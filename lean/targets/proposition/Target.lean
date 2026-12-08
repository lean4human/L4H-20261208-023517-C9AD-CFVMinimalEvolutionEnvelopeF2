import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

universe u v w z

abbrev CFVMinimalEnvelopeF2.Product (V : Type*) [AddCommGroup V] [Module (ZMod 2) V] :=
  V →ₗ[ZMod 2] V →ₗ[ZMod 2] V

/-- An evolution product is commutative and has a basis with vanishing mixed products. -/
def CFVMinimalEnvelopeF2.IsEvolution {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (ν : CFVMinimalEnvelopeF2.Product V) : Prop :=
  (∀ x y, ν x y = ν y x) ∧
    ∃ (ι : Type) (b : Module.Basis ι (ZMod 2) V), ∀ i j, i ≠ j → ν (b i) (b j) = 0

/-- The embedding is injective and multiplicative, and its image contains the product span. -/
def CFVMinimalEnvelopeF2.IsEnvelope
    {A : Type u} [AddCommGroup A] [Module (ZMod 2) A]
    {E : Type v} [AddCommGroup E] [Module (ZMod 2) E]
    (μ : CFVMinimalEnvelopeF2.Product A) (ν : CFVMinimalEnvelopeF2.Product E)
    (f : A →ₗ[ZMod 2] E) : Prop :=
  CFVMinimalEnvelopeF2.IsEvolution ν ∧ Function.Injective f ∧
    (∀ x y, f (μ x y) = ν (f x) (f y)) ∧
    Submodule.span (ZMod 2) {p | ∃ x y, ν x y = p} ≤ LinearMap.range f

/-- Minimum dimension is taken among all finite-dimensional evolution envelopes. -/
def CFVMinimalEnvelopeF2.IsMinimalEnvelope
    {A : Type u} [AddCommGroup A] [Module (ZMod 2) A]
    {E : Type v} [AddCommGroup E] [Module (ZMod 2) E] [FiniteDimensional (ZMod 2) E]
    (μ : CFVMinimalEnvelopeF2.Product A) (ν : CFVMinimalEnvelopeF2.Product E)
    (f : A →ₗ[ZMod 2] E) : Prop :=
  CFVMinimalEnvelopeF2.IsEnvelope μ ν f ∧
    ∀ (H : Type z) [AddCommGroup H] [Module (ZMod 2) H] [FiniteDimensional (ZMod 2) H]
      (ξ : CFVMinimalEnvelopeF2.Product H) (g : A →ₗ[ZMod 2] H),
      CFVMinimalEnvelopeF2.IsEnvelope μ ξ g → Module.finrank (ZMod 2) E ≤ Module.finrank (ZMod 2) H

/-- The multiplicative linear equivalence intertwines the specified source embeddings. -/
def CFVMinimalEnvelopeF2.EquivalentOver
    {A : Type u} [AddCommGroup A] [Module (ZMod 2) A]
    {E : Type v} [AddCommGroup E] [Module (ZMod 2) E]
    {G : Type w} [AddCommGroup G] [Module (ZMod 2) G]
    (ν : CFVMinimalEnvelopeF2.Product E) (ξ : CFVMinimalEnvelopeF2.Product G)
    (f : A →ₗ[ZMod 2] E) (g : A →ₗ[ZMod 2] G) : Prop :=
  ∃ e : E ≃ₗ[ZMod 2] G, (∀ x y, e (ν x y) = ξ (e x) (e y)) ∧ ∀ x, e (f x) = g x

/-- CFV Question 5.8 and KMV Question 42, uniqueness clause, in dimension two over F₂. -/
def wishpool_target_prop : Prop :=
  ∀ (A : Type u) [AddCommGroup A] [Module (ZMod 2) A]
    (μ : CFVMinimalEnvelopeF2.Product A),
    Module.finrank (ZMod 2) A = 2 → (∀ x y, μ x y = μ y x) →
    (∃ (n : ℕ) (ν : CFVMinimalEnvelopeF2.Product (Fin n → ZMod 2))
        (f : A →ₗ[ZMod 2] (Fin n → ZMod 2)),
      CFVMinimalEnvelopeF2.IsMinimalEnvelope.{u, 0, z} μ ν f) ∧
    ∀ (E : Type v) [AddCommGroup E] [Module (ZMod 2) E] [FiniteDimensional (ZMod 2) E]
      (G : Type w) [AddCommGroup G] [Module (ZMod 2) G] [FiniteDimensional (ZMod 2) G]
      (ν : CFVMinimalEnvelopeF2.Product E) (ξ : CFVMinimalEnvelopeF2.Product G)
      (f : A →ₗ[ZMod 2] E) (g : A →ₗ[ZMod 2] G),
      CFVMinimalEnvelopeF2.IsMinimalEnvelope.{u, v, z} μ ν f →
      CFVMinimalEnvelopeF2.IsMinimalEnvelope.{u, w, z} μ ξ g →
      CFVMinimalEnvelopeF2.EquivalentOver ν ξ f g
