/-
The Chern classes of a complex vector bundle in singular cohomology with integer coefficients.
-/
import Canon.AlgebraicTopology.ComplexGenerator
import Canon.Topology.VectorBundle.CanonicalQuotient

/-!
# Integral Chern classes

The Chern classes of a complex vector bundle `V` of rank `n` over a space `B` are defined by
induction on the rank.  The class `c_n(V)` is the Euler class of `V` with its complex orientation.
The lower classes are those that the projection of the nonzero vectors `V₀` to `B` pulls back to the
classes of the bundle of rank `n - 1` over `V₀` whose fibre over `v` is the quotient by the line of
`v`.

## Main definitions

* `ComparisonTheorems.FramingNumber.IsTopChernClass`: the Euler class of a complex vector bundle.
* `ComparisonTheorems.FramingNumber.IsChernClass`: the Chern classes of a complex vector bundle.
-/

open AlgebraicTopology Bundle Module

noncomputable section

namespace ComparisonTheorems.FramingNumber

section Chern

variable {B : Type} [TopologicalSpace B] (F : Type) [NormedAddCommGroup F] [NormedSpace ℂ F]
  (V : B → Type) [∀ b, AddCommGroup (V b)] [∀ b, Module ℂ (V b)] [∀ b, TopologicalSpace (V b)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V]

/-- The map `z ↦ (b, φ z)` of `ℂ^n` into the total space given by a linear identification `φ` of
`ℂ^n` with the fibre over `b`. -/
def fibreFrame {n : ℕ} (b : B) (φ : (Fin n → ℂ) ≃L[ℂ] V b) : C(Fin n → ℂ, TotalSpace F V) :=
  ⟨fun z => ⟨b, φ z⟩, (FiberBundle.continuous_totalSpaceMk F V b).comp φ.continuous⟩

omit [NormedSpace ℂ F] in
/-- A linear identification carries the vectors other than zero to nonzero vectors. -/
theorem mapsTo_fibreFrame {n : ℕ} (b : B) (φ : (Fin n → ℂ) ≃L[ℂ] V b) :
    Set.MapsTo (fibreFrame F V b φ) ({0}ᶜ : Set (Fin n → ℂ)) (nonzeroVectors F V) :=
  fun _ hz h => hz (φ.map_eq_zero_iff.1 h)

/-- A class `u` of degree `2n` of the total space relative to the nonzero vectors is a Thom class
when its restriction along every linear identification of `ℂ^n` with a fibre is the class of the
complex orientation. -/
def IsThomClass (n : ℕ)
    (u : relativeCohomology ℤ (TotalSpace F V) ℤ (nonzeroVectors F V) (2 * n)) : Prop :=
  ∀ (b : B) (φ : (Fin n → ℂ) ≃L[ℂ] V b),
    relativeCohomology.map ℤ ℤ (2 * n) (fibreFrame F V b φ) (mapsTo_fibreFrame F V b φ) u =
      relativeCohomology.complexGenerator n

/-- A class `c` of `H^{2n}(B; ℤ)` is the top Chern class of the complex vector bundle `V` of rank
`n`, its Euler class for the complex orientation: there is exactly one class relative to the
nonzero vectors, the Thom class, that restricts on every fibre to the class of the complex
orientation, and `c` is the only class that the projection pulls back to the absolute class of the
Thom class. -/
def IsTopChernClass (n : ℕ) (c : singularCohomologyB ℤ B ℤ (2 * n)) : Prop :=
  finrank ℂ F = n ∧
    ∃ u, (∀ v, IsThomClass F V n v ↔ v = u) ∧
      ∀ x, singularCohomologyB.map ℤ ℤ (2 * n) ⟨π F V, FiberBundle.continuous_proj F V⟩ x =
        relativeCohomology.forget ℤ (TotalSpace F V) ℤ (nonzeroVectors F V) (2 * n) u ↔ x = c

/-- The projection of the nonzero vectors to the base, as a continuous map. -/
def nonzeroProjection : C(nonzeroVectors F V, B) :=
  ⟨fun v => v.1.proj, (FiberBundle.continuous_proj F V).comp continuous_subtype_val⟩

end Chern

/-- A class `c` of `H^{2i}(B; ℤ)` is the Chern class `c_i` of the complex vector bundle `V` of rank
`i + k`.  For `k = 0` it is the top Chern class.  Otherwise it is the only class that the
projection of the nonzero vectors to `B` pulls back to the class `c_i` of the bundle of rank
`i + k - 1` over the nonzero vectors. -/
def IsChernClassOfCorank : ℕ → ∀ {B : Type} [TopologicalSpace B] (F : Type)
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F] (V : B → Type)
    [∀ b, AddCommGroup (V b)] [∀ b, Module ℂ (V b)] [∀ b, TopologicalSpace (V b)]
    [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℂ F V] (i : ℕ),
    singularCohomologyB ℤ B ℤ (2 * i) → Prop
  | 0, _, _, F, _, _, _, V, _, _, _, _, _, _, i, c => IsTopChernClass F V i c
  | k + 1, _, _, F, _, _, _, V, _, _, _, _, _, _, i, c =>
    ∃ c₀, IsChernClassOfCorank k (canonicalQuotient.ModelFiber F) (canonicalQuotient.Fiber F V) i c₀ ∧
      ∀ x, singularCohomologyB.map ℤ ℤ (2 * i) (nonzeroProjection F V) x = c₀ ↔ x = c

/-- A class `c` of `H^{2i}(B; ℤ)` is the **Chern class** `c_i(V)` of the complex vector bundle `V` of
rank `n` over `B`.  For `i = n` it is the Euler class of `V` with its complex orientation.  For
`i < n` it is the only class that the projection `V₀ → B` of the nonzero vectors pulls back to the
class `c_i` of the canonical bundle over `V₀`, of rank `n - 1`, whose fibre over `v` is the quotient
by the line of `v`.  For `i > n` it is zero.

Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.331.
See more: Wikipedia, Chern class; Miller, Lectures on Algebraic Topology
Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.332.
See more: Wikipedia, Chern class; Miller, Lectures on Algebraic Topology
Convention: a relation between the bundle and the class, as existence and uniqueness are theorems; `V` is a vector bundle of constant rank `n`, the dimension of its model fibre; its fibres carry the orientation of `v₁, i v₁, …, vₙ, i vₙ`. -/
def IsChernClass {B : Type} [TopologicalSpace B] (F : Type) [NormedAddCommGroup F]
    [NormedSpace ℂ F] [FiniteDimensional ℂ F] (V : B → Type) [∀ b, AddCommGroup (V b)]
    [∀ b, Module ℂ (V b)] [∀ b, TopologicalSpace (V b)] [TopologicalSpace (TotalSpace F V)]
    [FiberBundle F V] [VectorBundle ℂ F V] (i : ℕ) (c : singularCohomologyB ℤ B ℤ (2 * i)) : Prop :=
  (∃ k, finrank ℂ F = i + k ∧ IsChernClassOfCorank k F V i c) ∨ finrank ℂ F < i ∧ c = 0

end ComparisonTheorems.FramingNumber
