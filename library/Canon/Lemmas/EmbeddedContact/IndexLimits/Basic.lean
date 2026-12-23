/-
Families of surfaces with multiplicities in a symplectisation.
-/
import Canon.Lemmas.EmbeddedContact.Index.Homotopy

/-!
# Families of surfaces

A holomorphic current is a finite family of surfaces with multiplicities.  Its ends, its
intersections with discs and its index make sense for all surfaces with ends at closed orbits.

## Main definitions

* `EmbeddedContact.HasFamilyEnds α u d p m`: the family goes from the orbit set `p` to `m`.
* `EmbeddedContact.CountsDiscs α u d c`: the function `c` counts the intersections of discs with the
  family.
* `EmbeddedContact.HasFamilyIndex α J ψ u d p m I`: the index of the family.
* `EmbeddedContact.HasZeroCount α ψ v O n`: in the part `O` of the surface `v` the section `ψ` of
  the contact planes has `n` zeros.
-/

open Metric Set
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

variable {M K : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] (α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ)
  (J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x)
  (ψ : (x : M) → TangentSpace (𝓡 3) x) [Fintype K] (u : K → Parametrisation M) (d : K → ℕ)

/-- The ends of the surfaces `u k`, with the multiplicities `d k`, add up to the orbit set `p` at
plus infinity and to `m` at minus infinity. -/
def HasFamilyEnds (p m : Set M →₀ ℕ) : Prop :=
  ∃ P N : K → (Set M →₀ ℕ), (∀ k, (u k).HasEnds α (P k) (N k)) ∧
    p = ∑ k, d k • P k ∧ m = ∑ k, d k • N k

/-- The function `c` counts the intersections of the surfaces `u k`, with the multiplicities `d k`,
with smooth discs that have their boundary off the surfaces. -/
def CountsDiscs (c : (ℂ → ℝ × M) → ℤ) : Prop :=
  ∀ D : ℂ → ℝ × M, ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ D →
    (∀ k, ∀ w, ‖w‖ = 1 → D w ∉ (u k).image) →
      ∃ n : K → ℤ, (∀ k, HasIntersectionNumber α ((u k).interior ×ˢ ball 0 1) (u k).map D (n k)) ∧
        c D = ∑ k, d k * n k

/-- The index of the surfaces `u k` with the multiplicities `d k`, which go from the orbit set `p`
to the orbit set `m`, in the frame `ψ` over these orbits. -/
def HasFamilyIndex (p m : Set M →₀ ℕ) (I : ℤ) : Prop :=
  ∃ (c : K → ℤ) (q : K → K → ℤ) (n : Set M → ℕ → ℤ),
    (∀ k, HasRelativeChernNumber α ψ (u k) (c k)) ∧
    (∀ k l, HasRelativeIntersection α ψ (u k) (u l) (q k l)) ∧
    (∀ C ∈ p.support ∪ m.support, ∀ k ∈ Finset.Icc 1 (max (p C) (m C)),
      HasOrbitIndex α J ψ C k (n C k)) ∧
    I = indexValue d c q n p m

/-- In the open part `O` of the surface `v` the section `ψ` of the contact planes has `n` zeros,
counted with signs after a change of the section inside a compact subset of `O`. -/
def HasZeroCount (v : Parametrisation M) (O : Set v.Domain) (n : ℤ) : Prop :=
  ∃ (s : v.Domain → EuclideanSpace ℝ (Fin 3)) (K : Set v.Domain), IsCompact K ∧ K ⊆ O ∧
    ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 3).tangent ∞
      (fun z => (⟨(v.map z).2, s z⟩ : TangentBundle (𝓡 3) M)) v.interior ∧
    (∀ z ∈ v.interior, α (v.map z).2 (fun _ => s z) = 0) ∧
    (∀ z ∈ v.interior \ K, s z = ψ (v.map z).2) ∧
    ∃ Z : Finset v.Domain, (Z : Set v.Domain) = {z ∈ O | s z = 0} ∧
      (∀ z ∈ Z, zeroSign α (fun z' => (v.map z').2) s z ≠ 0) ∧
      ∑ z ∈ Z, zeroSign α (fun z' => (v.map z').2) s z = n

end EmbeddedContact
