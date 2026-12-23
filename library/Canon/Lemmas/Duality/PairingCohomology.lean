/-
The cohomology with compact support of a space, on classes: cocycles and coboundaries on the
whole space, and the endomorphism induced by a homeomorphism.
-/
import Canon.Lemmas.Duality.CupPairingInvariance
import Canon.Lemmas.LinearAlgebra.Subquotient

/-!
# The cohomology with compact support, on classes

The cohomology with compact support `H_c^q(M; ℚ)` of a space `M` is taken as the subquotient of
the rational cocycles with compact support by the coboundaries of the cochains with compact
support.  This file identifies the cocycles and coboundaries on the whole space with the cocycles
and coboundaries, and defines the endomorphism of `H_c^q(M; ℚ)` induced by a homeomorphism of
`M`.  The cup pairing of an oriented manifold on classes, with `H^j(M; ℚ)` in the first variable
and `H_c^q(M; ℚ)` in the second, is `AlgebraicTopology.Oriented.cohomologyCupPairing`.

## Main definitions

* `AlgebraicTopology.compactSupportCohomologyMap`: the endomorphism of the cohomology with
  compact support induced by a homeomorphism.

## Main statements

* `AlgebraicTopology.cocyclesOn_univ`, `AlgebraicTopology.coboundariesOn_univ`: on the whole
  space, the cocycles and coboundaries on a set are the cocycles and the coboundaries.
-/

open Set Submodule

universe u

noncomputable section

namespace AlgebraicTopology

section Univ

variable {M : Type u} [TopologicalSpace M]

/-- The cocycles on the whole space are the cocycles. -/
theorem cocyclesOn_univ (j : ℕ) : cocyclesOn (univ : Set M) j = singularCocyclesB ℚ M ℚ j := by
  ext ψ
  rw [mem_cocyclesOn, isVanishingOn_univ_iff, singularCocyclesB, LinearMap.mem_ker]

/-- The coboundaries on the whole space are the coboundaries. -/
theorem coboundariesOn_univ (j : ℕ) :
    coboundariesOn (univ : Set M) j = singularCoboundariesB ℚ M ℚ j := by
  ext ψ
  cases j with
  | zero =>
    rw [mem_coboundariesOn_zero, isVanishingOn_univ_iff]
    exact (Submodule.mem_bot ℚ).symm
  | succ i =>
    rw [mem_coboundariesOn_succ]
    simp_rw [isVanishingOn_univ_iff, sub_eq_zero]
    exact ⟨fun ⟨β, h⟩ => ⟨β, h.symm⟩, fun ⟨β, h⟩ => ⟨β, h.symm⟩⟩

/-- The pull-back along a homeomorphism of a cocycle with compact support is a cocycle with
compact support. -/
theorem singularCochainMap_mem_compactSupportCocycles_univ (f : M ≃ₜ M) {q : ℕ}
    (φ : singularCochain M ℚ q) (hφ : φ ∈ compactSupportCocycles (univ : Set M) q) :
    singularCochainMap ℚ ℚ q (f : C(M, M)) φ ∈ compactSupportCocycles (univ : Set M) q :=
  singularCochainMap_mem_compactSupportCocycles f hφ

/-- The pull-back along a homeomorphism of the coboundary of a cochain with compact support is
the coboundary of a cochain with compact support. -/
theorem singularCochainMap_mem_compactSupportCoboundaries_univ (f : M ≃ₜ M) {q : ℕ}
    (φ : singularCochain M ℚ q) (hφ : φ ∈ compactSupportCoboundaries (univ : Set M) q) :
    singularCochainMap ℚ ℚ q (f : C(M, M)) φ ∈ compactSupportCoboundaries (univ : Set M) q := by
  cases q with
  | zero =>
    rw [mem_compactSupportCoboundaries_zero] at hφ ⊢
    rw [hφ, map_zero]
  | succ m =>
    obtain ⟨γ, hγ, rfl⟩ := mem_compactSupportCoboundaries_succ.1 hφ
    exact mem_compactSupportCoboundaries_succ.2 ⟨singularCochainMap ℚ ℚ m (f : C(M, M)) γ,
      singularCochainMap_mem_compactSupportCochains f hγ,
      (singularCochainMap_singularCoboundary ℚ ℚ m (f : C(M, M)) γ).symm⟩

/-- The endomorphism of the cohomology with compact support induced by a homeomorphism `f`: the
class of a cocycle with compact support goes to the class of its pull-back along `f`. -/
def compactSupportCohomologyMap (q : ℕ) (f : M ≃ₜ M) :
    Module.End ℚ (Subquotient (compactSupportCocycles (univ : Set M) q)
      (compactSupportCoboundaries univ q)) :=
  Subquotient.map (singularCochainMap ℚ ℚ q (f : C(M, M)))
    (singularCochainMap_mem_compactSupportCocycles_univ f)
    fun φ _ hφ => singularCochainMap_mem_compactSupportCoboundaries_univ f φ hφ

/-- The endomorphism induced by a homeomorphism `f` sends the class of a cocycle with compact
support to the class of its pull-back along `f`. -/
theorem compactSupportCohomologyMap_mk (q : ℕ) (f : M ≃ₜ M) {φ : singularCochain M ℚ q}
    (hφ : φ ∈ compactSupportCocycles (univ : Set M) q) :
    compactSupportCohomologyMap q f (Subquotient.mk hφ) =
      Subquotient.mk (singularCochainMap_mem_compactSupportCocycles_univ f φ hφ) :=
  rfl

end Univ

end AlgebraicTopology
