/-
The Rosati involution is the adjoint for the form of a polarization.
-/
import Canon.Lemmas.ComplementaryLemmas.WeilPairing.PolarizationForm

/-!
# The Rosati involution is an adjoint

Let `p` be a polarization of an abelian variety `A`. An endomorphism `u` of `A` up to isogeny and
its image `u†` under the Rosati involution are adjoint for the form of `p`.

* `ComplementaryLemmas.WeilPairing.polarizationForm_rosati`: `ψ_p(ux, y) = ψ_p(x, u†y)`.
-/

universe u

open CategoryTheory MonoidalCategory MonObj AlgebraicGeometry
open scoped TensorProduct

noncomputable section

namespace ComplementaryLemmas.WeilPairing

variable {K : Type u} [Field K] {A : IsogenyCategory K ℚ} (N : NeronSeveri A) (e : N.WeilPairing)

/-- **The Rosati involution is the adjoint for the form of the polarization.** -/
theorem polarizationForm_rosati [CharZero K] {p : ℚ ⊗[ℤ] N.carrier} (hp : N.IsPolarization p)
    (u : End A) (x y : rationalAdelicTateModule A.toOver) :
    N.polarizationForm e p (IsogenyCategory.tateMap u x) y =
      N.polarizationForm e p x (IsogenyCategory.tateMap (N.rosati hp u) y) := by
  have := ComplementaryLemmas.isIso_homQ N hp
  have h : N.rosati hp u ≫ N.homQ p = N.homQ p ≫ (N.dualEnd u).unop := by
    rw [AlgebraicGeometry.NeronSeveri.rosati, AlgebraicGeometry.NeronSeveri.rosatiOf,
      Category.assoc, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  have h' := LinearMap.congr_fun (congrArg IsogenyCategory.tateMap h) y
  rw [tateMap_comp, tateMap_comp, LinearMap.comp_apply, LinearMap.comp_apply] at h'
  rw [polarizationForm_apply, polarizationForm_apply, toLinearMap_dualEnd, h']

end ComplementaryLemmas.WeilPairing

end
