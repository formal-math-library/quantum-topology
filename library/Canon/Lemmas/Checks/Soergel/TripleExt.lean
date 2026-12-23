/-
The triply graded homology of a complex of bimodules is the homology of a complex of `Ext` groups.
-/
import Canon.Lemmas.Checks.Soergel.GradedHomology
import Canon.Lemmas.Checks.Soergel.HochschildExt

/-!
# Triply graded homology from `Ext`

The triply graded homology `HHH(M)` of a complex `M` of graded bimodules over the polynomial ring
`R` is obtained by applying `Ext_{R ⊗ R}(R, -)` to every term of `M` and taking the homology of the
resulting complexes.

## Main definitions

* `Checks.Hochschild.extFunctor k n j`: the functor `Ext_{R ⊗ R}(R, -)` of degree `j`.
* `Checks.Hochschild.tripleEquivExt`.
-/

open CategoryTheory Abelian DirectSum Soergel BimoduleComplex
open scoped ModuleCat.Algebra

noncomputable section

namespace Checks.Hochschild

section Functor

variable (k : Type) [CommRing k] (n j : ℕ)

/-- The functor `Ext_{R ⊗ R}(R, -)` of degree `j`, for the polynomial ring `R` in `n` variables. -/
def extFunctor : ModuleCat.{0} (Env k n) ⥤ ModuleCat.{0} k where
  obj N := ModuleCat.of k (Ext (ringModule k n) N j)
  map f := ModuleCat.ofHom (Ext.postcompOfLinear (Ext.mk₀ f) k (ringModule k n) (add_zero j))
  map_id N := ModuleCat.hom_ext (LinearMap.ext fun x => by simp)
  map_comp f g := ModuleCat.hom_ext (LinearMap.ext fun x => by simp)

instance : (extFunctor k n j).Additive where
  map_add {_ _ f g} := ModuleCat.hom_ext (LinearMap.ext fun x =>
    (congrArg (fun y => Ext.comp x y (add_zero j)) (Ext.mk₀_add f g)).trans (Ext.comp_add _ _ _ _))

end Functor

variable {k : Type} [CommRing k] {n : ℕ} (M : BimoduleComplex k n) (j : ℕ)

/-- The complex `Ext_{R ⊗ R}(R, M)`, for the terms of a complex `M` of bimodules. -/
def extComplex : CochainComplex (ModuleCat.{0} k) ℤ :=
  ((extFunctor k n j).mapHomologicalComplex (ComplexShape.up ℤ)).obj (termComplex M)

/-- The differential of the complex of `Ext` groups is the map that the differential of `M` induces
on Hochschild cohomology. -/
theorem extComplex_d_apply (a b b' : ℤ) (hb : b + 1 = b') (x : M.hochschildCohomology a j b) :
    (extComplex M j).d b b' (cohomologyEquivExt M j b (lof k ℤ _ a x)) =
      cohomologyEquivExt M j b' (lof k ℤ _ a (M.hochschildMap a j b b' hb x)) := by
  subst hb
  exact (congrArg (fun f => (extFunctor k n j).map f _) (termComplex_d M b)).trans
    (cohomologyEquivExt_lof_hochschildMap a x).symm

/-- **Triply graded homology from `Ext`.** -/
def tripleEquivExt (b : ℤ) : (⨁ a : ℤ, HHH M a j b) ≃ₗ[k] (extComplex M j).homology b :=
  directSumEquivHomology (fun a b b' hb => M.hochschildMap a j b b' hb) (cohomologyEquivExt M j)
    (extComplex_d_apply M j) b

end Checks.Hochschild
