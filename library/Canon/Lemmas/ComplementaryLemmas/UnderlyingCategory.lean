import Canon.AlgebraicTopology.Quasicategory.SymmetricMonoidal.Basic
import Canon.Lemmas.InfinityCat.NFinOperad

/-!
# The two forms of the underlying ∞-category

The fibre over `⟨1⟩` of a map to the finite pointed sets is a subcomplex and a pullback.

## Main definitions

* `ComplementaryLemmas.underlyingCategoryIso`: the isomorphism of the two forms.
-/

universe u

open CategoryTheory SSet Limits InfinityCat

namespace ComplementaryLemmas

/-- The underlying ∞-category does not depend on the choice of the nerve of pointed finite sets. -/
noncomputable def underlyingCategoryIso {C : SSet.{u}} (q : C ⟶ NFin.{u}) :
    (underlying q : SSet.{u}) ≅ underlyingCategory (q ≫ nfinIso.hom) where
  hom := pullback.lift (underlying q).ι (stdSimplex.isTerminalObj₀.from _) (by
    rw [← Category.assoc, fibre_ι_comp, const_comp, comp_const, nfinIso_hom_pt])
  inv := Subcomplex.lift (underlyingι _) (range_le_fibre _ _ _ (by
    rw [← cancel_mono nfinIso.hom, Category.assoc, pullback.condition, comp_const, const_comp,
      nfinIso_hom_pt]))
  hom_inv_id := by
    rw [← cancel_mono (underlying q).ι, Category.assoc, Subcomplex.lift_ι, pullback.lift_fst,
      Category.id_comp]
  inv_hom_id := pullback.hom_ext
    (by rw [Category.assoc, pullback.lift_fst, Subcomplex.lift_ι, Category.id_comp])
    (stdSimplex.isTerminalObj₀.hom_ext _ _)

end ComplementaryLemmas
