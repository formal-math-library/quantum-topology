import Canon.AlgebraicTopology.Quasicategory.IndCompletion
import Canon.Bridge.Proofs.InfinityCat.IndCompletion.Restriction
import Canon.Bridge.Proofs.InfinityCat.Presheaves.Smallness

/-!
# Presheaves with filtered slices are Ind-objects

Let `j` be a map of a small infinity-category `C` to its presheaves whose values are representable.
A presheaf at which `j` is dense and whose slice `C ×_P P_{/X}` is filtered is a colimit of
representable presheaves over a small filtered shape, so it lies in the Ind-category.

See more: Lurie, *Higher topos theory*, Corollary 5.3.5.4.

## Main results

* `InfinityCat.mem_indCategory_of_isExtendedAt`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Cardinal
open SSet (mapCollage)
open SSet.mapCollage (IsSource inclSource inclBase proj toSlice)
open InfinityCat.KanExtensions (IsExtendedAt comma commaProj collageCone ι₀_collageCone)

universe w

namespace InfinityCat

/-- A presheaf at which a map with representable values is dense, with filtered slice, is an
Ind-object. -/
theorem mem_indCategory_of_isExtendedAt {C : SSet.{w + 1}} [∀ n, Small.{w} (C.obj n)]
    [SSet.Quasicategory (SSet.presheaves.{w} C)] (j : C ⟶ SSet.presheaves.{w} C)
    (hj : ∀ c : C _⦋0⦌, SSet.presheaves.IsRepresentable (j.app _ c))
    {X : (SSet.presheaves.{w} C) _⦋0⦌}
    (hd : IsExtendedAt (IsSource j) (proj j) ((inclBase j).app _ X))
    (hfil : SSet.IsCardinalFiltered.{w} ℵ₀ (comma j X)) {hκ : (ℵ₀ : Cardinal.{w}).IsRegular} :
    X ∈ (SSet.indCategory C ℵ₀ hκ).obj (op ⦋0⦌) := by
  intro f P hrep hclosed
  rw [show f = 𝟙 _ from SimplexCategory.isTerminalZero.hom_ext _ _, op_id,
    Functor.map_id_apply]
  obtain ⟨c, hc, hx⟩ := SSet.exists_coconeCylinder_eq (p := SSet.ι₀ ≫ _)
    (KanExtensions.sliceCylinder (IsSource j) ((inclBase j).app _ X) ≫ proj j)
    ((proj j).app _ ((inclBase j).app _ X)) rfl
    (isColimitCocone_iff_isColimitCylinder.2 hd).choose
  have hcol : SSet.IsColimitCocone c := by
    have h := isColimitCocone_iff_isColimitCylinder.2 hd
    rw [← hc, ← hx] at h
    exact h.sset
  have hX : (proj j).app _ ((inclBase j).app _ X) = X :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (SSet.mapCollage.inclBase_proj j) _) X
  rw [← hX, ← hx]
  refine hclosed _ (small_collage_slice j (hasSmallSimplices_presheaves C) X) _ c
    (hfil.of_iso (asIso (toSlice j X))) hcol fun k => ?_
  obtain ⟨z, rfl⟩ : ∃ z, (toSlice j X).app _ z = k :=
    ⟨_, ConcreteCategory.congr_hom (NatTrans.congr_app (IsIso.inv_hom_id (toSlice j X)) _) k⟩
  have e : toSlice j X ≫ SSet.ι₀ ≫
      KanExtensions.sliceCylinder (IsSource j) ((inclBase j).app _ X) ≫ proj j =
      commaProj j X ≫ j := by
    calc _ = (SSet.ι₀ ≫ collageCone j X) ≫ proj j := by
          rw [← SSet.ι₀_comp_assoc]; simp only [Category.assoc]
      _ = _ := by rw [ι₀_collageCone, Category.assoc, SSet.mapCollage.inclSource_proj]
  have hz := ConcreteCategory.congr_hom (NatTrans.congr_app e (op ⦋0⦌)) z
  exact hrep _ (hz ▸ hj _)

end InfinityCat
