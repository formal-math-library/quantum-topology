/-
Evaluation of maps out of a point.
-/
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Rows.FullPartMonomorphism
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Rows.LevelMaps

/-!
# Maps out of a point

Evaluation at the point identifies the maps out of a point into a simplicial set with the
simplicial set.  So homotopy pullback squares of cores of these maps are those of cores.

## Main results

* `HigherCat.Bridge.isIso_evalAt_point`
* `HigherCat.Bridge.isHomotopyPullback_coreMap_of_point`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory

namespace HigherCat.Bridge

/-- Evaluation of maps out of a point is an isomorphism. -/
theorem isIso_evalAt_point (v : (Δ[0] : SSet.{u}) _⦋0⦌) (X : SSet.{u}) : IsIso (evalAt v X) := by
  refine ⟨constMaps _ X, MonoidalClosed.uncurry_injective ?_, constMaps_evalAt v X⟩
  rw [MonoidalClosed.uncurry_natural_left, constMaps, MonoidalClosed.uncurry_curry, evalAt,
    whiskerLeft_snd, ← Category.assoc]
  have e : snd (Δ[0] : SSet.{u}) ((ihom (Δ[0] : SSet.{u})).obj X) ≫ lift (SSet.const v) (𝟙 _) =
      𝟙 _ :=
    CartesianMonoidalCategory.hom_ext _ _ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) (by simp)
  rw [e, Category.id_comp]

/-- A homotopy pullback square of cores of maps out of a point is one of cores. -/
theorem isHomotopyPullback_coreMap_of_point {W X Y Z : SSet.{u}} [SSet.Quasicategory W]
    [SSet.Quasicategory X] [SSet.Quasicategory Y] [SSet.Quasicategory Z] {a : W ⟶ X} {b : W ⟶ Y} {f : X ⟶ Z}
    {g : Y ⟶ Z} (w : a ≫ f = b ≫ g)
    (h : IsHomotopyPullback (SSet.coreMap ((ihom (Δ[0] : SSet.{u})).map a))
      (SSet.coreMap ((ihom (Δ[0] : SSet.{u})).map b))
      (SSet.coreMap ((ihom (Δ[0] : SSet.{u})).map f))
      (SSet.coreMap ((ihom (Δ[0] : SSet.{u})).map g))) :
    IsHomotopyPullback (SSet.coreMap a) (SSet.coreMap b) (SSet.coreMap f) (SSet.coreMap g) := by
  let v : (Δ[0] : SSet.{u}) _⦋0⦌ := SSet.stdSimplex.obj₀Equiv.symm 0
  have hwe : ∀ (V : SSet.{u}) [SSet.Quasicategory V], IsWeakEquivalence (SSet.coreMap (evalAt v V)) := by
    intro V _
    have := isIso_evalAt_point v V
    have : IsIso (SSet.coreMap (evalAt v V)) := ⟨SSet.coreMap (inv (evalAt v V)),
      by rw [← SSet.coreMap_comp, IsIso.hom_inv_id, SSet.coreMap_id],
      by rw [← SSet.coreMap_comp, IsIso.inv_hom_id, SSet.coreMap_id]⟩
    exact isWeakEquivalence_of_isIso _
  refine (isHomotopyPullback_iff_of_isWeakEquivalence (hwe W) (hwe X) (hwe Y) (hwe Z) ?_ ?_ ?_ ?_
    h.w (by rw [← SSet.coreMap_comp, ← SSet.coreMap_comp, w])).1 h
  all_goals rw [← SSet.coreMap_comp, ← SSet.coreMap_comp, evalAt_naturality]

/-- A homotopy monomorphism of cores of maps out of a point is one of cores. -/
theorem isHomotopyPullback_diag_coreMap_of_point {W X : SSet.{u}} [SSet.Quasicategory W]
    [SSet.Quasicategory X] {f : W ⟶ X}
    (h : IsHomotopyPullback (𝟙 _) (𝟙 _) (SSet.coreMap ((ihom (Δ[0] : SSet.{u})).map f))
      (SSet.coreMap ((ihom (Δ[0] : SSet.{u})).map f))) :
    IsHomotopyPullback (𝟙 _) (𝟙 _) (SSet.coreMap f) (SSet.coreMap f) := by
  rw [← SSet.coreMap_id W]
  refine isHomotopyPullback_coreMap_of_point (a := 𝟙 W) (b := 𝟙 W) rfl ?_
  rwa [CategoryTheory.Functor.map_id, SSet.coreMap_id]

end HigherCat.Bridge
