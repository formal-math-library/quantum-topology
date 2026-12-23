import Canon.Bridge.Proofs.HigherCat.PointedMorita.Instance.BindingCellMaps
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Instance.BindingPoints
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Planar.DeletionPaths
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Planar.EmptyVertex

/-!
# Chains of curves in the first direction

At the indices `([a], [0], [0])` a curve over `[a]` in the first direction gives, at a point of
the one-point shape, a chain of the ground diagram. Restrictions and pushes carry these chains to
those of restricted curves, and the arrows of paths to those of the images of the paths; deleting
visits gives arrows with exact images.

## Main definitions and results

* `HigherCat.Bridge.fstPoint`, with `HigherCat.Bridge.map_fstPoint`
* `HigherCat.Bridge.exists_pathHom`, `HigherCat.Bridge.arrow_map_pathHom`
* `HigherCat.Bridge.exists_deletesHom`
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat.Bridge

open Canon (bindingShape bindingMap)
open Canon.Planar (Curve curveVertex deletesPath)
open GammaFibred

/-- The collapse of the first index to a point. -/
abbrev fstShrink (a : ℕ) : bindingShape a 0 ⟶ bindingShape 0 0 :=
  bindingMap (SimplexCategory.const ⦋a⦌ ⦋0⦌ 0) (𝟙 ⦋0⦌)

/-- The indices of short chains are short. -/
theorem bindingShape_fst_len_le_one {a : ℕ} (ha : a ≤ 1) (i : Fin 2) :
    (bindingShape a 0 i.castSucc).len ≤ 1 :=
  match i with
  | 0 => ha
  | 1 => zero_le_one

variable (S : Canon.SymmetricMonoidalQuasicategory.{u})
  (hgood : Canon.HasGoodEnRelativeTensorProducts (S.underlyingEn 2))

section Paths

variable {q q' : SegalGamma} {a a' : ℕ}

/-- A path of points gives an arrow of ground chains between its ends. -/
theorem exists_pathHom
    (P : Δ[1] ⟶ (S.moritaGamma 2).obj (toCanonGamma.obj q, op (bindingShape a 0)))
    {s t : ((S.moritaGamma 2).obj (toCanonGamma.obj q, op (bindingShape a 0))) _⦋0⦌}
    (h₀ : intervalVertex 0 ≫ P = SSet.const s) (h₁ : intervalVertex 1 ≫ P = SSet.const t) :
    ∃ f : groundObj S hgood q a s ⟶ groundObj S hgood q a t,
      HoPoint.arrow f = pathArrow (P ≫ toCells S q a 0) :=
  HoPoint.exists_arrow_eq (pathArrow (P ≫ toCells S q a 0))
    (p := groundObj S hgood q a s) (q := groundObj S hgood q a t)
    (by
      refine (congrArg SSet.yonedaEquiv ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ toCells S q a 0) h₀))).trans ?_
      rw [SSet.const_comp, SSet.yonedaEquiv_const]
      rfl)
    (by
      refine (congrArg SSet.yonedaEquiv ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ toCells S q a 0) h₁))).trans ?_
      rw [SSet.const_comp, SSet.yonedaEquiv_const]
      rfl)

/-- The image of the arrow of a path is that of the image of the path. -/
theorem arrow_map_pathHom (f : q ⟶ q') (θ : ⦋a'⦌ ⟶ ⦋a⦌)
    {s t : ((S.moritaGamma 2).obj (toCanonGamma.obj q, op (bindingShape a 0))) _⦋0⦌}
    {v : groundObj S hgood q a s ⟶ groundObj S hgood q a t}
    {P : Δ[1] ⟶ (S.moritaGamma 2).obj (toCanonGamma.obj q, op (bindingShape a 0))}
    (hv : HoPoint.arrow v = pathArrow (P ≫ toCells S q a 0))
    {P' : Δ[1] ⟶ (S.moritaGamma 2).obj (toCanonGamma.obj q', op (bindingShape a' 0))}
    (hP : P ≫ (S.moritaGamma 2).map
      (Prod.mkHom (toCanonGamma.map f) (bindingMap θ (𝟙 ⦋0⦌)).op) = P') :
    HoPoint.arrow (((hoFunctor (isSegalDiagram_ground (isSegalDiagram_bindingCells S hgood))).map
        ((f, θ.op) : (q, op ⦋a⦌) ⟶ (q', op ⦋a'⦌))).toFunctor.map v) =
      pathArrow (P' ≫ toCells S q' a' 0) := by
  refine (arrow_hoFunctor_map _ _ _).trans ?_
  refine (congrArg (HoArrow.map _) hv).trans ?_
  refine (pathArrow_map ((((moritaCells S 2 1).map f).app (op ⦋a⦌)).app (op ⦋0⦌) ≫
    (((moritaCells S 2 1).obj q').map θ.op).app (op ⦋0⦌)) _).trans (congrArg pathArrow ?_)
  refine Eq.trans ?_ (congrArg (· ≫ toCells S q' a' 0) hP)
  refine (Category.assoc _ _ _).trans ((congrArg (P ≫ ·) ?_).trans (Category.assoc _ _ _).symm)
  refine Eq.trans ?_ (toCells_map S f θ (𝟙 ⦋0⦌))
  refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_)
  exact ((congrArg (_ ≫ ·) (CategoryTheory.Functor.map_id _ _)).trans (Category.comp_id _)).symm

end Paths

section Curves

variable {q q' : SegalGamma} {a a' : ℕ}
  (x : ((S.moritaGamma 2).obj (Canon.SegalGamma.mk 1, op (bindingShape 0 0))) _⦋0⦌)

/-- The cell of a curve in the first direction at a point. -/
noncomputable abbrev fstVertexPoint
    (C : Curve (Canon.SegalGamma.mk 1) (toCanonGamma.obj q) ⦋a⦌) (hC : C.IsValid) (ha : a ≤ 1) :
    ((S.moritaGamma 2).obj (toCanonGamma.obj q, op (bindingShape a 0))) _⦋0⦌ :=
  curveVertex C hC (fstShrink a) (0 : Fin 2) (𝟙 ⦋a⦌) hgood (bindingShape_fst_len_le_one ha) x

/-- Its chain. -/
noncomputable abbrev fstPoint
    (C : Curve (Canon.SegalGamma.mk 1) (toCanonGamma.obj q) ⦋a⦌) (hC : C.IsValid) (ha : a ≤ 1) :
    (hoFunctor (isSegalDiagram_ground (isSegalDiagram_bindingCells S hgood))).obj (q, op ⦋a⦌) :=
  groundObj S hgood q a (fstVertexPoint S hgood x C hC ha)

/-- Any collapse gives the same cell. -/
theorem curveVertex_eq_fstVertexPoint
    {C : Curve (Canon.SegalGamma.mk 1) (toCanonGamma.obj q) ⦋a⦌} (hC : C.IsValid) (ha : a ≤ 1)
    (r : bindingShape a 0 ⟶ bindingShape 0 0)
    (hv : ∀ i : Fin 2, (bindingShape a 0 i.castSucc).len ≤ 1) :
    curveVertex C hC r (0 : Fin 2) (𝟙 ⦋a⦌) hgood hv x = fstVertexPoint S hgood x C hC ha := by
  rw [hom_bindingShape_zero_ext r (fstShrink a)]

variable {C : Curve (Canon.SegalGamma.mk 1) (toCanonGamma.obj q) ⦋a⦌}
  {C' : Curve (Canon.SegalGamma.mk 1) (toCanonGamma.obj q') ⦋a'⦌}
  (hC : C.IsValid) (hC' : C'.IsValid) (ha : a ≤ 1) (ha' : a' ≤ 1) (f : q ⟶ q')
  (θ : ⦋a'⦌ ⟶ ⦋a⦌) {ψ : toCanonGamma.obj q ⟶ toCanonGamma.obj q'}

/-- The image of the chain of a curve is that of the restricted and pushed curve. -/
theorem map_fstPoint (hψ : toCanonGamma.map f = ψ) (R : Curve.Restricts C' C θ (𝟙 _) ψ) :
    ((hoFunctor (isSegalDiagram_ground (isSegalDiagram_bindingCells S hgood))).map
        ((f, θ.op) : (q, op ⦋a⦌) ⟶ (q', op ⦋a'⦌))).toFunctor.obj (fstPoint S hgood x C hC ha) =
      fstPoint S hgood x C' hC' ha' := by
  subst hψ
  refine (map_groundObj S hgood f θ _).trans (congrArg (groundObj S hgood q' a') ?_)
  refine (Canon.Planar.map_curveVertex_restricts hgood hC hC' R (fstShrink a) (0 : Fin 2) (𝟙 ⦋a⦌)
    (bindingMap θ (𝟙 ⦋0⦌)) (𝟙 ⦋a'⦌)
    ((Category.id_comp θ).trans (Category.comp_id θ).symm) (bindingShape_fst_len_le_one ha)
    (bindingShape_fst_len_le_one ha') x).trans ?_
  exact curveVertex_eq_fstVertexPoint S hgood x hC' ha' _ _

variable {D : Curve (Canon.SegalGamma.mk 1) (toCanonGamma.obj q) ⦋a⦌}
  {D' : Curve (Canon.SegalGamma.mk 1) (toCanonGamma.obj q') ⦋a'⦌}
  (hD : D.IsValid) (hD' : D'.IsValid) (P : Curve.Deletes D C) (P' : Curve.Deletes D' C')

/-- The path of a deletion in the first direction. -/
noncomputable abbrev fstPath :
    Δ[1] ⟶ (S.moritaGamma 2).obj (toCanonGamma.obj q, op (bindingShape a 0)) :=
  deletesPath hC hD (fstShrink a) (0 : Fin 2) (𝟙 ⦋a⦌) hgood (bindingShape_fst_len_le_one ha) P x

/-- Deleting visits gives an arrow of chains. -/
theorem exists_deletesHom :
    ∃ v : fstPoint S hgood x C hC ha ⟶ fstPoint S hgood x D hD ha,
      HoPoint.arrow v = pathArrow (fstPath S hgood x hC ha hD P ≫ toCells S q a 0) :=
  exists_pathHom S hgood _ (Canon.Planar.deletesPath_zero _ _ _ _ _ _ _ _ _)
    (Canon.Planar.deletesPath_one _ _ _ _ _ _ _ _ _)

/-- Restrictions and pushes carry the path of a deletion to that of the restricted one. -/
theorem map_fstPath (hψ : toCanonGamma.map f = ψ) (RC : Curve.Restricts C' C θ (𝟙 _) ψ)
    (RD : Curve.Restricts D' D θ (𝟙 _) ψ)
    (hkeep : ∀ t, RC.under (P'.keep t) = P.keep (RD.under t)) :
    fstPath S hgood x hC ha hD P ≫
        (S.moritaGamma 2).map (Prod.mkHom (toCanonGamma.map f) (bindingMap θ (𝟙 ⦋0⦌)).op) =
      fstPath S hgood x hC' ha' hD' P' := by
  subst hψ
  refine (Canon.Planar.map_deletesPath hC hD (fstShrink a) (0 : Fin 2) (𝟙 ⦋a⦌) hgood
    (bindingShape_fst_len_le_one ha) P x hC' hD' RC RD hkeep (bindingMap θ (𝟙 ⦋0⦌)) (𝟙 ⦋a'⦌)
    ((Category.id_comp θ).trans (Category.comp_id θ).symm)
    (bindingShape_fst_len_le_one ha')).trans ?_
  unfold fstPath
  congr 1
  exact hom_bindingShape_zero_ext _ _

end Curves

end HigherCat.Bridge
