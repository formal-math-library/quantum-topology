/-
Disjoint unions, isomorphisms and units of mixed surfaces with a single class.
-/
import Canon.DefectTQFT.RTDefect.Proofs.Classes.SingleClass
import Canon.DefectTQFT.RTDefect.Proofs.ClassSplit.MixedCoherence
import Canon.DefectTQFT.RTDefect.Proofs.Value.PlainSpace

/-!
# Mixed surfaces with a single class: unions, isomorphisms and units

When one class occurs, the isomorphisms of unions, the maps of isomorphisms and the unit of the
spaces of mixed surfaces are those of the whole surfaces with the circles of that class.

## Main results

* `FieldTheoryResults.RTDefect.mixedSumIso_singleClassIso`: unions.
* `FieldTheoryResults.RTDefect.mixedRename_singleClassIso`: isomorphisms.
* `FieldTheoryResults.RTDefect.mixedEmptyIso_singleClassIso`: the unit, without circles.
-/

open Set Function CategoryTheory MonoidalCategory BordismB DGGPR
open DefectTQFT DefectTQFT.RTDefect
open scoped Manifold ContDiff TensorProduct

noncomputable section

universe w v u

namespace FieldTheoryResults.RTDefect

variable {k : Type v} [Field k] {K : Type w} {C : K → Type u} [∀ r, Category.{v} (C r)]
  [∀ r, Preadditive (C r)] [∀ r, Linear k (C r)] [∀ r, MonoidalCategory (C r)]
  [∀ r, MonoidalPreadditive (C r)] [∀ r, MonoidalLinear k (C r)] [∀ r, BraidedCategory (C r)]
  [∀ r, RightRigidCategory (C r)] {θ : ∀ r, 𝟭 (C r) ≅ 𝟭 (C r)} {D : K → k}
  {Z : ∀ r, RTTheory k (θ r) (D r)} {val : ∀ r, WallValues (Z r)}
  {hne : ∀ r, HasStates (θ r)} (h : ∀ r, IsWallValue (Z r) (val r))
  {X Y : MixedSurface θ} {r : K}

omit [∀ r, Preadditive (C r)] [∀ r, MonoidalPreadditive (C r)] in
/-- A union of surfaces with one class has that class. -/
theorem MixedSurface.cls_sum_eq (hX : ∀ x, X.cls x = r) (hY : ∀ y, Y.cls y = r) :
    ∀ z, (X.sum Y).cls z = r := by
  rintro (x | y)
  exacts [hX x, hY y]

omit [∀ r, Preadditive (C r)] [∀ r, MonoidalPreadditive (C r)] in
/-- A union of surfaces whose subspaces sum to their own has this property. -/
theorem MixedSurface.total_sum_eq (hX : X.lagrangian.total = X.surface.lagrangian)
    (hY : Y.lagrangian.total = Y.surface.lagrangian) :
    (X.sum Y).lagrangian.total = (X.sum Y).surface.lagrangian :=
  ((exists_partLagrangians_sum (c := sumClass X.cls Y.cls) (fun _ => rfl) (fun _ => rfl)
    X.lagrangian Y.lagrangian).choose_spec.1).trans
      (show sumLagrangian X.lagrangian.total Y.lagrangian.total =
        sumLagrangian X.surface.lagrangian Y.surface.lagrangian by rw [hX, hY])

variable (u : EmptyUnits val hne)

omit [∀ r, MonoidalPreadditive (C r)] [∀ r, MonoidalLinear k (C r)] in
/-- **The isomorphism of a union with one class** is that of the whole surfaces with circles. -/
theorem mixedSumIso_singleClassIso (hu : u.IsMultiplicative h)
    (hcX : ∀ x, X.cls x = r) (hcY : ∀ y, Y.cls y = r)
    (hX : X.lagrangian.total = X.surface.lagrangian)
    (hY : Y.lagrangian.total = Y.surface.lagrangian) :
    (mixedSumIso X Y h u).hom ≫ (singleClassIso h u (MixedSurface.cls_sum_eq hcX hcY)
        (MixedSurface.total_sum_eq hX hY)).hom =
      ((singleClassIso h u hcX hX).hom ⊗ₘ (singleClassIso h u hcY hY).hom) ≫
        ((h r).circleSpaceSum (val r) (hne r) (X.whole r) (Y.whole r)
          ((h r).stateProj_join _ _)).hom := by
  classical
  set gX := MixedSurface.partWholeIso hcX hX
  set gY := MixedSurface.partWholeIso hcY hY
  set gS := MixedSurface.partWholeIso (MixedSurface.cls_sum_eq hcX hcY)
    (MixedSurface.total_sum_eq hX hY)
  have key : (partSum (val := val) (hne := hne) X Y h r).hom ≫
      renameMap (val r) (hne r) gS =
      (renameMap (val r) (hne r) gX ⊗ₘ renameMap (val r) (hne r) gY) ≫
        ((h r).circleSpaceSum (val r) (hne r) (X.whole r) (Y.whole r)
          ((h r).stateProj_join _ _)).hom := by
    rw [(h r).circleSpaceSum_renameMap (hne r) gX gY]
    simp only [partSum, Iso.trans_hom, IsWallValue.renameIso, Category.assoc]
    rw [(h r).renameMap_trans]
    refine congrArg (fun g => _ ≫ renameMap (val r) (hne r) g) (CircleIso.ext ?_)
    refine Diffeomorph.ext fun z => ?_
    rcases z with x | y <;> rfl
  refine ModuleCat.hom_ext ?_
  show (_ : classProduct k X.classes (partSpace val hne X) ⊗[k]
      classProduct k Y.classes (partSpace val hne Y) →ₗ[k]
        ↥(circleSpace (val r) (hne r) ((X.sum Y).whole r))) = _
  refine classProduct_ext₂ (k := k) (V := partSpace val hne X) (W := partSpace val hne Y)
    (J := X.classes) (J' := Y.classes) fun x y => ?_
  have e := congrArg (fun f => f.hom
    (fillUnits (u.units X) x r ⊗ₜ fillUnits (u.units Y) y r)) key
  show (renameMap (val r) (hne r) gS).hom (classSingle r (classExtend _ (u.units (X.sum Y))
      (classSum (X.classes_subset_sum_left Y) (X.classes_subset_sum_right Y) (u.units X)
        (u.units Y) (partSumEquiv X Y h) (classTprod k X.classes x ⊗ₜ classTprod k Y.classes y)))) =
    ((h r).circleSpaceSum (val r) (hne r) (X.whole r) (Y.whole r)
      ((h r).stateProj_join _ _)).hom.hom
      ((renameMap (val r) (hne r) gX).hom (classSingle r (classExtend _ (u.units X)
          (classTprod k X.classes x))) ⊗ₜ
        (renameMap (val r) (hne r) gY).hom (classSingle r (classExtend _ (u.units Y)
          (classTprod k Y.classes y))))
  rw [classSum_tmul, classExtend_classTprod, classExtend_classTprod, classExtend_classTprod,
    fillUnits_sum (X.classes_subset_sum_left Y) (X.classes_subset_sum_right Y)
      (isSumUnits_partSum X Y h u hu), classSingle_classTprod, classSingle_classTprod,
    classSingle_classTprod]
  exact e

omit [∀ r, MonoidalPreadditive (C r)] [∀ r, MonoidalLinear k (C r)] in
/-- **The map of an isomorphism with one class** is that of the whole surfaces with circles. -/
theorem mixedRename_singleClassIso {κ : k} (hw : IsWeightFactor val hne κ) (g : MixedIso X Y)
    (hcX : ∀ x, X.cls x = r) (hcY : ∀ y, Y.cls y = r)
    (hX : X.lagrangian.total = X.surface.lagrangian)
    (hY : Y.lagrangian.total = Y.surface.lagrangian) :
    mixedRename κ u g ≫ (singleClassIso h u hcY hY).hom =
      (singleClassIso h u hcX hX).hom ≫ renameMap (val r) (hne r) (g.circles r) :=
  mixedMap_singleClassIso h u hw g.cylinder
    (fun w => hcY (cylinderDiffeomorph Y.surface.surface w).2) hX hY

omit [∀ r, MonoidalPreadditive (C r)] [∀ r, MonoidalLinear k (C r)] in
/-- **The unit with one class.**  On a surface without points the distinguished vector is that
of the theory. -/
theorem mixedEmptyIso_singleClassIso (hE : IsEmpty X.surface.surface.carrier)
    (hc : ∀ x, X.cls x = r) (hX : X.lagrangian.total = X.surface.lagrangian)
    (hs : (X.pattern r).support = ∅) :
    (mixedEmptyIso val hne X hE).hom ≫ (singleClassIso h (emptyUnits h hne) hc hX).hom ≫
        ((h r).plainSpaceIso (hne r) (X.whole r) hs).hom =
      (emptyIso (Z r) (DecoratedSurface.ofExtended X.surface) hE).inv := by
  classical
  set g := MixedSurface.partWholeIso hc hX
  have hP : IsEmpty (X.part r).surface.surface.carrier := ⟨fun x => hE.false x.1⟩
  have hr : r ∉ X.classes := X.not_mem_classes_of_isEmpty r hE
  -- the coordinate of the whole of the carried unit of the part
  have h1 : (emptyUnits h hne).unit r (X.whole r) hE ((renameMap (val r) (hne r) g).hom
      (((emptyUnits h hne).unit r (X.part r) hP).symm 1)) = 1 := by
    rw [renameMap, (emptyUnits h hne).wallMap_unit r (X.part r) (X.whole r) hP hE g.cylinder
      g.pattern ⟨fun w => hE.false (cylinderDiffeomorph X.surface.surface w).2⟩ rfl,
      LinearEquiv.apply_symm_apply]
  have h2 := ((emptyUnits h hne).unit r (X.whole r) hE).injective
    (h1.trans (((emptyUnits h hne).unit r (X.whole r) hE).apply_symm_apply 1).symm)
  have h3 : ((h r).emptyCoordinate (Z r) (hne r) (X.whole r) hE).inv ≫
      ((h r).plainSpaceIso (hne r) (X.whole r) hs).hom =
        (emptyIso (Z r) (DecoratedSurface.ofExtended X.surface) hE).inv := by
    have aux : ∀ (A : DecoratedSurface (C r)) (hA : IsEmpty A.surface.carrier)
        (e : A = DecoratedSurface.ofExtended X.surface),
        (emptyIso (Z r) A hA).inv ≫ eqToHom (congrArg (Z r).obj e) =
          (emptyIso (Z r) (DecoratedSurface.ofExtended X.surface) hE).inv := by
      intro A hA e
      subst e
      rw [eqToHom_refl, Category.comp_id]
    simp only [IsWallValue.emptyCoordinate, IsWallValue.plainSpaceIso, Category.assoc]
    rw [chosenRetraction_chosenInclusion_assoc, (h r).stateProj_of_support_eq_empty hs,
      Category.id_comp]
    exact aux _ _ (CircleMarks.marked_eq_ofExtended (S := X.surface) hs _)
  refine ModuleCat.hom_ext (LinearMap.ext_ring ?_)
  show ((h r).plainSpaceIso (hne r) (X.whole r) hs).hom.hom ((renameMap (val r) (hne r) g).hom
      (classSingle r (classExtend _ ((emptyUnits h hne).units X)
        ((mixedEmptyIso val hne X hE).hom.hom 1)))) = _
  rw [mixedEmptyIso_one, classExtend_classTprod, classSingle_classTprod, fillUnits, dif_neg hr]
  refine (congrArg (((h r).plainSpaceIso (hne r) (X.whole r) hs).hom.hom ·) ?_).trans
    (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h3) (1 : k))
  exact h2

end FieldTheoryResults.RTDefect

end
