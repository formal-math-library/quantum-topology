/-
The coordinates of empty parts and the common factor of the weight.
-/
import Canon.DefectTQFT.RTDefect.Proofs.ClassSplit.MixedValue
import Canon.Lemmas.DGGPR.EmptyCobordism

/-!
# Empty parts and the weight factor

In a theory the space of a surface without points is the line, compatibly with the cobordisms
without points of weight zero, so the spaces of circles on such surfaces have coordinates.  The
laws of values give the factor of a change of weight.

## Main definitions and results

* `FieldTheoryResults.RTDefect.emptyIso`: the space of a surface without points.
* `FieldTheoryResults.RTDefect.emptyUnits`: the coordinates on the spaces of empty parts.
* `FieldTheoryResults.RTDefect.isWeightFactor_of_anomaly`: the factor of a change of weight.
-/

open Set CategoryTheory MonoidalCategory BordismB DGGPR
open DefectTQFT DefectTQFT.RTDefect
open scoped Manifold ContDiff

noncomputable section

universe w v u

namespace FieldTheoryResults.RTDefect

section Theory

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {D : k}
  (Z : RTTheory k θ D)

/-- A cobordism without points has the map of the standard one of its weight. -/
theorem map_eq_map_ofIsEmpty {E E' : DecoratedSurface C} [IsEmpty E.surface.carrier]
    [IsEmpty E'.surface.carrier] (M : DecoratedCobordism E E')
    (hM : IsEmpty M.toBordismB.carrier) :
    Z.map M = Z.map (DecoratedCobordism.ofIsEmpty E E' M.weight) := by
  refine Z.isGraphTQFT.1.map_congr _ _ ⟨{ toEquiv := Equiv.equivOfIsEmpty _ _
                                          contMDiff_toFun := fun x => isEmptyElim x
                                          contMDiff_invFun := fun x => isEmptyElim x },
    ⟨Manifold.Orientation.preserves_of_isEmpty _ _ _, ⟨1, one_pos, fun p => isEmptyElim p.2⟩,
      ⟨1, one_pos, fun p => isEmptyElim p.2⟩⟩, ?_, rfl⟩
  refine Prod.ext ?_ ?_
  · ext z
    exact isEmptyElim (α := (DecoratedCobordism.ofIsEmpty E E' M.weight).toBordismB.carrier) z.1
  · ext w
    exact isEmptyElim (α := (DecoratedCobordism.ofIsEmpty E E' M.weight).toBordismB.carrier)
      (w.1 ⟨(0, 0), by simp [RibbonGraphB.unitSquare]⟩)

/-- The standard cobordisms without points of weight zero compose. -/
theorem map_ofIsEmpty_comp (E E' E'' : DecoratedSurface C) [IsEmpty E.surface.carrier]
    [IsEmpty E'.surface.carrier] [IsEmpty E''.surface.carrier] :
    Z.map (DecoratedCobordism.ofIsEmpty E E' 0) ≫ Z.map (DecoratedCobordism.ofIsEmpty E' E'' 0) =
      Z.map (DecoratedCobordism.ofIsEmpty E E'' 0) :=
  ((congrArg (fun n => Z.map (DecoratedCobordism.ofIsEmpty E E'' n)) (add_zero 0).symm).trans
    (Z.isGraphTQFT.1.map_comp _ _ _ (DecoratedCobordism.isGluing_ofIsEmpty E E' E'' 0 0))).symm

/-- The standard endomorphism of a surface without points is the identity. -/
theorem map_ofIsEmpty_self (E : DecoratedSurface C) [IsEmpty E.surface.carrier] :
    Z.map (DecoratedCobordism.ofIsEmpty E E 0) = 𝟙 _ :=
  Z.isGraphTQFT.1.map_id E _ (DecoratedCobordism.isMappingCylinder_ofIsEmpty E E _)

/-- The space of a surface without points is the line. -/
def emptyIso (E : DecoratedSurface C) (hE : IsEmpty E.surface.carrier) :
    Z.obj E ≅ 𝟙_ (ModuleCat.{v} k) :=
  have : IsEmpty (DecoratedSurface.empty (C := C)).surface.carrier :=
    inferInstanceAs (IsEmpty (ClosedOrientedManifold.empty 2).carrier)
  { hom := Z.map (DecoratedCobordism.ofIsEmpty E DecoratedSurface.empty 0) ≫ Z.unit.inv
    inv := Z.unit.hom ≫ Z.map (DecoratedCobordism.ofIsEmpty DecoratedSurface.empty E 0)
    hom_inv_id := by
      rw [Category.assoc, Iso.inv_hom_id_assoc, map_ofIsEmpty_comp, map_ofIsEmpty_self]
    inv_hom_id := by
      rw [Category.assoc, ← Category.assoc (Z.map _), map_ofIsEmpty_comp, map_ofIsEmpty_self,
        Category.id_comp, Iso.hom_inv_id] }

/-- The identification is kept by cobordisms without points of weight zero. -/
theorem map_comp_emptyIso {E E' : DecoratedSurface C} (hE : IsEmpty E.surface.carrier)
    (hE' : IsEmpty E'.surface.carrier) (M : DecoratedCobordism E E')
    (hM : IsEmpty M.toBordismB.carrier) (hn : M.weight = 0) :
    Z.map M ≫ (emptyIso Z E' hE').hom = (emptyIso Z E hE).hom := by
  rw [map_eq_map_ofIsEmpty Z M hM, hn]
  simp only [emptyIso, ← Category.assoc, map_ofIsEmpty_comp]

variable [MonoidalPreadditive C] [MonoidalLinear k C] {val : WallValues Z} (h : IsWallValue Z val)
include h

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The value of walls without points is the map of a cobordism without points. -/
theorem IsWallValue.val_of_isEmpty {X Y : CircleSurface θ}
    (V : ExtendedBordismB X.surface Y.surface) (W : WallPattern θ V.toBordismB.carrier)
    (hX : IsEmpty X.surface.surface.carrier) (hY : IsEmpty Y.surface.surface.carrier)
    (hV : IsEmpty V.toBordismB.carrier) (a : CircleMarks X.pattern) (b : CircleMarks Y.pattern) :
    ∃ M : DecoratedCobordism (a.model.marked true) (b.model.marked true),
      IsEmpty M.toBordismB.carrier ∧ M.weight = V.weight ∧ val V W a b = Z.map M := by
  have : IsEmpty (a.model.marked true).surface.carrier := hX
  have : IsEmpty (b.model.marked true).surface.carrier := hY
  refine ⟨⟨V.toBordismB, CobordismGraph.void (a.model.marked true).marks_eq_empty_of_isEmpty
    (b.model.marked true).marks_eq_empty_of_isEmpty _, V.weight⟩, hV, rfl,
    h.map_plain V W a b ⟨⟨?_, fun x => isEmptyElim x, fun x => isEmptyElim x.1⟩,
      ⟨⟨1, one_pos, fun t _ y => isEmptyElim y⟩⟩, ⟨⟨1, one_pos, fun t _ y => isEmptyElim y⟩⟩⟩
      (eq_empty_of_isEmpty _) _ ?_⟩
  · exact (eq_empty_of_isEmpty W.support).symm ▸ isClosed_empty
  · refine Prod.ext ?_ ?_
    · ext z
      exact isEmptyElim z.1
    · ext w
      exact isEmptyElim (w.1 ⟨(0, 0), by simp [RibbonGraphB.unitSquare]⟩)

variable (hne : HasStates θ)

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- On a surface without points the cylinder of a state is the identity. -/
theorem IsWallValue.stateProj_of_isEmpty (X : CircleSurface θ)
    (hX : IsEmpty X.surface.surface.carrier) (a : CircleMarks X.pattern) :
    stateProj val a = 𝟙 _ := by
  have : IsEmpty (a.model.marked true).surface.carrier := hX
  have hV : IsEmpty (idCylinder X.surface).toBordismB.carrier :=
    ⟨fun x => hX.false (cylinderDiffeomorph X.surface.surface x).2⟩
  obtain ⟨M, hM, hn, e⟩ := h.val_of_isEmpty Z (idCylinder X.surface) _ hX hX hV a a
  exact e.trans ((map_eq_map_ofIsEmpty Z M hM).trans
    ((congrArg (fun n => Z.map (DecoratedCobordism.ofIsEmpty _ _ n)) hn).trans
      (map_ofIsEmpty_self Z _)))

/-- The coordinate on the space of circles of a surface without points. -/
def IsWallValue.emptyCoordinate (X : CircleSurface θ) (hX : IsEmpty X.surface.surface.carrier) :
    circleSpace val hne X ≅ 𝟙_ (ModuleCat.{v} k) where
  hom := chosenInclusion val hne X ≫ (emptyIso Z ((hne X).some.model.marked true) hX).hom
  inv := (emptyIso Z ((hne X).some.model.marked true) hX).inv ≫ chosenRetraction val hne X
  hom_inv_id := by
    rw [Category.assoc, Iso.hom_inv_id_assoc, h.chosenInclusion_chosenRetraction]
  inv_hom_id := by
    rw [Category.assoc, chosenRetraction_chosenInclusion_assoc, h.stateProj_of_isEmpty Z X hX,
      Category.id_comp, Iso.inv_hom_id]

end Theory

variable {k : Type v} [Field k] {K : Type w} {C : K → Type u} [∀ r, Category.{v} (C r)]
  [∀ r, Preadditive (C r)] [∀ r, Linear k (C r)] [∀ r, MonoidalCategory (C r)]
  [∀ r, MonoidalPreadditive (C r)] [∀ r, MonoidalLinear k (C r)] [∀ r, BraidedCategory (C r)]
  [∀ r, RightRigidCategory (C r)] {θ : ∀ r, 𝟭 (C r) ≅ 𝟭 (C r)} {D : K → k}
  {Z : ∀ r, RTTheory k (θ r) (D r)} {val : ∀ r, WallValues (Z r)}
  (h : ∀ r, IsWallValue (Z r) (val r)) (hne : ∀ r, HasStates (θ r))

/-- The coordinates on the spaces of empty parts. -/
def emptyUnits : EmptyUnits val hne where
  unit r X hX := ((h r).emptyCoordinate (Z r) (hne r) X hX).toLinearEquiv
  wallMap_unit r X Y hX hY V W hV hn a := by
    have e : wallMap (val r) (hne r) V W ≫ ((h r).emptyCoordinate (Z r) (hne r) Y hY).hom =
        ((h r).emptyCoordinate (Z r) (hne r) X hX).hom := by
      obtain ⟨M, hM, hMn, eM⟩ :=
        (h r).val_of_isEmpty (Z r) V W hX hY hV ((hne r) X).some ((hne r) Y).some
      simp only [wallMap, IsWallValue.emptyCoordinate, Category.assoc]
      rw [chosenRetraction_chosenInclusion_assoc, (h r).stateProj_of_isEmpty (Z r) Y hY,
        Category.id_comp, eM, map_comp_emptyIso (Z r) hX hY M hM (hMn.trans hn)]
    exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom e) a

include h in
omit [∀ r, MonoidalPreadditive (C r)] [∀ r, MonoidalLinear k (C r)] in
/-- **The common factor.**  When `D / τ⁻` is `κ` in every class, `κ` is the factor of a change of
weight. -/
theorem isWeightFactor_of_anomaly {κ : k}
    (hκ : ∀ r, D r / TensorCat.gaussSum k (θ r) (-1) = κ) : IsWeightFactor val hne κ := by
  intro r X Y V W n hW
  have e := (h r).map_reweight (Wᵢ := X.pattern) (Wₒ := Y.pattern) ⟨V, 0⟩ W hW n
    ((hne r) X).some ((hne r) Y).some
  have e' := (congrArg (fun m : ℤ => val r (⟨V, m⟩ : ExtendedBordismB X.surface Y.surface) W
    ((hne r) X).some ((hne r) Y).some) (zero_add n)).symm.trans e
  simp only [wallMap]
  rw [e', Linear.smul_comp, Linear.comp_smul, ReshetikhinTuraev.anomalyFactor, hκ]

end FieldTheoryResults.RTDefect

end
