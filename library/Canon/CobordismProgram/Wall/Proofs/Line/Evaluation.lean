import Canon.CobordismProgram.Wall.Proofs.Line.Assembly
import Canon.CobordismProgram.Wall.Proofs.Line.Crossing
import Canon.CobordismProgram.Wall.Proofs.Line.RisingPoints
import Canon.CobordismProgram.Wall.Proofs.Strands.Model
import Canon.Lemmas.HigherCat.DiscretePullback

/-!
# Evaluation at the crossing in dimension one

Strands are curves increasing in time labelled by classes, these are regraded points, and the
crossing strand generates the regraded points.  The crossing interval goes to the component of
that point, so for targets with duals evaluation at the crossing interval is a weak equivalence.

## Main results

* `CobordismProgram.Line.isWeakEquivalence_evalCrossing`
-/

open CategoryTheory Simplicial Opposite Set Canon Canon.Bordism HigherCat
open CobordismLow (Opens.fieldBord Semiadditive.valuesEquiv)
open CobordismLow.Local (Index corep corepMap model)
open CobordismGeneral.DimensionZero (bordDiagram)
open CobordismProgram.Strands

noncomputable section

namespace CobordismProgram.Line

/-- The index of the crossing strand as that of the crossing interval. -/
def crossingIso : Strands.crossingIndex ≅ Wall.crossingIndex 0 where
  hom := (𝟙 _, Quiver.Hom.op fun i ↦
    eqToHom (by obtain rfl := Subsingleton.elim i 0; rfl))
  inv := (𝟙 _, Quiver.Hom.op fun i ↦
    eqToHom (by obtain rfl := Subsingleton.elim i 0; rfl))
  hom_inv_id := Prod.ext (Category.id_comp _) (Quiver.Hom.unop_inj (funext fun i ↦ by
    obtain rfl := Subsingleton.elim i 0
    rfl))
  inv_hom_id := Prod.ext (Category.id_comp _) (Quiver.Hom.unop_inj (funext fun i ↦ by
    obtain rfl := Subsingleton.elim i 0
    rfl))

/-- The same on the diagrams that the indices corepresent. -/
theorem isIso_corepMap_crossingIso : IsIso (corepMap crossingIso.hom) :=
  ⟨corepMap crossingIso.inv, by
    constructor <;> ext e l p <;> refine (Category.assoc _ _ _).symm.trans ?_
    · exact (congrArg (· ≫ p) crossingIso.inv_hom_id).trans (Category.id_comp p)
    · exact (congrArg (· ≫ p) crossingIso.hom_inv_id).trans (Category.id_comp p)⟩

/-- The crossing strand among the curves labelled by classes. -/
def crossingRisingHom :
    corep (Wall.crossingIndex 0) ⟶ classLevels ⋙ risingSub.toDiagram :=
  corepMap crossingIso.hom ≫ crossingPointHom ≫ Functor.whiskerLeft classLevels toRisingPlain

/-- The crossing strand generates the curves labelled by classes. -/
theorem isLocal_crossingRisingHom : CobordismLow.Local.IsLocal crossingRisingHom :=
  have := isIso_corepMap_crossingIso
  (CobordismLow.Local.isLocal_of_isIso _).comp (isLocal_crossingPointHom.comp
    (CobordismLow.Local.isLocal_of_levelwise
      fun d ↦ isWeakEquivalence_toRisingPlain_app (classLevels.obj d)))

/-- The point with the label of a map out of one label. -/
theorem mem_part_pointHom {d : Index 0}
    (u : CobordismGeneral.DimensionZero.tupleIndex 1 ⟶ d)
    (β : Fin (CobordismLow.Semiadditive.rank d.1)) (p : Point 0 (⦋0⦌ : SimplexCategory).len) :
    p ∈ ((CobordismGeneral.DimensionZero.pointHom.app d).app (op ⦋0⦌) u :
        StructuredFamily (framingStructure 0) _ _ ⦋0⦌).family.part β ↔
      u.1.hom.toFun (Fin.succ (0 : Fin 1)) = β.succ ∧ p.1.1 = 0 := by
  let z := (CobordismGeneral.DimensionZero.single (q := op ⦋0⦌)
    (CobordismGeneral.DimensionZero.zeroSect 0)).element
  change p ∈ ((bordDiagram.map u).app (op ⦋0⦌) z :
    StructuredFamily (framingStructure 0) _ _ ⦋0⦌).family.part β ↔ _
  rw [CobordismLow.Opens.gammaSpace_map_apply u z]
  have hg : ∀ q : Point 0 (⦋0⦌ : SimplexCategory).len,
      q ∈ CobordismGeneral.DimensionZero.parts z (0 : Fin 1) ↔ q.1.1 = 0 := fun q ↦ by
    refine Iff.trans ?_ eq_comm
    change q ∈ ((CobordismGeneral.DimensionZero.single (q := op ⦋0⦌)
      (CobordismGeneral.DimensionZero.zeroSect 0)).enum 0).graph ↔ _
    rw [CobordismGeneral.DimensionZero.enum_single, CobordismGeneral.DimensionZero.Sect.mem_graph]
    rfl
  have hu : (Bridge.toCanonGamma.map u.1).toFun (0 : Fin 1) = some β ↔
      u.1.hom.toFun (Fin.succ (0 : Fin 1)) = β.succ := by
    change finSuccEquiv _ (u.1.hom.toFun (Fin.succ (0 : Fin 1))) = some β ↔ _
    rw [← finSuccEquiv_succ, (finSuccEquiv _).apply_eq_iff_eq]
  constructor
  · rintro ⟨-, γ, hγ, hp⟩
    obtain rfl : γ = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    exact ⟨hu.1 hγ, (hg (p.1, TopologicalSimplex.map (𝟙 _) p.2)).1 hp⟩
  · exact fun h ↦ ⟨fun i ↦ i.elim0, (0 : Fin 1), hu.2 h.1,
      (hg (p.1, TopologicalSimplex.map (𝟙 _) p.2)).2 h.2⟩

/-- The class of the crossing strand read at the crossing interval. -/
theorem classSlab_crossingIso :
    (classSlab crossingIso.hom crossingClass).val = 1 := by
  let θ : Fin (levels (Wall.crossingIndex 0) + 1) →o Fin 2 :=
    (crossingIso.hom.2.unop 0).toOrderHom
  have hθ : ∀ j, (θ j).val = j.val := fun _ ↦ rfl
  have key := fun j ↦ (CobordismLow.DimensionOne.Lists.lt_slabMap_iff θ 1 j).trans
    (by rw [hθ j])
  have h0 := (key ⟨0, Nat.succ_pos _⟩).2 Nat.one_pos
  have h1 : ¬ 1 < CobordismLow.DimensionOne.Lists.slabMap θ 1 := fun h ↦
    lt_irrefl _ ((key ⟨1, Nat.succ_lt_succ Nat.one_pos⟩).1 h)
  change CobordismLow.DimensionOne.Lists.slabMap θ 1 = 1
  change 0 < CobordismLow.DimensionOne.Lists.slabMap θ 1 at h0
  omega

/-- **The crossing interval is in the component of the crossing strand.** -/
theorem π₀_mk_toClasses_crossingStrand :
    SSet.π₀.mk ((toClasses.app (Wall.crossingIndex 0)).app (op ⦋0⦌) crossingStrand) =
      SSet.π₀.mk ((crossingRisingHom.app (Wall.crossingIndex 0)).app (op ⦋0⦌)
        (𝟙 (Wall.crossingIndex 0))) := by
  set W := classLevels.obj (Wall.crossingIndex 0)
  set z := (toClasses.app (Wall.crossingIndex 0)).app (op ⦋0⦌) crossingStrand
  set x := ((crossingPointHom.app (Wall.crossingIndex 0)).app (op ⦋0⦌)
    (crossingIso.hom : (corep Strands.crossingIndex).obj (Wall.crossingIndex 0) _⦋0⦌))
  have hr : toRisingPlain.app W ≫ middleHom W = 𝟙 _ := toRisingPlain_middleHom W
  obtain ⟨w, hw⟩ := (isWeakEquivalence_toRisingPlain_app W).bijective_mapπ₀.2 (SSet.π₀.mk z)
  have hwm : w = SSet.π₀.mk ((middleHom W).app (op ⦋0⦌) z) := by
    rw [← SSet.mapπ₀_mk, ← hw]
    obtain ⟨v, rfl⟩ := SSet.π₀.mk_surjective w
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, ← NatTrans.comp_app_apply, hr]
    rfl
  rw [← hw, hwm, SSet.mapπ₀_mk]
  refine congrArg (fun y ↦ SSet.π₀.mk ((toRisingPlain.app W).app (op ⦋0⦌) y)) (a₂ := x) ?_
  refine CobordismGeneral.DimensionZero.simplex_ext (funext fun β ↦ Set.ext fun p ↦ ?_)
  refine mem_part_middleSlice_classCurves.trans (Iff.trans ?_ (mem_part_pointHom _ β p).symm)
  have hv := crossingLabel_comp (U := Wall.crossingIndex 0) crossingIso.hom
  change _ ↔ Semiadditive.valuesEquiv _ _ (crossingLabel ≫ classIndex.map crossingIso.hom).1 0 =
    β.succ ∧ _
  rw [hv]
  change _ ↔ (finProdFinEquiv ((0 : Fin 1), classSlab crossingIso.hom crossingClass)).succ =
    β.succ ∧ _
  have hc : classSlab crossingIso.hom crossingClass = ⟨1, Nat.succ_lt_succ (Nat.succ_pos _)⟩ :=
    Fin.ext classSlab_crossingIso
  rw [hc]
  exact ⟨fun h ↦ ⟨congrArg Fin.succ h.2.symm, h.1⟩,
    fun h ↦ ⟨h.2, (Fin.succ_injective _ h.1).symm⟩⟩

/-- **Evaluation at the crossing in dimension one** is a weak equivalence for targets with
duals. -/
theorem isWeakEquivalence_evalCrossing
    {C : HigherCat.SegalGamma ⥤ NUpleSimplicialSpace.{0} 1}
    (hC : IsSymmetricMonoidalComplete C) (hD : HasDuals C) :
    HigherCat.IsWeakEquivalence (PBordFrWallGamma.evalCrossing 0 C) := by
  have hT := CobordismLow.Local.isTarget_of_isSymmetricMonoidalComplete hC
  refine isWeakEquivalence_evalCrossing_of_strandSub hC
    (isWeakEquivalence_precomp_risingSub hC hD) crossingStrand rfl ?_
  have h := isLocal_crossingRisingHom.isWeakEquivalence hT
  rw [eq_elementMap crossingRisingHom, ← isWeakEquivalence_evalAt_iff] at h
  have h' := (isWeakEquivalence_evalAt_iff _ C).1 (h.of_homotopyClass_eq
    (CobordismLow.DimensionOne.evalAt_eq_of_π₀_mk_eq _ π₀_mk_toClasses_crossingStrand.symm))
  rw [← CobordismGeneral.Slices.elementMap_comp crossingStrand toClasses,
    mapSpace.precomp_comp] at h'
  exact (Canon.IsWeakEquivalence.comp_iff_right
    (isLocal_toClasses.isWeakEquivalence hT)).1 h'

end CobordismProgram.Line
