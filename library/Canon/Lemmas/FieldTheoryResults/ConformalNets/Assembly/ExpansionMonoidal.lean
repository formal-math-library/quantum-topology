/-
The vertical expansions as invertible 2-morphisms.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Assembly.Base
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Assembly.Expansions
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Assembly.TwoIso
import Canon.Lemmas.FieldTheoryResults.ConformalNets.MonoidalCells.Expansions
import Canon.Lemmas.FieldTheoryResults.Dicategory.StrictPairs.Monoidality

/-!
# The vertical expansions are invertible 2-morphisms

With positive presentations the two expansions, as families on composable pairs of defects, are
natural and monoidal from the whiskers of vacuum sectors to the vacuum sectors of composites.

## Main results

* `FieldTheoryResults.ConformalNets.Choices.expandRight_isTwoIso`,
  `FieldTheoryResults.ConformalNets.Choices.expandLeft_isTwoIso`: the two 2-morphisms.
-/

noncomputable section

open CategoryTheory MonoidalCategory ConformalNet VonNeumannAlgebra
open FieldTheoryResults.ConcreteTwoCategory (smc lift fst snd pullback_square IsTwoIso)
open Functor.LaxMonoidal (μ)

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar
  FiniteNet.monoidalCategory FiniteNet.symmetricCategory DefectObj.monoidalCategory
  DefectObj.symmetricCategory SectorObj.monoidalCategory SectorObj.symmetricCategory
  DefectObj.srcBraided DefectObj.tgtBraided SectorObj.upperBraided SectorObj.lowerBraided
  identityBraided Operations.compBraided Operations.vacuumBraided
  ConcreteTwoCategory.liftBraided

open SectorObj (upperFunctor lowerFunctor)

namespace Choices

variable (C : Choices)

/-- The vacuum sector of the first defect of a pair can be whiskered with the second. -/
theorem vacuum_fst_whiskerable :
    (fst netCells.t₀ netCells.s₀ ≫ C.op.vacuumHom) ≫ netCells.t₁ ≫ netCells.t₀ =
      snd netCells.t₀ netCells.s₀ ≫ netCells.s₀ := by
  rw [Category.assoc, ← Category.assoc C.op.vacuumHom, C.op.vacuumHom_target, Category.id_comp,
    pullback_square]

/-- The first defect of a pair can be whiskered with the vacuum sector of the second. -/
theorem vacuum_snd_whiskerable :
    fst netCells.t₀ netCells.s₀ ≫ netCells.t₀ =
      (snd netCells.t₀ netCells.s₀ ≫ C.op.vacuumHom) ≫ netCells.s₁ ≫ netCells.s₀ := by
  rw [Category.assoc, ← Category.assoc C.op.vacuumHom, C.op.vacuumHom_source, Category.id_comp,
    pullback_square]

set_option maxHeartbeats 800000 in
-- unfolding the lifted functors makes the unification slow
/-- **The right expansion is an invertible 2-morphism.** -/
theorem expandRight_isTwoIso
    (hC : ∀ {A B N : FiniteNet} (D : Defect A B) (E : Defect B N),
      C.op.IsRealUnit B (C.leftGapUnit B) ∧
        C.op.IsPositive (C.leftGapUnit B) (C.presentation D E)) :
    IsTwoIso (lift (fst netCells.t₀ netCells.s₀ ≫ C.op.vacuumHom) (snd _ _)
          C.vacuum_fst_whiskerable ≫ C.op.whiskerRightHom C.middleSplitting)
      (C.op.compHom ≫ C.op.vacuumHom) fun x => C.expandRight x.eq := by
  let L := lift (f := netCells.t₁ ≫ netCells.t₀) (g := netCells.s₀)
    (fst netCells.t₀ netCells.s₀ ≫ C.op.vacuumHom) (snd _ _) C.vacuum_fst_whiskerable
  let L' : DefectPairs ⥤ RightWhiskerPairs := L.toFunctor
  let : L'.Braided := L.str
  have hs : (⟨(StrictPullback.π₁ DefectObj.tgtFunctor DefectObj.srcFunctor ⋙ C.op.vacuumFunctor) ⋙
        lowerFunctor ⋙ DefectObj.tgtFunctor, inferInstance⟩ :
      Σ J : DefectPairs ⥤ FiniteNet, J.Braided) =
      ⟨StrictPullback.π₂ DefectObj.tgtFunctor DefectObj.srcFunctor ⋙ DefectObj.srcFunctor,
        inferInstance⟩ :=
    congrArg (fun k : netCells.H ⟶ netCells.C₀ => (⟨k.toFunctor, k.str⟩ :
      Σ J : DefectPairs ⥤ FiniteNet, J.Braided)) C.vacuum_fst_whiskerable
  have := ConcreteTwoCategory.isMonoidal_of_sigma_eq hs
  have hl := StrictPullback.lift_μ_fst (congrArg Sigma.fst hs)
  have hr := StrictPullback.lift_μ_snd (congrArg Sigma.fst hs)
  let e : L' ⋙ C.op.whiskerRightFunctor ≅ C.op.compFunctor ⋙ C.op.vacuumFunctor :=
    NatIso.ofComponents (fun x => C.expandRight x.eq)
      fun {x y} m => C.expandRight_natural x.eq y.eq m.fst m.snd m.w _
  refine ConcreteTwoCategory.isTwoIso_smc _ _ _ (fun m => e.hom.naturality m) ?_
  refine (C.op.whiskerRightSplitting C.middleSplitting).isMonoidal_comp L' e
    fun x y => ?_
  let t := (StrictPullback.tensorIso x y).inv
  let q : StrictPullback.tensorPair (L'.obj x) (L'.obj y) ⟶
      L'.obj (StrictPullback.tensorPair x y) :=
    { fst := C.op.vacuumComparison x.fst y.fst
      snd := 𝟙 (DefectObj.tensor x.snd y.snd)
      w := (congrArg (· ≫ _) (congrArg DefectHom.tgt
        (C.op.lower_vacuumComparison x.fst y.fst))).trans
          ((Category.id_comp _).trans (Category.comp_id _).symm) }
  have hdec : (StrictPullback.tensorIso (L'.obj x) (L'.obj y)).inv ≫
      μ L' x y = q ≫ L'.map t := by
    refine StrictPullback.hom_ext ((hl x y).trans ?_)
      ((hr x y).trans ?_)
    · exact congrArg (_ ≫ C.op.vacuumFunctor.map ·) (StrictPullback.μ_fst x y)
    · exact (StrictPullback.μ_snd x y).trans (Category.id_comp _).symm
  have hkey := C.splitWhiskerRight_expandRight hC x.eq y.eq q.w
  have hq : C.op.whiskerRightFunctor.map q ≫ e.hom.app (StrictPullback.tensorPair x y) =
      ((C.op.whiskerRightSplitting C.middleSplitting).split (L'.obj x)
          (L'.obj y)).hom ≫ (e.hom.app x ⊗ₘ e.hom.app y) ≫
        C.op.vacuumComparison _ _ ≫ C.op.vacuumFunctor.map (C.op.compSplitting.split x y).inv := by
    rw [← cancel_mono (C.op.vacuumFunctor.map (C.op.compSplitting.split x y).hom)]
    simp only [Category.assoc, ← Functor.map_comp, Iso.inv_hom_id]
    exact hkey.symm.trans (congrArg (_ ≫ _ ≫ ·)
      ((congrArg (_ ≫ ·) (C.op.vacuumFunctor.map_id _)).trans (Category.comp_id _)).symm)
  refine (congrArg (C.op.whiskerRightFunctor.map · ≫ _) hdec).trans ?_
  rw [Functor.map_comp, Category.assoc]
  refine (congrArg (_ ≫ ·) (e.hom.naturality t)).trans ?_
  refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hq)).trans ?_
  simp only [Category.assoc]
  exact congrArg (_ ≫ _ ≫ _ ≫ ·) (C.op.vacuumFunctor.map_comp _ _).symm

set_option maxHeartbeats 800000 in
-- unfolding the lifted functors makes the unification slow
/-- **The left expansion is an invertible 2-morphism.** -/
theorem expandLeft_isTwoIso
    (hC : ∀ {A B N : FiniteNet} (D : Defect A B) (E : Defect B N),
      C.op.IsRealUnit B (C.leftGapUnit B) ∧
        C.op.IsPositive (C.leftGapUnit B) (C.presentation D E)) :
    haveI : IsIsofibration (netCells.s₁ ≫ netCells.s₀).toFunctor :=
      inferInstanceAs (IsIsofibration (upperFunctor ⋙ DefectObj.srcFunctor))
    IsTwoIso (lift (fst netCells.t₀ netCells.s₀) (snd _ _ ≫ C.op.vacuumHom)
          C.vacuum_snd_whiskerable ≫ C.op.whiskerLeftHom C.middleSplitting)
      (C.op.compHom ≫ C.op.vacuumHom) fun x => C.expandLeft x.eq := by
  have : IsIsofibration (netCells.s₁ ≫ netCells.s₀).toFunctor :=
    inferInstanceAs (IsIsofibration (upperFunctor ⋙ DefectObj.srcFunctor))
  let L := lift (f := netCells.t₀) (g := netCells.s₁ ≫ netCells.s₀)
    (fst netCells.t₀ netCells.s₀) (snd _ _ ≫ C.op.vacuumHom) C.vacuum_snd_whiskerable
  let L' : DefectPairs ⥤ LeftWhiskerPairs := L.toFunctor
  let : L'.Braided := L.str
  have hs : (⟨StrictPullback.π₁ DefectObj.tgtFunctor DefectObj.srcFunctor ⋙ DefectObj.tgtFunctor,
        inferInstance⟩ : Σ J : DefectPairs ⥤ FiniteNet, J.Braided) =
      ⟨(StrictPullback.π₂ DefectObj.tgtFunctor DefectObj.srcFunctor ⋙ C.op.vacuumFunctor) ⋙
        upperFunctor ⋙ DefectObj.srcFunctor, inferInstance⟩ :=
    congrArg (fun k : netCells.H ⟶ netCells.C₀ => (⟨k.toFunctor, k.str⟩ :
      Σ J : DefectPairs ⥤ FiniteNet, J.Braided)) C.vacuum_snd_whiskerable
  have := ConcreteTwoCategory.isMonoidal_of_sigma_eq hs
  have hl := StrictPullback.lift_μ_fst (congrArg Sigma.fst hs)
  have hr := StrictPullback.lift_μ_snd (congrArg Sigma.fst hs)
  let e : L' ⋙ C.op.whiskerLeftFunctor ≅ C.op.compFunctor ⋙ C.op.vacuumFunctor :=
    NatIso.ofComponents (fun x => C.expandLeft x.eq)
      fun {x y} m => C.expandLeft_natural x.eq y.eq m.fst m.snd m.w _
  refine ConcreteTwoCategory.isTwoIso_smc _ _ _ (fun m => e.hom.naturality m) ?_
  refine (C.op.whiskerLeftSplitting C.middleSplitting).isMonoidal_comp L' e fun x y => ?_
  let t := (StrictPullback.tensorIso x y).inv
  let q : StrictPullback.tensorPair (L'.obj x) (L'.obj y) ⟶
      L'.obj (StrictPullback.tensorPair x y) :=
    { fst := 𝟙 (DefectObj.tensor x.fst y.fst)
      snd := C.op.vacuumComparison x.snd y.snd
      w := (Category.id_comp _).trans ((Category.comp_id _).symm.trans (congrArg
        (CategoryStruct.comp (eqToHom _))
        (congrArg DefectHom.src (C.op.upper_vacuumComparison x.snd y.snd)).symm)) }
  have hdec : (StrictPullback.tensorIso (L'.obj x) (L'.obj y)).inv ≫ μ L' x y =
      q ≫ L'.map t := by
    refine StrictPullback.hom_ext ((hl x y).trans ?_) ((hr x y).trans ?_)
    · exact (StrictPullback.μ_fst x y).trans (Category.id_comp _).symm
    · exact congrArg (_ ≫ C.op.vacuumFunctor.map ·) (StrictPullback.μ_snd x y)
  have hkey := C.splitWhiskerLeft_expandLeft hC x.eq y.eq q.w
  have hq : C.op.whiskerLeftFunctor.map q ≫ e.hom.app (StrictPullback.tensorPair x y) =
      ((C.op.whiskerLeftSplitting C.middleSplitting).split (L'.obj x) (L'.obj y)).hom ≫
        (e.hom.app x ⊗ₘ e.hom.app y) ≫ C.op.vacuumComparison _ _ ≫
          C.op.vacuumFunctor.map (C.op.compSplitting.split x y).inv := by
    rw [← cancel_mono (C.op.vacuumFunctor.map (C.op.compSplitting.split x y).hom)]
    simp only [Category.assoc, ← Functor.map_comp, Iso.inv_hom_id]
    exact hkey.symm.trans (congrArg (_ ≫ _ ≫ ·)
      ((congrArg (_ ≫ ·) (C.op.vacuumFunctor.map_id _)).trans (Category.comp_id _)).symm)
  refine (congrArg (C.op.whiskerLeftFunctor.map · ≫ _) hdec).trans ?_
  rw [Functor.map_comp, Category.assoc]
  refine (congrArg (_ ≫ ·) (e.hom.naturality t)).trans ?_
  refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hq)).trans ?_
  simp only [Category.assoc]
  exact congrArg (_ ≫ _ ≫ _ ≫ ·) (C.op.vacuumFunctor.map_comp _ _).symm

end Choices

end FieldTheoryResults.ConformalNets
