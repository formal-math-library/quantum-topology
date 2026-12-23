/-
The flip as an invertible 2-morphism.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Assembly.Base
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Assembly.TwoIso
import Canon.Lemmas.FieldTheoryResults.ConformalNets.MonoidalCells.Flip
import Canon.Lemmas.FieldTheoryResults.Dicategory.StrictPairs.Monoidality

/-!
# The flip is an invertible 2-morphism

With positive presentations the flip, as a family on composable pairs of defects, is natural and
monoidal from right whiskers of right identity sectors to left whiskers of left identity sectors.

## Main results

* `FieldTheoryResults.ConformalNets.Choices.flip_isTwoIso`: the 2-morphism.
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

/-- The right identity of the first defect of a pair can be whiskered with the second. -/
theorem rightId_fst_whiskerable :
    (fst netCells.t₀ netCells.s₀ ≫ C.rightIdHom) ≫ netCells.t₁ ≫ netCells.t₀ =
      snd netCells.t₀ netCells.s₀ ≫ netCells.s₀ := by
  rw [Category.assoc, ← Category.assoc C.rightIdHom, C.rightIdHom_target, Category.id_comp,
    pullback_square]

/-- The first defect of a pair can be whiskered with the left identity of the second. -/
theorem leftId_snd_whiskerable :
    fst netCells.t₀ netCells.s₀ ≫ netCells.t₀ =
      (snd netCells.t₀ netCells.s₀ ≫ C.leftIdHom) ≫ netCells.s₁ ≫ netCells.s₀ := by
  rw [Category.assoc, ← netCells.target_source, ← Category.assoc C.leftIdHom,
    C.leftIdHom_target, Category.id_comp, pullback_square]

set_option maxHeartbeats 800000 in
-- unfolding the lifted functors makes the unification slow
/-- **The flip is an invertible 2-morphism.** -/
theorem flip_isTwoIso
    (hC : ∀ {A B N : FiniteNet} (D : Defect A B) (E : Defect B N),
      C.op.IsRealUnit B (C.leftGapUnit B) ∧
        C.op.IsPositive (C.leftGapUnit B) (C.presentation D E)) :
    haveI : IsIsofibration (netCells.s₁ ≫ netCells.s₀).toFunctor :=
      inferInstanceAs (IsIsofibration (upperFunctor ⋙ DefectObj.srcFunctor))
    IsTwoIso (lift (fst netCells.t₀ netCells.s₀ ≫ C.rightIdHom) (snd _ _)
          C.rightId_fst_whiskerable ≫ C.op.whiskerRightHom C.middleSplitting)
      (lift (fst netCells.t₀ netCells.s₀) (snd _ _ ≫ C.leftIdHom)
          C.leftId_snd_whiskerable ≫ C.op.whiskerLeftHom C.middleSplitting)
      fun x => C.flip x.fst x.snd x.eq := by
  have : IsIsofibration (netCells.s₁ ≫ netCells.s₀).toFunctor :=
    inferInstanceAs (IsIsofibration (upperFunctor ⋙ DefectObj.srcFunctor))
  let : (C.op.leftTwisting C.isLeftTwist).pairFunctor.Braided := C.op.leftPairBraided
  let : (C.op.rightTwisting C.isRightTwist).pairFunctor.Braided := C.op.rightPairBraided
  let : (C.op.leftTwisting C.isLeftTwist).functor.Braided := C.leftIdHom.str
  let : (C.op.rightTwisting C.isRightTwist).functor.Braided := C.rightIdHom.str
  let L₁ : DefectPairs ⥤ RightWhiskerPairs := (lift (f := netCells.t₁ ≫ netCells.t₀)
    (g := netCells.s₀) (fst netCells.t₀ netCells.s₀ ≫ C.rightIdHom) (snd _ _)
      C.rightId_fst_whiskerable).toFunctor
  let L₂ : DefectPairs ⥤ LeftWhiskerPairs := (lift (f := netCells.t₀)
    (g := netCells.s₁ ≫ netCells.s₀) (fst netCells.t₀ netCells.s₀) (snd _ _ ≫ C.leftIdHom)
      C.leftId_snd_whiskerable).toFunctor
  let : L₁.Braided := (lift (f := netCells.t₁ ≫ netCells.t₀) (g := netCells.s₀)
    (fst netCells.t₀ netCells.s₀ ≫ C.rightIdHom) (snd _ _) C.rightId_fst_whiskerable).str
  let : L₂.Braided := (lift (f := netCells.t₀) (g := netCells.s₁ ≫ netCells.s₀)
    (fst netCells.t₀ netCells.s₀) (snd _ _ ≫ C.leftIdHom) C.leftId_snd_whiskerable).str
  let T₁ := C.op.rightTwisting C.isRightTwist
  let T₂ := C.op.leftTwisting C.isLeftTwist
  let hT₁ := C.op.rightUnit_isTensorCompatible C.isRightTwist
  let hT₂ := C.op.leftUnit_isTensorCompatible C.isLeftTwist
  have hs₁ : (⟨(StrictPullback.π₁ DefectObj.tgtFunctor DefectObj.srcFunctor ⋙ T₁.functor) ⋙
        lowerFunctor ⋙ DefectObj.tgtFunctor, inferInstance⟩ :
      Σ J : DefectPairs ⥤ FiniteNet, J.Braided) =
      ⟨StrictPullback.π₂ DefectObj.tgtFunctor DefectObj.srcFunctor ⋙ DefectObj.srcFunctor,
        inferInstance⟩ :=
    congrArg (fun k : netCells.H ⟶ netCells.C₀ => (⟨k.toFunctor, k.str⟩ :
      Σ J : DefectPairs ⥤ FiniteNet, J.Braided)) C.rightId_fst_whiskerable
  have hs₂ : (⟨StrictPullback.π₁ DefectObj.tgtFunctor DefectObj.srcFunctor ⋙ DefectObj.tgtFunctor,
        inferInstance⟩ : Σ J : DefectPairs ⥤ FiniteNet, J.Braided) =
      ⟨(StrictPullback.π₂ DefectObj.tgtFunctor DefectObj.srcFunctor ⋙ T₂.functor) ⋙
        upperFunctor ⋙ DefectObj.srcFunctor, inferInstance⟩ :=
    congrArg (fun k : netCells.H ⟶ netCells.C₀ => (⟨k.toFunctor, k.str⟩ :
      Σ J : DefectPairs ⥤ FiniteNet, J.Braided)) C.leftId_snd_whiskerable
  have := ConcreteTwoCategory.isMonoidal_of_sigma_eq hs₁
  have := ConcreteTwoCategory.isMonoidal_of_sigma_eq hs₂
  let S₂ := C.op.whiskerLeftSplitting C.middleSplitting
  let : C.op.whiskerLeftFunctor.Braided := S₂.braided
  let e : L₁ ⋙ C.op.whiskerRightFunctor ≅ L₂ ⋙ C.op.whiskerLeftFunctor :=
    NatIso.ofComponents (fun x => C.flip x.fst x.snd x.eq)
      fun {x y} m => C.flip_natural x.eq y.eq m.fst m.snd m.w _ _
  refine ConcreteTwoCategory.isTwoIso_smc _ _ _ (fun m => e.hom.naturality m) ?_
  refine (C.op.whiskerRightSplitting C.middleSplitting).isMonoidal_comp L₁ e fun x y => ?_
  let t := (StrictPullback.tensorIso x y).inv
  let q₁ : StrictPullback.tensorPair (L₁.obj x) (L₁.obj y) ⟶
      L₁.obj (StrictPullback.tensorPair x y) :=
    { fst := Operations.Twisting.comparison hT₁ x.fst y.fst
      snd := 𝟙 (DefectObj.tensor x.snd y.snd)
      w := (congrArg (· ≫ _) (congrArg DefectHom.tgt
        (Operations.Twisting.isTwistHom_comparison hT₁ x.fst y.fst).2.1)).trans
          ((Category.id_comp _).trans (Category.comp_id _).symm) }
  let q₂ : StrictPullback.tensorPair (L₂.obj x) (L₂.obj y) ⟶
      L₂.obj (StrictPullback.tensorPair x y) :=
    { fst := 𝟙 (DefectObj.tensor x.fst y.fst)
      snd := Operations.Twisting.comparison hT₂ x.snd y.snd
      w := (Category.id_comp _).trans ((Category.comp_id _).symm.trans (congrArg
        (CategoryStruct.comp (eqToHom _)) (congrArg DefectHom.src
          (Operations.Twisting.isTwistHom_comparison hT₂ x.snd y.snd).2.1).symm)) }
  have hdec₁ : (StrictPullback.tensorIso (L₁.obj x) (L₁.obj y)).inv ≫ μ L₁ x y =
      q₁ ≫ L₁.map t := by
    refine StrictPullback.hom_ext
      ((StrictPullback.lift_μ_fst (congrArg Sigma.fst hs₁) x y).trans ?_)
      ((StrictPullback.lift_μ_snd (congrArg Sigma.fst hs₁) x y).trans ?_)
    · exact congrArg (_ ≫ T₁.functor.map ·) (StrictPullback.μ_fst x y)
    · exact (StrictPullback.μ_snd x y).trans (Category.id_comp _).symm
  have hdec₂ : (StrictPullback.tensorIso (L₂.obj x) (L₂.obj y)).inv ≫ μ L₂ x y =
      q₂ ≫ L₂.map t := by
    refine StrictPullback.hom_ext
      ((StrictPullback.lift_μ_fst (congrArg Sigma.fst hs₂) x y).trans ?_)
      ((StrictPullback.lift_μ_snd (congrArg Sigma.fst hs₂) x y).trans ?_)
    · exact (StrictPullback.μ_fst x y).trans (Category.id_comp _).symm
    · exact congrArg (_ ≫ T₂.functor.map ·) (StrictPullback.μ_snd x y)
  have : IsIso q₂ := by
    have : IsIso (q₂ ≫ L₂.map t) := by rw [← hdec₂]; infer_instance
    exact IsIso.of_isIso_comp_right q₂ (L₂.map t)
  let ψ := C.op.whiskerRightFunctor.map q₁ ≫ e.hom.app (StrictPullback.tensorPair x y) ≫
    inv (C.op.whiskerLeftFunctor.map q₂)
  have hψ : ψ ≫ C.op.whiskerLeftFunctor.map q₂ =
      C.op.whiskerRightFunctor.map q₁ ≫ e.hom.app (StrictPullback.tensorPair x y) := by
    simp only [ψ, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  have hkey : ((C.op.whiskerRightSplitting C.middleSplitting).split (L₁.obj x) (L₁.obj y)).hom ≫
      (e.hom.app x ⊗ₘ e.hom.app y) = ψ ≫ (S₂.split (L₂.obj x) (L₂.obj y)).hom :=
    C.splitWhiskerRight_flip hC x.eq y.eq q₁.w q₂.w ψ hψ
  refine Eq.trans ?_ ((congrArg (· ≫ μ (L₂ ⋙ C.op.whiskerLeftFunctor) x y) hkey).symm.trans
    (Category.assoc _ _ _))
  rw [Category.assoc, S₂.split_comp_μ L₂ x y, hdec₁, hdec₂, Functor.map_comp, Functor.map_comp,
    reassoc_of% hψ, Category.assoc]
  exact congrArg (_ ≫ ·) (e.hom.naturality t)

end Choices

end FieldTheoryResults.ConformalNets
