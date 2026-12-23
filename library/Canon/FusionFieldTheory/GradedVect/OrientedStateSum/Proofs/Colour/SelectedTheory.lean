/-
The theory with colours over the selected theory, in the two-level lax coslice.
-/
import Canon.CobordismGeneral.Slices.Proofs.TruncationDuals
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Colour.Assembly
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Colour.BaseTarget
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Colour.FixedCapTarget
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Colour.ForgetDiscrete
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.Complete
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.Duals.Main
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.ObjectFillers
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Stabilise.ColouredTheory
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Stabilise.Pair
import Canon.FusionFieldTheory.Proofs.Extension.ModelArrows

/-!
# The theory with colours over the selected theory

Let a part `D` of a presented target map by a weak equivalence to an injectively fibrant target
`GZ`, whose base retracts to the model of the truncation of `D`. A family of theories of curves of
the two-level lax coslice of `GZ` with the loops of caps over it then gives a family of fixed
theories over the nerve of a group, and so a theory on surfaces with colours in the lax coslice
with a path from its image to the stabilisation of the theory of the selected fixed point of
space, along a homotopy of families whose values in the theories of curves lie over an interval.

## Main results

* `FusionFieldTheory.Colour.isNullTurn_fieldsFibreMap`: the image of a null turn of discs.
* `FusionFieldTheory.Colour.exists_levelsFamily`: **the family of fixed theories.**
* `FusionFieldTheory.Colour.exists_levelsTheory`: **the theory with colours, on the plane pair
  below a pair of space.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherBord Canon.Bordism Bundle
open HigherCat hiding cellIndex mapSpace
open CobordismLow.DualLink (IsComponentInclusion)
open CobordismLow.Local (model)
open CobordismLow.Opens (fieldBord)
open CobordismLow.Slices (Directions forgetLast colouredFields)
open HigherCat.NUpleSimplicialSpace (truncation)
open FusionFieldTheory.Extension (modelUnit modelHom)
open FusionFieldTheory.RotationSphere (restrictFields forgetColourTheory fieldsFibre
  fieldsFibreModObj smoothTheory IsNullTurn fibreComparison discFibreEvaluation
  liftsFrom_discFibreEvaluation colouredFieldsModObj colouredFieldsIsModHom
  fieldTheoryModObj isModHom_restrictFields smulApp_forgetColourTheory_vertex)
open FusionFieldTheory.TwoDim

noncomputable section

namespace FusionFieldTheory.Colour

variable {k : Type} [Field k] [PerfectField k] {D A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
  {GZ : Canon.GammaSpace.{0} 3} {G : Type} [Group G]

/-- The map of the two-level lax coslice to the model of the truncation of `D`. -/
abbrev levelsForget (r : CosliceTwo.doubleBase (CosliceTwo.firstTwo.obj GZ) ⟶
    Functor.curry.obj (model (D ⋙ truncation 2 1))) :
    CosliceTwo.familyObj (CosliceTwo.levels GZ) ⟶
      Functor.curry.obj (model (D ⋙ truncation 2 1)) :=
  CosliceTwo.forget GZ ≫ r

attribute [local instance] directionAction continuousSMul_directions framesModObj framesIsModHom
  planeFramesModObj planeFramesIsModHom curveSourceModObj curveSourceIsModHom colouredFieldsModObj
  colouredFieldsIsModHom

/-- The map of the fibres of a map of targets is equivariant. -/
theorem isModHom_fieldsFibreMap {C C' : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} (Ψ : C ⟶ C')
    (u : (coherentNat (forgetLast ⋙ fieldBord (frameType 1 1)) (Functor.uncurry.obj C)) _⦋0⦌) :
    letI := fieldsFibreModObj C u
    letI := fieldsFibreModObj C' (curveImage Ψ u)
    IsModHom planeRotations (fieldsFibreMap Ψ u) := by
  let _ := planeTheoryModObj C
  let _ := planeTheoryModObj C'
  let _ := fieldTheoryModObj C
  let _ := fieldTheoryModObj C'
  let _ := pointModObj planeRotations
  have := isModHom_restrictFields C
  have := isModHom_restrictFields C'
  have := isModHom_const_of_fixed _ (smulApp_forgetColourTheory_vertex C u)
  have := isModHom_const_of_fixed _ (smulApp_forgetColourTheory_vertex C' (curveImage Ψ u))
  have := CobordismLow.isModHom_id (G := planeRotations) (P := (Δ[0] : SSet.{0}))
  have : IsModHom planeRotations (coherentNat.postcomp (fieldBord (frameType 2 2))
      (Functor.uncurry.map Ψ)) := (isModHom_iff_smulApp _ _ _ _).2 fun _ _ _ =>
    Subtype.ext (funext fun _ => funext fun _ => Category.assoc _ _ _)
  have : IsModHom planeRotations (coherentNat.postcomp (colouredFields Directions)
      (Functor.uncurry.map Ψ)) := (isModHom_iff_smulApp _ _ _ _).2 fun _ _ _ =>
    Subtype.ext (funext fun _ => funext fun _ => Category.assoc _ _ _)
  exact Rotation.isModHom_hoPullback_map (G := planeRotations) _ _ _ _ _

/-- **The image of a null turn of discs.** When the loop of one turn bounds along the values on
the standard disc of the orbit of a cap, it bounds along the orbit of the image of the cap. -/
theorem isNullTurn_fieldsFibreMap {C C' : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} (Ψ : C ⟶ C')
    (hC : IsSymmetricMonoidalComplete C) (hd : HasDuals C)
    (u : (coherentNat (forgetLast ⋙ fieldBord (frameType 1 1)) (Functor.uncurry.obj C)) _⦋0⦌)
    (v : (fieldsFibre C u) _⦋0⦌)
    (h : letI := fieldsFibreModObj C u
      IsNullTurn (orbitAt planeRotations v ≫ discFibreEvaluation C u)) :
    letI := fieldsFibreModObj C' (curveImage Ψ u)
    IsNullTurn (orbitAt planeRotations ((fieldsFibreMap Ψ u).app (op ⦋0⦌) v)) := by
  let _ := fieldsFibreModObj C u
  let _ := fieldsFibreModObj C' (curveImage Ψ u)
  have := isModHom_fieldsFibreMap Ψ u
  have h₁ : IsNullTurn (orbitAt planeRotations v) := by
    obtain ⟨s, hs⟩ := h
    have := liftsFrom_discFibreEvaluation hC hd u 2 one_le_two
    have sq : CommSq (turnBoundary 1 ≫ orbitAt planeRotations v ≫
        hoPullback.lift (a := 𝟙 _) (b := discFibreEvaluation C u) (f := discFibreEvaluation C u)
          (g := 𝟙 _) (by simp)) (∂Δ[2] : (Δ[2] : SSet.{0}).Subcomplex).ι
        (hoPullback.snd (discFibreEvaluation C u) (𝟙 _)) s :=
      ⟨by simp only [Category.assoc, hoPullback.lift_snd]; exact hs.symm⟩
    exact ⟨sq.lift ≫ hoPullback.fst _ _, by
      rw [← Category.assoc, sq.fac_left]
      simp only [Category.assoc, hoPullback.lift_fst, Category.comp_id]⟩
  obtain ⟨s, hs⟩ := h₁.comp (fieldsFibreMap Ψ u)
  refine ⟨s, hs.trans (congrArg (turnBoundary 1 ≫ ·) ?_)⟩
  ext c g
  exact ((isModHom_iff_smulApp _ _ _ _).1 (isModHom_fieldsFibreMap Ψ u) c g _).trans
    (congrArg (smulApp planeRotations _ g)
      (NatTrans.naturality_apply (fieldsFibreMap Ψ u) (c.unop.const ⦋0⦌ 0).op v))

variable {u : (coherentNat (forgetLast ⋙ fieldBord (frameType 1 1))
    (Functor.uncurry.obj (D ⋙ truncation 2 1))) _⦋0⦌}
  {pt : pointDiagram ⟶ model (D ⋙ truncation 2 1)}
  {t : fieldBord (frameType 2 2) ⟶ model (D ⋙ truncation 2 1)}
  {ht : (restrictFields _).app (op ⦋0⦌) ((Bridge.coherentNatIso _
      (Functor.uncurry.obj _)).inv.app (op ⦋0⦌) (Canon.mapSpace.ofHom t)) =
    (forgetColourTheory _).app (op ⦋0⦌) u}
  {x : (A.obj (1 : ℕ)).Obj}

/-- **The family of fixed theories in the two-level lax coslice.** A family of theories of curves
of the lax coslice over the nerve of `G` with the loops of caps over it gives a family of fixed
theories of the plane, whose image in the model is homotopic to the image of the constant fixed
theory of the selected cap, when the latter is the fixed theory of a fixed cap of the model. -/
theorem exists_levelsFamily (P : TensorCat.TCPresentation k A) {ι : D ⟶ A}
    (hι : ∀ m K, IsComponentInclusion ((ι.app m).app K)) (hD : IsSymmetricMonoidalComplete D)
    (hd : HasDuals D) (S : SelectedFixedPoint ι u pt t ht x)
    (hZ : GZ.IsSymmetricMonoidalCompleteNFoldSegalSpace) (hZ' : Canon.IsInjectivelyFibrant GZ)
    (Φ : D ⟶ Bridge.ofGammaSpace GZ) (hΦ : ∀ m K, HigherCat.IsWeakEquivalence ((Φ.app m).app K))
    (r : CosliceTwo.doubleBase (CosliceTwo.firstTwo.obj GZ) ⟶
      Functor.curry.obj (model (D ⋙ truncation 2 1)))
    (hr : Functor.whiskerRight Φ (truncation 2 1) ≫
      CosliceTwo.doubleUnit (CosliceTwo.firstTwo.obj GZ) ≫ r = modelUnit (D ⋙ truncation 2 1))
    (u' : (coherentNat (forgetLast ⋙ fieldBord (frameType 1 1))
      (Functor.uncurry.obj (Functor.curry.obj (model (D ⋙ truncation 2 1))))) _⦋0⦌)
    (v' : (fieldsFibre _ u') _⦋0⦌)
    (hnull : letI := fieldsFibreModObj _ u'; IsNullTurn (orbitAt planeRotations v'))
    (h' : letI := constantFibreModObj _ ((smoothTheory _).app (op ⦋0⦌) u')
      (homotopyFixedPoints planeRotations
        (constantFibre _ ((smoothTheory _).app (op ⦋0⦌) u'))) _⦋0⦌)
    (hh' : letI := constantFibreModObj _ ((smoothTheory _).app (op ⦋0⦌) u')
      SSet.π₀.mk ((homotopyFixedPoints.forget planeRotations _).app (op ⦋0⦌) h') =
        SSet.π₀.mk ((fibreComparison _ u').app (op ⦋0⦌) v'))
    (hplane : letI := constantFibreModObj _ ((smoothTheory _).app (op ⦋0⦌) u')
      letI := constantFibreModObj (D ⋙ truncation 2 1) ((smoothTheory _).app (op ⦋0⦌) u)
      letI := PBordFrGamma.symmMonoidalFunModObj.compHom 2
        (D ⋙ truncation 2 1) (Matrix.rotationGroup.inclusion 2)
      letI := PBordFrGamma.symmMonoidalFunModObj.compHom 2
        (Functor.curry.obj (model (D ⋙ truncation 2 1))) (Matrix.rotationGroup.inclusion 2)
      SSet.π₀.mk ((fixedTheories _ ((smoothTheory _).app (op ⦋0⦌) u')).app (op ⦋0⦌) h') =
        SSet.π₀.mk ((Stabilise.postcompFixedPoints (Matrix.rotationGroup.inclusion 2)
          (modelUnit (D ⋙ truncation 2 1))).app (op ⦋0⦌)
            ((fixedTheories _ ((smoothTheory _).app (op ⦋0⦌) u)).app (op ⦋0⦌) S.plane)))
    (x₁ : (hoPullback (restrictFields _) (forgetColourTheory
      (Functor.curry.obj (model (D ⋙ truncation 2 1))))) _⦋0⦌)
    (hx₁ : SSet.π₀.mk x₁ = SSet.π₀.mk ((fibreInclusion _ u').app (op ⦋0⦌) v'))
    (s : (nerve (SingleObj G)) _⦋0⦌)
    (φ : nerve (SingleObj G) ⟶ hoPullback (curveTheoriesMap (levelsForget r)) (SSet.const
      ((hoPullback.snd (restrictFields _) (forgetColourTheory _)).app (op ⦋0⦌) x₁) : Δ[0] ⟶ _))
    (hq : φ ≫ hoPullback.path _ _ = SSet.const ((pathSpace.const _).app (op ⦋0⦌)
      ((hoPullback.snd (restrictFields _) (forgetColourTheory _)).app (op ⦋0⦌) x₁)))
    (z : (hoPullback (capFamiliesMap (levelsForget r)) (SSet.const x₁ : Δ[0] ⟶ _)) _⦋0⦌)
    (hz : (hoFibreMap (capFamiliesMap_snd (levelsForget r)) x₁).app (op ⦋0⦌) z =
      φ.app (op ⦋0⦌) s)
    (hedge : ∀ e : (nerve (SingleObj G)) _⦋1⦌, ∃ a : (hoPullback (capFamiliesMap (levelsForget r))
        (SSet.const x₁ : Δ[0] ⟶ _)) _⦋1⦌,
      (∀ i, (hoPullback (capFamiliesMap (levelsForget r))
          (SSet.const x₁ : Δ[0] ⟶ _)).δ i a = z) ∧
        (hoFibreMap (capFamiliesMap_snd (levelsForget r)) x₁).app (op ⦋1⦌) a =
          φ.app (op ⦋1⦌) e) :
    letI := PBordFrGamma.symmMonoidalFunModObj.compHom 2
      (D ⋙ truncation 2 1) (Matrix.rotationGroup.inclusion 2)
    letI := PBordFrGamma.symmMonoidalFunModObj.compHom 2
      (Functor.curry.obj (model (D ⋙ truncation 2 1))) (Matrix.rotationGroup.inclusion 2)
    letI := constantFibreModObj (D ⋙ truncation 2 1) ((smoothTheory _).app (op ⦋0⦌) u)
    letI := capFamiliesModObj (CosliceTwo.familyObj (CosliceTwo.levels GZ))
    letI := capFamiliesModObj (Functor.curry.obj (model (D ⋙ truncation 2 1)))
    haveI := isModHom_capFamiliesMap (levelsForget r)
    ∃ (H : nerve (SingleObj G) ⟶ homotopyFixedPoints planeRotations (hoPullback (restrictFields
        (CosliceTwo.familyObj (CosliceTwo.levels GZ))) (forgetColourTheory _)))
      (a : (homotopyFixedPoints planeRotations (hoPullback (restrictFields _)
        (forgetColourTheory (Functor.curry.obj (model (D ⋙ truncation 2 1)))))) _⦋0⦌)
      (Γ : SSet.Homotopy (H ≫ mapFixedPoints (capFamiliesMap (levelsForget r))) (SSet.const a))
      (γ : Δ[1] ⟶ coherentNat (forgetLast ⋙ fieldBord (frameType 1 1))
        (Functor.uncurry.obj (Functor.curry.obj (model (D ⋙ truncation 2 1))))),
      (H ≫ homotopyFixedPoints.forget _ _) ≫ hoPullback.snd _ _ = φ ≫ hoPullback.fst _ _ ∧
      (H ≫ homotopyFixedPoints.forget _ _).app (op ⦋0⦌) s =
        (hoPullback.fst (capFamiliesMap (levelsForget r))
          (SSet.const x₁ : Δ[0] ⟶ _)).app (op ⦋0⦌) z ∧
      IsFamilyOver (hoPullback.snd _ _) (CartesianMonoidalCategory.snd _ _ ≫ γ) Γ.h ∧
      SSet.π₀.mk ((planeTheories _).app (op ⦋0⦌) a) =
        SSet.π₀.mk ((Stabilise.postcompFixedPoints (Matrix.rotationGroup.inclusion 2)
          (modelUnit (D ⋙ truncation 2 1))).app (op ⦋0⦌)
            ((fixedTheories _ ((smoothTheory _).app (op ⦋0⦌) u)).app (op ⦋0⦌) S.plane)) := by
  let C := CosliceTwo.familyObj (CosliceTwo.levels GZ)
  let C' := Functor.curry.obj (model (D ⋙ truncation 2 1))
  have hC : IsSymmetricMonoidalComplete C :=
    CosliceTwo.isSymmetricMonoidalComplete_levels hZ hZ'
  have hCd : HasDuals C := CosliceTwo.hasDuals_levels hZ hZ'
    (hasDuals_of_isWeakEquivalence (by norm_num) hD
      (Bridge.isSymmetricMonoidalComplete_ofGammaSpace hZ) Φ hΦ hd)
  have hD₂ := CobordismGeneral.Slices.isSymmetricMonoidalComplete_truncation hD
  have hC' : IsSymmetricMonoidalComplete C' :=
    CobordismLow.Local.isSymmetricMonoidalComplete_curry_model hD₂
  have hC'd : HasDuals C' := hasDuals_curry_model hD₂
    (CobordismGeneral.Slices.hasDuals_truncation one_le_two hd)
  have hΨ := liftsFrom_forget_baseRetraction P hZ hZ' hD hι Φ hΦ hr
  have hs : ∀ a : (nerve (SingleObj G)) _⦋0⦌, a = s := fun a ↦
    ComposableArrows.ext₀ (Subsingleton.elim _ _)
  have hv : ∀ (u₀ : (coherentNat (forgetLast ⋙ fieldBord (frameType 1 1))
      (Functor.uncurry.obj C)) _⦋0⦌) (v : (fieldsFibre C u₀) _⦋0⦌),
      (fibreInclusion C u₀).app (op ⦋0⦌) v = (hoPullback.fst (capFamiliesMap (levelsForget r))
        (SSet.const x₁ : Δ[0] ⟶ _)).app (op ⦋0⦌) z →
      letI := fieldsFibreModObj C u₀
      IsNullTurn (orbitAt planeRotations v) := by
    intro u₀ v hv₀
    refine isNullTurn_of_capFamiliesMap (levelsForget r) hC hCd hC' hC'd hΨ u₀ v u' v'
      (Eq.trans ?_ hx₁) hnull
    rw [hv₀]
    exact (hoPullback.π₀_mk_app_fst_eq (capFamiliesMap (levelsForget r)) _ z).trans
      (congrArg SSet.π₀.mk (const_app_vertex (K := Δ[0]) _ _))
  obtain ⟨H, a, Γ, γ, hHs, hH, hΓ, ha⟩ := exists_family_fixedTheories_over (levelsForget r) hC hCd
    (CosliceTwo.exists_filler_objectIndex_levels P hZ hZ' hD hι Φ hΦ) hC' hC'd
    (exists_filler_objectIndex_model P hι hD) s hs x₁ φ z hz hedge
    (fun f g hf _ h ↦ exists_triangle_capFamilies (levelsForget r) hC hCd hC' hC'd hΨ f g hf h)
    hv u' v' hx₁ _ hq h' hh'
  exact ⟨H, a, Γ, γ, hHs, hH, hΓ, ha.trans hplane⟩

section Theory

variable {X' Q' : Type} [TopologicalSpace X'] [TopologicalSpace Q']
  [MulAction (Matrix.rotationGroup 3) Q'] [ContinuousSMul (Matrix.rotationGroup 3) Q']
  {E' : X' → Type} [∀ x, NormedAddCommGroup (E' x)] [∀ x, InnerProductSpace ℝ (E' x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 3)) E')]
  [FiberBundle (EuclideanSpace ℝ (Fin 3)) E'] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 3)) E']
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 3)) E']
  {pr' : Q' → X'} {φ' : Q' → (orthonormalFrameBundle 3 E').TotalSpace}
  [TopologicalSpace G] [DiscreteTopology G] [IsTopologicalGroup G]
  {B : Type} [TopologicalSpace B] [T2Space B] [Topology.CWComplex (Set.univ : Set B)]

-- the conclusion is stated at the pullback actions of the colours
set_option maxHeartbeats 1200000 in
/-- **The theory with colours, on the plane pair below a pair of space.** Below the pair of space
there is a plane pair, on whose product with a bundle of colours a theory in the two-level lax
coslice is the theory of a family of fixed caps. Its image in the model of the truncation of the
target has a path to the image of the stabilised theory of the selected fixed point of space,
along a homotopy of families over a path in the theories of curves and an edge without
colours. -/
theorem exists_levelsTheory (P : TensorCat.TCPresentation k A) {ι : D ⟶ A}
    (hι : ∀ m K, IsComponentInclusion ((ι.app m).app K)) (hD : IsSymmetricMonoidalComplete D)
    (hd : HasDuals D) (hA : IsSymmetricMonoidalComplete A)
    (S : SelectedFixedPoint ι u pt t ht x)
    (hnull : letI := fieldsFibreModObj (D ⋙ truncation 2 1) u
      IsNullTurn (orbitAt planeRotations (strictVertex (restrictFields _) _ ht) ≫
        discFibreEvaluation _ u))
    (hφ' : IsClassifyingReduction (Matrix.rotationGroup.inclusion 3 :
      Matrix.rotationGroup 3 →* Matrix.orthogonalGroup (Fin 3) ℝ) pr' φ')
    {Z : (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E' 3 3) A).Obj}
    (hZs :
      letI := PBordFrGamma.symmMonoidalFunModObj.compHom 3 A (Matrix.rotationGroup.inclusion 3)
      PBordStrGamma.IsTheoryOfFixedPoint (Matrix.rotationGroup.inclusion 3) E' hφ' Z
        ((targetFixedPoints ι).app (op ⦋0⦌) S.spatial))
    (W : FiniteGauge.PrincipalBundleB G B) (hne : Nonempty W.TotalSpace)
    (hW : ∀ (i : ℕ) (w : W.TotalSpace), Subsingleton (HomotopyGroup.Pi i W.TotalSpace w))
    (hZ : GZ.IsSymmetricMonoidalCompleteNFoldSegalSpace) (hZ' : Canon.IsInjectivelyFibrant GZ)
    (Φ : D ⟶ Bridge.ofGammaSpace GZ) (hΦ : ∀ m K, HigherCat.IsWeakEquivalence ((Φ.app m).app K))
    (r : CosliceTwo.doubleBase (CosliceTwo.firstTwo.obj GZ) ⟶
      Functor.curry.obj (model (D ⋙ truncation 2 1)))
    (hr : Functor.whiskerRight Φ (truncation 2 1) ≫
      CosliceTwo.doubleUnit (CosliceTwo.firstTwo.obj GZ) ≫ r = modelUnit (D ⋙ truncation 2 1))
    (x₁ : (hoPullback (restrictFields _) (forgetColourTheory
      (Functor.curry.obj (model (D ⋙ truncation 2 1))))) _⦋0⦌)
    (hx₁ : SSet.π₀.mk x₁ = SSet.π₀.mk ((fibreInclusion _
        (curveImage (modelUnit (D ⋙ truncation 2 1)) u)).app (op ⦋0⦌)
      ((fieldsFibreMap (modelUnit (D ⋙ truncation 2 1)) u).app (op ⦋0⦌)
        (strictVertex (restrictFields _) _ ht))))
    (s : (nerve (SingleObj G)) _⦋0⦌)
    (φ : nerve (SingleObj G) ⟶ hoPullback (curveTheoriesMap (levelsForget r)) (SSet.const
      ((hoPullback.snd (restrictFields _) (forgetColourTheory _)).app (op ⦋0⦌) x₁) : Δ[0] ⟶ _))
    (hq : φ ≫ hoPullback.path _ _ = SSet.const ((pathSpace.const _).app (op ⦋0⦌)
      ((hoPullback.snd (restrictFields _) (forgetColourTheory _)).app (op ⦋0⦌) x₁)))
    (z : (hoPullback (capFamiliesMap (levelsForget r)) (SSet.const x₁ : Δ[0] ⟶ _)) _⦋0⦌)
    (hz : (hoFibreMap (capFamiliesMap_snd (levelsForget r)) x₁).app (op ⦋0⦌) z =
      φ.app (op ⦋0⦌) s)
    (hedge : ∀ e : (nerve (SingleObj G)) _⦋1⦌, ∃ a : (hoPullback (capFamiliesMap (levelsForget r))
        (SSet.const x₁ : Δ[0] ⟶ _)) _⦋1⦌,
      (∀ i, (hoPullback (capFamiliesMap (levelsForget r))
          (SSet.const x₁ : Δ[0] ⟶ _)).δ i a = z) ∧
        (hoFibreMap (capFamiliesMap_snd (levelsForget r)) x₁).app (op ⦋1⦌) a =
          φ.app (op ⦋1⦌) e) :
    ∃ (X Q : Type) (_ : TopologicalSpace X) (_ : T2Space X)
      (_ : Topology.CWComplex (Set.univ : Set X)) (_ : TopologicalSpace Q)
      (_ : MulAction (Matrix.rotationGroup 2) Q) (_ : ContinuousSMul (Matrix.rotationGroup 2) Q)
      (E : X → Type) (_ : ∀ x, NormedAddCommGroup (E x)) (_ : ∀ x, InnerProductSpace ℝ (E x))
      (_ : TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E))
      (_ : FiberBundle (EuclideanSpace ℝ (Fin 2)) E)
      (_ : VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E)
      (_ : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2)) E)
      (pr : Q → X) (ψ : Q → (orthonormalFrameBundle 2 E).TotalSpace)
      (f : C(X, X')) (v : C(Q, Q'))
      (Ξ : TotalSpace (EuclideanSpace ℝ (Fin 2)) E × ℝ →
        TotalSpace (EuclideanSpace ℝ (Fin 3)) E')
      (hψ : IsClassifyingReduction (Matrix.rotationGroup.inclusion 2 :
        Matrix.rotationGroup 2 →* Matrix.orthogonalGroup (Fin 2) ℝ) pr ψ)
      (hΞ : Stabilise.IsStabilisingIso Ξ),
      (∀ q, pr' (v q) = f (pr q)) ∧
      (∀ (g : Matrix.rotationGroup 2) q, v (g • q) = Stabilisation.rotationHom 2 g • v q) ∧
      (∀ e, (Ξ e).proj = f e.1.proj) ∧ (∀ q, Stabilise.IsStabilisedFrame Ξ (ψ q) (φ' (v q))) ∧
      letI := colourAction (H := Matrix.rotationGroup 2) (Q := Q) B W
      letI := CobordismGeneral.StructureGroup.pullbackAction
        (isPrincipalBundle_prodMap B hψ.1 W fun _ _ _ _ => rfl) ColourBase.toProd
      haveI := (isClassifyingReduction_colourFrame B hψ W hne hW).1.continuousSMul
      letI := PBordFrGamma.symmMonoidalFunModObj.compHom 2
        (CosliceTwo.familyObj (CosliceTwo.levels GZ)) (Matrix.rotationGroup.inclusion 2)
      letI := PBordFrGamma.symmMonoidalFunModObj.compHom 2
        (D ⋙ truncation 2 1) (Matrix.rotationGroup.inclusion 2)
      letI := PBordFrGamma.symmMonoidalFunModObj.compHom 2
        (Functor.curry.obj (model (D ⋙ truncation 2 1))) (Matrix.rotationGroup.inclusion 2)
      letI := constantFibreModObj (D ⋙ truncation 2 1) ((smoothTheory _).app (op ⦋0⦌) u)
      letI := capFamiliesModObj (CosliceTwo.familyObj (CosliceTwo.levels GZ))
      letI := capFamiliesModObj (Functor.curry.obj (model (D ⋙ truncation 2 1)))
      haveI := isModHom_capFamiliesMap (levelsForget r)
      letI := PBordFrGamma.symmMonoidalFunModObj.compHom 2
        (Functor.curry.obj (model (A ⋙ truncation 2 1))) (Matrix.rotationGroup.inclusion 2)
      letI := extSing.compHom (ContinuousMonoidHom.fst (Matrix.rotationGroup 2) G)
        (symmMonoidalFun (PBordFrGamma 2 2) (Functor.curry.obj (model (A ⋙ truncation 2 1)))).core
      ∃ (Hc : nerve (SingleObj G) ⟶ homotopyFixedPoints planeRotations (hoPullback (restrictFields
          (CosliceTwo.familyObj (CosliceTwo.levels GZ))) (forgetColourTheory _)))
        (a : (homotopyFixedPoints planeRotations (hoPullback (restrictFields _)
          (forgetColourTheory (Functor.curry.obj (model (D ⋙ truncation 2 1)))))) _⦋0⦌)
        (Γ : SSet.Homotopy (Hc ≫ mapFixedPoints (capFamiliesMap (levelsForget r))) (SSet.const a))
        (γ : Δ[1] ⟶ coherentNat (forgetLast ⋙ fieldBord (frameType 1 1))
          (Functor.uncurry.obj (Functor.curry.obj (model (D ⋙ truncation 2 1)))))
        (T : (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin 2)) (colourBundle B E) 2 2)
          (CosliceTwo.familyObj (CosliceTwo.levels GZ))).Obj),
        (Hc ≫ homotopyFixedPoints.forget _ _) ≫ hoPullback.snd _ _ = φ ≫ hoPullback.fst _ _ ∧
        (Hc ≫ homotopyFixedPoints.forget _ _).app (op ⦋0⦌) s =
          (hoPullback.fst (capFamiliesMap (levelsForget r))
            (SSet.const x₁ : Δ[0] ⟶ _)).app (op ⦋0⦌) z ∧
        IsFamilyOver (hoPullback.snd _ _) (CartesianMonoidalCategory.snd _ _ ≫ γ) Γ.h ∧
        PBordStrGamma.IsTheoryOfFixedPoint
          ((Matrix.rotationGroup.inclusion 2).comp (ContinuousMonoidHom.fst _ G))
          (colourBundle B E) (isClassifyingReduction_colourFrame B hψ W hne hW) T
          (colouredFixedPoint (Hc ≫ planeTheories _)) ∧
        ∃ w w₀, Stabilise.IsColourPoint (pr := pr) W w w₀ ∧
        ∃ (e : SSet.Edge ((theoryPoint (Matrix.rotationGroup.inclusion 2) E hψ
              (Functor.curry.obj (model (A ⋙ truncation 2 1))) w₀).app (op ⦋0⦌)
              (symmMonoidalFun.postcompObj (modelUnit (A ⋙ truncation 2 1))
                ((Stabilise.truncationPrecomp (Stabilise.stabiliseTruncated 2 2 Ξ hΞ) A).app
                  (op ⦋0⦌) Z)))
            ((Stabilise.postcompFixedPoints (Matrix.rotationGroup.inclusion 2)
              (modelHom (Functor.whiskerRight ι (truncation 2 1)))).app (op ⦋0⦌)
                ((planeTheories _).app (op ⦋0⦌) a)))
          (P : SSet.Edge (X := (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin 2))
              (colourBundle B E) 2 2) (Functor.curry.obj (model (A ⋙ truncation 2 1)))).core)
            (symmMonoidalFun.postcompObj
              (levelsForget r ≫ modelHom (Functor.whiskerRight ι (truncation 2 1))) T)
            (symmMonoidalFun.postcompObj (modelUnit (A ⋙ truncation 2 1))
              ((Stabilise.truncationPrecomp (Stabilise.stabiliseTruncated 2 2
                (Stabilise.colourStabilisation B Ξ)
                (Stabilise.isStabilisingIso_colourStabilisation B hΞ)) A).app (op ⦋0⦌) Z))),
          IsPathAlong (levelsForget r ≫ modelHom (Functor.whiskerRight ι (truncation 2 1)))
            (colourBundle B E) (isClassifyingReduction_colourFrame B hψ W hne hW) w
            (Hc ≫ planeTheories _)
            ((Γ.h ≫ planeTheories _) ≫ Stabilise.postcompFixedPoints
              (Matrix.rotationGroup.inclusion 2) (modelHom (Functor.whiskerRight ι (truncation 2 1))))
            ((fixedPointsAlong (extSing.map
                ((ContinuousMonoidHom.fst (Matrix.rotationGroup 2) G) :
                  C(Matrix.rotationGroup 2 × G, Matrix.rotationGroup 2)))
              (𝟙 (symmMonoidalFun (PBordFrGamma 2 2)
                (Functor.curry.obj (model (A ⋙ truncation 2 1)))).core) (fun _ _ _ => rfl)).app
                (op ⦋1⦌) e.edge) P := by
  let C := D ⋙ truncation 2 1
  have hD₂ := CobordismGeneral.Slices.isSymmetricMonoidalComplete_truncation hD
  let _ := constantFibreModObj C ((smoothTheory _).app (op ⦋0⦌) u)
  let _ := constantFibreModObj (Functor.curry.obj (model C))
    ((smoothTheory _).app (op ⦋0⦌) (curveImage (modelUnit C) u))
  let _ := PBordFrGamma.symmMonoidalFunModObj.compHom 2 C (Matrix.rotationGroup.inclusion 2)
  let _ := PBordFrGamma.symmMonoidalFunModObj.compHom 2 (Functor.curry.obj (model C))
    (Matrix.rotationGroup.inclusion 2)
  obtain ⟨h', hh', hplane⟩ := exists_fixedCap_postcomp (modelUnit C) u
    (strictVertex (restrictFields C) _ ht) S.plane (congrArg SSet.π₀.mk S.plane_forget)
  let L := CosliceTwo.familyObj (CosliceTwo.levels GZ)
  let _ := PBordFrGamma.symmMonoidalFunModObj.compHom 2 L (Matrix.rotationGroup.inclusion 2)
  let _ := capFamiliesModObj L
  let _ := capFamiliesModObj (Functor.curry.obj (model C))
  have := isModHom_capFamiliesMap (levelsForget r)
  have := isModHom_planeTheory L
  obtain ⟨Hc, a, Γ, γ, hHs, hH, hΓ, ha⟩ := exists_levelsFamily P hι hD hd S hZ hZ' Φ hΦ r hr _ _
    (isNullTurn_fieldsFibreMap (modelUnit C) hD₂
      (CobordismGeneral.Slices.hasDuals_truncation one_le_two hd) u _ hnull)
    h' hh' (congrArg SSet.π₀.mk hplane.symm) x₁ hx₁ s φ hq z hz hedge
  let K : SSet.Homotopy ((Hc ≫ planeTheories L) ≫ Stabilise.postcompFixedPoints
      (Matrix.rotationGroup.inclusion 2) (levelsForget r))
      (SSet.const ((planeTheories (Functor.curry.obj (model C))).app (op ⦋0⦌) a)) :=
    { h := Γ.h ≫ planeTheories _
      h₀ := by
        rw [← Category.assoc, Γ.h₀, Category.assoc, Category.assoc,
          planeTheories_postcompFixedPoints]
        rfl
      h₁ := by
        rw [← Category.assoc, Γ.h₁, SSet.const_comp]
        rfl
      rel := by
        ext _ ⟨⟨_, hx⟩, _⟩
        simp at hx }
  obtain ⟨X, Q, i₁, i₂, i₃, i₄, i₅, i₆, E, i₇, i₈, i₉, i₁₀, i₁₁, i₁₂, pr, ψ, f, v, Ξ, hψ, hf, hv,
    hΞ, hΞf, hfr⟩ := Stabilisation.exists_classifyingPair_below hφ'
      (Matrix.rotationGroup.inclusion 2) (Stabilisation.rotationHom 2)
      (Stabilise.inclusion_rotationHom 2)
  obtain ⟨T, hT, hTZ⟩ := Stabilise.exists_colouredTheory_selected ι S hφ' hZs hψ hΞ v hv hfr W hne
    hW (CosliceTwo.isSymmetricMonoidalComplete_levels hZ hZ')
    (CobordismLow.Local.isSymmetricMonoidalComplete_curry_model
      (CobordismGeneral.Slices.isSymmetricMonoidalComplete_truncation hA))
    (modelUnit C) (modelHom (Functor.whiskerRight ι (truncation 2 1)))
    (modelUnit (A ⋙ truncation 2 1)) (Extension.modelUnit_naturality _) (levelsForget r)
    (Hc ≫ planeTheories L) _ ha K
  exact ⟨X, Q, i₁, i₂, i₃, i₄, i₅, i₆, E, i₇, i₈, i₉, i₁₀, i₁₁, i₁₂, pr, ψ, f, v, Ξ, hψ, hΞ, hf,
    hv, hΞf, hfr, Hc, a, Γ, γ, T, hHs, hH, hΓ, hT, hTZ⟩

end Theory

end FusionFieldTheory.Colour
