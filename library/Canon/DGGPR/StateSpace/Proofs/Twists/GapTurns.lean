/-
The turns about the gap ovals.
-/
import Canon.DGGPR.Proofs.StateSpace.Cylinder.JoiningCurves
import Canon.DGGPR.StateSpace.Proofs.Twists.Absorb
import Canon.DGGPR.StateSpace.Proofs.Twists.FootTurns
import Canon.DGGPR.StateSpace.Proofs.Twists.GapColumn
import Canon.DGGPR.StateSpace.Proofs.Twists.MovedTurns
import Canon.DGGPR.StateSpace.Proofs.Twists.TurnedReadings

/-!
# The turns about the gap ovals

The twist about the oval over a gap extends over the handlebody by the turn about the gap, so it
moves the fillings to ones which show the two feet beside the gap turned once.  These have the
classes of the fillings with the inner twist of the two loops, which read as the readings followed
by the operator of two factors.

## Main results

* `FieldTheoryResults.DGGPR.hasTurn_gapOval`.
-/

open scoped Manifold ContDiff
open BordismB CategoryTheory MonoidalCategory TensorCat Canon.SpinTQFT DGGPR
  DGGPR.Universal DGGPR.Spanning DGGPR.StateSpace
open Canon.StandardSurface (gapOval exists_isDehnTwist_handleCurves)

noncomputable section

universe v

namespace FieldTheoryResults.DGGPR

attribute [local instance 1100] RightRigidCategory.rightDual LeftRigidCategory.leftDual

variable {k : Type v} [Field k] {C : Type (v + 1)} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {g : ℕ}

/-- **The gap ovals have turns.** The twist about the oval over the gap right of a loop reads as
the operator of two factors at that loop and the next. -/
theorem hasTurn_gapOval [IsAlgClosed k] {F : C}
    {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F} {m : F ⊗ F ⟶ F} {ε : F ⟶ 𝟙_ C} {Λ : 𝟙_ C ⟶ F}
    {t : ∀ P : (isProjective C).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k} {dm D : k}
    {hF : IsDualCoend (𝟭 C) F i}
    {Z : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
      DecoratedSurface.empty → k}
    (hC : IsFiniteTensorCategory k C) (h1 : Simple (𝟙_ C)) (hθ : IsRibbon θ)
    (hu : IsDistinguishedInvertible (𝟙_ C)) (hm : IsDualCoendMul (𝟭 C) hF m)
    (hε : IsCoendCounit (𝟭 C) F i ε) (hΛi : IsTwoSidedIntegral m ε Λ)
    (ht : ModifiedTrace.IsRightTrace θ (isProjective C) t)
    (hZ : IsInvariantExtension θ hF Λ t D dm Z) (hδ : D / dm ≠ 0) {L' : CobordismLaws C}
    {G : C} (hG₀ : Projective G) {J : F ⊗ F ≅ F ⊗ F}
    (hJ : ∀ X Y : C, (i X ⊗ₘ i Y) ≫ J.hom = (α_ X (ᘁX : C) (Y ⊗ (ᘁY : C))).hom ≫
      (X ◁ ((α_ (ᘁX : C) Y (ᘁY : C)).inv ≫
        ((θ.hom.app ((ᘁX : C) ⊗ Y) : (ᘁX : C) ⊗ Y ⟶ (ᘁX : C) ⊗ Y) ▷ (ᘁY : C)) ≫
        (α_ (ᘁX : C) Y (ᘁY : C)).hom)) ≫
      (α_ X (ᘁX : C) (Y ⊗ (ᘁY : C))).inv ≫ (i X ⊗ₘ i Y)) (j : Fin g) :
    HasTurn (value (L := L') hZ.congr) i ⟨G, hG₀⟩ (gapOval (g + 1) (j + 1))
      (BraidRep.atPair J g j) := by
  obtain ⟨Φ, f, hΦ, hbd, hT, hfix, hcls⟩ := exists_gapTurnDiffeo_left j
  refine hasTurn_of_movedFilling i hZ hδ ⟨G, hG₀⟩ ((exists_isDehnTwist_handleCurves _).2 j) _ Φ hΦ
    hfix hbd hcls fun X φ => ?_
  obtain ⟨L, P, R, hY, A, h, ang, hL, hP, hc, hA, hang, h0, h2π, hfig⟩ :=
    exists_figure_movedFilling_gap (s := Shrink.half true) φ j hΦ hfix hT
  refine ⟨φ ≫ middleTwist θ L P R hY, ?_,
    classOf_movedFilling_eq_rowClass hC h1 hθ hu hm hε hΛi ht hZ
      (exists_projective_fingerRow hG₀) L P R hY hc hA hang h0 h2π hfig⟩
  rw [← couponReading_turn_join hJ j φ, ← comp_rowTurn_feet θ j φ]
  exact congrArg (couponReading k i g (fingerRow G) X) (congrArg (φ ≫ ·)
    ((rowObjIso_comp_twist θ L P R hY).trans (by rw [hL, hP])))

end FieldTheoryResults.DGGPR

end
