/-
The turns about the meridians.
-/
import Canon.DGGPR.Proofs.StateSpace.Cylinder.JoiningCurves
import Canon.DGGPR.StateSpace.Proofs.Twists.Absorb
import Canon.DGGPR.StateSpace.Proofs.Twists.FootColumn
import Canon.DGGPR.StateSpace.Proofs.Twists.FootTurns
import Canon.DGGPR.StateSpace.Proofs.Twists.MovedTurns
import Canon.DGGPR.StateSpace.Proofs.Twists.TurnedReadings

/-!
# The turns about the meridians

The twist about a meridian extends over the handlebody by a diffeomorphism which moves the
fillings to ones which show the left foot of the loop turned once.  These have the classes of the
fillings with the twist on the dual of the colour of the loop, which read as the readings followed
by the twist of the coend in that factor.

## Main results

* `FieldTheoryResults.DGGPR.hasTurn_arcCurve`.
-/

open CategoryTheory MonoidalCategory DGGPR.Spanning DGGPR.StateSpace RibbonGraphB
open DefectTQFT.HandlebodyModel (pairRow rowTurn rowConsIso loopColours)
open Canon.StandardSurface (arcCurve exists_isDehnTwist_handleCurves)

noncomputable section

universe v u

namespace FieldTheoryResults.DGGPR

attribute [local instance 1100] RightRigidCategory.rightDual LeftRigidCategory.leftDual

section Rows

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (θ : 𝟭 C ≅ 𝟭 C)

/-- The turn of the first of two ends. -/
theorem rowTurn_zero_one_split [RightRigidCategory C] (a b : C × Bool) (R : List (C × Bool)) :
    rowTurn θ (a :: b :: R) 0 1 = (splitTwo a b R).hom ≫
      (θ.hom.app (endColour a) ▷ endColour b) ▷ rowObj R ≫ (splitTwo a b R).inv := by
  have key : ∀ {U Y Z W : C} (f : U ⟶ U) (e : Z ≅ Y ⊗ W), f ▷ Z =
      U ◁ e.hom ≫ (α_ U Y W).inv ≫ f ▷ Y ▷ W ≫ (α_ U Y W).hom ≫ U ◁ e.inv := fun f e => by
    rw [show f ▷ _ = f ▷ _ ≫ _ ◁ (e.hom ≫ e.inv) by simp, MonoidalCategory.whiskerLeft_comp,
      ← whisker_exchange_assoc]
    simp
  rw [rowTurn_zero_one, key (θ.hom.app (endColour a)) (rowConsIso b R)]
  simp [splitTwo]

variable [RigidCategory C]

/-- The turn of the first foot of a loop is the twist of the dual of its colour. -/
theorem rowTurn_pairRow_left : ∀ (n : ℕ) (X : Fin n → C) (j : Fin n),
    rowTurn θ (pairRow X) (2 * j) 1 =
      (loopRowSplit n X).hom ≫ atLoop n X j (θ.hom.app ((X j)ᘁ : C) ▷ X j) ≫
        (loopRowSplit n X).inv
  | 0, _, j => j.elim0
  | n + 1, X, j => by
    refine Fin.cases ?_ (fun l => ?_) j
    · exact conj_congr (pairRow_cons n X) (fun R => rowTurn θ R 0 1) (loopRowSplit_succ n X)
        (conj_head _ _ (rowTurn_zero_one_split θ _ _ _))
    · rw [show 2 * ((l.succ : Fin (n + 1)) : ℕ) = 2 * (l : ℕ) + 2 by simp; ring]
      exact conj_congr (pairRow_cons n X) (fun R => rowTurn θ R (2 * (l : ℕ) + 2) 1)
        (loopRowSplit_succ n X) (conj_behind _ _ (rowTurn_behind_two θ _ _ _ _ _)
          (rowTurn_pairRow_left n (fun j => X j.succ) l))

/-- A coupon with the first foot of a loop turned. -/
theorem comp_rowTurn_leftFoot {g : ℕ} {r : List (C × Bool)} {X : Fin (g + 1) → C}
    (j : Fin (g + 1))
    (φ : 𝟙_ C ⟶ rowObj (Handlebody.handleRow g r (loopColours g X))) :
    φ ≫ rowTurn θ (Handlebody.handleRow g r (loopColours g X)) (r.length + 2 * j) 1 =
      turnCoupon (atLoop (g + 1) X j (θ.hom.app ((X j)ᘁ : C) ▷ X j)) φ :=
  comp_rowTurn_behind θ (rowTurn_pairRow_left θ (g + 1) X j) φ

end Rows

open scoped Manifold ContDiff
open BordismB TensorCat Canon.SpinTQFT _root_.DGGPR _root_.DGGPR.Universal

variable {k : Type v} [Field k] {C : Type (v + 1)} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {g : ℕ}

/-- **The meridians have turns.** The twist about the meridian of a loop reads as the twist of
the coend in the factor of that loop. -/
theorem hasTurn_arcCurve [IsAlgClosed k] {F : C}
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
    {G : C} (hG₀ : Projective G) {TL : F ≅ F}
    (hTL : ∀ Y : C, i Y ≫ TL.hom = ((θ.hom.app Y : Y ⟶ Y) ▷ (ᘁY : C)) ≫ i Y) (j : Fin (g + 1)) :
    HasTurn (value (L := L') hZ.congr) i ⟨G, hG₀⟩ (arcCurve (g + 1) true j.2).range
      (BraidRep.atFactor TL (g + 1) j) := by
  obtain ⟨ψ, f, hψ, hfix, hbd, hcls, hfigs⟩ := exists_footTurned C (Shrink.half true) j
  refine hasTurn_of_movedFilling i hZ hδ ⟨G, hG₀⟩ ((exists_isDehnTwist_handleCurves _).1 j).1 _ ψ
    hψ hfix hbd hcls fun X φ => ?_
  obtain ⟨L, P, R, hY, A, h, ang, hL, hP, hc, hA, hang, h0, h2π, hfig⟩ := hfigs _ X φ
  refine ⟨φ ≫ middleTwist θ L P R hY, ?_,
    classOf_movedFilling_eq_rowClass hC h1 hθ hu hm hε hΛi ht hZ
      (exists_projective_fingerRow hG₀) L P R hY hc hA hang h0 h2π hfig⟩
  rw [← couponReading_turn (loopLegs_comp_atFactor TL _ X j _
    (toRightCoendLeg_comp_of_first (u := fun Y => θ.hom.app Y) hTL (X j))) φ,
    ← comp_rowTurn_leftFoot θ j φ]
  exact congrArg (couponReading k i g (fingerRow G) X) (congrArg (φ ≫ ·)
    ((rowObjIso_comp_twist θ L P R hY).trans (by rw [hL, hP])))

end FieldTheoryResults.DGGPR

end
