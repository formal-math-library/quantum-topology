/-
The two lobes of a figure eight.
-/
import Canon.Bridge.Proofs.BarNatan.CircleLabel
import Canon.Bridge.Proofs.BarNatan.LabelledSurface
import Canon.Bridge.Proofs.BarNatan.StepValue
import Canon.Bridge.Proofs.BarNatan.TwistNatural
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Sweep.Kink
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.StepMapExistence.InverseEquivalence
import Canon.Other.Proofs.Lemmas.LinkHomology.CurlPoints

/-!
# A first move at the other lobe

When both lobes of the crossing of a curl are monogons, the component is a figure eight made from
the last free circle, and the move may be read at either lobe.  The inclusion of the one reading
followed by the retraction of the other is, up to sign, the flip of that circle; so the two maps
differ by twists.

## Main definitions

* `Canon.LinkHomology.ReidemeisterOneData.otherLobe`.

## Main results

* `Canon.LinkHomology.ReidemeisterOneData.stepRel_otherLobe`: the two readings have the same
  relations;
* `Canon.LinkHomology.ReidemeisterOneData.toKobUpToSign_map_otherLobe`,
  `Canon.LinkHomology.ReidemeisterOneData.toKobUpToSign_map_inverse_otherLobe`: their maps differ by
  the twists.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

open CategoryTheory

namespace Canon

open _root_.Canon.BarNatan _root_.BarNatan LinkHomology UnorientedVirtualTangleDiagram

namespace LinkHomology.ReidemeisterOneData

variable {D D' : LinkDiagram} (M : ReidemeisterOneData D D')
  (hk : D'.IsKink M.crossing (M.s + 2))

/-- The move that takes away the other lobe. -/
abbrev otherLobe : ReidemeisterOneData D D' := { M with s := M.s + 2, isKink := hk }

theorem otherLobe_s_mod : ((M.otherLobe hk).s : ℕ) % 2 = (M.s : ℕ) % 2 :=
  (by decide : ∀ s : Fin 4, ((s + 2 : Fin 4) : ℕ) % 2 = (s : ℕ) % 2) M.s

theorem strandPoint_otherLobe : (M.otherLobe hk).strandPoint = M.loopPoint :=
  congrArg Sum.inl (Prod.ext rfl
    ((by decide : ∀ s : Fin 4, s + 2 + 2 = s) M.s))

include hk in
/-- The figure eight is made from the last free circle. -/
theorem numFreeCircles_eq_add_one : D.numFreeCircles = D'.numFreeCircles + 1 :=
  M.isKink.numFreeCircles_of_loop M.isErasure (by
    have := hk
    rw [UnorientedDiagram.IsKink, add_assoc] at this
    exact this)

/-- The free circle that becomes the figure eight. -/
def lobeCircle : Fin D.numFreeCircles :=
  ⟨D'.numFreeCircles, by have := M.numFreeCircles_eq_add_one hk; omega⟩

theorem curlPoint_lobeCircle : M.curlPoint (.inr (M.lobeCircle hk)) = M.strandPoint :=
  dif_neg (lt_irrefl _)

theorem curlPoint_otherLobe_lobeCircle :
    (M.otherLobe hk).curlPoint (.inr (M.lobeCircle hk)) = M.loopPoint :=
  (dif_neg (lt_irrefl _)).trans (M.strandPoint_otherLobe hk)

/-- Away from the figure eight the two readings follow the points alike. -/
theorem curlPoint_otherLobe_of_ne {p : MarkedPoint D.toUnorientedDiagram}
    (hp : p ≠ .inr (M.lobeCircle hk)) : (M.otherLobe hk).curlPoint p = M.curlPoint p := by
  rcases p with x | k
  · rfl
  · have hlt : (k : ℕ) < D'.numFreeCircles := by
      have := M.numFreeCircles_eq_add_one hk
      have := k.isLt
      have hne : (k : ℕ) ≠ D'.numFreeCircles := fun e => hp (congrArg Sum.inr (Fin.ext e))
      omega
    simp only [mapPoint, kinkPoint, Sum.elim_inr, dif_pos hlt]

/-- **The two readings have the same relations.** -/
theorem stepRel_otherLobe :
    (ReidemeisterMove.one (M.otherLobe hk)).stepRel = (ReidemeisterMove.one M).stepRel := by
  simp only [ReidemeisterMove.stepRel, StepRel.mk.injEq]
  refine ⟨rfl, funext fun k => funext fun l => propext ?_, funext fun k => funext fun y => ?_,
    trivial⟩
  · unfold kinkPoint
    split_ifs with hlt
    · exact Iff.rfl
    · simp
  · unfold kinkPoint
    split_ifs with hlt
    · rfl
    · refine propext ⟨fun ⟨z, hz, hy⟩ => ?_, fun ⟨z, hz, hy⟩ => ?_⟩ <;>
        obtain rfl := Sum.inl_injective hz
      all_goals
        refine ⟨_, rfl, ?_⟩
        rw [UnorientedDiagram.mem_closureUnder_opposite_iff] at hy ⊢
        refine Setoid.trans' _ ?_ hy
      · exact .rel _ _ (Or.inr rfl)
      · exact .symm _ _ (.rel _ _ (Or.inr rfl))

variable {hk}

theorem loopState_otherLobe (B : Finset (Fin D.numCrossings)) :
    (M.otherLobe hk).loopState B = M.loopState B := by
  unfold loopState
  rw [M.otherLobe_s_mod hk]
  rfl

/-- The state with the loop cut off has the degree of the state it lies over. -/
theorem stateDegree_loopState (B : Finset (Fin D.numCrossings)) :
    (VirtualTangleDiagram.ofLinkDiagram D').stateDegree (M.loopState B) =
      (VirtualTangleDiagram.ofLinkDiagram D).stateDegree B := by
  show ((M.loopState B).card : ℤ) - D'.numNegative = (B.card : ℤ) - D.numNegative
  rw [(M.numSigns).2, loopState]
  split_ifs with hs
  · rw [Finset.card_image_of_injective _ (show Function.Injective M.old from M.isErasure.injective)]
    simp
  · rw [Finset.card_insert_of_notMem fun h => by
        obtain ⟨c, -, e⟩ := Finset.mem_image.1 h
        exact (M.old_lt_crossing c).ne e,
      Finset.card_image_of_injective _ (show Function.Injective M.old from M.isErasure.injective)]
    push_cast
    ring

variable (hD : (VirtualTangleDiagram.ofLinkDiagram D).IsPlanar)
  (hD' : (VirtualTangleDiagram.ofLinkDiagram D').IsPlanar)

/-- Points with one old circle have images on one circle. -/
theorem exists_circleMap (B : Finset (Fin D.numCrossings)) :
    ∃ e : (stateSmoothing hD B).Circle → (stateSmoothing hD' (M.loopState B)).Circle,
      Function.Injective e ∧
      ∀ p, e (closedCircleOf hD B p) = closedCircleOf hD' (M.loopState B) (M.curlPoint p) := by
  have H := (M.curlCircles fun c => (M.old_mem_loopState_iff B c).symm).agree
  have key : ∀ p q, closedCircleOf hD' (M.loopState B) (M.curlPoint p) =
      closedCircleOf hD' (M.loopState B) (M.curlPoint q) ↔
        closedCircleOf hD B p = closedCircleOf hD B q := fun p q => by
    rw [closedCircleOf_eq_iff_markedCircle, closedCircleOf_eq_iff_markedCircle]
    exact H p q
  obtain ⟨g, hg⟩ := (closedCircleOf_surjective hD (B := B)).hasRightInverse
  refine ⟨fun C => closedCircleOf hD' _ (M.curlPoint (g C)), fun C C' e => ?_,
    fun p => (key _ _).2 (hg _)⟩
  rw [← hg C, ← hg C', (key _ _).1 e]

variable (hk)

/-- The core: the inclusion at one lobe, a handle at the other less the tube and the retraction. -/
theorem sub_comp_eq_neg_flip (B : Finset (Fin D.numCrossings)) :
    pointSurface ℤ hD hD' B (M.loopState B) (fun p q => q = (M.otherLobe hk).curlPoint p) ≫
        (tubeEnd ℤ hD' (M.loopState B) M.strandPoint M.strandPoint -
          tubeEnd ℤ hD' (M.loopState B) M.strandPoint M.loopPoint) ≫
        pointSurface ℤ hD' hD (M.loopState B) B (fun q p => q = M.curlPoint p) =
      -flipCircles _ {closedCircleOf hD B (.inr (M.lobeCircle hk))} := by
  obtain ⟨eM, hMi, hM⟩ := M.exists_circleMap hD hD' B
  obtain ⟨eN, hNi, hN⟩ : ∃ e : (stateSmoothing hD B).Circle →
      (stateSmoothing hD' (M.loopState B)).Circle, Function.Injective e ∧
      ∀ p, e (closedCircleOf hD B p) =
        closedCircleOf hD' (M.loopState B) ((M.otherLobe hk).curlPoint p) := by
    rw [← M.loopState_otherLobe (hk := hk) B]
    exact (M.otherLobe hk).exists_circleMap hD hD' B
  have hKM : eM (closedCircleOf hD B (.inr (M.lobeCircle hk))) =
      closedCircleOf hD' (M.loopState B) M.strandPoint :=
    (hM _).trans (congrArg _ (M.curlPoint_lobeCircle hk))
  have hKN : eN (closedCircleOf hD B (.inr (M.lobeCircle hk))) =
      closedCircleOf hD' (M.loopState B) M.loopPoint :=
    (hN _).trans (congrArg _ (M.curlPoint_otherLobe_lobeCircle hk))
  have H := (M.otherLobe hk).curlCircles (B := B) (B' := (M.loopState B)) fun c =>
    (M.old_mem_loopState_iff B c).symm
  have hcut : M.crossing ∈ (M.loopState B) ↔ ((M.otherLobe hk).s : ℕ) % 2 = 1 := by
    rw [M.otherLobe_s_mod hk]; exact M.crossing_mem_loopState_iff B
  have hb : ∀ C, eN C ≠ eM (closedCircleOf hD B (.inr (M.lobeCircle hk))) := fun C e => by
    obtain ⟨p, rfl⟩ := closedCircleOf_surjective hD C
    rw [hN, hKM, closedCircleOf_eq_iff_markedCircle] at e
    exact H.ne_loop hcut p e
  have hne := hb (closedCircleOf hD B (.inr (M.lobeCircle hk)))
  have hAL : markedCircle M.strandPoint (M.loopState B) ≠
      markedCircle M.loopPoint (M.loopState B) := fun e => hne (hKN.trans
    (((closedCircleOf_eq_iff_markedCircle hD' _ _).2 e).symm.trans hKM.symm))
  rw [pointSurface_eq_cupCylinders hD hD' eN hN,
    pointSurface_eq_capCylinders hD hD' eM hM, ← pointSurface_handle,
    ← pointSurface_tube _ _ _ hAL, pointSurface_handle_eq_labelledSurface,
    pointSurface_tube_eq_labelledSurface, ← hKM, ← hKN]
  refine cupCylinders_comp_handle_sub_tube_comp_capCylinders eN eM hNi hMi _ (fun C hC => ?_)
    hne hb fun y => ?_
  · obtain ⟨p, rfl⟩ := closedCircleOf_surjective hD C
    rw [hM, hN, M.curlPoint_otherLobe_of_ne hk fun e => hC (congrArg _ e)]
  · obtain ⟨q, rfl⟩ := closedCircleOf_surjective hD' y
    rcases H.cases q with ⟨p, hp⟩ | hp
    · exact .inl ⟨_, (hN p).trans ((closedCircleOf_eq_iff_markedCircle hD' _ _).2 hp).symm⟩
    · exact .inr (((closedCircleOf_eq_iff_markedCircle hD' _ _).2 hp).trans hKM.symm)

variable {hk}

/-- The inclusion at the other lobe and the retraction make the flip, up to one sign, at every
state. -/
theorem formalEntry_otherLobe_comp_retractEntry (B : Finset (Fin D.numCrossings)) :
    (M.otherLobe hk).formalEntry ℤ hD hD' B (M.loopState B) ≫
        M.retractEntry ℤ hD hD' (M.loopState B) B =
      (if (M.s : ℕ) % 2 = 0 then -1 else 1 : ℤ) •
        flipCircles (stateSmoothing hD B) {closedCircleOf hD B (.inr (M.lobeCircle hk))} := by
  classical
  have H := (M.otherLobe hk).curlCircles (B := B) (B' := M.loopState B) fun c =>
    (M.old_mem_loopState_iff B c).symm
  have hcut : M.crossing ∈ M.loopState B ↔ ((M.otherLobe hk).s : ℕ) % 2 = 1 := by
    rw [M.otherLobe_s_mod hk]; exact M.crossing_mem_loopState_iff B
  have hk' := M.curlPoint_otherLobe_lobeCircle hk
  have hLA : markedCircle M.strandPoint (M.loopState B) ≠
      markedCircle M.loopPoint (M.loopState B) := fun e =>
    H.ne_loop hcut (.inr (M.lobeCircle hk)) ((congrArg (markedCircle · _) hk').trans e.symm)
  have core := M.sub_comp_eq_neg_flip hk hD hD' B
  by_cases hs : (M.s : ℕ) % 2 = 0
  · have hA : M.loopState B = B.image M.old := if_pos hs
    rw [if_pos hs, neg_one_zsmul]
    refine Eq.trans ?_ core
    rw [← Category.assoc]
    refine congrArg₂ (· ≫ ·) ?_ ?_
    · simp only [formalEntry, M.otherLobe_s_mod hk, hs, if_pos, hA]
      refine (if_pos rfl).trans ?_
      rw [Preadditive.comp_sub]
      refine congrArg₂ (· - ·) (pointSurface_comp_tubeEnd_self (k := ℤ) _).symm ?_
      rw [pointSurface_comp_tubeEnd (k := ℤ) (x₀ := .inr (M.lobeCircle hk))
        (q := M.loopPoint) (y := M.strandPoint)
        (R := fun p q => q = (M.otherLobe hk).curlPoint p)
        ⟨_, _, rfl, rfl, congrArg (markedCircle · _) hk'⟩ fun p z h => h ▸ H.ne_loop hcut p]
      refine congrArg (pointSurface ℤ hD hD' B _) ?_
      funext p q
      refine propext (or_congr Iff.rfl (and_congr Iff.rfl ?_))
      change markedCircle ((M.otherLobe hk).curlPoint p) _ =
        markedCircle (M.otherLobe hk).strandPoint _ ↔ _
      rw [M.strandPoint_otherLobe hk, ← hk']
      exact H.agree p _
    · simp only [retractEntry, hs, if_pos, hA]
  · have hA : M.loopState B = insert M.crossing (B.image M.old) := if_neg hs
    rw [if_neg hs, one_zsmul]
    refine Eq.trans ?_ ((congrArg Neg.neg core).trans (neg_neg _))
    rw [← Preadditive.comp_neg, ← Preadditive.neg_comp]
    refine congrArg₂ (· ≫ ·) ?_ ?_
    · simp only [formalEntry, M.otherLobe_s_mod hk, hs, if_false, hA]
      exact if_pos rfl
    · have h4 : handleMinusTube ℤ hD' M.loopPoint M.strandPoint (M.loopState B) (M.loopState B) =
          -handleMinusTube ℤ hD' M.strandPoint M.loopPoint (M.loopState B) (M.loopState B) :=
        congrArg (fun F => F (M.loopState B) (M.loopState B)) (handleMinusTube_swap _ _)
      rw [handleMinusTube_self, handleMinusTube_self] at h4
      simp only [retractEntry, hs, if_false, hA, if_true]
      refine congrArg (· ≫ _) ?_
      rw [pointSurface_handle]
      exact (congrArg (_ - ·) (pointSurface_tube ℤ hD' _ (Ne.symm hLA))).trans h4

variable {hD hD'}

/-- The inclusion at the other lobe and the retraction give the twist of the figure eight. -/
theorem toKobUpToSign_map_otherLobe_comp_inverse
    {φ' : (VirtualTangleDiagram.ofLinkDiagram D).bracket ℤ hD ⟶
      (VirtualTangleDiagram.ofLinkDiagram D').bracket ℤ hD'}
    {ψ : (VirtualTangleDiagram.ofLinkDiagram D').bracket ℤ hD' ⟶
      (VirtualTangleDiagram.ofLinkDiagram D).bracket ℤ hD}
    (hφ' : (ReidemeisterMove.one (M.otherLobe hk)).IsFormalMoveMap ℤ hD hD' φ')
    (hψ : (ReidemeisterMove.one M).IsFormalInverseMoveMap ℤ hD hD' ψ) :
    (toKobUpToSign ℤ).map (φ' ≫ ψ) =
      (toKobUpToSign ℤ).map (twistHom hD _ (isPieceLabelling_circleLabel (M.lobeCircle hk))) := by
  classical
  let σ : ℤˣ := if (M.s : ℕ) % 2 = 0 then -1 else 1
  have hσ : (σ : ℤ) = if (M.s : ℕ) % 2 = 0 then -1 else 1 := by
    simp only [σ]; split_ifs <;> rfl
  refine Eq.trans (congrArg (toKobUpToSign ℤ).map ?_) (toKobUpToSign_map_units_smul σ _)
  refine eq_of_chainEntry_eq fun r B B₁ => ?_
  refine Eq.trans ?_ (chainEntry_zsmul _ _ r B B₁).symm
  rw [chainEntry_twistHom, chainEntry_comp]
  let A : (VirtualTangleDiagram.ofLinkDiagram D').Layer r :=
    ⟨M.loopState (layerState B), (M.stateDegree_loopState _).trans B.2⟩
  have hother : ∀ A' : (VirtualTangleDiagram.ofLinkDiagram D').Layer r, A' ≠ A →
      (M.otherLobe hk).formalEntry ℤ hD hD' (layerState B) (layerState A') = 0 := fun A' hA' => by
    have hne : layerState A' ≠ M.loopState (layerState B) := fun e => hA' (Subtype.ext e)
    simp only [formalEntry, loopState, M.otherLobe_s_mod hk] at hne ⊢
    split_ifs at hne ⊢ with hs h h <;> first | exact absurd h hne | rfl
  rw [Finset.sum_eq_single A (fun A' _ hA' => by
      rw [hφ' r B A', hother A' hA', Limits.zero_comp]) fun h => absurd (Finset.mem_univ _) h,
    hφ' r B A, hψ r A B₁]
  by_cases hB : B = B₁
  · subst hB
    rw [twistMatrix, dif_pos rfl, twistEntry_circleLabel, hσ]
    exact M.formalEntry_otherLobe_comp_retractEntry hD hD' (layerState B)
  · have hne : layerState A ≠ M.loopState (layerState B₁) := fun e => hB (Subtype.ext
      (Finset.ext fun c => ((M.old_mem_loopState_iff _ c).symm.trans
        (by rw [show M.loopState (layerState B) = _ from e])).trans (M.old_mem_loopState_iff _ c)))
    have h0 : M.retractEntry ℤ hD hD' (layerState A) (layerState B₁) = 0 := by
      simp only [retractEntry, loopState] at hne ⊢
      split_ifs at hne ⊢ with hs h h <;> first | exact absurd h hne | rfl
    rw [h0, Limits.comp_zero, twistMatrix, dif_neg fun h => hB (Subtype.ext h), smul_zero]

/-- **The other lobe**: the two maps differ by the twists by where colourings differ that agree
away from the one and the other lobe. -/
theorem toKobUpToSign_map_otherLobe
    {c e : MarkedPoint D.toUnorientedDiagram → Bool}
    {c' e' : MarkedPoint D'.toUnorientedDiagram → Bool}
    (hc : D.IsLeftColouring c) (he : D.IsLeftColouring e) (hc' : D'.IsLeftColouring c')
    (he' : D'.IsLeftColouring e') (hcc : (ReidemeisterMove.one M).Compat c c')
    (hee : (ReidemeisterMove.one (M.otherLobe hk)).Compat e e')
    {φ φ' : (VirtualTangleDiagram.ofLinkDiagram D).bracket ℤ hD ⟶
      (VirtualTangleDiagram.ofLinkDiagram D').bracket ℤ hD'}
    (hφ : (ReidemeisterMove.one M).IsFormalMoveMap ℤ hD hD' φ)
    (hφ' : (ReidemeisterMove.one (M.otherLobe hk)).IsFormalMoveMap ℤ hD hD' φ') :
    colourTwist hD hc he ≫ (toKobUpToSign ℤ).map φ =
      (toKobUpToSign ℤ).map φ' ≫ colourTwist hD' hc' he' := by
  obtain ⟨-, ψ, hψ, -⟩ := M.exists_isFormalMoveMap ℤ hD hD'
  have h₀ := isPieceLabelling_circleLabel (M.lobeCircle hk)
  have hδ := hc.isPieceLabelling he
  have hδ' := hc'.isPieceLabelling he'
  have hδ₁ : D.IsPieceLabelling fun p => (c p ^^ e p) ^^ circleLabel (M.lobeCircle hk) p :=
    ⟨fun x => congrArg₂ _ (hδ.edge x) (h₀.edge x), fun x => congrArg₂ _ (hδ.turn x) (h₀.turn x)⟩
  have hcompat : (MovieStep.move (.one M)).Compat
      (fun p => (c p ^^ e p) ^^ circleLabel (M.lobeCircle hk) p)
      fun q => c' q ^^ e' q := fun p => by
    show (c' (M.curlPoint p) ^^ e' (M.curlPoint p)) = _
    by_cases hp : p = .inr (M.lobeCircle hk)
    · subst hp
      have h₁ : c' (M.curlPoint (.inr (M.lobeCircle hk))) = c (.inr (M.lobeCircle hk)) := hcc _
      have h₂ : e' ((M.otherLobe hk).curlPoint (.inr (M.lobeCircle hk))) =
          e (.inr (M.lobeCircle hk)) := hee _
      rw [M.curlPoint_lobeCircle hk] at h₁ ⊢
      rw [M.curlPoint_otherLobe_lobeCircle hk] at h₂
      simp [h₁, circleLabel, strandPoint, he'.opposite, ← h₂, loopPoint]
    · have e₁ : e' (M.curlPoint p) = e p := M.curlPoint_otherLobe_of_ne hk hp ▸ hee p
      have e₂ : c' (M.curlPoint p) = c p := hcc p
      simp [e₁, e₂, circleLabel, hp]
  have nat := MovieStep.IsFormalStepMap.toKobUpToSign_map_comp_twistHom hδ₁ hδ'
    (show (MovieStep.move (.one M)).IsFormalStepMap ℤ hD hD' φ from hφ) hcompat
  obtain ⟨h⟩ := hφ.nonempty_homotopy_inverse_comp_one hψ
  have hinv : (toKobUpToSign ℤ).map φ' =
      (toKobUpToSign ℤ).map (twistHom hD _ h₀) ≫ (toKobUpToSign ℤ).map φ := by
    rw [← M.toKobUpToSign_map_otherLobe_comp_inverse hφ' hψ, Functor.map_comp, Category.assoc,
      ← Functor.map_comp _ ψ φ, toKobUpToSign_map_eq (.inl ⟨h⟩),
      CategoryTheory.Functor.map_id, Category.comp_id]
  have hsq : twistHom hD _ h₀ ≫ twistHom hD _ hδ₁ = twistHom hD _ hδ := by
    have h' : D.IsPieceLabelling fun p => circleLabel (M.lobeCircle hk) p ^^
        ((c p ^^ e p) ^^ circleLabel (M.lobeCircle hk) p) :=
      ⟨fun x => congrArg₂ _ (h₀.edge x) (hδ₁.edge x), fun x => congrArg₂ _ (h₀.turn x) (hδ₁.turn x)⟩
    rw [twistHom_comp hD h₀ hδ₁ h']
    congr 1
    funext p
    cases c p <;> cases e p <;> cases circleLabel (M.lobeCircle hk) p <;> rfl
  simp only [Functor.map_comp] at nat
  simp only [colourTwist, hinv, Category.assoc]
  rw [nat, ← Category.assoc, ← (toKobUpToSign ℤ).map_comp (twistHom hD _ h₀) (twistHom hD _ hδ₁),
    hsq]

/-- **The other lobe, undone**: the maps of the inverse moves differ by the same twists. -/
theorem toKobUpToSign_map_inverse_otherLobe
    {c e : MarkedPoint D.toUnorientedDiagram → Bool}
    {c' e' : MarkedPoint D'.toUnorientedDiagram → Bool}
    (hc : D.IsLeftColouring c) (he : D.IsLeftColouring e) (hc' : D'.IsLeftColouring c')
    (he' : D'.IsLeftColouring e') (hcc : (ReidemeisterMove.one M).Compat c c')
    (hee : (ReidemeisterMove.one (M.otherLobe hk)).Compat e e')
    {ψ ψ' : (VirtualTangleDiagram.ofLinkDiagram D').bracket ℤ hD' ⟶
      (VirtualTangleDiagram.ofLinkDiagram D).bracket ℤ hD}
    (hψ : (ReidemeisterMove.one M).IsFormalInverseMoveMap ℤ hD hD' ψ)
    (hψ' : (ReidemeisterMove.one (M.otherLobe hk)).IsFormalInverseMoveMap ℤ hD hD' ψ') :
    colourTwist hD' hc' he' ≫ (toKobUpToSign ℤ).map ψ =
      (toKobUpToSign ℤ).map ψ' ≫ colourTwist hD hc he := by
  obtain ⟨φ, hφ, -⟩ := (M.exists_isFormalMoveMap ℤ hD hD').1
  obtain ⟨φ', hφ', -⟩ := ((M.otherLobe hk).exists_isFormalMoveMap ℤ hD hD').1
  have key := M.toKobUpToSign_map_otherLobe hc he hc' he' hcc hee hφ hφ'
  have h₁ : (toKobUpToSign ℤ).map φ ≫ (toKobUpToSign ℤ).map ψ = 𝟙 _ :=
    ((toKobUpToSign ℤ).map_comp φ ψ).symm.trans
      ((toKobUpToSign_map_eq (.inl (hφ.nonempty_homotopy_comp hψ))).trans
        ((toKobUpToSign ℤ).map_id _))
  have h₂ : (toKobUpToSign ℤ).map ψ' ≫ (toKobUpToSign ℤ).map φ' = 𝟙 _ :=
    ((toKobUpToSign ℤ).map_comp ψ' φ').symm.trans
      ((toKobUpToSign_map_eq (.inl (hφ'.nonempty_homotopy_inverse_comp_one hψ'))).trans
        ((toKobUpToSign ℤ).map_id _))
  calc colourTwist hD' hc' he' ≫ (toKobUpToSign ℤ).map ψ
      = ((toKobUpToSign ℤ).map ψ' ≫ (toKobUpToSign ℤ).map φ') ≫
          colourTwist hD' hc' he' ≫ (toKobUpToSign ℤ).map ψ := by rw [h₂, Category.id_comp]
    _ = (toKobUpToSign ℤ).map ψ' ≫ colourTwist hD hc he ≫
          ((toKobUpToSign ℤ).map φ ≫ (toKobUpToSign ℤ).map ψ) := by
        simp only [Category.assoc]
        rw [← Category.assoc ((toKobUpToSign ℤ).map φ'), ← key, Category.assoc]
    _ = _ := by rw [h₁, Category.comp_id]

end LinkHomology.ReidemeisterOneData

end Canon

end
