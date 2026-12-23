/-
Pair stretches in which the pair slides over a crossing.
-/
import Canon.Bridge.Proofs.BarNatan.CarriedCrossing.PairThirdMove
import Canon.Bridge.Proofs.Lasagna.CableBraid.PairStretch.SecondMove
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Sweep.SwitchedThirdMoveDrawn

/-!
# Slides of the pair

A third move whose apex is reversed and whose two other corners are not is drawn, on the link with
the reversed heights, as a move of the other configuration over the same set.  So it is a pair
stretch for parities that change at the apex.

## Main results

* `LinkHomology.Twin.IsApexStep.isDrawnOver_exchanged`;
* `LinkCobordism.hasPairStretch_three`.
-/

noncomputable section

open Set

namespace Canon

open LinkHomology CategoryTheory BarNatan UnorientedVirtualTangleDiagram
open VirtualTangleDiagram (ofLinkDiagram)
open Sum (inl inr)

namespace LinkHomology.Twin

variable {D D' : LinkDiagram} {T : Finset (Fin D.numCrossings)}
  {T' : Finset (Fin D'.numCrossings)} {odd : Fin D.numCrossings → Bool}
  {odd' : Fin D'.numCrossings → Bool}

/-- An injective map carries a triple onto that of the images, two of them exchanged. -/
theorem apply_mem_triple_iff {α β : Type*} [DecidableEq α] [DecidableEq β] {f : α → β}
    (hf : Function.Injective f) {a b c : α} {a' b' c' : β} (ha : f a = b') (hb : f b = a')
    (hc : f c = c') (x : α) :
    f x ∈ ({a', b', c'} : Finset β) ↔ x ∈ ({a, b, c} : Finset α) := by
  subst ha hb hc
  simp only [Finset.mem_insert, Finset.mem_singleton, hf.eq_iff]
  tauto

/-- A slot of the mirror image of an exchanged twin is the place of a slot. -/
private theorem exists_slot {a b : Fin D.numCrossings} (o : Fin D.numCrossings → Bool)
    (y : Fin ((D.switchSet T).renumber (m := D.numCrossings) (Equiv.swap a b)).numCrossings ×
      Fin 4) :
    ∃ x : Fin D.numCrossings × Fin 4,
      ((exchanged D T odd a b).mirrorRight o).point (inl x) = inl y ∧
        (exchanged D T odd a b).crossing x.1 = y.1 ∧
        (exchanged D T odd a b).point (inl x) =
          inl (((D.switchSet T).renumber (m := D.numCrossings) (Equiv.swap a b)).rotateSlots
            (mirrorShift _) y) := by
  obtain ⟨x, hx, hc⟩ := exists_point_exchanged (odd := odd) (T := T) (a := a) (b := b)
    (((D.switchSet T).renumber (m := D.numCrossings) (Equiv.swap a b)).rotateSlots
      (mirrorShift _) y)
  refine ⟨x, ?_, hc, hx⟩
  show (mirrorPointEquiv _).symm ((exchanged D T odd a b).point (inl x)) = _
  rw [hx]
  exact (Equiv.symm_apply_eq _).2 rfl

variable {L L' N N' : Link} {V : D.Drawing L} {V' : D'.Drawing L'} {O : Set (ℝ × ℝ)}
  (S : V.Switching T N) (S' : V'.Switching T' N')

/-- **The switched move of a third move with a reversed apex is made where the move is.** -/
theorem IsApexStep.isDrawnOver_exchanged {M : ReidemeisterThreeData D D'}
    {M₂ : ReidemeisterThreeData
      ((D.switchSet T).renumber (m := D.numCrossings)
        (Equiv.swap M.crossingA M.crossingB)).mirror
      ((D'.switchSet T').renumber (m := D'.numCrossings)
        (Equiv.swap (M.samePlace M.crossingA) (M.samePlace M.crossingB))).mirror}
    (h : IsApexStep (exchanged D T odd M.crossingA M.crossingB)
      (exchanged D' T' odd' (M.samePlace M.crossingA) (M.samePlace M.crossingB)) M M₂)
    (hV : (ReidemeisterMove.three M).IsDrawnOver V V' O)
    (himage : N.image \ cylinderOver O = N'.image \ cylinderOver O)
    (hpoint : ∀ (p : Fin L.numComponents × ℝ) (q : Fin L'.numComponents × ℝ),
      L.shadow p.1 p.2 ∉ O → L.curve p.1 p.2 = L'.curve q.1 q.2 →
        N.curve (S.component p.1) p.2 = N'.curve (S'.component q.1) q.2) :
    (ReidemeisterMove.mirrorThree M₂).IsDrawnOver
      (S.drawing.renumber (m := D.numCrossings) (Equiv.swap M.crossingA M.crossingB))
      (S'.drawing.renumber (m := D'.numCrossings)
        (Equiv.swap (M.samePlace M.crossingA) (M.samePlace M.crossingB))) O := by
  obtain ⟨o, o', ht⟩ := h.threeStep
  rw [M.isDrawnOver_three_iff] at hV
  obtain ⟨hagree, hold, hnew, hold', hnew'⟩ := hV
  refine M₂.isDrawnOver_mirrorThree_iff.2 ⟨agreesOutside_exchanged S S' hagree himage hpoint
    ?_ ?_ fun c => (ht.crossing_samePlace c).symm, fun y hy => ?_, fun y hy => ?_,
    fun y h₁ h₂ => ?_, fun y h₁ h₂ => ?_⟩
  · exact apply_mem_triple_iff (exchanged D T odd M.crossingA M.crossingB).crossing.injective
      ht.crossing_crossingA ht.crossing_crossingB ht.crossing_crossingC
  · exact apply_mem_triple_iff (exchanged D' T' odd' _ _).crossing.injective
      ((ht.crossing_samePlace _).trans (congrArg _ ht.crossing_crossingA))
      ((ht.crossing_samePlace _).trans (congrArg _ ht.crossing_crossingB))
      ((ht.crossing_samePlace _).trans (congrArg _ ht.crossing_crossingC))
  · obtain ⟨x, hx, -, hrot⟩ := exists_slot (odd := odd) (T := T) o y
    exact (edgeInside_exchanged S hrot O).2 (hold x ((ht.isSidePoint_iff _).1 (hx ▸ hy)))
  · obtain ⟨x, hx, -, hrot⟩ := exists_slot (odd := odd') (T := T') o' y
    exact (edgeInside_exchanged S' hrot O).2 (hnew x ((ht.isSlidSidePoint_iff _).1 (hx ▸ hy)))
  · obtain ⟨x, hx, hc, hrot⟩ := exists_slot (odd := odd) (T := T) o y
    replace h₁ : V.crossingPoint x.1 ∈ O := (congrArg (· ∈ O) ((congrArg _ hc.symm).trans
      (crossingPoint_exchanged (odd := odd) S M.crossingA M.crossingB x.1))).mp h₁
    exact hx ▸ (ht.isSidePoint_iff _).2 (hold' x h₁ ((edgeInside_exchanged S hrot _).1 h₂))
  · obtain ⟨x, hx, hc, hrot⟩ := exists_slot (odd := odd') (T := T') o' y
    replace h₁ : V'.crossingPoint x.1 ∈ O := (congrArg (· ∈ O) ((congrArg _ hc.symm).trans
      (crossingPoint_exchanged (odd := odd') S' (M.samePlace M.crossingA)
        (M.samePlace M.crossingB) x.1))).mp h₁
    exact hx ▸ (ht.isSlidSidePoint_iff _).2 (hnew' x h₁ ((edgeInside_exchanged S' hrot _).1 h₂))

end LinkHomology.Twin

namespace LinkCobordism

variable {A B A' B' : Link} {T : LinkCobordism A B} {T' : LinkCobordism A' B'} {t m m' t' : ℝ}
  {D E : LinkDiagram} {L L' N N' L₀ N₀ L₁ N₁ : Link} {V : D.Drawing L} {W : E.Drawing L'}
  {V₀ : D.Drawing L₀} {W₁ : E.Drawing L₁}
  {U : Finset (Fin D.numCrossings)} {U' : Finset (Fin E.numCrossings)} {S : V.Switching U N}
  {S' : W.Switching U' N'} {S₀ : V₀.Switching U N₀} {S₁ : W₁.Switching U' N₁}
  {odd : Fin D.numCrossings → Bool} {odd' : Fin E.numCrossings → Bool}

/-- A step between twins with two crossings exchanged in the order at both ends, between the
renumberings, makes a pair stretch. -/
theorem hasPairStretch_of_step {a b : Fin D.numCrossings} {a' b' : Fin E.numCrossings}
    {step : MovieStep D E}
    {step' : MovieStep ((D.switchSet U).renumber (m := D.numCrossings) (Equiv.swap a b))
      ((E.switchSet U').renumber (m := E.numCrossings) (Equiv.swap a' b'))}
    (hiso : step.IsIsotopyStep) (hiso' : step'.IsIsotopyStep) (htm : t < m) (hmm : m < m')
    (hmt : m' < t') (hstart : T.IsSliceAt m L) (hstart' : T'.IsSliceAt m N)
    (hend : T.IsSliceAt m' L') (hend' : T'.IsSliceAt m' N')
    (hend₁ : T.IsSliceAt t' L₁) (hend₁' : T'.IsSliceAt t' N₁)
    (hr₀ : (MovieStep.relabel D.identityRelabelling).IsSweptOut T t m V₀ V)
    (hr₀' : (MovieStep.relabel ((D.switchSet U).renumberRelabelling (m := D.numCrossings)
      (Equiv.swap a b))).IsSweptOut T' t m S₀.drawing
        (S.drawing.renumber (m := D.numCrossings) (Equiv.swap a b)))
    (hr₁ : (MovieStep.relabel E.identityRelabelling).IsSweptOut T m' t' W W₁)
    (hr₁' : (MovieStep.relabel ((E.switchSet U').renumberRelabellingBack (m := E.numCrossings)
      (Equiv.swap a' b'))).IsSweptOut T' m' t'
        (S'.drawing.renumber (m := E.numCrossings) (Equiv.swap a' b')) S₁.drawing)
    (hsw : step.IsSweptOut T m m' V W)
    (hsw' : step'.IsSweptOut T' m m'
      (S.drawing.renumber (m := D.numCrossings) (Equiv.swap a b))
      (S'.drawing.renumber (m := E.numCrossings) (Equiv.swap a' b')))
    {G : allStates ℤ V.isPlanar_ofLinkDiagram ⟶ allStates ℤ W.isPlanar_ofLinkDiagram}
    {G' : allStates ℤ (S.drawing.renumber (m := D.numCrossings)
        (Equiv.swap a b)).isPlanar_ofLinkDiagram ⟶
      allStates ℤ (S'.drawing.renumber (m := E.numCrossings)
        (Equiv.swap a' b')).isPlanar_ofLinkDiagram}
    (hG : step.HasMatrix G) (hG' : step'.HasMatrix G')
    (hpair : Twin.IsPairTwinMap (Twin.exchanged D U odd a b) (Twin.exchanged E U' odd' a' b') ℤ
      G G') :
    HasPairStretch T T' t t' S₀ S₁ odd odd' := by
  let R := (D.switchSet U).renumberRelabelling (m := D.numCrossings) (Equiv.swap a b)
  let R' := (E.switchSet U').renumberRelabellingBack (m := E.numCrossings) (Equiv.swap a' b')
  refine ⟨.cons (.cons (.cons (.nil V₀) (.relabel _) htm hstart hr₀) step hmm hend
      hsw) (.relabel _) hmt hend₁ hr₁,
    .cons (.cons (.cons (.nil _) (.relabel R) htm hstart' hr₀') step' hmm hend'
      hsw') (.relabel R') hmt hend₁' hr₁', _, _, ?_, ?_,
    ((Movie.hasMatrix_nil.cons (MovieStep.hasMatrix_relabel _) htm hstart hr₀).cons hG hmm
      hend hsw).cons (MovieStep.hasMatrix_relabel _) hmt hend₁ hr₁,
    ((Movie.hasMatrix_nil.cons (MovieStep.hasMatrix_relabel _) htm hstart' hr₀').cons hG'
      hmm hend' hsw').cons (MovieStep.hasMatrix_relabel _) hmt hend₁' hr₁', ?_⟩
  · simp only [Movie.HasNoMorseStep]
    exact ⟨⟨⟨trivial, trivial⟩, hiso⟩, trivial⟩
  · simp only [Movie.HasNoMorseStep]
    exact ⟨⟨⟨trivial, trivial⟩, hiso'⟩, trivial⟩
  · refine ((Twin.isPairTwinMap_relabel (Twin.switchSet D U odd) (Twin.exchanged D U odd a b)
      D.identityRelabelling R (fun _ => rfl) Finset.map_refl.symm (fun _ _ => rfl)
        fun p => ?_).id_comp.comp hpair).comp
      (Twin.isPairTwinMap_relabel _ _ E.identityRelabelling R'
        (fun c => ((Equiv.swap a' b').symm_apply_apply c).symm) Finset.map_refl.symm
        (fun _ _ => rfl) fun p => ?_)
    · show (LinkDiagram.Relabelling.slotMatch R).point (D.switchPoint _ _) = _
      rw [slotMatch_point]
      rcases p with x | k <;> rfl
    · exact (congrArg _ (by rcases p with x | k <;> rfl)).trans
        (Twin.point_exchanged (odd := odd') a' b' p).symm

variable {q : ℝ × ℝ} {radius : ℝ}

/-- **A third move with the reversed apex is a pair stretch**, the parity changing at the apex. -/
theorem hasPairStretch_three {M : ReidemeisterThreeData D E}
    (hm : (ReidemeisterMove.three M).IsDrawnOver V W (openRoundDisc q radius))
    (hp : T.IsLocalIsotopyPiece m m' L L' (openRoundDisc q radius))
    (hp' : T'.IsLocalIsotopyPiece m m' N N' (openRoundDisc q radius))
    (himage : N.image \ cylinderOver (openRoundDisc q radius) =
      N'.image \ cylinderOver (openRoundDisc q radius))
    (hpoint : ∀ (p : Fin L.numComponents × ℝ) (p' : Fin L'.numComponents × ℝ),
      L.shadow p.1 p.2 ∉ openRoundDisc q radius → L.curve p.1 p.2 = L'.curve p'.1 p'.2 →
        N.curve (S.component p.1) p.2 = N'.curve (S'.component p'.1) p'.2)
    (htm : t < m) (hmm : m < m') (hmt : m' < t') (hstart : T.IsSliceAt m L)
    (hstart' : T'.IsSliceAt m N)
    (hend : T.IsSliceAt m' L') (hend' : T'.IsSliceAt m' N')
    (hend₁ : T.IsSliceAt t' L₁) (hend₁' : T'.IsSliceAt t' N₁)
    (hr₀ : (MovieStep.relabel D.identityRelabelling).IsSweptOut T t m V₀ V)
    (hr₀' : (MovieStep.relabel ((D.switchSet U).renumberRelabelling (m := D.numCrossings)
      (Equiv.swap M.crossingA M.crossingB))).IsSweptOut T' t m S₀.drawing
        (S.drawing.renumber (m := D.numCrossings) (Equiv.swap M.crossingA M.crossingB)))
    (hr₁ : (MovieStep.relabel E.identityRelabelling).IsSweptOut T m' t' W W₁)
    (hr₁' : (MovieStep.relabel ((E.switchSet U').renumberRelabellingBack (m := E.numCrossings)
      (Equiv.swap (M.samePlace M.crossingA) (M.samePlace M.crossingB)))).IsSweptOut T' m' t'
        (S'.drawing.renumber (m := E.numCrossings)
          (Equiv.swap (M.samePlace M.crossingA) (M.samePlace M.crossingB))) S₁.drawing)
    (hc : M.crossingC ∈ U)
    (ha : M.crossingA ∉ U) (hb : M.crossingB ∉ U) (hU : ∀ x, M.samePlace x ∈ U' ↔ x ∈ U)
    (hodd : ∀ x ∈ U, odd' (M.samePlace x) = (odd x ^^ decide (x = M.crossingC))) :
    HasPairStretch T T' t t' S₀ S₁ odd odd' := by
  obtain ⟨M₂, hM⟩ := M.exists_isApexStep_exchanged hc ha hb hU hodd
  obtain ⟨φ, G, φ₂, G', ⟨hφ, -, hG, hGe⟩, ⟨hφ', -, hG', hGe'⟩, hpair⟩ :=
    hM.exists_isPairTwinMap (k := ℤ) (hD := V.isPlanar_ofLinkDiagram)
      (hD' := W.isPlanar_ofLinkDiagram)
      (hE := (S.drawing.renumber (m := D.numCrossings) _).isPlanar_ofLinkDiagram)
      (hE' := (S'.drawing.renumber (m := E.numCrossings) _).isPlanar_ofLinkDiagram)
  exact hasPairStretch_of_step (step := .move (.three M)) (step' := .move (.mirrorThree M₂))
    trivial trivial htm hmm hmt hstart hstart' hend hend' hend₁
    hend₁' hr₀ hr₀' hr₁ hr₁' ⟨q, radius, hp, hm⟩
    ⟨q, radius, hp', hM.isDrawnOver_exchanged S S' hm himage hpoint⟩
    ⟨hG, φ, hφ, hGe⟩ ⟨hG', φ₂, hφ', hGe'⟩ hpair

end LinkCobordism

end Canon

end
