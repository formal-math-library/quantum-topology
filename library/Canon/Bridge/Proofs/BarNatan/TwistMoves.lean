/-
The entries of first and second moves under the twists.
-/
import Canon.Bridge.Proofs.BarNatan.TwistEntries
import Canon.Other.Proofs.Lemmas.LinkHomology.CurlPoints
import Canon.Other.Proofs.Lemmas.LinkHomology.ReidemeisterTwo.Circles

/-!
# Entries of first and second moves commute with the twists

Away from a loop or a bigon that carries no label the maps of the first and second moves, in both
directions, are cylinders.  So their entries commute with the twists up to one sign for each move.

## Main results

* `Canon.LinkHomology.commutesWithTwist_kinkFormalEntry`,
  `Canon.LinkHomology.commutesWithTwist_kinkRetractEntry`;
* `Canon.LinkHomology.commutesWithTwist_bigonFormalEntry`,
  `Canon.LinkHomology.commutesWithTwist_bigonRetractEntry`.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

open CategoryTheory

namespace Canon.LinkHomology

open _root_.Canon.BarNatan UnorientedVirtualTangleDiagram

variable {D D' : LinkDiagram} {δ : MarkedPoint D.toUnorientedDiagram → Bool}
  {δ' : MarkedPoint D'.toUnorientedDiagram → Bool}
  (hD : (VirtualTangleDiagram.ofLinkDiagram D).IsPlanar)
  (hD' : (VirtualTangleDiagram.ofLinkDiagram D').IsPlanar)
  (hδ : D.IsPieceLabelling δ) (hδ' : D'.IsPieceLabelling δ')

include hδ'

/-- Erasing unlabelled crossings keeps the labelled edges. -/
theorem edge_of_isErasure {S : Finset (Fin D'.numCrossings)}
    {e : Fin D.numCrossings → Fin D'.numCrossings}
    (he : D'.IsErasure S D.toUnorientedDiagram e)
    (hS : ∀ c ∈ S, δ' (.inl (c, 0)) = false) {x : Fin D.numCrossings × Fin 4}
    (hx : δ' (.inl (e x.1, x.2)) = true) :
    D'.edge (e x.1, x.2) = (e (D.edge x).1, (D.edge x).2) := by
  have hy : δ' (.inl (D'.edge (e x.1, x.2))) = true := (hδ'.edge _).trans hx
  obtain ⟨z, hz⟩ := (he.mem_range_map (D'.edge (e x.1, x.2))).2
    fun h => Bool.false_ne_true ((hS _ h).symm.trans ((label_slot hδ' _ _).symm.trans hy))
  rw [show D.edge x = z from he.edge_eq_of_edge hz.symm]
  exact hz.symm

section One

variable (M : ReidemeisterOneData D D') (hc : ∀ p, δ' (M.curlPoint p) = δ p)
  (h₀ : δ' (.inl (M.crossing, 0)) = false)

include hc h₀

/-- The labelled pieces correspond across an unlabelled loop. -/
theorem labelledMatch_kink : LabelledMatch δ δ' M.old (kinkPoint M.crossing M.s) where
  label p h := (hc p).trans h
  cover q h := by
    rcases q with ⟨c, i⟩ | j
    · rcases M.eq_crossing_or_exists_old c with rfl | ⟨c₀, rfl⟩
      · exact absurd (h₀.symm.trans ((label_slot hδ' _ i).symm.trans h)) Bool.false_ne_true
      · exact ⟨.inl (c₀, i), (hc (.inl (c₀, i))).symm.trans h, rfl⟩
    · rcases M.point_cases (.inr j) with ⟨p, hp⟩ | hp
      · rcases p with x | k
        · exact nomatch hp ∅
        · have e : mapPoint M.old (kinkPoint M.crossing M.s) (.inr k) = .inr j := by
            have := hp ∅
            revert this
            show _ = markedCircle (kinkPoint M.crossing M.s k) ∅ → _ = _
            show _ → kinkPoint M.crossing M.s k = _
            rcases kinkPoint M.crossing M.s k with y | l
            · exact fun h => nomatch h
            · exact fun h => congrArg Sum.inr (Sum.inr_injective h).symm
          exact ⟨_, (hc _).symm.trans ((congrArg δ' e).trans h), e⟩
      · exact nomatch hp ∅
  injective _ _ _ _ h := M.isErasure.injective h
  edge x hx := edge_of_isErasure hδ' M.isErasure
    (fun c hc => (Finset.mem_singleton.1 hc).symm ▸ h₀) ((hc (.inl x)).trans hx)
  circle k hk := by
    by_cases h : (k : ℕ) < D'.numFreeCircles
    · exact ⟨_, dif_pos h⟩
    · have e : δ' (kinkPoint M.crossing M.s k) = false :=
        (congrArg δ' (dif_neg h)).trans ((label_slot hδ' _ _).trans h₀)
      exact absurd (e.symm.trans ((hc (.inr k)).trans hk)) Bool.false_ne_true
  circle_injective k k' hk hk' h := by
    have hlt : ∀ {l}, δ (.inr l) = true → (l : ℕ) < D'.numFreeCircles := fun {l} hl =>
      not_not.1 fun hn => Bool.false_ne_true ((((congrArg δ' (dif_neg hn)).trans
        ((label_slot hδ' _ _).trans h₀)).symm.trans ((hc (.inr l)).trans hl)))
    have h' := Sum.inr_injective ((dif_pos (hlt hk)).symm.trans (h.trans (dif_pos (hlt hk'))))
    exact Fin.ext (congrArg Fin.val h' :)

include hδ

/-- The entries of a first move commute with the twists. -/
theorem commutesWithTwist_kinkFormalEntry (B : Finset (Fin D.numCrossings))
    (B' : Finset (Fin D'.numCrossings)) :
    CommutesWithTwist hD hD' (matchSign hD hD' δ δ') δ δ' (M.formalEntry ℤ hD hD' B B') := by
  have hL := labelledMatch_kink hδ' M hc h₀
  have hloop : δ' M.loopPoint = false := (label_slot hδ' _ _).trans h₀
  have hne : ∀ c, δ (.inl (c, 0)) = true → M.old c ≠ M.crossing := fun c h e =>
    Bool.false_ne_true (((congrArg (fun d => δ' (.inl (d, 0))) e).trans h₀).symm.trans
      ((hc (.inl (c, 0))).trans h))
  dsimp only [ReidemeisterOneData.formalEntry]
  split_ifs with hs hB hB
  · subst hB
    have hS := statesMatch_image (δ := δ) M.isErasure.injective B
    rw [sub_eq_add_neg]
    refine CommutesWithTwist.add ?_ (CommutesWithTwist.neg ?_)
    · exact hL.commutesWithTwist_pointSurface hD hD' hδ hδ' hS _ _
        (fun p q h => h ▸ (hc p).symm) (fun p q _ h => by rw [h]) (fun _ _ => rfl)
        (fun q hq => (Finset.mem_singleton.1 hq).symm ▸ hloop)
    · refine hL.commutesWithTwist_pointSurface hD hD' hδ hδ' hS _ ∅
        (fun p q h => ?_) (fun p q hp h => ?_) (fun _ _ => .inl rfl) (by simp)
      · rcases h with rfl | ⟨rfl, h⟩
        · exact (hc p).symm
        · refine (((hc p).symm.trans (label_eq_of_circle hD' hδ'
            ((closedCircleOf_eq_iff_markedCircle hD' _ _).2 h))).trans
              ((label_slot hδ' _ _).trans h₀)).trans hloop.symm
      · rcases h with rfl | ⟨rfl, h⟩
        · rfl
        · exact absurd ((((hc p).symm.trans (label_eq_of_circle hD' hδ'
            ((closedCircleOf_eq_iff_markedCircle hD' _ _).2 h))).trans
              ((label_slot hδ' _ _).trans h₀)).symm.trans hp) Bool.false_ne_true
  · exact commutesWithTwist_zero
  · subst hB
    exact hL.commutesWithTwist_pointSurface hD hD' hδ hδ'
      ((statesMatch_image M.isErasure.injective B).insert hne) _ ∅
      (fun p q h => h ▸ (hc p).symm) (fun p q _ h => by rw [h]) (fun _ _ => rfl) (by simp)
  · exact commutesWithTwist_zero

/-- The entries of the inverse of a first move commute with the twists. -/
theorem commutesWithTwist_kinkRetractEntry (B' : Finset (Fin D'.numCrossings))
    (B : Finset (Fin D.numCrossings)) :
    CommutesWithTwist hD' hD (matchSign hD' hD δ' δ) δ' δ (M.retractEntry ℤ hD hD' B' B) := by
  have hL := labelledMatch_kink hδ' M hc h₀
  have hloop : δ' M.loopPoint = false := (label_slot hδ' _ _).trans h₀
  have hne : ∀ c, δ (.inl (c, 0)) = true → M.old c ≠ M.crossing := fun c h e =>
    Bool.false_ne_true (((congrArg (fun d => δ' (.inl (d, 0))) e).trans h₀).symm.trans
      ((hc (.inl (c, 0))).trans h))
  dsimp only [ReidemeisterOneData.retractEntry]
  split_ifs with hs hB hB
  · subst hB
    exact hL.commutesWithTwist_pointSurface_rev hD hD' hδ hδ'
      (statesMatch_image M.isErasure.injective B) _ ∅
      (fun q p h => h ▸ hc p) (fun q p _ h => by rw [h]) (fun _ _ => rfl) (by simp)
  · exact commutesWithTwist_zero
  · subst hB
    have hR := LabelledMatch.refl δ'
    have hrefl : StatesMatch δ' id (insert M.crossing (B.image M.old))
        (insert M.crossing (B.image M.old)) := fun _ _ => Iff.rfl
    rw [← one_mul (matchSign hD' hD δ' δ)]
    refine CommutesWithTwist.comp (hD' := hD') (δ' := δ') ?_
      (hL.commutesWithTwist_pointSurface_rev hD hD' hδ hδ'
        ((statesMatch_image M.isErasure.injective B).insert hne) _ ∅
        (fun q p h => h ▸ hc p) (fun q p _ h => by rw [h]) (fun _ _ => rfl) (by simp))
    rw [← matchSign_self hD' (δ := δ'), sub_eq_add_neg]
    refine CommutesWithTwist.add ?_ (CommutesWithTwist.neg ?_)
    · exact hR.commutesWithTwist_pointSurface hD' hD' hδ' hδ' hrefl _ _
        (fun p q h => h ▸ rfl) (fun p q _ h => by rw [mapPoint_id_inr, h])
        (fun p _ => (mapPoint_id_inr p).symm)
        (fun q hq => (Finset.mem_singleton.1 hq).symm ▸ hloop)
    · refine hR.commutesWithTwist_pointSurface hD' hD' hδ' hδ' hrefl _ ∅
        (fun p q h => ?_) (fun p q hp h => ?_) (fun p _ => .inl (mapPoint_id_inr p).symm) (by simp)
      · rcases h with rfl | ⟨rfl, rfl⟩
        exacts [rfl, hloop.trans ((label_slot hδ' _ _).trans h₀).symm]
      · rcases h with rfl | ⟨rfl, -⟩
        exacts [by rw [mapPoint_id_inr], absurd (hloop.symm.trans hp) Bool.false_ne_true]
  · exact commutesWithTwist_zero

end One

section Two

variable (M : ReidemeisterTwoData D D') (hc : (ReidemeisterMove.two M).Compat δ δ')

include hc

/-- Colourings compatible with a second move agree at the chosen points of the free circles. -/
theorem label_freeCircle (k : Fin D.numFreeCircles) : δ' (M.freeCircle k) = δ (.inr k) := by
  have key : ∀ q, markedCircle q {M.crossingB} = markedCircle (M.freeCircle k) {M.crossingB} →
      (∀ y, q = .inl y → ¬ M.IsInner y) → δ' q = δ (.inr k) := fun q hq hn =>
    hc.2 k q hq fun y hy => by
      have hy' : y = (M.crossingA, M.s) ∨ y = (M.crossingA, M.s + 3) := by
        simpa [ReidemeisterMove.newSides] using hy
      refine ⟨fun e => hn y e ?_, fun e => hn _ e ?_⟩
      · rcases hy' with rfl | rfl <;> simp [ReidemeisterTwoData.IsInner]
      · rcases hy' with rfl | rfl <;>
          simp [ReidemeisterTwoData.IsInner, M.edge_s, M.edge_s_add_three]
  by_cases h : ∃ y, M.freeCircle k = .inl y ∧ M.IsInner y
  swap
  · exact key _ rfl fun y e hy => h ⟨y, e, hy⟩
  obtain ⟨y, hy, hin⟩ := h
  have hB : ∀ u : Fin 4, ¬ M.IsInner (M.crossingB, u + 3) ∨ u ≠ M.t := fun u => by
    rw [M.isInner_crossingB_iff]
    generalize M.t = t
    revert t u
    decide
  have hn : ¬ M.IsInner (D'.smoothPartner {M.crossingB} y) := by
    have pa := (ReidemeisterTwoData.smoothPartner_even {M.crossingB} M.crossingA M.s_even).2
      (by simpa using M.crossingA_ne_crossingB)
    have pb := (ReidemeisterTwoData.smoothPartner_even {M.crossingB} M.crossingB M.t_even).1
      (Finset.mem_singleton_self _)
    rcases hin with rfl | rfl | rfl | rfl
    · rw [pa.1]; exact M.not_isInner_a₁
    · rw [pa.2.2.2]; exact M.not_isInner_a₂
    · rw [pb.1]; exact (hB M.t).resolve_right (not_not.2 rfl)
    · rw [pb.2.1]; exact M.not_isInner_b₂
  refine (congrArg δ' hy).trans ((key (.inl (D'.smoothPartner {M.crossingB} y)) ?_
    fun z e => Sum.inl_injective e ▸ hn).symm ▸ ?_)
  · rw [hy]
    exact (markedCircle_inl_eq_iff _).2 (.symm _ _ (.rel _ _ (Or.inr rfl)))
  · exact (label_slot hδ' _ _).trans (label_slot hδ' y.1 _).symm

/-- Colourings compatible with a second move agree at all points before it. -/
theorem label_bigonPoint_old (p : MarkedPoint D.toUnorientedDiagram) :
    δ' (mapPoint M.old M.freeCircle p) = δ p := by
  rcases p with x | k
  exacts [hc.1 x, label_freeCircle hδ' M hc k]

variable (h₀ : δ' (.inl (M.crossingA, 0)) = false)

include h₀

omit hc in
/-- Both corners of an unlabelled bigon are unlabelled. -/
theorem label_corner {c : Fin D'.numCrossings} (h : c = M.crossingA ∨ c = M.crossingB)
    (i : Fin 4) : δ' (.inl (c, i)) = false := by
  rcases h with rfl | rfl
  · exact (label_slot hδ' _ i).trans h₀
  · rw [label_slot hδ', ← label_slot hδ' M.crossingB M.t, ← M.edge_s, hδ'.edge, label_slot hδ', h₀]

/-- The labelled pieces correspond across an unlabelled bigon. -/
theorem labelledMatch_bigon : LabelledMatch δ δ' M.old M.freeCircle where
  label p h := (label_bigonPoint_old hδ' M hc p).trans h
  cover q h := by
    rcases q with ⟨c, i⟩ | j
    · obtain ⟨c₀, rfl⟩ := M.exists_old_of_ne
        (fun e => Bool.false_ne_true ((label_corner hδ' M h₀ (.inl e) i).symm.trans h))
        (fun e => Bool.false_ne_true ((label_corner hδ' M h₀ (.inr e) i).symm.trans h))
      exact ⟨.inl (c₀, i), (hc.1 (c₀, i)).symm.trans h, rfl⟩
    · obtain ⟨k, hk⟩ := (M.freeCircle_range (.inr j)).2 fun _ _ e => nomatch e
      have e : M.freeCircle k = .inr j := by
        revert hk
        rcases M.freeCircle k with y | l
        · exact fun h => nomatch h
        · exact fun h => congrArg Sum.inr (Sum.inr_injective h)
      exact ⟨.inr k, (label_freeCircle hδ' M hc k).symm.trans (e ▸ h), e⟩
  injective _ _ _ _ h := M.old_injective h
  edge x hx := edge_of_isErasure hδ' M.isErasure
    (fun c h => label_corner hδ' M h₀
      ((Finset.mem_insert.1 h).imp_right Finset.mem_singleton.1) 0)
    ((hc.1 x).trans hx)
  circle k hk := by
    have hl := (label_freeCircle hδ' M hc k).trans hk
    have hr := (M.freeCircle_range _).1 ⟨k, rfl⟩
    revert hl hr
    rcases M.freeCircle k with ⟨c, i⟩ | l
    · intro hl hr
      obtain ⟨c₀, hc₀⟩ := M.exists_old_of_ne
        (fun e => Bool.false_ne_true ((label_corner hδ' M h₀ (.inl e) i).symm.trans hl))
        (fun e => Bool.false_ne_true ((label_corner hδ' M h₀ (.inr e) i).symm.trans hl))
      exact absurd (congrArg (fun d => D'.circleThrough {M.crossingB} (d, i)) hc₀) (hr c₀ i)
    · exact fun _ _ => ⟨l, rfl⟩
  circle_injective k k' _ _ h :=
    M.freeCircle_injective (congrArg (fun q => markedCircle q {M.crossingB}) h)

/-- A state with the old crossings of `B` and corners of the bigon matches `B`. -/
theorem statesMatch_bigon {B : Finset (Fin D.numCrossings)} {c : Fin D'.numCrossings}
    (h : c = M.crossingA ∨ c = M.crossingB) :
    StatesMatch δ M.old B (insert c (B.image M.old)) :=
  (statesMatch_image M.old_injective B).insert fun d hd e =>
    Bool.false_ne_true ((label_corner hδ' M h₀ h 0).symm.trans
      ((e ▸ hc.1 (d, 0) :).trans hd))

include hD'

/-- The links of the saddle entry keep the labels and the labelled circles. -/
theorem linked_bigon {B : Finset (Fin D.numCrossings)} {B' : Finset (Fin D'.numCrossings)}
    (hB' : B' = insert M.crossingA (B.image M.old)) {p : MarkedPoint D.toUnorientedDiagram}
    {q : MarkedPoint D'.toUnorientedDiagram}
    (h : markedCircle (mapPoint M.old M.freeCircle p) (insert M.crossingB (B.image M.old)) =
      markedCircle q (insert M.crossingB (B.image M.old))) :
    δ p = δ' q ∧
      (δ p = true → markedCircle q B' = markedCircle (mapPoint M.old M.freeCircle p) B') := by
  have hl : δ p = δ' q := (label_bigonPoint_old hδ' M hc p).symm.trans
    (label_eq_of_circle hD' hδ' ((closedCircleOf_eq_iff_markedCircle hD' _ _).2 h))
  refine ⟨hl, fun hp => ?_⟩
  have hs : StatesMatch δ' id (insert M.crossingB (B.image M.old)) B' := by
    intro c hc'
    have ha : c ≠ M.crossingA := fun e =>
      Bool.false_ne_true ((label_corner hδ' M h₀ (.inl e) 0).symm.trans hc')
    have hb : c ≠ M.crossingB := fun e =>
      Bool.false_ne_true ((label_corner hδ' M h₀ (.inr e) 0).symm.trans hc')
    simp [hB', ha, hb]
  have := ((LabelledMatch.refl δ').markedCircle_eq_iff hδ' hδ' hs
    ((label_bigonPoint_old hδ' M hc p).trans hp) (hl.symm.trans hp)).2 h
  rw [mapPoint_id_inr, mapPoint_id_inr] at this
  exact this.symm

/-- A labelled circle is not that of an unlabelled bigon. -/
theorem ne_small {p : MarkedPoint D.toUnorientedDiagram} (hp : δ p = true)
    (B' : Finset (Fin D'.numCrossings)) :
    markedCircle (mapPoint M.old M.freeCircle p) B' ≠
      markedCircle (.inl (M.crossingA, M.s)) B' := fun e =>
  Bool.false_ne_true ((label_corner hδ' M h₀ (.inl rfl) M.s).symm.trans
    ((label_eq_of_circle hD' hδ' ((closedCircleOf_eq_iff_markedCircle hD' _ _).2 e)).symm.trans
      ((label_bigonPoint_old hδ' M hc p).trans hp)))

include hδ

/-- The entries of a second move commute with the twists. -/
theorem commutesWithTwist_bigonFormalEntry (B : Finset (Fin D.numCrossings))
    (B' : Finset (Fin D'.numCrossings)) :
    CommutesWithTwist hD hD' (matchSign hD hD' δ δ') δ δ' (M.formalEntry ℤ hD hD' B B') := by
  have hL := labelledMatch_bigon hδ' M hc h₀
  dsimp only [ReidemeisterTwoData.formalEntry]
  split_ifs with h₁ h₂
  · subst h₁
    exact hL.commutesWithTwist_pointSurface hD hD' hδ hδ'
      (statesMatch_bigon hδ' M hc h₀ (.inr rfl)) _ ∅
      (fun p q h => h ▸ (label_bigonPoint_old hδ' M hc p).symm) (fun p q _ h => by rw [h])
      (fun _ _ => rfl) (by simp)
  · exact hL.commutesWithTwist_pointSurface hD hD' hδ hδ'
      (h₂ ▸ statesMatch_bigon hδ' M hc h₀ (.inl rfl)) _ ∅
      (fun p q h => (linked_bigon hD' hδ' M hc h₀ h₂ h.1).1)
      (fun p q hp h => (linked_bigon hD' hδ' M hc h₀ h₂ h.1).2 hp)
      (fun p hp => ⟨rfl, ne_small hD' hδ' M hc h₀ hp B'⟩) (by simp)
  · exact commutesWithTwist_zero

/-- The entries of the inverse of a second move commute with the twists. -/
theorem commutesWithTwist_bigonRetractEntry (B' : Finset (Fin D'.numCrossings))
    (B : Finset (Fin D.numCrossings)) :
    CommutesWithTwist hD' hD (matchSign hD' hD δ' δ) δ' δ (M.retractEntry ℤ hD hD' B' B) := by
  have hL := labelledMatch_bigon hδ' M hc h₀
  dsimp only [ReidemeisterTwoData.retractEntry]
  split_ifs with h₁ h₂
  · subst h₁
    exact hL.commutesWithTwist_pointSurface_rev hD hD' hδ hδ'
      (statesMatch_bigon hδ' M hc h₀ (.inr rfl)) _ ∅
      (fun q p h => h ▸ label_bigonPoint_old hδ' M hc p) (fun q p _ h => by rw [h])
      (fun _ _ => rfl) (by simp)
  · exact CommutesWithTwist.neg (hL.commutesWithTwist_pointSurface_rev hD hD' hδ hδ'
      (h₂ ▸ statesMatch_bigon hδ' M hc h₀ (.inl rfl)) _ ∅
      (fun q p h => (linked_bigon hD' hδ' M hc h₀ h₂ h.1).1.symm)
      (fun q p hp h => (linked_bigon hD' hδ' M hc h₀ h₂ h.1).2 hp)
      (fun p hp => ⟨rfl, ne_small hD' hδ' M hc h₀ hp B'⟩) (by simp))
  · exact commutesWithTwist_zero

end Two

end Canon.LinkHomology

end
