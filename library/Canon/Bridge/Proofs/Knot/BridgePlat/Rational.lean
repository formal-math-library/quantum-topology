import Canon.Other.Proofs.Lemmas.Knot.SmallDiagramUnknot
import Canon.Other.Proofs.Lemmas.Knot.TwoBridge.AdequateDiagram
import Canon.Other.Proofs.Lemmas.Knot.TwoBridge.Parity
import Canon.Other.Proofs.Lemmas.Knot.Tangle.PictureSum
import Canon.Bridge.Proofs.Diagram.TangleCode
import Canon.Bridge.Proofs.Knot.BridgePlat.Moves

/-!
# A knotted plat of four strands is drawn by a closed rational tangle

A plat on three positions has a reduced alternating form. If this is empty the knot is trivial,
and otherwise its code is that of the denominator closure of a rational tangle whose bands are
all of one hand, so that the value of the tangle has a denominator of absolute value at least two.

## Main results

* `Canon.BridgePlat.numFreeCircles_denominatorClosure_eq_zero`
* `Canon.BridgePlat.exists_rationalTangle_represents`
-/

noncomputable section

namespace Canon.BridgePlat

open Sum UnorientedVirtualTangleDiagram
open SlicedTangle (NoCoupon alternatingLetter alternatingWord)

variable {b : ℕ}

/-! ### Free circles -/

/-- Every end of the code is joined to a crossing. -/
def EndsAtCrossings (T : UnorientedVirtualTangleDiagram b) : Prop :=
  ∀ i, ∃ x, T.edge (inr i) = inl x

/-- Renumbering the ends keeps them at crossings. -/
theorem EndsAtCrossings.renumberEnds {b' : ℕ} {T : UnorientedVirtualTangleDiagram b}
    (h : EndsAtCrossings T) (e : Fin b ≃ Fin b') : EndsAtCrossings (T.renumberEnds e) := fun i => by
  obtain ⟨x, hx⟩ := h (e.symm i)
  refine ⟨x, ?_⟩
  change (Equiv.sumCongr (Equiv.refl _) e).permCongr T.edge (inr i) = inl x
  simp only [Equiv.permCongr_apply, Equiv.sumCongr_symm, Equiv.refl_symm, Equiv.sumCongr_apply,
    Sum.map_inr, hx, Sum.map_inl, Equiv.refl_apply]

/-- Joining two ends that run to crossings closes no circle and keeps the other ends at
crossings. -/
theorem EndsAtCrossings.joinLastEnds {T : UnorientedVirtualTangleDiagram (b + 2)}
    (h : EndsAtCrossings T) :
    EndsAtCrossings T.joinLastEnds ∧ T.joinLastEnds.numFreeCircles = T.numFreeCircles := by
  refine ⟨fun i => ?_, ?_⟩
  · obtain ⟨x, hx⟩ := h (Fin.castAdd 2 i)
    refine ⟨x, ?_⟩
    change dropEnds (inr i) (T.throughJoin (inr i)) = inl x
    have hx' : T.edge (keepEnds T.numCrossings (inr i)) = inl x := hx
    simp [throughJoin, hx', dropEnds]
  · change T.numFreeCircles + (if _ then 1 else 0) = _
    obtain ⟨x, hx⟩ := h ⟨b, by omega⟩
    simp [hx]

/-- The left ends of a band of crossings are not one arc. -/
theorem edge_band_ne (positive : Bool) (n : ℕ) :
    ((fun T : UnorientedVirtualTangleDiagram 4 => T.sum (singleCrossing positive))^[n]
      zeroTangle).edge (inr 0) ≠ inr 3 := by
  intro e
  have h := (respects_band (α := ℕ × Bool) positive
    (F := fun k s => ![(k, false), (k + 1, false), (k + 1, true), (k, true)]
      (s + if positive then 1 else 0))
    (lo := fun k => (k, false)) (hi := fun k => (k, true)) n fun k _ s => rfl).1 (inr 0)
  rw [e] at h
  simp at h

/-- A band of crossings has no free circle. -/
theorem numFreeCircles_band (positive : Bool) : ∀ n : ℕ,
    ((fun T : UnorientedVirtualTangleDiagram 4 => T.sum (singleCrossing positive))^[n]
      zeroTangle).numFreeCircles = 0
  | 0 => rfl
  | n + 1 => by
    rw [Function.iterate_succ_apply']
    rw [numFreeCircles_sum (by cases positive <;> decide), numFreeCircles_band positive n]
    rfl

/-- A rational tangle has no free circle. -/
theorem numFreeCircles_rationalTangleAux : ∀ (h : Bool) (l : List ℤ),
    (rationalTangleAux h l).numFreeCircles = 0
  | true, [] => rfl
  | false, [] => rfl
  | true, a :: l => by
    change ((rationalTangleAux false l).sum (integerTangle a)).numFreeCircles = 0
    rw [numFreeCircles_sum (S := integerTangle a) (edge_band_ne _ _),
      numFreeCircles_rationalTangleAux false l]
    exact (Nat.zero_add _).trans (numFreeCircles_band _ _)
  | false, a :: l => by
    change ((rationalTangleAux true l).quarterTurnBack.sum (integerTangle (-a))).numFreeCircles = 0
    rw [numFreeCircles_sum (S := integerTangle (-a)) (edge_band_ne _ _)]
    change (rationalTangleAux true l).numFreeCircles + _ = 0
    rw [numFreeCircles_rationalTangleAux true l]
    exact (Nat.zero_add _).trans (numFreeCircles_band _ _)

/-- The name of the part of a strand through a position at a level of a word: where it was last
in a letter, or its minimum. -/
def segment (L : BraidWord 4) : ℕ → Fin 4 → ℕ × Fin 4
  | 0, p => (0, if p = 0 ∨ p = 3 then 0 else 1)
  | k + 1, p => if hk : k < L.length then
      (if p = BraidGroup.left L[k].1 ∨ p = BraidGroup.right L[k].1 then (k + 1, p)
        else segment L k p)
    else segment L k p

/-- The part through a position was made no higher than the position. -/
theorem segment_fst_le (L : BraidWord 4) : ∀ (k : ℕ) (p : Fin 4), (segment L k p).1 ≤ k
  | 0, p => by simp [segment]
  | k + 1, p => by
    have := segment_fst_le L k p
    simp only [segment]
    split_ifs <;> simp_all <;> omega

/-- Below a word on three positions the two right positions are on different parts. -/
theorem segment_two_ne_three {L : BraidWord 4} (hL : ∀ x ∈ L, x.1 ≠ 2) : ∀ k,
    segment L k 3 = (0, 0) ∧ segment L k 2 ≠ (0, 0)
  | 0 => by simp [segment]
  | k + 1 => by
    obtain ⟨h₃, h₂⟩ := segment_two_ne_three hL k
    by_cases hk : k < L.length
    · have hi := hL _ (List.getElem_mem hk)
      have key : ∀ i : Fin (4 - 1), i ≠ 2 → (3 : Fin 4) ≠ BraidGroup.left i ∧
          (3 : Fin 4) ≠ BraidGroup.right i := by decide
      obtain ⟨hl, hr⟩ := key _ hi
      refine ⟨by simp only [segment, dif_pos hk]; rw [if_neg (by simp [hl, hr])]; exact h₃, ?_⟩
      simp only [segment, dif_pos hk]
      split_ifs
      · simp
      · exact h₂
    · simp only [segment, dif_neg hk]
      exact ⟨h₃, h₂⟩

/-- The denominator closure of a rational tangle whose outermost crossing is on the left pair of
positions has no free circle. -/
theorem numFreeCircles_denominatorClosure_eq_zero {l : List ℤ} {L : BraidWord 4} {o : Bool}
    (hb : rationalPlatBase true l = true)
    (hl : rationalPlatWord true l = L ++ [(0, o)]) :
    (denominatorClosure (rationalTangle l)).numFreeCircles = 0 := by
  set W := rationalPlatWord true l with hW
  set n := W.length with hn
  set F : ℕ → Fin 4 → ℕ × Fin 4 := fun k s => if hk : k < W.length then
    ![segment W k (BraidGroup.right W[k].1), segment W (k + 1) (BraidGroup.right W[k].1),
      segment W (k + 1) (BraidGroup.left W[k].1), segment W k (BraidGroup.left W[k].1)]
        (s + if W[k].2 then 0 else 1) else (0, 0)
  have hth : IsThreaded (segment W) F W := fun k hk => by
    refine ⟨fun p hp₁ hp₂ => ?_, fun s => dif_pos hk⟩
    simp only [segment, dif_pos hk]
    rw [if_neg (by simp [hp₁, hp₂])]
  have hbase : IsBaseValue (rationalPlatBase true l) (segment W 0) := by
    simp [hb, IsBaseValue, segment]
  have hres := (respects_rationalTangleAux true l (segment W) F hbase hth).1
  have hne : ∀ k, segment W k 3 = (0, 0) ∧ segment W k 2 ≠ (0, 0) :=
    segment_two_ne_three (letter_ne_two true l)
  obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := ⟨L.length, by simp [hn, hl]⟩
  have hlast : ∀ hk : m < W.length, W[m] = ((0 : Fin (4 - 1)), o) := fun hk => by
    have : m = L.length := by simp [hn, hl] at hm; omega
    subst this
    simp [hl]
  have hmW : m < W.length := by omega
  have h0 : segment W n 0 = (n, 0) := by
    simp [hm, segment, hmW, hlast hmW, BraidGroup.left]
  have h1 : segment W n 1 = (n, 1) := by
    simp [hm, segment, hmW, hlast hmW, BraidGroup.right]
  have h2 : (segment W n 2).1 < n := by
    have := segment_fst_le W m 2
    have e : segment W n 2 = segment W m 2 := by
      simp [hm, segment, hmW, hlast hmW, BraidGroup.left, BraidGroup.right]
    rw [e]
    omega
  have hinj : Function.Injective fun i : Fin 4 => segment W n i.rev := by
    suffices h : Function.Injective (segment W n) from h.comp Fin.rev_injective
    obtain ⟨h3, h23⟩ := hne n
    have hne₀ : n ≠ 0 := by omega
    intro i j hij
    fin_cases i <;> fin_cases j <;> first
      | rfl
      | (exfalso
         simp only [Fin.zero_eta, Fin.isValue, h0, Fin.mk_one, h1, Prod.mk.injEq, zero_ne_one,
           and_false, Fin.reduceFinMk, h3, hne₀, and_true, one_ne_zero, and_self,
           Ne.symm hne₀] at hij
         all_goals first
          | exact h23 hij
          | exact h23 hij.symm
          | (rw [hij] at h2; simp at h2)
          | (rw [← hij] at h2; simp at h2))
  have hends : EndsAtCrossings (rationalTangle l) := fun i => by
    have := hres (inr i)
    rcases hi : (rationalTangle l).edge (inr i) with x | j
    · exact ⟨x, rfl⟩
    · exfalso
      have hi' : (rationalTangleAux true l).edge (inr i) = inr j := hi
      rw [hi'] at this
      have hji : j = i := hinj this
      exact (rationalTangle l).edge_ne (inr i) (hji ▸ hi)
  obtain ⟨h₁, e₁⟩ := (hends.renumberEnds
    { toFun := ![0, 2, 3, 1]
      invFun := ![0, 3, 1, 2]
      left_inv := by decide
      right_inv := by decide }).joinLastEnds (b := 2)
  obtain ⟨-, e₂⟩ := h₁.joinLastEnds (b := 0)
  exact e₂.trans (e₁.trans (numFreeCircles_rationalTangleAux true l))

/-! ### The value of an alternating plat -/

/-- The hand of an alternating word as a sign. -/
def handSign (s : Bool) : ℤ := if s then 1 else -1

/-- An alternating word is the plat word of a rational tangle on nested arcs whose value has
numerator and denominator of the signs `+` and that of the hand; the denominator is not zero once
a crossing is on the left pair. -/
theorem exists_rationalPlatWord_value (s : Bool) (ns : List Bool) : ∃ (l : List ℤ) (X Y : ℕ),
    rationalPlatWord true l = ns.map (alternatingLetter s) ∧ rationalPlatBase true l = true ∧
      0 < X ∧ continuedFractionPair l = ((X : ℤ), handSign s * Y) ∧ (false ∈ ns → 0 < Y) := by
  induction ns using List.reverseRecOn with
  | nil => exact ⟨[], 1, 0, rfl, rfl, one_pos, by simp [continuedFractionPair], by simp⟩
  | append_singleton ns m ih =>
    obtain ⟨l, X, Y, h₁, h₂, hX, hp, hY⟩ := ih
    refine ⟨(if m then [handSign s, 0] else [0, handSign s]) ++ l, if m then X + Y else X,
      if m then Y else X + Y, ?_, ?_, ?_, ?_, ?_⟩
    · cases m <;> cases s <;>
        simp [rationalPlatWord, bandLetters, alternatingLetter, handSign, h₁]
    · cases m <;> simp [rationalPlatBase, h₂]
    · split_ifs <;> omega
    · cases m <;> cases s <;> simp [continuedFractionPair, hp, handSign] <;> ring
    · intro hmem
      cases m
      · simp; omega
      · simpa using hY (by simpa using hmem)

/-- The numerator and the denominator of a continued fraction are coprime. -/
theorem isCoprime_continuedFractionPair : ∀ l : List ℤ,
    IsCoprime (continuedFractionPair l).1 (continuedFractionPair l).2
  | [] => isCoprime_one_left
  | a :: l => by
    simp only [continuedFractionPair]
    rw [add_comm]
    exact (isCoprime_continuedFractionPair l).symm.add_mul_right_left a

/-- A knot with a plat of four strands is trivial or has as a diagram the denominator closure of
a rational tangle whose value has an odd denominator of absolute value at least two. -/
theorem exists_rationalTangle_represents {K : Knot} {β : BraidGroup 4} {h : Bool}
    (hK : SlicedTangle.IsPlatOf K β h) (hu : ¬ K.1.IsUnknot) :
    ∃ l : List ℤ, (denominatorClosure (rationalTangle l)).Represents K.1 ∧
      Odd (continuedFractionPair l).2 ∧ 2 ≤ (continuedFractionPair l).2.natAbs ∧
      IsCoprime (continuedFractionPair l).1 (continuedFractionPair l).2 := by
  obtain ⟨w, hw, hplat⟩ := exists_isPlatOf_ne_two hK
  obtain ⟨s, ms, h₁, hequiv⟩ := SlicedTangle.exists_alternating_platBottom false w hw
  obtain ⟨ms', h₂, hred, hform⟩ := SlicedTangle.exists_reduced_alternating s _ ms h₁ rfl
    (by simpa using (hequiv K 1).1 (by simpa using hplat))
  obtain ⟨a₁, b₁, a₁', b₁', hp₁, hword⟩ := hred.exists_word rfl
  set d₁ : SlicedTangle Unit (NoCoupon Unit) [] [] := ⟨_, SlicedTangle.isPath_platWord hp₁⟩
  obtain ⟨L₁, hL₁⟩ :=
    LinkDiagram.IsPlanar.exists_represents (SlicedTangle.isPlanar_linkDiagram d₁)
  obtain ⟨v₁, hv₁, hvd₁⟩ := d₁.exists_hasValue_linkDiagram
  obtain ⟨D', v', hD', hv', hvw⟩ := hword
  have hrep : d₁.linkDiagram.Represents K.1 := hL₁.of_isIsotopic
    (hL₁.isIsotopic_of_plainIsotopic hD' hv₁ hv' (hvd₁.trans hvw.symm))
  have hrep' : d₁.linkDiagram.toUnorientedDiagram.Represents K.1 :=
    UnorientedDiagram.Represents.of_linkDiagram hrep 
      ⟨rfl, Equiv.refl _, fun _ => false, fun x => by simp⟩
  rcases hform with rfl | ⟨rfl, ns, rfl⟩
  · refine absurd (UnorientedDiagram.Represents.isUnknot_of_numCrossings_le_one hrep'
      (hrep'.numComponents_eq.trans K.2) ?_) hu
    have := (SlicedTangle.exists_isThreaded_platWord hp₁ (fun _ _ => ()) () fun _ => rfl).1
    exact this.trans_le (by simp [alternatingWord])
  · obtain ⟨l₀, X, Y, hl₀, hb₀, hX, hv₀, hY₀⟩ :=
      exists_rationalPlatWord_value s (false :: ns.reverse)
    set l := [0, handSign s] ++ l₀ with hl
    have hlw : rationalPlatWord true l =
        (false :: (ns.reverse ++ [false])).map (alternatingLetter s) := by
      cases s <;> simp [hl, rationalPlatWord, bandLetters, alternatingLetter, handSign, hl₀]
    have hlb : rationalPlatBase true l = true := by simp [hl, rationalPlatBase, hb₀]
    obtain ⟨⟨e, r, hedge⟩, hfree⟩ := SlicedTangle.exists_slotEquiv_platWord hp₁ (l := l)
      (by simp [hlw, alternatingWord, List.map_reverse]) hlb
    have hd0 : d₁.linkDiagram.numFreeCircles = 0 :=
      hfree (by simp [alternatingWord])
        (Or.inr ⟨alternatingLetter s false, by simp [alternatingWord],
          by simp [alternatingLetter]⟩)
    have hT0 : (denominatorClosure (rationalTangle l)).numFreeCircles = 0 :=
      numFreeCircles_denominatorClosure_eq_zero hlb
        (L := (false :: ns.reverse).map (alternatingLetter s))
        (o := s) (by simp [hlw, alternatingLetter])
    have hiso : (denominatorClosure (rationalTangle l)).IsIso
        d₁.linkDiagram.toUnorientedDiagram := ⟨hT0.trans hd0.symm, e, r, hedge⟩
    have hT := hrep'.of_isIso hiso.symm
    refine ⟨l, hT, ?_, ?_, isCoprime_continuedFractionPair l⟩
    · refine odd_of_represents_denominatorClosure hT ?_
      have := (respects_rationalTangleAux true l (fun _ _ => ()) (fun _ _ => ())
        (by cases rationalPlatBase true l <;> exact ⟨rfl, rfl⟩)
        (fun _ _ => ⟨fun _ _ _ => rfl, fun _ => rfl⟩)).2
      exact (Nat.lt_of_lt_of_eq (by simp [hlw]) this.symm)
    · have hY := hY₀ (List.mem_cons_self ..)
      cases s <;> simp [hl, continuedFractionPair, hv₀, handSign] <;> omega

end Canon.BridgePlat

end
