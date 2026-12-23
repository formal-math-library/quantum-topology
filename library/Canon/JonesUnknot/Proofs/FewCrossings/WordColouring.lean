/-
Fox colourings of signed Gauss words, checked in the kernel.
-/
import Canon.JonesUnknot.Proofs.FewCrossings.Colourings
import Canon.Lemmas.Diagram.PresentsNatural
import Canon.VolumeConjecture.KashaevExpansion.Proofs.Tabulation.FromCode
import Canon.VolumeConjecture.KashaevExpansion.Proofs.Tabulation.KernelChecker

/-!
# Colourings of signed Gauss words

A colouring of a word gives a colour to the arc that follows each position.  It keeps the colour
at an upper visit, and at a lower visit the two colours add up to twice the colour of the upper
strand.  A word with such a colouring in two colours is the word of no knot with Jones
polynomial `1`.
-/

open scoped Manifold

namespace ConjectureProofs.JonesUnknot

open VolumeConjecture.Expansion VolumeConjecture.Expansion.SignedWord
open VolumeConjecture.Expansion.SignedWord.KernelChecker
open Diagram

/-- The test of a colouring of a word modulo `q`, written by the recursors for the kernel. -/
noncomputable def colourTest (q : ℕ) (c : List ℕ) (W : SignedWord) : Bool :=
  forceNat (count W.word) fun m =>
  cond (Nat.ble 2 q)
    (cond (every (fun k =>
        forceNat (natAt W.word k) fun x =>
        forceNat (natAt c (Nat.mod (Nat.add k (Nat.sub m 1)) m)) fun a =>
        forceNat (natAt c k) fun b =>
        cond (Nat.beq (Nat.mod x 2) 0)
          (Nat.beq (Nat.mod (Nat.add a b) q)
            (Nat.mod (Nat.mul 2 (natAt c (position W.word (Nat.add x 1)))) q))
          (Nat.beq (Nat.mod a q) (Nat.mod b q))) (below m))
      (KernelChecker.any (fun k => !Nat.beq (Nat.mod (natAt c k) q) (Nat.mod (natAt c 0) q))
        (below m)) false) false

variable {W : SignedWord} {q : ℕ} {c : List ℕ}

/-- What an accepted colouring says. -/
theorem colourTest_spec (h : colourTest q c W = true) :
    2 ≤ q ∧ (∀ k < W.word.length,
      (W.word.getD k 0 % 2 = 0 →
        ((c.getD ((k + (W.word.length - 1)) % W.word.length) 0 : ℕ) : ZMod q) + (c.getD k 0 : ℕ) =
          2 * (c.getD (W.word.idxOf (W.word.getD k 0 + 1)) 0 : ℕ)) ∧
      (W.word.getD k 0 % 2 ≠ 0 →
        ((c.getD ((k + (W.word.length - 1)) % W.word.length) 0 : ℕ) : ZMod q) =
          (c.getD k 0 : ℕ))) ∧
      ∃ k < W.word.length, ((c.getD k 0 : ℕ) : ZMod q) ≠ (c.getD 0 0 : ℕ) := by
  simp only [colourTest, forceNat_eq, count_eq, Bool.cond_false_right, Bool.and_eq_true,
    every_eq, below_eq, List.all_eq_true, List.mem_range, Nat.ble_eq, any_eq, List.any_eq_true,
    natAt_eq, position_eq, beq_eq_decide, Bool.not_eq_true', decide_eq_false_iff_not] at h
  obtain ⟨hq, hall, k, hk, hne⟩ := h
  refine ⟨hq, fun j hj => ⟨fun hx => ?_, fun hx => ?_⟩, k, hk, ?_⟩
  · have := hall j hj
    rw [show Nat.mod (W.word.getD j 0) 2 = W.word.getD j 0 % 2 from rfl, hx] at this
    simp only [decide_true, cond_true, decide_eq_true_eq] at this
    rw [← Nat.cast_add, ← Nat.cast_ofNat (R := ZMod q), ← Nat.cast_mul,
      ZMod.natCast_eq_natCast_iff']
    exact this
  · have := hall j hj
    rw [show Nat.mod (W.word.getD j 0) 2 = W.word.getD j 0 % 2 from rfl,
      decide_eq_false hx] at this
    simp only [cond_false, decide_eq_true_eq] at this
    rw [ZMod.natCast_eq_natCast_iff']
    exact this
  · rw [ne_eq, ZMod.natCast_eq_natCast_iff']
    exact hne

/-- The colour of the arc after a position. -/
def colourAfter (q : ℕ) (c : List ℕ) (W : SignedWord) (v : Fin W.size × Bool) : ZMod q :=
  (c.getD (W.position v) 0 : ℕ)

/-- The visit of a slot. -/
def slotVisit (x : Fin W.size × Fin 4) : Fin W.size × Bool := (x.1, ![false, true, false, true] x.2)

/-- The colour of a slot: the arc after a visit at an outgoing slot, the arc before it else. -/
def slotColour (q : ℕ) (c : List ℕ) (W : SignedWord) (x : Fin W.size × Fin 4) : ZMod q :=
  if x = W.gauss.outEnd (slotVisit x) then colourAfter q c W (slotVisit x)
  else colourAfter q c W (W.gauss.next.symm (slotVisit x))

/-- The colour at an outgoing slot. -/
theorem slotColour_outEnd (v : Fin W.size × Bool) :
    slotColour q c W (W.gauss.outEnd v) = colourAfter q c W v := by
  have hv : slotVisit (W.gauss.outEnd v) = v := by
    obtain ⟨a, b⟩ := v
    cases b <;> cases h : W.gauss.isPositive a <;>
      simp_all [slotVisit, Canon.GaussDiagram.outEnd]
  rw [slotColour, hv, if_pos rfl]

/-- The colour at an incoming slot. -/
theorem slotColour_inEnd (v : Fin W.size × Bool) :
    slotColour q c W (W.gauss.inEnd v) = colourAfter q c W (W.gauss.next.symm v) := by
  have hv : slotVisit (W.gauss.inEnd v) = v := by
    obtain ⟨a, b⟩ := v
    cases b <;> cases h : W.gauss.isPositive a <;>
      simp_all [slotVisit, Canon.GaussDiagram.inEnd]
  rw [slotColour, hv, if_neg (W.gauss.inEnd_ne_outEnd v v)]

/-- The colour before a visit is the colour after the previous position. -/
theorem colourAfter_symm (hv : W.Valid) (v : Fin W.size × Bool) :
    colourAfter q c W (W.gauss.next.symm v) =
      ((c.getD ((W.position v + (W.word.length - 1)) % W.word.length) 0 : ℕ) : ZMod q) := by
  unfold colourAfter
  have h := hv.position_next (W.gauss.next.symm v)
  rw [Equiv.apply_symm_apply] at h
  have h1 := hv.position_lt (W.gauss.next.symm v)
  rw [h, hv.length_word]
  congr 2
  rcases Nat.lt_or_ge (W.position (W.gauss.next.symm v) + 1) (2 * W.size) with hl | hl
  · rw [Nat.mod_eq_of_lt hl, show W.position (W.gauss.next.symm v) + 1 + (2 * W.size - 1) =
      W.position (W.gauss.next.symm v) + 2 * W.size by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt h1]
  · rw [show W.position (W.gauss.next.symm v) + 1 = 2 * W.size by omega, Nat.mod_self, zero_add,
      Nat.mod_eq_of_lt (by omega : 2 * W.size - 1 < 2 * W.size)]
    omega

/-- The four slots of a crossing. -/
theorem fin_four : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide

/-- An accepted colouring is a Fox colouring with two colours of the code of the word. -/
theorem exists_foxColouring (hv : W.Valid) (h : colourTest q c W = true)
    (hP : W.diagram.IsPlanar) :
    ∃ (C : (PD.ofUnoriented W.diagram.toUnorientedDiagram hP).FoxColouring q)
      (d d' : (PD.ofUnoriented W.diagram.toUnorientedDiagram hP).Dart), C.dart d ≠ C.dart d' := by
  obtain ⟨hq, hall, k, hk, hne⟩ := colourTest_spec h
  have hlen := hv.length_word
  have hrule : ∀ (a : Fin W.size) (b : Bool),
      colourAfter q c W (W.gauss.next.symm (a, b)) = if b = true then colourAfter q c W (a, b)
        else 2 * colourAfter q c W (a, true) - colourAfter q c W (a, b) := by
    intro a b
    have hp : W.position (a, b) < W.word.length := hlen.symm ▸ hv.position_lt _
    obtain ⟨h0, h1⟩ := hall _ hp
    rw [colourAfter_symm hv]
    rw [hv.getD_position] at h0 h1
    cases b
    · rw [if_neg (by simp)]
      have := h0 (by simp [visitCode])
      rw [eq_sub_iff_add_eq]
      simpa [colourAfter, visitCode, SignedWord.position] using this
    · rw [if_pos rfl]
      exact h1 (by simp [visitCode])
  have hsame : ∀ a : Fin W.size,
      slotColour q c W (a, 1) = colourAfter q c W (a, true) ∧
        slotColour q c W (a, 3) = colourAfter q c W (a, true) := by
    intro a
    have e1 := slotColour_outEnd (q := q) (c := c) (a, true)
    have e2 := slotColour_inEnd (q := q) (c := c) (a, true)
    rw [hrule a true, if_pos rfl] at e2
    cases hp : W.gauss.isPositive a <;>
      simp_all [Canon.GaussDiagram.outEnd, Canon.GaussDiagram.inEnd]
  have hunder : ∀ a : Fin W.size,
      slotColour q c W (a, 0) + slotColour q c W (a, 2) = 2 * colourAfter q c W (a, true) ∧
      slotColour q c W (a, 2) + slotColour q c W (a, 0) = 2 * colourAfter q c W (a, true) := by
    intro a
    have e1 := slotColour_outEnd (q := q) (c := c) (a, false)
    have e2 := slotColour_inEnd (q := q) (c := c) (a, false)
    rw [hrule a false, if_neg (by simp)] at e2
    simp only [Canon.GaussDiagram.outEnd, Canon.GaussDiagram.inEnd, Bool.false_eq_true,
      if_false] at e1 e2
    rw [e1, e2]
    exact ⟨by ring, by ring⟩
  refine ⟨⟨slotColour q c W, fun _ => 0, fun d => ?_, fun d hd => ?_, fun d hd => ?_⟩, ?_⟩
  · show slotColour q c W (W.gauss.edgeFun d) = slotColour q c W d
    rcases W.gauss.eq_inEnd_or_outEnd d with ⟨v, rfl⟩ | ⟨v, rfl⟩
    · rw [W.gauss.edgeFun_inEnd, slotColour_outEnd, slotColour_inEnd]
    · rw [W.gauss.edgeFun_outEnd, slotColour_outEnd, slotColour_inEnd, Equiv.symm_apply_apply]
  · obtain ⟨a, i⟩ := d
    change Fin 4 at i
    change PD.overOfOdd (fun _ => true) (a, i) = true at hd
    show slotColour q c W (a, i + 2) = slotColour q c W (a, i)
    obtain ⟨s1, s3⟩ := hsame a
    rcases fin_four i with rfl | rfl | rfl | rfl
    · exact Bool.noConfusion hd
    · exact s3.trans s1.symm
    · exact Bool.noConfusion hd
    · exact s1.trans s3.symm
  · obtain ⟨a, i⟩ := d
    change Fin 4 at i
    change PD.overOfOdd (fun _ => true) (a, i) = false at hd
    show slotColour q c W (a, i) + slotColour q c W (a, i + 2) = 2 * slotColour q c W (a, i + 1)
    obtain ⟨s1, s3⟩ := hsame a
    obtain ⟨u0, u2⟩ := hunder a
    rcases fin_four i with rfl | rfl | rfl | rfl
    · exact u0.trans (congrArg (2 * ·) s1.symm)
    · exact Bool.noConfusion hd
    · exact u2.trans (congrArg (2 * ·) s3.symm)
    · exact Bool.noConfusion hd
  · obtain ⟨v, hv'⟩ := hv.exists_position_eq (hlen ▸ hk)
    obtain ⟨w, hw'⟩ := hv.exists_position_eq (k := 0) (by omega)
    refine ⟨W.gauss.outEnd v, W.gauss.outEnd w, ?_⟩
    show slotColour q c W (W.gauss.outEnd v) ≠ slotColour q c W (W.gauss.outEnd w)
    rw [slotColour_outEnd, slotColour_outEnd, colourAfter, colourAfter, hv', hw']
    exact hne

/-- **A word with a colouring is the word of no knot with Jones polynomial one.** -/
theorem jones_ne_one_of_colourTest
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {K₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} (h : W.IsCodeOf K)
    (h₀ : K₀.toSphere.IsotopicB K) (hc : colourTest q c W = true)
    {P₀ : PD} {o₀ : P₀.Orientation} (hP₀ : P₀.IsDiagramOf o₀ K₀) :
    LinkPoly.jones P₀ o₀ ≠ 1 := by
  have : NeZero q := ⟨by have := (colourTest_spec hc).1; omega⟩
  obtain ⟨hv, L, hL, hK⟩ := h
  have hpl : W.diagram.IsPlanar := hL.isPlanar
  obtain ⟨C, d, d', hne⟩ := exists_foxColouring hv hc hpl
  have hLP : (PD.ofUnoriented W.diagram.toUnorientedDiagram hpl).IsDiagramOf
      (PD.ofLinkOrientation W.diagram hpl) L :=
    PD.isDiagramOf_iff_represents.2
      (hL.of_isIso (W.diagram.isIso_toLinkDiagram_ofUnoriented hpl).symm)
  intro hV
  rcases hK with hK | hK
  · refine jones_ne_one_of_foxColouring hLP C hne ?_
    rw [LinkPoly.jones_eq_of_isDiagramOf_of_isotopic
      (Knot.Link.isotopic_of_isotopic_toSphere (hK.trans h₀.symm)) hLP hP₀]
    exact hV
  · let o' : (PD.ofUnoriented W.diagram.toUnorientedDiagram hpl).Orientation :=
      ⟨fun x => !(PD.ofLinkOrientation W.diagram hpl).out x,
        fun x => by rw [(PD.ofLinkOrientation W.diagram hpl).out_edge],
        fun x => by rw [(PD.ofLinkOrientation W.diagram hpl).out_opp],
        (PD.ofLinkOrientation W.diagram hpl).loopDir⟩
    have hR := hLP.reverse (o' := o') fun _ => rfl
    refine jones_ne_one_of_foxColouring hR C hne ?_
    rw [LinkPoly.jones_eq_of_isDiagramOf_of_isotopic
      (Knot.Link.isotopic_of_isotopic_toSphere (k := L.reverse) (k' := K₀) (by
        rw [Knot.Link.toSphere_reverse]
        exact hK.trans h₀.symm)) hR hP₀]
    exact hV

end ConjectureProofs.JonesUnknot
