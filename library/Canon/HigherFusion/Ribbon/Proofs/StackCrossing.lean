import Canon.HigherFusion.Ribbon.Proofs.EndsStack
import Canon.HigherFusion.Ribbon.Proofs.EndsCrossing
import Canon.HigherFusion.Ribbon.Proofs.RescaledEnds
import Canon.Tangle.FramedRibbon

/-!
# Two stacks of juxtapositions against two juxtapositions of stacks

Four configurations in the quarters of the square can be straightened as a stack of two
juxtapositions or as a juxtaposition of two stacks.  The class of vertical lines between the two
straightenings is the middle crossing: the word of the lower right quarter passes in front of
that of the upper left one.

The straightenings are first run back to the line and then moved to a model in which the four
words lie in fifths of the line and the lower right one passes along the front.

## Main definitions

* `HigherFusion.Ribbon.quad`: data given on the four blocks of indices.
* `HigherFusion.Ribbon.quarterMoves`: the moving points between the two straightenings.

## Main results

* `HigherFusion.Ribbon.Straightening.moves_stack`: the moving points of a stack.
* `HigherFusion.Ribbon.IsEndsClass.heq_tensorμ`: the class is the middle crossing.
-/

open Set Filter Topology Function
open scoped ContDiff

noncomputable section

namespace HigherFusion.Ribbon

open CategoryTheory MonoidalCategory TangleB

/-- **The moving points of a straightened stack**: both straightenings, moved by the two blocks
from the stack to the juxtaposition. -/
theorem Straightening.moves_stack {m n : ℕ} {P : PointConfig m} {Q : PointConfig n}
    (S : Straightening P) (T : Straightening Q) (s u : ℝ) :
    let w := (precedeTime s 0).2
    let r := (precedeTime s 0).1
    (∀ i : Fin m, (S.stack T).moves.point (Fin.castAdd n i) (s, u) =
        (lowerBlock id contDiff_id).apply w (S.moves.point i (r, 0)) ∧
      (S.stack T).moves.frame (Fin.castAdd n i) (s, u) =
        ((stackScale w).1 * (S.moves.frame i (r, 0)).1,
          (stackScale w).2 * (S.moves.frame i (r, 0)).2)) ∧
    ∀ j : Fin n, (S.stack T).moves.point (Fin.natAdd m j) (s, u) =
        (upperBlock id contDiff_id).apply w (T.moves.point j (r, 0)) ∧
      (S.stack T).moves.frame (Fin.natAdd m j) (s, u) =
        ((stackScale w).1 * (T.moves.frame j (r, 0)).1,
          (stackScale w).2 * (T.moves.frame j (r, 0)).2) := by
  intro w r
  rcases le_or_gt r (3 / 2) with h | h
  · have hw : w = 1 := by
      simp only [r, precedeTime] at h
      simp only [w, precedeTime]
      rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul, sub_zero]
    have hs : slideAmount w = 1 ∧ stretchAmount w = 1 := by
      rw [hw]
      exact ⟨Real.smoothTransition.one_of_one_le (by norm_num),
        Real.smoothTransition.one_of_one_le (by norm_num)⟩
    have hr : (precedeTime s 0).1 ≤ 3 / 2 := h
    refine ⟨fun i => ?_, fun j => ?_⟩ <;>
      simp [Straightening.stack, Straightening.precede, precedeMoves, precedePoint, hr,
        Straightening.juxtapose, EndMoves.juxtapose, BlockMove.apply, lowerBlock, upperBlock,
        halfPoint, stackScale, hs, r] <;>
      refine ⟨?_, ?_⟩ <;> ring_nf
  · have hr : ¬ (precedeTime s 0).1 ≤ 3 / 2 := not_le.2 h
    refine ⟨fun i => ?_, fun j => ?_⟩
    · obtain ⟨e, e'⟩ := S.fixed i r 0 (by linarith)
      simp [Straightening.stack, Straightening.precede, precedeMoves, precedePoint, hr,
        stackMoves, e, e', w]
    · obtain ⟨e, e'⟩ := T.fixed j r 0 (by linarith)
      simp [Straightening.stack, Straightening.precede, precedeMoves, precedePoint, hr,
        stackMoves, e, e', w]

/-! ### Four blocks -/

variable {α : Type*} {k₁ k₂ k₃ k₄ : ℕ}

/-- Data given on each of four blocks of indices. -/
def quad (f₁ : Fin k₁ → α) (f₂ : Fin k₂ → α) (f₃ : Fin k₃ → α) (f₄ : Fin k₄ → α) :
    Fin ((k₁ + k₂) + (k₃ + k₄)) → α :=
  Fin.addCases (Fin.addCases f₁ f₂) (Fin.addCases f₃ f₄)

/-- The values on the blocks. -/
theorem quad_apply (f₁ : Fin k₁ → α) (f₂ : Fin k₂ → α) (f₃ : Fin k₃ → α) (f₄ : Fin k₄ → α) :
    (∀ i, quad f₁ f₂ f₃ f₄ (Fin.castAdd _ (Fin.castAdd _ i)) = f₁ i) ∧
      (∀ i, quad f₁ f₂ f₃ f₄ (Fin.castAdd _ (Fin.natAdd _ i)) = f₂ i) ∧
      (∀ i, quad f₁ f₂ f₃ f₄ (Fin.natAdd _ (Fin.castAdd _ i)) = f₃ i) ∧
      ∀ i, quad f₁ f₂ f₃ f₄ (Fin.natAdd _ (Fin.natAdd _ i)) = f₄ i := by
  simp [quad]

/-- What holds on the blocks holds everywhere. -/
theorem forall_quad {p : Fin ((k₁ + k₂) + (k₃ + k₄)) → Prop}
    (h₁ : ∀ i, p (Fin.castAdd _ (Fin.castAdd _ i))) (h₂ : ∀ i, p (Fin.castAdd _ (Fin.natAdd _ i)))
    (h₃ : ∀ i, p (Fin.natAdd _ (Fin.castAdd _ i))) (h₄ : ∀ i, p (Fin.natAdd _ (Fin.natAdd _ i)))
    (i : Fin ((k₁ + k₂) + (k₃ + k₄))) : p i :=
  i.addCases (fun i => i.addCases h₁ h₂) fun i => i.addCases h₃ h₄

/-! ### The quarters -/

open FrontPath (rigidPath rigidPath_fst depth_spec contDiff_rigidPath)

/-- The point of a quarter (upper, right) with both slides `a`, `b` and the stretching `c`. -/
def quarterPoint (a b c : ℝ) (s : Bool × Bool) (p : ℝ × ℝ) : ℝ × ℝ :=
  ((cond s.1 (a / 2 + b / 4) 0 + cond s.2 ((1 - a / 2) / 2) 0) +
      (1 - a / 2) * (1 - b / 2) / 2 * p.1,
    cond s.1 ((1 - c) / 2) (-((1 - c) / 2)) + (1 + c) / 2 * p.2)

/-- The path of the lower right quarter in the model. -/
def quarterPath (h : ℝ) : ℝ × ℝ :=
  (3 / 5 * (rigidPath h).1, (rigidPath h).2)

/-- The point of the model: fifths of the middle line, with the lower right one passing. -/
def quarterModel (h : ℝ) (s : Bool × Bool) (x : ℝ) : ℝ × ℝ :=
  cond s.1 (cond s.2 (4 / 5 + x / 5, 0) (2 / 5 + x / 5, 0))
    (cond s.2 ((quarterPath h).1 + (1 / 5 + x / 5), (quarterPath h).2) (x / 5, 0))

/-- Places between a point of a quarter and its place in the model. -/
def quarterBlend (a b c t h : ℝ) (s : Bool × Bool) (p : ℝ × ℝ) : ℝ × ℝ :=
  (1 - t) • quarterPoint a b c s p + t • quarterModel h s p.1

/-- Amounts of sliding and stretching that occur over the height `h`. -/
structure IsQuarterAmount (a b c h : ℝ) : Prop where
  mem_a : a ∈ Icc (0 : ℝ) 1
  mem_b : b ∈ Icc (0 : ℝ) 1
  mem_c : c ∈ Icc (0 : ℝ) 1
  one_slide : a = 0 ∨ b = 0
  slid : c = 0 ∨ a + b = 1
  low : h ≤ 1 / 4 → b = 0
  high : 3 / 4 ≤ h → a = 0

/-- The path of the lower right quarter. -/
theorem quarterPath_spec (h : ℝ) : (h ≤ 1 / 4 → (quarterPath h).1 = 0) ∧
    (3 / 4 ≤ h → (quarterPath h).1 = 2 / 5) ∧ (quarterPath h).1 ∈ Icc (0 : ℝ) (2 / 5) ∧
    (quarterPath h).2 ∈ Ioc (-1 : ℝ) 0 ∧ (h ∈ Ioo (1 / 4 : ℝ) (3 / 4) → (quarterPath h).2 < 0) ∧
    (h ∉ Ioo (1 / 4 : ℝ) (3 / 4) → (quarterPath h).2 = 0) := by
  obtain ⟨e0, e1, e2⟩ := rigidPath_fst h
  obtain ⟨d0, d1, d2, d3⟩ := depth_spec h
  refine ⟨fun hh => ?_, fun hh => ?_, ?_, ?_, fun hh => ?_, fun hh => ?_⟩ <;>
    simp only [quarterPath]
  · rw [e0 hh, mul_zero]
  · rw [e1 hh]; norm_num
  · exact ⟨by linarith [e2.1], by linarith [e2.2]⟩
  · exact ⟨by simp only [rigidPath]; linarith, by simp only [rigidPath]; linarith⟩
  · simp only [rigidPath]; linarith [d1 hh]
  · simp only [rigidPath, d0 hh, neg_zero]

/-- The path is smooth. -/
theorem contDiff_quarterPath : ContDiff ℝ ∞ quarterPath :=
  (contDiff_const.mul (contDiff_fst.comp contDiff_rigidPath)).prodMk
    (contDiff_snd.comp contDiff_rigidPath)

variable {a b c t h : ℝ}

/-- The blended places are in the square. -/
theorem quarterBlend_mem (H : IsQuarterAmount a b c h) (ht : t ∈ Icc (0 : ℝ) 1) (s : Bool × Bool)
    {p : ℝ × ℝ} (hp : p.1 ∈ Ioo (0 : ℝ) 1 ∧ p.2 ∈ Ioo (-1 : ℝ) 1) :
    (quarterBlend a b c t h s p).1 ∈ Ioo (0 : ℝ) 1 ∧
      (quarterBlend a b c t h s p).2 ∈ Ioo (-1 : ℝ) 1 := by
  obtain ⟨-, -, q1, q2, -, -⟩ := quarterPath_spec h
  have ha := H.mem_a
  have hb := H.mem_b
  have hc := H.mem_c
  have hμ : 0 < (1 - a / 2) * (1 - b / 2) / 2 := by
    have h1 : 0 < 1 - a / 2 := by linarith [ha.2]
    have h2 : 0 < 1 - b / 2 := by linarith [hb.2]
    positivity
  have hab : (1 - a / 2) * (1 - b / 2) = 1 - a / 2 - b / 2 := by
    rcases H.one_slide with h | h <;> simp [h]
  have hpos := mul_pos hμ hp.1.1
  have hlt := mul_lt_mul_of_pos_left hp.1.2 hμ
  have hy : (1 + c) / 2 * -1 < (1 + c) / 2 * p.2 ∧ (1 + c) / 2 * p.2 < (1 + c) / 2 * 1 :=
    ⟨mul_lt_mul_of_pos_left hp.2.1 (by linarith [hc.1]),
      mul_lt_mul_of_pos_left hp.2.2 (by linarith [hc.1])⟩
  have hQ : quarterPoint a b c s p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1 := by
    obtain ⟨u, w⟩ := s
    simp only [quarterPoint, mem_prod, mem_Ioo]
    cases u <;> cases w <;> simp only [cond_true, cond_false] <;>
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [ha.1, ha.2, hb.1, hb.2, hc.1, hc.2]
  have hM : quarterModel h s p.1 ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1 := by
    obtain ⟨u, w⟩ := s
    simp only [quarterModel, mem_prod, mem_Ioo]
    cases u <;> cases w <;> simp only [cond_true, cond_false] <;>
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [hp.1.1, hp.1.2, q1.1, q1.2, q2.1, q2.2]
  exact mem_prod.1 (((convex_Ioo (0 : ℝ) 1).prod (convex_Ioo (-1 : ℝ) 1)) hQ hM
    (by linarith [ht.2]) ht.1 (by ring))

/-- One quarter is moved injectively. -/
theorem quarterBlend_injective (H : IsQuarterAmount a b c h) (ht : t ∈ Icc (0 : ℝ) 1)
    (s : Bool × Bool) {p q : ℝ × ℝ} (hl : t = 0 ∨ p.2 = 0 ∧ q.2 = 0)
    (e : quarterBlend a b c t h s p = quarterBlend a b c t h s q) : p = q := by
  have hμ : 0 < (1 - a / 2) * (1 - b / 2) / 2 := by
    have h1 : 0 < 1 - a / 2 := by linarith [H.mem_a.2]
    have h2 : 0 < 1 - b / 2 := by linarith [H.mem_b.2]
    positivity
  set μ := (1 - a / 2) * (1 - b / 2) / 2
  have hpos : 0 < (1 - t) * μ + t / 5 := by
    rcases ht.1.eq_or_lt with h' | h'
    · simp [← h', hμ]
    · nlinarith [mul_nonneg (sub_nonneg.2 ht.2) hμ.le]
  have e1 := congrArg Prod.fst e
  have e2 := congrArg Prod.snd e
  have h1 : ((1 - t) * μ + t / 5) * (p.1 - q.1) = 0 := by
    obtain ⟨u, w⟩ := s
    cases u <;> cases w <;>
      simp only [quarterBlend, quarterPoint, quarterModel, Prod.smul_fst, Prod.fst_add,
        smul_eq_mul, cond_true, cond_false] at e1 <;> simp only [μ] <;> linear_combination e1
  refine Prod.ext (by linarith [(mul_eq_zero.1 h1).resolve_left hpos.ne']) ?_
  rcases hl with rfl | ⟨hp, hq⟩
  · simp only [quarterBlend, quarterPoint, Prod.smul_snd, Prod.snd_add, smul_eq_mul] at e2
    have := H.mem_c.1
    have h2 : (1 + c) / 2 * (p.2 - q.2) = 0 := by linarith
    linarith [(mul_eq_zero.1 h2).resolve_left (by linarith)]
  · rw [hp, hq]

/-- Two quarters side by side stay apart. -/
theorem quarterBlend_left_lt_right (H : IsQuarterAmount a b c h) (ht : t ∈ Icc (0 : ℝ) 1) (u : Bool)
    {p q : ℝ × ℝ} (hp : p.1 ∈ Ioo (0 : ℝ) 1) (hq : q.1 ∈ Ioo (0 : ℝ) 1) :
    (quarterBlend a b c t h (u, false) p).1 < (quarterBlend a b c t h (u, true) q).1 := by
  obtain ⟨-, -, q1, -, -, -⟩ := quarterPath_spec h
  have hμl : (1 - a / 2) * (1 - b / 2) / 2 = (1 - a / 2 - b / 2) / 2 := by
    rcases H.one_slide with h | h <;> simp [h]
  have hμ : 0 < (1 - a / 2 - b / 2) / 2 := by
    rcases H.one_slide with h | h <;> rw [h] <;> linarith [H.mem_a.2, H.mem_b.2]
  have p1 := mul_lt_mul_of_pos_left hp.2 hμ
  have r0 := mul_pos hμ hq.1
  simp only [quarterBlend, Prod.smul_fst, Prod.fst_add, smul_eq_mul, quarterPoint, hμl]
  refine convex_lt ht ?_ ?_
  · cases u <;> simp only [cond_true, cond_false] <;>
      linarith [H.mem_a.1, H.mem_a.2, H.mem_b.1]
  · cases u <;> simp only [quarterModel, cond_true, cond_false] <;>
      linarith [hp.1, hp.2, hq.1, q1.1]

/-- A lower and an upper quarter stay apart. -/
theorem quarterBlend_lower_ne_upper (H : IsQuarterAmount a b c h) (ht : t ∈ Icc (0 : ℝ) 1)
    (w w' : Bool) {p q : ℝ × ℝ} (hp : p.1 ∈ Ioo (0 : ℝ) 1 ∧ p.2 ∈ Ioo (-1 : ℝ) 1)
    (hq : q.1 ∈ Ioo (0 : ℝ) 1 ∧ q.2 ∈ Ioo (-1 : ℝ) 1) (hl : t = 0 ∨ p.2 = 0 ∧ q.2 = 0) :
    quarterBlend a b c t h (false, w) p ≠ quarterBlend a b c t h (true, w') q := by
  obtain ⟨e0, e1, q1, q2, d1, -⟩ := quarterPath_spec h
  have hμl : (1 - a / 2) * (1 - b / 2) / 2 = (1 - a / 2 - b / 2) / 2 := by
    rcases H.one_slide with h | h <;> simp [h]
  intro e
  have ex := congrArg Prod.fst e
  have ey := congrArg Prod.snd e
  simp only [quarterBlend, quarterPoint, hμl, Prod.smul_fst, Prod.fst_add, Prod.smul_snd,
    Prod.snd_add, smul_eq_mul, cond_true, cond_false] at ex ey
  -- the first coordinates when the quarters have slid
  have slid : a + b = 1 → (w = true ∧ w' = false → b = 0) →
      (cond w ((1 - a / 2) / 2) 0) + (1 - a / 2 - b / 2) / 2 * p.1 <
        a / 2 + b / 4 + cond w' ((1 - a / 2) / 2) 0 + (1 - a / 2 - b / 2) / 2 * q.1 := by
    intro hs hbc
    rw [show (1 - a / 2 - b / 2) / 2 = 1 / 4 by linarith]
    revert hbc
    cases w <;> cases w' <;> intro hbc <;> simp only [cond_true, cond_false] <;>
      first
      | linarith [hp.1.2, hq.1.1, H.mem_a.1, H.mem_b.1]
      | linarith [hp.1.2, hq.1.1, hbc ⟨rfl, rfl⟩]
  have slidR : a = 0 → b = 1 → w = true → w' = false →
      a / 2 + b / 4 + cond w' ((1 - a / 2) / 2) 0 + (1 - a / 2 - b / 2) / 2 * q.1 <
        (cond w ((1 - a / 2) / 2) 0) + (1 - a / 2 - b / 2) / 2 * p.1 := by
    rintro rfl rfl rfl rfl
    simp only [cond_true, cond_false]
    linarith [hp.1.1, hq.1.2]
  by_cases hBC : w = true ∧ w' = false
  · -- the crossing quarters
    obtain ⟨rfl, rfl⟩ := hBC
    simp only [cond_true, cond_false] at slid slidR ex
    rcases ht.1.eq_or_lt with h0 | h0
    · subst h0
      simp only [sub_zero, one_mul, zero_mul, add_zero] at ex ey
      rcases H.slid with hc | hs
      · subst hc
        linarith [hp.2.2, hq.2.1]
      rcases H.one_slide with h' | h'
      · linarith [slidR h' (by linarith) trivial trivial]
      · linarith [slid hs fun _ => h']
    obtain ⟨hp2, hq2⟩ := hl.resolve_left h0.ne'
    simp only [hp2, hq2, quarterModel, cond_true, cond_false] at ey ex
    have n1 : 0 ≤ (1 - t) * (1 - c) :=
      mul_nonneg (by linarith [ht.2]) (by linarith [H.mem_c.2])
    have hzero : (quarterPath h).2 = 0 ∧ (1 - t) * (1 - c) = 0 := by
      have n2 : t * (quarterPath h).2 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h0.le q2.2
      exact ⟨(mul_eq_zero.1 (show t * (quarterPath h).2 = 0 by linarith)).resolve_left h0.ne',
        by linarith⟩
    have hout : h ∉ Ioo (1 / 4 : ℝ) (3 / 4) := fun hh => (d1 hh).ne hzero.1
    rcases ht.2.eq_or_lt with h1 | h1
    · subst h1
      simp only [sub_self, zero_mul, one_mul, zero_add] at ex
      rcases not_and_or.1 hout with hh | hh
      · linarith [e0 (not_lt.1 hh), hp.1.2, hq.1.1]
      · linarith [e1 (not_lt.1 hh), hp.1.1, hq.1.2]
    have hc : c = 1 := by
      linarith [(mul_eq_zero.1 hzero.2).resolve_left (by linarith)]
    have hs := H.slid.resolve_left (by rw [hc]; exact one_ne_zero)
    rcases not_and_or.1 hout with hh | hh
    · have hm : (quarterPath h).1 + (1 / 5 + p.1 / 5) < 2 / 5 + q.1 / 5 := by
        linarith [e0 (not_lt.1 hh), hp.1.2, hq.1.1]
      linarith [convex_lt ht (slid hs fun _ => H.low (not_lt.1 hh)) hm]
    · have hm : 2 / 5 + q.1 / 5 < (quarterPath h).1 + (1 / 5 + p.1 / 5) := by
        linarith [e1 (not_lt.1 hh), hp.1.1, hq.1.2]
      have ha := H.high (not_lt.1 hh)
      linarith [convex_lt ht (slidR ha (by linarith) trivial trivial) hm]
  · have hm : (quarterModel h (false, w) p.1).1 < (quarterModel h (true, w') q.1).1 := by
      revert hBC
      cases w <;> cases w' <;> simp [quarterModel] <;>
        linarith [hp.1.1, hp.1.2, hq.1.1, hq.1.2, q1.2]
    by_cases hs : a + b = 1
    · linarith [convex_lt ht (slid hs fun hw => absurd hw hBC) hm]
    have hc := H.slid.resolve_right hs
    subst hc
    rcases hl with h0 | ⟨hp2, hq2⟩
    · subst h0
      linarith [hp.2.2, hq.2.1]
    rcases ht.2.eq_or_lt with h1 | h1
    · subst h1
      linarith
    have m1 : (quarterModel h (false, w) p.1).2 ≤ 0 := by
      cases w <;> simp [quarterModel, q2.2]
    have m2 : (quarterModel h (true, w') q.1).2 = 0 := by cases w' <;> simp [quarterModel]
    rw [m2, hp2, hq2] at ey
    linarith [mul_nonpos_of_nonneg_of_nonpos ht.1 m1]

/-- Different quarters stay apart. -/
theorem quarterBlend_apart (H : IsQuarterAmount a b c h) (ht : t ∈ Icc (0 : ℝ) 1)
    {s s' : Bool × Bool} (hs : s ≠ s') {p q : ℝ × ℝ}
    (hp : p.1 ∈ Ioo (0 : ℝ) 1 ∧ p.2 ∈ Ioo (-1 : ℝ) 1)
    (hq : q.1 ∈ Ioo (0 : ℝ) 1 ∧ q.2 ∈ Ioo (-1 : ℝ) 1) (hl : t = 0 ∨ p.2 = 0 ∧ q.2 = 0) :
    quarterBlend a b c t h s p ≠ quarterBlend a b c t h s' q := by
  obtain ⟨u, w⟩ := s
  obtain ⟨u', w'⟩ := s'
  cases u <;> cases u'
  case false.true => exact quarterBlend_lower_ne_upper H ht w w' hp hq hl
  case true.false =>
    exact fun e => quarterBlend_lower_ne_upper H ht w' w hq hp (hl.imp_right And.symm) e.symm
  all_goals
    cases w <;> cases w'
    · exact absurd rfl hs
    · exact fun e => (quarterBlend_left_lt_right H ht _ hp.1 hq.1).ne (congrArg Prod.fst e)
    · exact fun e => (quarterBlend_left_lt_right H ht _ hq.1 hp.1).ne' (congrArg Prod.fst e)
    · exact absurd rfl hs

/-- Blended places are smooth in their data. -/
theorem contDiff_quarterBlend {a b c t h : ℝ × ℝ → ℝ} {p : ℝ × ℝ → ℝ × ℝ} (ha : ContDiff ℝ ∞ a)
    (hb : ContDiff ℝ ∞ b) (hc : ContDiff ℝ ∞ c) (ht : ContDiff ℝ ∞ t) (hh : ContDiff ℝ ∞ h)
    (hp : ContDiff ℝ ∞ p) (s : Bool × Bool) :
    ContDiff ℝ ∞ fun q => quarterBlend (a q) (b q) (c q) (t q) (h q) s (p q) := by
  have hq₁ : ContDiff ℝ ∞ fun q => (quarterPath (h q)).1 := (contDiff_quarterPath.comp hh).fst
  have hq₂ : ContDiff ℝ ∞ fun q => (quarterPath (h q)).2 := (contDiff_quarterPath.comp hh).snd
  obtain ⟨u, w⟩ := s
  cases u <;> cases w <;>
    simp only [quarterBlend, quarterPoint, quarterModel, cond_true, cond_false] <;>
    refine ((contDiff_const.sub ht).smul (ContDiff.prodMk ?_ ?_)).add (ht.smul ?_) <;>
    fun_prop

/-- A collared member that is vertical lines in the middle is the graphs of moving points that
agree with both collars and with the lines. -/
theorem IsCollared.hasClass_of_agree {k m n : ℕ} {M : Set (EuclideanThree × ℝ)}
    {v ν : EuclideanThree × ℝ → EuclideanThree} {Γ₀ : EndMoves m} {Γ₁ : EndMoves n}
    (hC : IsCollared M v ν Γ₀ Γ₁) {R : PointConfig k} (hP : R.IsAlong (Ioo (-1) 2) M v ν)
    {u w : ℝ} {a b : List Bool} {f : FramedHom a b}
    (hf : IsCurveClass (slice (collared M Γ₀ Γ₁) u) 1 1
      (fun x => collaredField Γ₀ Γ₁ v Γ₀.velocity Γ₁.velocity (x, u))
      (fun x => collaredField Γ₀ Γ₁ ν Γ₀.normalVector Γ₁.normalVector (x, u)) f)
    {Γ : EndMoves k} {e₀ : Fin k → Fin m} (he₀ : Surjective e₀) {e₁ : Fin k → Fin n}
    (he₁ : Surjective e₁)
    (h₀ : ∀ i, ∀ h < (1 / 4 : ℝ), Γ.point i (h, w) = Γ₀.point (e₀ i) (h, u) ∧
      Γ.frame i (h, w) = Γ₀.frame (e₀ i) (h, u))
    (h₁ : ∀ i, ∀ h > (3 / 4 : ℝ), Γ.point i (h, w) = Γ₁.point (e₁ i) (h, u) ∧
      Γ.frame i (h, w) = Γ₁.frame (e₁ i) (h, u))
    (hmid : ∀ i, ∀ h ∈ Ioo (1 / 9 : ℝ) (8 / 9),
      Γ.point i (h, w) = R.point i ∧ Γ.frame i (h, w) = R.frame i)
    (hs₀ : ∀ i, Γ.speed i w = Γ₀.speed (e₀ i) u) (hs₁ : ∀ i, Γ.speed i w = Γ₁.speed (e₁ i) u)
    (hs : ∀ i, Γ.speed i w = R.speed i) : Γ.HasClass w f := by
  -- equal points give equal vectors
  have key : ∀ {l : ℕ} (Δ : EndMoves l) (j : Fin l) (i : Fin k) {J : Set ℝ}, IsOpen J →
      (∀ h ∈ J, Γ.point i (h, w) = Δ.point j (h, u) ∧ Γ.frame i (h, w) = Δ.frame j (h, u)) →
      Γ.speed i w = Δ.speed j u → ∀ h ∈ J, Γ.velocity i (h, w) = Δ.velocity j (h, u) ∧
        Γ.normalVector i (h, w) = Δ.normalVector j (h, u) := by
    intro l Δ j i J hJ hpt hsp h hh
    have hd := (Γ.hasDerivAt_point i h w).congr_of_eventuallyEq
      (eventually_of_mem (hJ.mem_nhds hh) fun t ht => (hpt t ht).1.symm)
    refine ⟨?_, ?_⟩
    · simp only [EndMoves.velocity, hd.unique (Δ.hasDerivAt_point j h u), hsp]
    · simp only [EndMoves.normalVector, (hpt h hh).2]
  have hmem : ∀ x, height x ∈ Icc (0 : ℝ) 1 →
      ((x, u) ∈ collared M Γ₀ Γ₁ ↔ ∃ i, (x, w) = Γ.lift i (height x, w)) ∧
      ((x, u) ∈ collared M Γ₀ Γ₁ →
        collaredField Γ₀ Γ₁ v Γ₀.velocity Γ₁.velocity (x, u) = Γ.field Γ.velocity (x, w) ∧
        collaredField Γ₀ Γ₁ ν Γ₀.normalVector Γ₁.normalVector (x, u) =
          Γ.field Γ.normalVector (x, w)) := by
    intro x hx
    have hl : ∀ {l : ℕ} (Δ : EndMoves l) j i, Γ.point i (height x, w) = Δ.point j (height x, u) →
        ((x, u) = Δ.lift j (height x, u) ↔ (x, w) = Γ.lift i (height x, w)) :=
      fun Δ j i e => by simp [EndMoves.lift, e]
    have hfld : ∀ (F : Fin k → ℝ × ℝ → EuclideanThree) i, (x, w) = Γ.lift i (height x, w) →
        Γ.field F (x, w) = F i (height x, w) := fun F i e => by
      conv_lhs => rw [e, EndMoves.field_lift]
    rcases le_or_gt (height x) (1 / 6) with h | h
    · have h' : height x < 1 / 4 := by linarith
      refine ⟨(hC.mem_bottom ⟨hx.1, h⟩).trans ⟨fun ⟨j, hj⟩ => ?_, fun ⟨i, hi⟩ =>
        ⟨e₀ i, (hl Γ₀ (e₀ i) i (h₀ i _ h').1).2 hi⟩⟩, fun hm => ?_⟩
      · obtain ⟨i, rfl⟩ := he₀ j
        exact ⟨i, (hl Γ₀ (e₀ i) i (h₀ i _ h').1).1 hj⟩
      · obtain ⟨j, hj⟩ := (hC.mem_bottom ⟨hx.1, h⟩).1 hm
        obtain ⟨i, rfl⟩ := he₀ j
        have hi := (hl Γ₀ (e₀ i) i (h₀ i _ h').1).1 hj
        obtain ⟨k1, k2⟩ := key Γ₀ (e₀ i) i isOpen_Iio (fun t ht => h₀ i t ht) (hs₀ i) _ h'
        rw [hfld _ i hi, hfld _ i hi, k1, k2, collaredField_bottom Γ₀ Γ₁ v _ _ h hj,
          collaredField_bottom Γ₀ Γ₁ ν _ _ h hj]
        exact ⟨rfl, rfl⟩
    rcases le_or_gt (5 / 6) (height x) with h' | h'
    · have h'' : height x > 3 / 4 := by linarith
      refine ⟨(hC.mem_top ⟨h', hx.2⟩).trans ⟨fun ⟨j, hj⟩ => ?_, fun ⟨i, hi⟩ =>
        ⟨e₁ i, (hl Γ₁ (e₁ i) i (h₁ i _ h'').1).2 hi⟩⟩, fun hm => ?_⟩
      · obtain ⟨i, rfl⟩ := he₁ j
        exact ⟨i, (hl Γ₁ (e₁ i) i (h₁ i _ h'').1).1 hj⟩
      · obtain ⟨j, hj⟩ := (hC.mem_top ⟨h', hx.2⟩).1 hm
        obtain ⟨i, rfl⟩ := he₁ j
        have hi := (hl Γ₁ (e₁ i) i (h₁ i _ h'').1).1 hj
        obtain ⟨k1, k2⟩ := key Γ₁ (e₁ i) i isOpen_Ioi (fun t ht => h₁ i t ht) (hs₁ i) _ h''
        rw [hfld _ i hi, hfld _ i hi, k1, k2, collaredField_top Γ₀ Γ₁ v _ _ h' hj,
          collaredField_top Γ₀ Γ₁ ν _ _ h' hj]
        exact ⟨rfl, rfl⟩
    · have hh : height x ∈ Ioo (1 / 9 : ℝ) (8 / 9) := ⟨by linarith, by linarith⟩
      have hh' : height x ∈ Ioo (-1 : ℝ) 2 := ⟨by linarith, by linarith⟩
      have hlift : ∀ i, (x, w) = Γ.lift i (height x, w) ↔ x = R.above i (height x) := fun i => by
        simp [EndMoves.lift, (hmid i _ hh).1, PointConfig.above]
      refine ⟨(hC.mem_middle ⟨h, h'⟩).trans ((hP.1 (x, u) hh').trans
        (exists_congr fun i => (hlift i).symm)), fun hm => ?_⟩
      have hM := (hC.mem_middle (y := (x, u)) ⟨h, h'⟩).1 hm
      obtain ⟨i, hi⟩ := (hP.1 (x, u) hh').1 hM
      obtain ⟨f1, f2⟩ := hP.2 _ hM hh' i hi
      have hd := (Γ.hasDerivAt_point i (height x) w).congr_of_eventuallyEq
        (eventually_of_mem (isOpen_Ioo.mem_nhds hh) fun t ht => ((hmid i t ht).1).symm)
      rw [collaredField_middle Γ₀ Γ₁ v _ _ ⟨h, h'⟩, collaredField_middle Γ₀ Γ₁ ν _ _ ⟨h, h'⟩,
        hfld _ i ((hlift i).2 hi), hfld _ i ((hlift i).2 hi), f1, f2]
      simp [EndMoves.velocity, hd.unique (hasDerivAt_const (height x) (R.point i)), hs,
        EndMoves.normalVector, (hmid i _ hh).2]
  refine hf.congr (Set.ext fun x => and_congr_left fun hx => (hmem x hx).1.trans
    ⟨fun hi => ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, hi⟩, fun hi => hi.2⟩)
    (fun x hx hh => ((hmem x hh).2 hx).1) fun x hx hh => ((hmem x hh).2 hx).2

/-! ### The moving points between the two straightenings -/

variable {A : PointConfig k₁} {B : PointConfig k₂} {C : PointConfig k₃} {D : PointConfig k₄}
  (SA : Straightening A) (SB : Straightening B) (SC : Straightening C) (SD : Straightening D)

/-- The quarter of an index. -/
def quarterSide : Fin ((k₁ + k₂) + (k₃ + k₄)) → Bool × Bool :=
  quad (fun _ => (false, false)) (fun _ => (false, true)) (fun _ => (true, false))
    fun _ => (true, true)

/-- The straightenings of the four quarters. -/
def quarterStraight (i : Fin ((k₁ + k₂) + (k₃ + k₄))) (r : ℝ) : (ℝ × ℝ) × (ℝ × ℝ) :=
  quad (fun i => (SA.moves.point i (r, 0), SA.moves.frame i (r, 0)))
    (fun i => (SB.moves.point i (r, 0), SB.moves.frame i (r, 0)))
    (fun i => (SC.moves.point i (r, 0), SC.moves.frame i (r, 0)))
    (fun i => (SD.moves.point i (r, 0), SD.moves.frame i (r, 0))) i

/-- The four straightenings are smooth, in the square, framed and standard at the end. -/
theorem quarterStraight_spec :
    (∀ i, ContDiff ℝ ∞ (fun r => (quarterStraight SA SB SC SD i r).1) ∧
      Continuous fun r => (quarterStraight SA SB SC SD i r).2) ∧
    (∀ i r, ((quarterStraight SA SB SC SD i r).1.1 ∈ Ioo (0 : ℝ) 1 ∧
        (quarterStraight SA SB SC SD i r).1.2 ∈ Ioo (-1 : ℝ) 1) ∧
      (quarterStraight SA SB SC SD i r).2 ≠ 0) ∧
    (∀ i r, r ≤ 0 → quarterStraight SA SB SC SD i r =
      ((quad SA.base SB.base SC.base SD.base i, 0), (0, -1))) ∧
    ∀ i j r, quarterSide i = quarterSide j →
      (quarterStraight SA SB SC SD i r).1 = (quarterStraight SA SB SC SD j r).1 → i = j := by
  refine ⟨?_, ?_, ?_, fun i j r => ?_⟩
  · have h : ∀ {k : ℕ} {P : PointConfig k} (S : Straightening P) (i : Fin k),
        ContDiff ℝ ∞ (fun r : ℝ => S.moves.point i (r, 0)) ∧
          Continuous fun r : ℝ => S.moves.frame i (r, 0) := fun S i =>
      ⟨(S.moves.point_contDiff i).comp (contDiff_id.prodMk contDiff_const),
        (S.moves.frame_continuous i).comp (continuous_id.prodMk continuous_const)⟩
    refine forall_quad ?_ ?_ ?_ ?_ <;> intro i <;> simp only [quarterStraight, quad_apply] <;>
      exact h _ i
  · refine forall_quad ?_ ?_ ?_ ?_ <;> intro i r <;> simp only [quarterStraight, quad_apply] <;>
      exact ⟨EndMoves.point_mem _ i _, EndMoves.frame_ne _ i _⟩
  · refine forall_quad ?_ ?_ ?_ ?_ <;> intro i r hr <;>
      simp only [quarterStraight, quad_apply] <;>
      exact Prod.ext (Straightening.standard _ i r 0 hr).1 (Straightening.standard _ i r 0 hr).2
  · induction i using Fin.addCases <;> rename_i i <;> induction i using Fin.addCases <;>
      induction j using Fin.addCases <;> rename_i j <;> induction j using Fin.addCases <;>
      simp only [quarterSide, quarterStraight, quad_apply] <;> intro e e' <;>
      first
      | simp at e
      | rw [EndMoves.point_injective _ (r, 0) e']

/-- The slides and the stretching over a height, and the place in the straightenings. -/
def quarterAmounts (h : ℝ) : (ℝ × ℝ × ℝ) × ℝ :=
  let w := precedeTime (21 * (h * (1 - h)) - 1) 0
  let e := Real.smoothTransition (2 * h - 1 / 2)
  ((slideAmount w.2 * (1 - e), slideAmount w.2 * e, stretchAmount w.2), w.1)

/-- The amounts over a height. -/
theorem quarterAmounts_spec (h : ℝ) :
    IsQuarterAmount (quarterAmounts h).1.1 (quarterAmounts h).1.2.1 (quarterAmounts h).1.2.2 h ∧
    (h ∈ Ioo (1 / 9 : ℝ) (8 / 9) →
      (quarterAmounts h).1 = (0, 0, 0) ∧ 3 ≤ (quarterAmounts h).2) ∧
    (h = 0 ∨ h = 1 → (quarterAmounts h).1.2.2 = 1 ∧ (quarterAmounts h).2 ≤ 0) := by
  set τ := 21 * (h * (1 - h)) - 1 with hτ
  obtain ⟨hs, ht, hor⟩ := slide_stretch_spec.2 (precedeTime τ 0).2
  have h0 : h ∈ Ioo (1 / 9 : ℝ) (8 / 9) → 1 ≤ τ ∧ (precedeTime τ 0).2 = 0 := fun hh => by
    have h1 : 1 ≤ τ := by
      rw [hτ]; nlinarith [mul_pos (sub_pos.2 hh.1) (sub_pos.2 hh.2)]
    exact ⟨h1, by
      simp [precedeTime, Real.smoothTransition.one_of_one_le (show 1 ≤ 4 * τ - 3 by linarith)]⟩
  have hz : h ∈ Ioo (1 / 9 : ℝ) (8 / 9) → slideAmount (precedeTime τ 0).2 = 0 ∧
      stretchAmount (precedeTime τ 0).2 = 0 := fun hh => by
    rw [(h0 hh).2]
    exact ⟨Real.smoothTransition.zero_of_nonpos (by norm_num),
      Real.smoothTransition.zero_of_nonpos (by norm_num)⟩
  set e := Real.smoothTransition (2 * h - 1 / 2) with he
  have he0 : 0 ≤ e ∧ e ≤ 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hlow : h ≤ 1 / 4 → e = 0 := fun hh => Real.smoothTransition.zero_of_nonpos (by linarith)
  have hhigh : 3 / 4 ≤ h → e = 1 := fun hh => Real.smoothTransition.one_of_one_le (by linarith)
  have hcases : (slideAmount (precedeTime τ 0).2 = 0 ∧ stretchAmount (precedeTime τ 0).2 = 0) ∨
      e = 0 ∨ e = 1 := by
    rcases le_or_gt h (1 / 4) with a | a
    · exact .inr (.inl (hlow a))
    rcases le_or_gt (3 / 4) h with b | b
    · exact .inr (.inr (hhigh b))
    · exact .inl (hz ⟨by linarith, by linarith⟩)
  refine ⟨⟨⟨mul_nonneg hs.1 (sub_nonneg.2 he0.2), ?_⟩, ⟨mul_nonneg hs.1 he0.1, ?_⟩, ht, ?_, ?_,
    fun hh => ?_, fun hh => ?_⟩, fun hh => ?_, fun hh => ?_⟩
  · exact mul_le_one₀ hs.2 (sub_nonneg.2 he0.2) (by linarith)
  · exact mul_le_one₀ hs.2 he0.1 he0.2
  · rcases hcases with ⟨a, -⟩ | a | a
    exacts [.inl (mul_eq_zero_of_left a _), .inr (mul_eq_zero_of_right _ a),
      .inl (mul_eq_zero_of_right _ (show 1 - e = 0 by linarith))]
  · refine hor.imp id fun a => ?_
    show slideAmount _ * (1 - e) + slideAmount _ * e = 1
    rw [a]; ring
  · exact mul_eq_zero_of_right _ (hlow hh)
  · exact mul_eq_zero_of_right _ (show 1 - e = 0 by linarith [hhigh hh])
  · refine ⟨?_, show 3 ≤ (precedeTime τ 0).1 by
      simp only [precedeTime]; linarith [(h0 hh).1]⟩
    simp only [quarterAmounts, ← hτ, (hz hh).1, (hz hh).2, zero_mul]
  · have hm : τ = -1 := by rcases hh with rfl | rfl <;> norm_num [hτ]
    refine ⟨show stretchAmount (precedeTime τ 0).2 = 1 from ?_,
      show (precedeTime τ 0).1 ≤ 0 by simp [precedeTime, hm]; norm_num⟩
    simp only [precedeTime, hm]
    rw [Real.smoothTransition.zero_of_nonpos (by norm_num), zero_mul, sub_zero]
    exact Real.smoothTransition.one_of_one_le (by norm_num)

/-- The amounts are smooth. -/
theorem contDiff_quarterAmounts : ContDiff ℝ ∞ quarterAmounts := by
  have hst : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have hτ : ContDiff ℝ ∞ fun h : ℝ => 21 * (h * (1 - h)) - 1 := by fun_prop
  have hw : ContDiff ℝ ∞ fun h : ℝ => (precedeTime (21 * (h * (1 - h)) - 1) 0).2 :=
    contDiff_const.sub ((hst.comp ((contDiff_const.mul hτ).sub contDiff_const)).mul contDiff_const)
  have he : ContDiff ℝ ∞ fun h : ℝ => Real.smoothTransition (2 * h - 1 / 2) :=
    hst.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have hsl := slide_stretch_spec.1.1.comp hw
  exact ((hsl.mul (contDiff_const.sub he)).prodMk
    ((hsl.mul he).prodMk (slide_stretch_spec.1.2.comp hw))).prodMk
      ((contDiff_const.mul hτ).sub contDiff_const)

/-- The place in the straightenings and the place on the way to the model. -/
def quarterSteps (q : ℝ × ℝ) : ℝ × ℝ :=
  ((1 - Real.smoothTransition (2 * q.2)) * (quarterAmounts q.1).2,
    Real.smoothTransition (2 * q.2 - 1))

/-- Once the model is approached the points are straightened. -/
theorem quarterSteps_spec (q : ℝ × ℝ) : (quarterSteps q).2 ∈ Icc (0 : ℝ) 1 ∧
    ((quarterSteps q).2 = 0 ∨ ∀ i, quarterStraight SA SB SC SD i (quarterSteps q).1 =
      ((quad SA.base SB.base SC.base SD.base i, 0), (0, -1))) := by
  refine ⟨⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩, ?_⟩
  rcases le_or_gt (2 * q.2) 1 with h | h
  · exact .inl (Real.smoothTransition.zero_of_nonpos (by linarith))
  · refine .inr fun i => (quarterStraight_spec SA SB SC SD).2.2.1 i _ (le_of_eq ?_)
    simp only [quarterSteps]
    rw [Real.smoothTransition.one_of_one_le h.le, sub_self, zero_mul]

/-- **The moving points of the four quarters** between the two straightenings, which are first
straightened and then moved to the model. -/
def quarterMoves (s : Fin ((k₁ + k₂) + (k₃ + k₄)) → ℝ) (hs : ∀ i, s i ≠ 0) :
    EndMoves ((k₁ + k₂) + (k₃ + k₄)) where
  point i q := quarterBlend (quarterAmounts q.1).1.1 (quarterAmounts q.1).1.2.1
    (quarterAmounts q.1).1.2.2 (quarterSteps q).2 q.1 (quarterSide i)
    (quarterStraight SA SB SC SD i (quarterSteps q).1).1
  frame i q := (1 - (quarterSteps q).2) •
      ((1 - (quarterAmounts q.1).1.1 / 2) * (1 - (quarterAmounts q.1).1.2.1 / 2) / 2 *
          (quarterStraight SA SB SC SD i (quarterSteps q).1).2.1,
        (1 + (quarterAmounts q.1).1.2.2) / 2 *
          (quarterStraight SA SB SC SD i (quarterSteps q).1).2.2) +
    (quarterSteps q).2 • (0, -1)
  speed i _ := s i
  point_contDiff i := by
    have hA : ContDiff ℝ ∞ fun q : ℝ × ℝ => quarterAmounts q.1 := contDiff_quarterAmounts.fst'
    have hst : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
    have hr : ContDiff ℝ ∞ fun q : ℝ × ℝ => (quarterSteps q).1 :=
      (contDiff_const.sub (hst.comp (contDiff_const.mul contDiff_snd))).mul hA.snd
    exact contDiff_quarterBlend hA.fst.fst hA.fst.snd.fst hA.fst.snd.snd
      (hst.comp ((contDiff_const.mul contDiff_snd).sub contDiff_const)) contDiff_fst
      (((quarterStraight_spec SA SB SC SD).1 i).1.comp hr) _
  frame_continuous i := by
    have hA : Continuous fun q : ℝ × ℝ => quarterAmounts q.1 :=
      contDiff_quarterAmounts.continuous.comp continuous_fst
    have hst : Continuous Real.smoothTransition := Real.smoothTransition.continuous
    have hf := ((quarterStraight_spec SA SB SC SD).1 i).2.comp
      (show Continuous fun q : ℝ × ℝ => (quarterSteps q).1 from
        (continuous_const.sub (hst.comp (continuous_const.mul continuous_snd))).mul hA.snd)
    have ht : Continuous fun q : ℝ × ℝ => (quarterSteps q).2 :=
      hst.comp ((continuous_const.mul continuous_snd).sub continuous_const)
    simp only [Function.comp_def] at hf
    fun_prop
  speed_continuous _ := continuous_const
  frame_ne i q := by
    obtain ⟨H, -, -⟩ := quarterAmounts_spec q.1
    obtain ⟨⟨t0, t1⟩, hl⟩ := quarterSteps_spec SA SB SC SD q
    have hμ : 0 < (1 - (quarterAmounts q.1).1.1 / 2) *
        (1 - (quarterAmounts q.1).1.2.1 / 2) / 2 :=
      div_pos (mul_pos (by linarith [H.mem_a.2]) (by linarith [H.mem_b.2])) two_pos
    have hν : 0 < (1 + (quarterAmounts q.1).1.2.2) / 2 := by linarith [H.mem_c.1]
    rcases hl with h | h
    · simpa [h, Prod.ext_iff, hμ.ne', hν.ne'] using
        ((quarterStraight_spec SA SB SC SD).2.1 i (quarterSteps q).1).2
    · rw [h i]
      simp only [ne_eq, Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul, Prod.fst_zero, Prod.snd_zero]
      rintro ⟨-, e⟩
      rcases t0.eq_or_lt with h' | h'
      · rw [← h'] at e; linarith
      · nlinarith [mul_nonneg (sub_nonneg.2 t1) hν.le]
  speed_ne i _ := hs i
  point_injective q i j e := by
    obtain ⟨H, -, -⟩ := quarterAmounts_spec q.1
    obtain ⟨ht, hl⟩ := quarterSteps_spec SA SB SC SD q
    obtain ⟨-, hS, -, hinj⟩ := quarterStraight_spec SA SB SC SD
    have hl' : ∀ i j, (quarterSteps q).2 = 0 ∨
        (quarterStraight SA SB SC SD i (quarterSteps q).1).1.2 = 0 ∧
          (quarterStraight SA SB SC SD j (quarterSteps q).1).1.2 = 0 :=
      fun i j => hl.imp_right fun h => ⟨by rw [h i], by rw [h j]⟩
    by_cases hij : quarterSide i = quarterSide j
    · refine hinj i j _ hij (quarterBlend_injective H ht (quarterSide i) (hl' i j) ?_)
      simp only at e
      rwa [← hij] at e
    · exact absurd e (quarterBlend_apart H ht hij (hS i _).1 (hS j _).1 (hl' i j))
  point_mem i q := quarterBlend_mem (quarterAmounts_spec q.1).1
    (quarterSteps_spec SA SB SC SD q).1 _ ((quarterStraight_spec SA SB SC SD).2.1 i _).1

/-- They are standard at the faces. -/
theorem isStandard_quarterMoves (s : Fin ((k₁ + k₂) + (k₃ + k₄)) → ℝ) (hs : ∀ i, s i ≠ 0) :
    (quarterMoves SA SB SC SD s hs).IsStandard := by
  have key : ∀ h, h = 0 ∨ h = 1 → ∀ i u,
      ((quarterMoves SA SB SC SD s hs).point i (h, u)).2 = 0 ∧
        (quarterMoves SA SB SC SD s hs).frame i (h, u) = (0, -1) := by
    intro h hh i u
    obtain ⟨-, -, hface⟩ := quarterAmounts_spec h
    obtain ⟨hc, hr⟩ := hface hh
    have hout : h ∉ Ioo (1 / 4 : ℝ) (3 / 4) := fun hm => by
      rcases hh with rfl | rfl <;> linarith [hm.1, hm.2]
    have hz := (quarterPath_spec h).2.2.2.2.2 hout
    have hS := (quarterStraight_spec SA SB SC SD).2.2.1 i (quarterSteps (h, u)).1
      (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 (Real.smoothTransition.le_one _)) hr)
    simp only [quarterMoves, hS, hc]
    refine ⟨?_, ?_⟩
    · rcases quarterSide i with ⟨u, w⟩
      cases u <;> cases w <;> simp [quarterBlend, quarterPoint, quarterModel, hz]
    · ext
      · simp
      · simp; ring
  exact fun i u => ⟨key 0 (.inl rfl) i u, key 1 (.inr rfl) i u⟩

/-! ### The class -/

/-- The slabs of a braiding between passive strands have the braiding between identities as
class. -/
theorem heq_wordClass_braidSlabs (l v w r : List Bool)
    (h : Autonomous.WordCat.IsPath (l ++ ((v ++ w) ++ r))
      (((RibbonCat.braidSlabs [] v w []).map (Autonomous.WordCat.Slab.addRight r)).map
        (Autonomous.WordCat.Slab.addLeft l)) (l ++ ((w ++ v) ++ r))) :
    FramedHom.stacking.wordClass _ h =
      FramedHom.tensor (FramedHom.strands l)
        (FramedHom.tensor (FT.braid true v w) (FramedHom.strands r)) := by
  have hp : Autonomous.WordCat.IsPath (v ++ w) (RibbonCat.braidSlabs [] v w []) (w ++ v) := by
    simpa using RibbonCat.isPath_braidSlabs [] v w []
  have hp' : Autonomous.WordCat.IsPath ((v ++ w) ++ r)
      ((RibbonCat.braidSlabs [] v w []).map (Autonomous.WordCat.Slab.addRight r))
      ((w ++ v) ++ r) := by
    simpa [RibbonCat.braidSlabs_map_addRight] using RibbonCat.isPath_braidSlabs [] v w r
  have hb : FramedHom.stacking.real (RibbonCat.ofWord _ hp) = FT.braid true v w := by
    rw [← FT.classFunctor_map_braiding_hom]
    rfl
  have e₁ := (congrArg FramedHom.stacking.real (RibbonCat.ofWord_map_addRight r hp hp')).trans
    (FramedHom.stacking.real_whiskerRight _ _)
  have e₂ := (congrArg FramedHom.stacking.real (RibbonCat.ofWord_map_addLeft l hp' h)).trans
    (FramedHom.stacking.real_whiskerLeft _ _)
  refine (FramedHom.stacking.real_ofWord _ h).symm.trans (e₂.trans ?_)
  rw [e₁, hb]
  rfl

/-- The cable of the lower right quarter passes the three others. -/
theorem isCablePass_quarterPath {L K M R : List (ℝ × Bool)}
    (sc : (L ++ M ++ R).Pairwise fun p q => p.1 < q.1) (sK : K.Pairwise fun p q => p.1 < q.1)
    (iL : ∀ o ∈ L, o.1 ∈ Ioo (0 : ℝ) (1 / 5)) (iK : ∀ o ∈ K, o.1 ∈ Ioo (1 / 5 : ℝ) (2 / 5))
    (iM : ∀ o ∈ M, o.1 ∈ Ioo (2 / 5 : ℝ) (3 / 5)) (iR : ∀ o ∈ R, o.1 ∈ Ioo (4 / 5 : ℝ) 1) :
    IsCablePass 1 1 (L ++ M ++ R) K quarterPath := by
  have cases_of : ∀ {o}, o ∈ L ++ M ++ R → o.1 ∈ Ioo (0 : ℝ) (1 / 5) ∨
      o.1 ∈ Ioo (2 / 5 : ℝ) (3 / 5) ∨ o.1 ∈ Ioo (4 / 5 : ℝ) 1 := fun ho => by
    rcases List.mem_append.1 ho with ho | ho
    · exact (List.mem_append.1 ho).imp (iL _) fun h => .inl (iM _ h)
    · exact .inr (.inr (iR _ ho))
  refine ⟨one_pos, one_pos, sc, fun o ho => ?_, sK, contDiff_quarterPath, fun z _ o ho => ?_,
    ?_, ?_, fun z _ x hx o ho e => ?_⟩
  · rcases cases_of ho with h | h | h <;> exact ⟨by linarith [h.1], by linarith [h.2]⟩
  · obtain ⟨-, -, q1, q2, -, -⟩ := quarterPath_spec z
    exact ⟨by linarith [q1.1, (iK o ho).1], by linarith [q1.2, (iK o ho).2], q2.1,
      by linarith [q2.2]⟩
  · exact (quarterPath_spec 0).2.2.2.2.2 fun h => by linarith [h.1]
  · exact (quarterPath_spec 1).2.2.2.2.2 fun h => by linarith [h.2]
  · obtain ⟨e0, e1, q1, -, d1, -⟩ := quarterPath_spec z
    have := iK o ho
    refine d1 ⟨?_, ?_⟩ <;> by_contra hz <;> rcases cases_of hx with h | h | h
    all_goals first
      | linarith [h.1, h.2, this.1, this.2, e0 (not_lt.1 hz)]
      | linarith [h.1, h.2, this.1, this.2, e1 (not_lt.1 hz)]

/-- The class of that cable. -/
theorem isClassOf_quarterPass {L K M R : List (ℝ × Bool)} {lw kw mw rw' : List Bool}
    (hq : IsCablePass 1 1 (L ++ M ++ R) K quarterPath) (sL : L.Pairwise fun p q => p.1 < q.1)
    (sM : M.Pairwise fun p q => p.1 < q.1) (sR : R.Pairwise fun p q => p.1 < q.1)
    (iL : ∀ o ∈ L, o.1 ∈ Ioo (0 : ℝ) (1 / 5)) (iK : ∀ o ∈ K, o.1 ∈ Ioo (1 / 5 : ℝ) (2 / 5))
    (iM : ∀ o ∈ M, o.1 ∈ Ioo (2 / 5 : ℝ) (3 / 5)) (iR : ∀ o ∈ R, o.1 ∈ Ioo (4 / 5 : ℝ) 1)
    (eL : L.map Prod.snd = lw) (eK : K.map Prod.snd = kw) (eM : M.map Prod.snd = mw)
    (eR : R.map Prod.snd = rw') {a b : List Bool} {f : FramedHom a b}
    (hf : f.IsClassOf (FramedTangleB.graphBraid hq.isCable.isGraphBraid (isGraphFraming_zero 1)
      (cableDirs (L ++ M ++ R) fun j => (K.get j).2))) :
    HEq f (FramedHom.tensor (FramedHom.strands lw)
      (FramedHom.tensor (FT.braid true kw mw) (FramedHom.strands rw'))) := by
  have sK := hq.cable_sorted
  set d := cableDirs (L ++ M ++ R) fun j => (K.get j).2
  set X := FramedTangleB.graphBraid hq.isCable.isGraphBraid (isGraphFraming_zero 1) d
  obtain ⟨q00, -, -, -, -, -⟩ := quarterPath_spec 0
  obtain ⟨-, q11, -, -, -, -⟩ := quarterPath_spec 1
  have hbot : X.botWord = L.map Prod.snd ++
      (K.map Prod.snd ++ (M.map Prod.snd ++ R.map Prod.snd)) := by
    refine (hq.isCable.botWord_tangle_of_list _ (l := L ++ K ++ M ++ R) ?_ fun x => ?_).trans
      (by simp)
    · refine List.pairwise_append.2 ⟨List.pairwise_append.2 ⟨List.pairwise_append.2 ⟨sL, sK,
        fun p hp q hq => by linarith [(iL p hp).1, (iL p hp).2, (iK q hq).1, (iK q hq).2]⟩, sM,
          fun p hp q hq => ?_⟩, sR,
        fun p hp q hq => ?_⟩
      · rcases List.mem_append.1 hp with hp | hp
        · linarith [(iL p hp).1, (iL p hp).2, (iM q hq).1, (iM q hq).2]
        · linarith [(iK p hp).1, (iK p hp).2, (iM q hq).1, (iM q hq).2]
      · rcases List.mem_append.1 hp with hp | hp
        · rcases List.mem_append.1 hp with hp | hp
          · linarith [(iL p hp).1, (iL p hp).2, (iR q hq).1, (iR q hq).2]
          · linarith [(iK p hp).1, (iK p hp).2, (iR q hq).1, (iR q hq).2]
        · linarith [(iM p hp).1, (iM p hp).2, (iR q hq).1, (iR q hq).2]
    · simp only [cablePaths, q00 (by norm_num), zero_add, List.mem_append,
        List.mem_iff_get (a := x) (l := K), eq_comm (a := x)]
      exact (or_congr or_right_comm Iff.rfl).trans or_right_comm
  have htop : X.topWord = L.map Prod.snd ++
      (M.map Prod.snd ++ (K.map Prod.snd ++ R.map Prod.snd)) := by
    refine (hq.isCable.topWord_tangle_of_list _
      (l := L ++ M ++ (K.map fun o => (2 / 5 + o.1, o.2)) ++ R) ?_ fun x => ?_).trans
        (by simp [List.map_map, comp_def])
    · refine List.pairwise_append.2 ⟨List.pairwise_append.2 ⟨List.pairwise_append.2 ⟨sL, sM,
        fun p hp q hq => by linarith [(iL p hp).1, (iL p hp).2, (iM q hq).1, (iM q hq).2]⟩,
        sK.map _ fun p q h => by simp only; linarith, fun p hp q hq => ?_⟩, sR,
        fun p hp q hq => ?_⟩
      · obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hq
        rcases List.mem_append.1 hp with hp | hp
        · linarith [(iL p hp).1, (iL p hp).2, (iK o ho).1, (iK o ho).2]
        · linarith [(iM p hp).1, (iM p hp).2, (iK o ho).1, (iK o ho).2]
      · rcases List.mem_append.1 hp with hp | hp
        · rcases List.mem_append.1 hp with hp | hp
          · linarith [(iL p hp).1, (iL p hp).2, (iR q hq).1, (iR q hq).2]
          · linarith [(iM p hp).1, (iM p hp).2, (iR q hq).1, (iR q hq).2]
        · obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hp
          linarith [(iK o ho).1, (iK o ho).2, (iR q hq).1, (iR q hq).2]
    · simp only [cablePaths, q11 (by norm_num), List.mem_append, List.mem_map,
        List.exists_mem_iff_get, eq_comm (a := x)]
      exact or_right_comm
  have hX := FramedHom.stacking.isClassOf_braidSlabs (L := L) (B := M) (R := R) (K := K)
    (FramedTangleB.graphBraid_isBlackboard hq.isCable.isGraphBraid d) hq
    (fun p => hq.mem_carrier_tangle d)
    (by rw [q00 (by norm_num)]
        exact q11 (by norm_num) ▸ (by norm_num : (0 : ℝ) < 2 / 5))
    (fun x hx o ho => by rw [q00 (by norm_num)]; linarith
      [(iL x hx).1, (iL x hx).2, (iK o ho).1, (iK o ho).2])
    (fun x hx o ho => by
      rw [q00 (by norm_num)]
      refine ⟨by linarith [(iM x hx).1, (iM x hx).2, (iK o ho).1, (iK o ho).2], ?_⟩
      show x.1 < (quarterPath 1).1 + o.1
      linarith [q11 (by norm_num), (iM x hx).1, (iM x hx).2, (iK o ho).1, (iK o ho).2])
    (fun x hx o ho => by
      show (quarterPath 1).1 + o.1 < x.1
      linarith [q11 (by norm_num), (iR x hx).1, (iR x hx).2, (iK o ho).1, (iK o ho).2]) hbot htop
  have hslabs : RibbonCat.braidSlabs lw kw mw rw' =
      ((RibbonCat.braidSlabs [] kw mw []).map
        (Autonomous.WordCat.Slab.addRight rw')).map
          (Autonomous.WordCat.Slab.addLeft lw) := by
    rw [RibbonCat.braidSlabs_map_addRight, RibbonCat.braidSlabs_map_addLeft]
    simp
  have hpath : Autonomous.WordCat.IsPath (lw ++ ((kw ++ mw) ++ rw'))
      (((RibbonCat.braidSlabs [] kw mw []).map
        (Autonomous.WordCat.Slab.addRight rw')).map
          (Autonomous.WordCat.Slab.addLeft lw))
      (lw ++ ((mw ++ kw) ++ rw')) := by
    rw [← hslabs]
    simpa using RibbonCat.isPath_braidSlabs lw kw mw rw'
  obtain ⟨hd, -⟩ := id hf
  obtain rfl : a = lw ++ ((kw ++ mw) ++ rw') :=
    hd.1.symm.trans (hbot.trans (by simp [eL, eK, eM, eR]))
  obtain rfl : b = lw ++ ((mw ++ kw) ++ rw') :=
    hd.2.symm.trans (htop.trans (by simp [eL, eK, eM, eR]))
  refine heq_of_eq ((hf.eq ?_).trans (heq_wordClass_braidSlabs _ _ _ _ hpath))
  exact FramedHom.stacking.isClassOf_wordClass_cast _ _ (by rw [eL, eK, eM, eR]; exact hslabs)
    (by simp [eL, eK, eM, eR]) (by simp [eL, eK, eM, eR]) hX

/-- **The model.**  The class of the last moving points is the middle crossing. -/
theorem heq_quarterMoves (s : Fin ((k₁ + k₂) + (k₃ + k₄)) → ℝ) (hs : ∀ i, s i ≠ 0)
    (hsign : ∀ i, decide (s i < 0) =
      decide (quad A.speed B.speed C.speed D.speed i < 0))
    {a b : List Bool} {f : FramedHom a b} (hf : (quarterMoves SA SB SC SD s hs).HasClass 1 f) :
    HEq f (FramedHom.tensor (FramedHom.strands SA.word)
      (FramedHom.tensor (FT.braid true SB.word SC.word) (FramedHom.strands SD.word))) := by
  set L := (linePairs SA.base A.speed).map fun p => (p.1 / 5, p.2) with hL
  set K := (linePairs SB.base B.speed).map fun p => (1 / 5 + p.1 / 5, p.2) with hK
  set M := (linePairs SC.base C.speed).map fun p => (2 / 5 + p.1 / 5, p.2) with hM
  set R := (linePairs SD.base D.speed).map fun p => (4 / 5 + p.1 / 5, p.2) with hR
  have sorted : ∀ {k : ℕ} {P : PointConfig k} (S : Straightening P) (d : ℝ)
      (g : ℝ × Bool → ℝ × Bool),
      (∀ p, g p = (d + p.1 / 5, p.2)) →
      ((linePairs S.base P.speed).map g).Pairwise (fun p q => p.1 < q.1) ∧
        ∀ o, o ∈ (linePairs S.base P.speed).map g ↔
          ∃ i, o = (d + S.base i / 5, decide (P.speed i < 0)) := fun S d g hg => by
    refine ⟨(pairwise_linePairs S.base_injective.1).map _ fun p q h => by
      rw [hg, hg]; simp only; linarith, fun o => ⟨fun ho => ?_, fun ⟨i, hi⟩ => ?_⟩⟩
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ho
      obtain ⟨i, rfl⟩ := mem_linePairs.1 hp
      exact ⟨i, hg _⟩
    · exact List.mem_map.2 ⟨_, mem_linePairs.2 ⟨i, rfl⟩, by rw [hg, hi]⟩
  obtain ⟨sL, mL⟩ := sorted SA 0 _ (fun p => by rw [zero_add] : ∀ p : ℝ × Bool,
    (fun p : ℝ × Bool => (p.1 / 5, p.2)) p = (0 + p.1 / 5, p.2))
  obtain ⟨sK, mK⟩ := sorted SB (1 / 5) (fun p => (1 / 5 + p.1 / 5, p.2)) fun _ => rfl
  obtain ⟨sM, mM⟩ := sorted SC (2 / 5) (fun p => (2 / 5 + p.1 / 5, p.2)) fun _ => rfl
  obtain ⟨sR, mR⟩ := sorted SD (4 / 5) (fun p => (4 / 5 + p.1 / 5, p.2)) fun _ => rfl
  rw [← hL] at sL mL
  rw [← hK] at sK mK
  rw [← hM] at sM mM
  rw [← hR] at sR mR
  have bd : ∀ {k : ℕ} {P : PointConfig k} (S : Straightening P) (d e : ℝ) {o : ℝ × Bool},
      e = d + 1 / 5 → (∃ i, o = (d + S.base i / 5, decide (P.speed i < 0))) → o.1 ∈ Ioo d e := by
    rintro k P S d e o rfl ⟨i, rfl⟩
    exact ⟨by linarith [(S.base_injective.2 i).1], by linarith [(S.base_injective.2 i).2]⟩
  have iL := fun o ho => bd SA 0 (1 / 5) (zero_add _).symm ((mL o).1 ho)
  have iK := fun o ho => bd SB (1 / 5) (2 / 5) (by norm_num) ((mK o).1 ho)
  have iM := fun o ho => bd SC (2 / 5) (3 / 5) (by norm_num) ((mM o).1 ho)
  have iR := fun o ho => bd SD (4 / 5) 1 (by norm_num) ((mR o).1 ho)
  -- the cable in front of the three resting quarters
  have sc : (L ++ M ++ R).Pairwise fun p q => p.1 < q.1 :=
    List.pairwise_append.2 ⟨List.pairwise_append.2 ⟨sL, sM, fun p hp q hq => by
      linarith [(iL p hp).1, (iL p hp).2, (iM q hq).1, (iM q hq).2]⟩, sR, fun p hp q hq => by
      rcases List.mem_append.1 hp with hp | hp
      · linarith [(iL p hp).1, (iL p hp).2, (iR q hq).1, (iR q hq).2]
      · linarith [(iM p hp).1, (iM p hp).2, (iR q hq).1, (iR q hq).2]⟩
  have hq := isCablePass_quarterPath sc sK iL iK iM iR
  set d := cableDirs (L ++ M ++ R) fun j => (K.get j).2
  set X := FramedTangleB.graphBraid hq.isCable.isGraphBraid (isGraphFraming_zero 1) d
  -- the last moving points
  have hlast : ∀ i z, (quarterMoves SA SB SC SD s hs).point i (z, 1) =
        quarterModel z (quarterSide i) (quad SA.base SB.base SC.base SD.base i) ∧
      (quarterMoves SA SB SC SD s hs).frame i (z, 1) = (0, -1) := by
    intro i z
    have hst : Real.smoothTransition (2 * 1) = 1 ∧ Real.smoothTransition (2 * 1 - 1) = 1 :=
      ⟨Real.smoothTransition.one_of_one_le (by norm_num),
        Real.smoothTransition.one_of_one_le (by norm_num)⟩
    have hS := (quarterStraight_spec SA SB SC SD).2.2.1 i (quarterSteps (z, 1)).1
      (le_of_eq (by simp only [quarterSteps]; rw [hst.1, sub_self, zero_mul]))
    have ht : (quarterSteps (z, 1)).2 = 1 := hst.2
    simp [quarterMoves, quarterBlend, hS, ht]
  have hkey : ∀ k, ∃ i, (∀ z, (quarterMoves SA SB SC SD s hs).point i (z, 1) =
      cableStrands (L ++ M ++ R) (cablePaths K quarterPath) k z) ∧ d k = decide (s i < 0) := by
    intro k
    induction k using Fin.addCases with
    | left j =>
      obtain ⟨i, hi⟩ := (mK _).1 (List.get_mem K j)
      refine ⟨Fin.castAdd _ (Fin.natAdd _ i), fun z => ?_, ?_⟩
      · rw [cableStrands_castAdd, (hlast _ z).1]
        simp only [quarterSide, quad_apply, quarterModel, cablePaths, hi, cond_true, cond_false]
      · simp only [d, cableDirs_castAdd, hi, hsign, quad_apply]
    | right j =>
      have hj := List.get_mem (L ++ M ++ R) j
      rcases List.mem_append.1 hj with hj | hj
      · rcases List.mem_append.1 hj with hj | hj
        · obtain ⟨i, hi⟩ := (mL _).1 hj
          refine ⟨Fin.castAdd _ (Fin.castAdd _ i), fun z => ?_, ?_⟩
          · rw [cableStrands_natAdd, (hlast _ z).1]
            simp only [quarterSide, quad_apply, quarterModel, hi, cond_false, zero_add]
          · simp only [d, cableDirs_natAdd, hi, hsign, quad_apply]
        · obtain ⟨i, hi⟩ := (mM _).1 hj
          refine ⟨Fin.natAdd _ (Fin.castAdd _ i), fun z => ?_, ?_⟩
          · rw [cableStrands_natAdd, (hlast _ z).1]
            simp only [quarterSide, quad_apply, quarterModel, hi, cond_true, cond_false]
          · simp only [d, cableDirs_natAdd, hi, hsign, quad_apply]
      · obtain ⟨i, hi⟩ := (mR _).1 hj
        refine ⟨Fin.natAdd _ (Fin.natAdd _ i), fun z => ?_, ?_⟩
        · rw [cableStrands_natAdd, (hlast _ z).1]
          simp only [quarterSide, quad_apply, quarterModel, hi, cond_true]
        · simp only [d, cableDirs_natAdd, hi, hsign, quad_apply]
  choose e he hde using hkey
  have hsurj : Surjective e := by
    have get : ∀ {o}, o ∈ L ++ M ++ R → ∃ j, (L ++ M ++ R).get j = o := fun ho =>
      List.mem_iff_get.1 ho
    have inj := fun i j => (quarterMoves SA SB SC SD s hs).point_injective (0, 1) (a₁ := i)
      (a₂ := j)
    refine forall_quad (fun i => ?_) (fun i => ?_) (fun i => ?_) fun i => ?_
    · obtain ⟨j, hj⟩ := get (List.mem_append_left _ (List.mem_append_left _ ((mL _).2 ⟨i, rfl⟩)))
      refine ⟨Fin.natAdd _ j, inj _ _ ?_⟩
      simp only
      rw [he, cableStrands_natAdd, (hlast _ _).1, hj]
      simp [quarterSide, quad_apply, quarterModel]
    · obtain ⟨j, hj⟩ := List.mem_iff_get.1 ((mK _).2 ⟨i, rfl⟩)
      refine ⟨Fin.castAdd _ j, inj _ _ ?_⟩
      simp only
      rw [he, cableStrands_castAdd, (hlast _ _).1, cablePaths, hj]
      simp [quarterSide, quad_apply, quarterModel]
    · obtain ⟨j, hj⟩ := get (List.mem_append_left _ (List.mem_append_right _ ((mM _).2 ⟨i, rfl⟩)))
      refine ⟨Fin.natAdd _ j, inj _ _ ?_⟩
      simp only
      rw [he, cableStrands_natAdd, (hlast _ _).1, hj]
      simp [quarterSide, quad_apply, quarterModel]
    · obtain ⟨j, hj⟩ := get (List.mem_append_right _ ((mR _).2 ⟨i, rfl⟩))
      refine ⟨Fin.natAdd _ j, inj _ _ ?_⟩
      simp only
      rw [he, cableStrands_natAdd, (hlast _ _).1, hj]
      simp [quarterSide, quad_apply, quarterModel]
  have hfX : f.IsClassOf X := hf.isClassOf_graphBraid (isStandard_quarterMoves SA SB SC SD s hs)
    hq.isCable.isGraphBraid (isGraphFraming_zero 1) d e hsurj (fun k z => he k z)
    (fun k z _ => ⟨1, one_pos, by rw [(hlast _ z).2]; simp⟩) fun k => hde k
  -- its class in the stacking
  have word_eq : ∀ {k : ℕ} {P : PointConfig k} (S : Straightening P),
      S.word = lineWord S.base P.speed := fun S => by
    rw [lineWord, linePairs, List.map_map]
    rfl
  have eL : L.map Prod.snd = SA.word := by
    rw [hL, List.map_map, word_eq SA]; rfl
  have eK : K.map Prod.snd = SB.word := by
    rw [hK, List.map_map, word_eq SB]; rfl
  have eM : M.map Prod.snd = SC.word := by
    rw [hM, List.map_map, word_eq SC]; rfl
  have eR : R.map Prod.snd = SD.word := by
    rw [hR, List.map_map, word_eq SD]; rfl
  exact isClassOf_quarterPass hq sL sM sR iL iK iM iR eL eK eM eR hfX

/-- The four blocks of indices, with the two middle ones exchanged. -/
def quarterSwap : Fin ((k₁ + k₂) + (k₃ + k₄)) → Fin ((k₁ + k₃) + (k₂ + k₄)) :=
  quad (fun i => Fin.castAdd _ (Fin.castAdd _ i)) (fun i => Fin.natAdd _ (Fin.castAdd _ i))
    (fun i => Fin.castAdd _ (Fin.natAdd _ i)) fun i => Fin.natAdd _ (Fin.natAdd _ i)

/-- It is onto. -/
theorem surjective_quarterSwap : Surjective
    (quarterSwap (k₁ := k₁) (k₂ := k₂) (k₃ := k₃) (k₄ := k₄)) :=
  forall_quad (fun i => ⟨Fin.castAdd _ (Fin.castAdd _ i), by simp [quarterSwap, quad_apply]⟩)
    (fun i => ⟨Fin.natAdd _ (Fin.castAdd _ i), by simp [quarterSwap, quad_apply]⟩)
    (fun i => ⟨Fin.castAdd _ (Fin.natAdd _ i), by simp [quarterSwap, quad_apply]⟩)
    fun i => ⟨Fin.natAdd _ (Fin.natAdd _ i), by simp [quarterSwap, quad_apply]⟩

/-- The middle crossing of four words is the braiding between identities. -/
theorem heq_tensorμ_braid (v₁ v₂ v₃ v₄ : FT) :
    HEq (tensorμ v₁ v₂ v₃ v₄)
      (FramedHom.tensor (FramedHom.strands v₁)
        (FramedHom.tensor (FT.braid true v₂ v₃) (FramedHom.strands v₄))) := by
  have hα : ∀ u v w : FT,
      (α_ u v w).hom = eqToHom (show (u ⊗ v) ⊗ w = u ⊗ (v ⊗ w) from List.append_assoc u v w) ∧
        (α_ u v w).inv =
          eqToHom (show u ⊗ (v ⊗ w) = (u ⊗ v) ⊗ w from (List.append_assoc u v w).symm) :=
    fun _ _ _ => ⟨rfl, rfl⟩
  simp only [tensorμ, (hα _ _ _).1, (hα _ _ _).2, MonoidalCategory.whiskerLeft_eqToHom,
    eqToHom_trans]
  refine (eqToHom_comp_heq _ _).trans ((eqToHom_comp_heq _ _).trans
    ((comp_eqToHom_heq _ _).trans ?_))
  rfl

/-- **Interchanging.**  Vertical lines over a stack of two juxtapositions, read between its
straightening and that of the juxtaposition of the two stacks, have the middle crossing as
class. -/
theorem IsEndsClass.heq_tensorμ {c : ℝ} (hc : 0 < c) {M : Set (EuclideanThree × ℝ)}
    {v ν : EuclideanThree × ℝ → EuclideanThree} {u : ℝ}
    {f : FramedHom (((SA.juxtapose SB).rescale hc).stack ((SC.juxtapose SD).rescale hc)).word
      (((SA.stack SC).juxtapose (SB.stack SD)).rescale hc).word}
    (hf : IsEndsClass M v ν (((SA.juxtapose SB).rescale hc).stack ((SC.juxtapose SD).rescale hc))
      (((SA.stack SC).juxtapose (SB.stack SD)).rescale hc) u f)
    (hP : (((A.juxtapose B).rescale hc).stack ((C.juxtapose D).rescale hc)).IsAlong
      (Ioo (-1) 2) M v ν) :
    HEq f (tensorμ (C := FT) SA.word SB.word SC.word SD.word) := by
  set R₁ := ((A.juxtapose B).rescale hc).stack ((C.juxtapose D).rescale hc) with hR₁
  set R₂ := ((A.stack C).juxtapose (B.stack D)).rescale hc with hR₂
  have hst : IsStill M v ν := by
    have hmem : ∀ x w w', (x, w) ∈ M → (x, w') ∈ M ∧ v (x, w') = v (x, w) ∧
        ν (x, w') = ν (x, w) := fun x w w' h => by
      have hx : height x ∈ Ioo (-1 : ℝ) 2 := hf.1.family.mem_range _ h
      obtain ⟨i, hi⟩ := (hP.1 _ hx).1 h
      have h' := (hP.1 (x, w') hx).2 ⟨i, hi⟩
      obtain ⟨p, q⟩ := hP.2 _ h hx i hi
      obtain ⟨p', q'⟩ := hP.2 _ h' hx i hi
      exact ⟨h', p'.trans p.symm, q'.trans q.symm⟩
    exact ⟨fun x w w' => ⟨fun h => (hmem x w w' h).1, fun h => (hmem x w' w h).1⟩,
      fun x w w' h => (hmem x w w' h).2.1.symm, fun x w w' h => (hmem x w w' h).2.2.symm⟩
  let τ : ℝ × ℝ → ℝ := fun q => 21 * (q.1 * (1 - q.1)) - 1
  have hτ : ContDiff ℝ ∞ τ := by fun_prop
  have hmid : ∀ h ∈ Ioo (1 / 9 : ℝ) (8 / 9), ∀ w, 1 ≤ τ (h, w) := fun h hh w => by
    simp only [τ]
    nlinarith [mul_pos (sub_pos.2 hh.1) (sub_pos.2 hh.2)]
  have hb : IsBottomFn τ :=
    ⟨fun h hh => hmid h ⟨hh.1, by linarith [hh.2]⟩, fun w => by norm_num [τ]⟩
  have ht : IsTopFn τ :=
    ⟨fun h hh => hmid h ⟨by linarith [hh.1], hh.2⟩, fun w => by norm_num [τ]⟩
  have h0 := hf.change_collars hst hτ hb hτ ht (u' := 0)
  have hC := hf.1.isCollared hτ hb hτ ht (((SA.juxtapose SB).rescale hc).stack
    ((SC.juxtapose SD).rescale hc)) (((SA.stack SC).juxtapose (SB.stack SD)).rescale hc)
  have hz : (stackScale 0).1 = 1 ∧ (stackScale 0).2 = 1 / 2 ∧ slideAmount 0 = 0 ∧
      stretchAmount 0 = 0 := by
    have h1 : slideAmount 0 = 0 := Real.smoothTransition.zero_of_nonpos (by norm_num)
    have h2 : stretchAmount 0 = 0 := Real.smoothTransition.zero_of_nonpos (by norm_num)
    simp [stackScale, h1, h2]
  have hswap : ∀ i, R₂.speed (quarterSwap i) = R₁.speed i := by
    refine forall_quad ?_ ?_ ?_ ?_ <;> intro i <;>
      simp [hR₁, hR₂, quarterSwap, quad_apply, PointConfig.stack, PointConfig.juxtapose,
        PointConfig.rescale, stackMoves, hz] <;> ring
  set Γ := quarterMoves SA SB SC SD R₁.speed R₁.speed_ne
  have hstart : ∀ z, quarterSteps (z, 0) = ((quarterAmounts z).2, 0) := fun z => by
    simp [quarterSteps, Real.smoothTransition.zero_of_nonpos]
  have hside : ∀ z, (z < 1 / 4 → (quarterAmounts z).1 =
        (slideAmount (precedeTime (τ (z, 0)) 0).2, 0,
          stretchAmount (precedeTime (τ (z, 0)) 0).2)) ∧
      (z > 3 / 4 → (quarterAmounts z).1 =
        (0, slideAmount (precedeTime (τ (z, 0)) 0).2,
          stretchAmount (precedeTime (τ (z, 0)) 0).2)) := fun z => by
    refine ⟨fun hz' => ?_, fun hz' => ?_⟩
    · simp only [quarterAmounts, τ]
      rw [Real.smoothTransition.zero_of_nonpos (show 2 * z - 1 / 2 ≤ 0 by linarith), sub_zero,
        mul_one, mul_zero]
    · simp only [quarterAmounts, τ]
      rw [Real.smoothTransition.one_of_one_le (show 1 ≤ 2 * z - 1 / 2 by linarith), sub_self,
        mul_one, mul_zero]
  have hΓ : Γ.HasClass 0 f := by
    refine hC.hasClass_of_agree hP h0 (Γ := Γ) (e₀ := id) surjective_id surjective_quarterSwap
      ?_ ?_ ?_ (fun i => ?_) (fun i => ?_) fun _ => rfl
    · intro i z hz'
      revert i
      have hr : (quarterAmounts z).2 = (precedeTime (τ (z, 0)) 0).1 := rfl
      refine forall_quad ?_ ?_ ?_ ?_ <;> intro i <;>
        simp [Γ, quarterMoves, quarterBlend, quarterPoint, quarterSide, quarterStraight,
          quad_apply, hstart, (hside z).1 hz', hr, EndMoves.comap,
          Straightening.moves_stack, Straightening.rescale, Straightening.juxtapose,
          EndMoves.juxtapose, BlockMove.apply, lowerBlock, upperBlock, stackScale, halfPoint] <;>
        and_intros <;> ring
    · intro i z hz'
      revert i
      have hr : (quarterAmounts z).2 = (precedeTime (τ (z, 0)) 0).1 := rfl
      refine forall_quad ?_ ?_ ?_ ?_ <;> intro i <;>
        simp [Γ, quarterMoves, quarterBlend, quarterPoint, quarterSide, quarterStraight,
          quad_apply, quarterSwap, hstart, (hside z).2 hz', hr, EndMoves.comap,
          Straightening.moves_stack, Straightening.rescale, Straightening.juxtapose,
          EndMoves.juxtapose, BlockMove.apply, lowerBlock, upperBlock, stackScale, halfPoint] <;>
        and_intros <;> ring
    · intro i z hz'
      revert i
      obtain ⟨h000, h3⟩ := (quarterAmounts_spec z).2.1 hz'
      refine forall_quad ?_ ?_ ?_ ?_ <;> intro i <;>
        simp [Γ, quarterMoves, quarterBlend, quarterPoint, quarterSide, quarterStraight,
          quad_apply, hstart, h000, hR₁, PointConfig.stack, PointConfig.rescale,
          PointConfig.juxtapose, stackMoves, BlockMove.apply, lowerBlock, upperBlock, halfPoint,
          hz, (Straightening.fixed _ _ _ (0 : ℝ) (show (1 : ℝ) ≤ (quarterAmounts z).2 by
            linarith))] <;>
        and_intros <;> ring
    · exact ((((SA.juxtapose SB).rescale hc).stack ((SC.juxtapose SD).rescale hc)).speed_eq i
        0).symm
    · exact (((((SA.stack SC).juxtapose (SB.stack SD)).rescale hc).speed_eq _ 0).trans
        (hswap i)).symm
  have h1 := hΓ.of_family (isStandard_quarterMoves SA SB SC SD _ R₁.speed_ne)
  refine (heq_quarterMoves SA SB SC SD _ R₁.speed_ne (fun i => ?_) h1).trans
    (heq_tensorμ_braid _ _ _ _).symm
  revert i
  refine forall_quad ?_ ?_ ?_ ?_ <;> intro i <;>
    simp [hR₁, PointConfig.stack, PointConfig.juxtapose, PointConfig.rescale, stackMoves, hz,
      quad_apply, mul_neg_iff, hc, hc.not_gt]

end HigherFusion.Ribbon
