import Canon.FoamCategories.Webster.Proofs.CupFirst.Colours

/-!
# The red dots of the box and of the strands beside it

A red dot in the box or on another strand is, juxtaposed, the red dot of its colour in the longer
row. So juxtaposition takes red dots to red dots.

## Main statements

* `FloerLinks.Webster.CupFirst.boxJoin_mem_redIdeal`: juxtaposition respects red dots.
-/

noncomputable section

namespace FloerLinks.Webster.CupFirst

universe u v

open Canon Canon.Stendhal FloerLinks.Webster.Stendhal
open FloerLinks.Webster.RedKLR
open FoamCat.Webster (gapSkip)
open scoped TensorProduct Classical

attribute [local instance high] instBEqOfDecidableEq

variable {I : Type u} {k : Type v} [Field k] {D : Canon.CartanDatum I}
  {P : Canon.KLRParameters D k}

/-- A red dot at a colour sequence. -/
theorem redDot_mul_e {n : ℕ} {lam : Fin n → I → ℕ} {μ : I →₀ ℕ}
    (c : ℕ) (s : Canon.KLR.Seq (redContent μ n)) :
    redDot P lam μ c * Canon.KLR.e (extParams P lam) s =
      Canon.KLR.x (extParams P lam) _ (s.1.idxOf (Sum.inr c)) * Canon.KLR.e (extParams P lam) s
        := by
  rw [redDot, Finset.sum_mul, Finset.sum_eq_single s]
  · rw [mul_assoc, Canon.KLR.e_mul_self]
  · exact fun t _ h => by rw [mul_assoc, Canon.KLR.e_mul_of_ne _ h, mul_zero]
  · simp

/-- A renamed colour is at the place of its label. -/
theorem idxOf_map_strandColour (f : ℕ ↪ ℕ) (L : List (I ⊕ ℕ)) (c : ℕ) :
    (L.map (strandColour I f)).idxOf (Sum.inr (f c)) = L.idxOf (Sum.inr c) := by
  induction L with
  | nil => rfl
  | cons d L ih =>
    rw [List.map_cons, ← strandColour_inr (I := I) f c]
    by_cases h : d = Sum.inr c
    · simp [h]
    · rw [List.idxOf_cons_ne _ ((strandColour I f).injective.ne h), List.idxOf_cons_ne _ h,
        strandColour_inr, ih]

/-- The colours of a row. -/
theorem mem_inr_iff {n : ℕ} {μ : I →₀ ℕ} (s : Canon.KLR.Seq (redContent μ n)) (c : ℕ) :
    Sum.inr c ∈ s.1 ↔ c < n := by
  rw [← Multiset.mem_coe, s.2, toMultiset_redContent]
  simp

variable {l : ℕ} {Lam : Fin (l + 2) → I → ℕ} {j : Fin (l + 1)} {μ g : I →₀ ℕ}

/-- A red dot of the box. -/
theorem boxJoin_redDot_left {c : ℕ} (hc : c < 2) (a : Canon.KLR.Seq (redContent g 2))
    (b : Canon.KLR.Seq (redContent μ l)) :
    boxJoin j Lam P μ g
        ((redDot P (boxLabels Lam j) g c * Canon.KLR.e _ a) ⊗ₜ Canon.KLR.e _ b) =
      redDot P Lam (μ + g) (boxColour j c) *
        boxJoin j Lam P μ g (Canon.KLR.e _ a ⊗ₜ Canon.KLR.e _ b) := by
  have hmem : Sum.inr (boxColour j c) ∈ a.1.map (strandColour I (boxColour j)) :=
    List.mem_map.2 ⟨_, (mem_inr_iff a c).2 hc, rfl⟩
  have hlt := List.idxOf_lt_length_of_mem hmem
  rw [idxOf_map_strandColour, ← Canon.KLR.seqEquiv_val (strandColour I (boxColour j)) rfl a,
    Canon.KLR.Seq.length_eq] at hlt
  rw [redDot_mul_e, boxJoin_tmul, boxJoin_tmul, map_mul, embedIso_x,
    Canon.KLR.juxtapose_x_mul _ hlt, map_mul, Canon.KLR.weightCast_x, embedIso_e, embedIso_e,
    Canon.KLR.juxtapose_e, Canon.KLR.weightCast_e, redDot_mul_e]
  refine congrArg (fun q => Canon.KLR.x (extParams P Lam) _ q * _) ?_
  show _ = (a.1.map (strandColour I (boxColour j)) ++ _).idxOf _
  rw [List.idxOf_append_of_mem hmem, idxOf_map_strandColour]

/-- A red dot beside the box. -/
theorem boxJoin_redDot_right (c : ℕ) (a : Canon.KLR.Seq (redContent g 2))
    (b : Canon.KLR.Seq (redContent μ l)) :
    boxJoin j Lam P μ g
        (Canon.KLR.e _ a ⊗ₜ (redDot P (Lam ∘ gapSkip j) μ c * Canon.KLR.e _ b)) =
      redDot P Lam (μ + g) (restColour j c) *
        boxJoin j Lam P μ g (Canon.KLR.e _ a ⊗ₜ Canon.KLR.e _ b) := by
  have hmem : Sum.inr (restColour j c) ∉ a.1.map (strandColour I (boxColour j)) := fun h => by
    obtain ⟨d, hd, hdc⟩ := List.mem_map.1 h
    rcases d with i | d
    · simp at hdc
    · have hd2 := (mem_inr_iff a d).1 hd
      rw [strandColour_inr, Sum.inr.injEq, show boxColour j d = (j : ℕ) + d from if_pos hd2,
        show restColour j c = if c < j then c else c + 2 from rfl] at hdc
      split_ifs at hdc <;> omega
  rw [redDot_mul_e, boxJoin_tmul, boxJoin_tmul, map_mul, embedIso_x,
    Canon.KLR.juxtapose_mul_x, map_mul, Canon.KLR.weightCast_x, embedIso_e, embedIso_e,
    Canon.KLR.juxtapose_e, Canon.KLR.weightCast_e, redDot_mul_e]
  refine congrArg (fun q => Canon.KLR.x (extParams P Lam) _ q * _) ?_
  show _ = (a.1.map (strandColour I (boxColour j)) ++
    b.1.map (strandColour I (restColour j))).idxOf _
  rw [List.idxOf_append_of_notMem hmem, idxOf_map_strandColour,
    ← Canon.KLR.seqEquiv_val (strandColour I (boxColour j)) rfl a, Canon.KLR.Seq.length_eq]

/-- Red dots in either part go to red dots. -/
theorem boxJoin_mem_redIdeal {x : RedAlgebra P (boxLabels Lam j) g}
    {y : RedAlgebra P (Lam ∘ gapSkip j) μ}
    (h : x ∈ redIdeal P (boxLabels Lam j) g ∨ y ∈ redIdeal P (Lam ∘ gapSkip j) μ) :
    boxJoin j Lam P μ g (x ⊗ₜ y) ∈ redIdeal P Lam (μ + g) := by
  rcases h with h | h
  · induction h using Submodule.span_induction generalizing y with
    | mem x hx =>
      obtain ⟨c, rfl⟩ := hx
      beta_reduce
      rw [← mul_one (redDot P (boxLabels Lam j) g c), ← one_mul y, boxJoin_mul_tmul]
      refine Ideal.mul_mem_right _ _ ?_
      rw [← mul_one (redDot P (boxLabels Lam j) g c),
        ← Canon.KLR.sum_e (extParams P (boxLabels Lam j)), Finset.mul_sum,
        ← Canon.KLR.sum_e (extParams P (Lam ∘ gapSkip j)), TensorProduct.sum_tmul, map_sum]
      refine sum_mem fun a _ => ?_
      rw [TensorProduct.tmul_sum, map_sum]
      refine sum_mem fun b _ => ?_
      rw [boxJoin_redDot_left c.isLt]
      refine Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨⟨_, ?_⟩, rfl⟩)
      show boxColour j c < l + 2
      have := j.isLt
      have := c.isLt
      rw [show boxColour j c = (j : ℕ) + c from if_pos c.isLt]
      omega
    | zero => simp
    | add a b _ _ ha hb => rw [TensorProduct.add_tmul, map_add]; exact add_mem ha hb
    | smul a x _ hx =>
      rw [smul_eq_mul, ← one_mul y, boxJoin_mul_tmul]
      exact Ideal.mul_mem_left _ _ hx
  · induction h using Submodule.span_induction generalizing x with
    | mem y hy =>
      obtain ⟨c, rfl⟩ := hy
      beta_reduce
      rw [← mul_one x, ← mul_one (redDot P (Lam ∘ gapSkip j) μ c),
        ← Canon.KLR.sum_e (extParams P (Lam ∘ gapSkip j)), Finset.mul_sum, TensorProduct.tmul_sum,
        map_sum]
      refine sum_mem fun b _ => ?_
      rw [← Canon.KLR.sum_e (extParams P (boxLabels Lam j)), Finset.mul_sum, TensorProduct.sum_tmul,
        map_sum]
      refine sum_mem fun a _ => ?_
      rw [← one_mul (redDot P (Lam ∘ gapSkip j) μ c * _), boxJoin_mul_tmul, boxJoin_redDot_right]
      refine Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨⟨_, ?_⟩, rfl⟩))
      show (if (c : ℕ) < j then (c : ℕ) else c + 2) < l + 2
      have := c.isLt
      split_ifs <;> omega
    | zero => simp
    | add a b _ _ ha hb => rw [TensorProduct.tmul_add, map_add]; exact add_mem ha hb
    | smul a y _ hy =>
      rw [smul_eq_mul, ← one_mul x, boxJoin_mul_tmul]
      exact Ideal.mul_mem_left _ _ hy

end FloerLinks.Webster.CupFirst

end
