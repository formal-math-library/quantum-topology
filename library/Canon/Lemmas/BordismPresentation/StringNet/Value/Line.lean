import Canon.Lemmas.BordismPresentation.StringNet.Value.Marks
import Canon.Lemmas.BordismPresentation.StringNet.Value.Pieces

/-!
# A line through a piece

A line through the interior of a piece meets its frontier at an upper and a lower end, and seen
from a point between them the frontier points of the lower side come after the upper end and
before the lower end.

## Main results

* `BordismPresentation.StringNets.exists_lineEnds`: the two ends.
* `BordismPresentation.StringNets.isCcwList_side`: the order on one side.
-/

namespace BordismPresentation.StringNets

open Set Filter Topology
open scoped ComplexConjugate

variable {Q : Set ℂ} {n : ℂ} {b : ℝ}

theorem cross_conj_mul (n u v : ℂ) :
    cross (conj n * u) (conj n * v) = Complex.normSq n * cross u v := by
  simp only [cross, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    Complex.normSq_apply]
  ring

/-- In the coordinates of a line a point on the line turns to one by the sign of the side. -/
theorem cross_pos_iff {z x y : ℂ} (hn : n ≠ 0) :
    0 < cross (x - z) (y - z) ↔
      0 < ((conj n * x).re - (conj n * z).re) * ((conj n * y).im - (conj n * z).im) -
        ((conj n * x).im - (conj n * z).im) * ((conj n * y).re - (conj n * z).re) := by
  have h := cross_conj_mul n (x - z) (y - z)
  have hp := Complex.normSq_pos.2 hn
  simp only [mul_sub] at h
  rw [← mul_pos_iff_of_pos_left hp (b := cross (x - z) (y - z)), ← h]
  simp only [cross, Complex.sub_re, Complex.sub_im]

/-- A line through the interior of a piece meets the frontier above and below. -/
theorem exists_lineEnds (hQ : IsPiece Q) (hn : n ≠ 0) {m : ℂ} (hm : m ∈ interior Q)
    (hmb : (conj n * m).re = b) :
    ∃ s ∈ frontier Q, ∃ t ∈ frontier Q, (conj n * s).re = b ∧ (conj n * t).re = b ∧
      (conj n * t).im < (conj n * m).im ∧ (conj n * m).im < (conj n * s).im := by
  have hcomp : IsCompact (Q ∩ {z | (conj n * z).re = b}) :=
    hQ.isCompact.inter_right (isClosed_eq (by fun_prop) continuous_const)
  have hcont : ContinuousOn (fun z => (conj n * z).im) (Q ∩ {z | (conj n * z).re = b}) :=
    Continuous.continuousOn (by fun_prop)
  obtain ⟨s, hs, hsmax⟩ := hcomp.exists_isMaxOn ⟨m, interior_subset hm, hmb⟩ hcont
  obtain ⟨t, ht, htmin⟩ := hcomp.exists_isMinOn ⟨m, interior_subset hm, hmb⟩ hcont
  -- from an interior point of the line one can move along the line in both directions
  have move : ∀ z ∈ interior Q, (conj n * z).re = b → ∀ σ : ℝ, σ ≠ 0 →
      ∃ w ∈ Q ∩ {z | (conj n * z).re = b}, 0 < σ * ((conj n * w).im - (conj n * z).im) := by
    intro z hz hzb σ hσ
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hz)
    set r : ℝ := σ / |σ| * (ε / 2 / ‖n‖) with hr
    have hnn : 0 < ‖n‖ := norm_pos_iff.2 hn
    have habs : 0 < |σ| := abs_pos.2 hσ
    refine ⟨z + (r : ℂ) * (Complex.I * n), ⟨hball ?_, ?_⟩, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, norm_mul, Complex.norm_I,
        one_mul, Complex.norm_real, Real.norm_eq_abs, hr, abs_mul, abs_div, abs_abs,
        div_self habs.ne', one_mul, abs_of_pos (by positivity), div_mul_cancel₀ _ hnn.ne']
      exact half_lt_self hε
    · simp only [mem_ofPred_eq, mul_add, Complex.add_re, hzb, add_eq_left]
      simp [Complex.mul_re, Complex.mul_im]
      ring
    · have : (conj n * (z + (r : ℂ) * (Complex.I * n))).im - (conj n * z).im =
          r * Complex.normSq n := by
        simp [mul_add, Complex.mul_re, Complex.mul_im, Complex.normSq_apply]
        ring
      rw [this, hr, show σ * (σ / |σ| * (ε / 2 / ‖n‖) * Complex.normSq n) =
        σ * σ / |σ| * (ε / 2 / ‖n‖) * Complex.normSq n by ring]
      have := Complex.normSq_pos.2 hn
      have := mul_self_pos.2 hσ
      positivity
  have hfr : ∀ z ∈ Q, z ∉ interior Q → z ∈ frontier Q := fun z hz h => ⟨subset_closure hz, h⟩
  obtain ⟨w, hw, hw'⟩ := move m hm hmb 1 one_ne_zero
  obtain ⟨w₂, hw₂, hw₂'⟩ := move m hm hmb (-1) (by norm_num)
  have h1 := hsmax hw
  have h2 := htmin hw₂
  simp only [Set.mem_ofPred_eq] at h1 h2
  refine ⟨s, hfr s hs.1 fun hsi => ?_, t, hfr t ht.1 fun hti => ?_, hs.2, ht.2,
    by linarith, by linarith⟩
  · obtain ⟨x, hx, hx'⟩ := move s hsi hs.2 1 one_ne_zero
    have := hsmax hx
    simp only [Set.mem_ofPred_eq] at this
    linarith
  · obtain ⟨x, hx, hx'⟩ := move t hti ht.2 (-1) (by norm_num)
    have := htmin hx
    simp only [Set.mem_ofPred_eq] at this
    linarith

variable {m m₁ s t : ℂ}

/-- The data of a line with a point between its ends on the frontier. -/
structure IsMarkedLine (Q : Set ℂ) (n : ℂ) (b : ℝ) (m s t : ℂ) : Prop where
  ne_zero : n ≠ 0
  mem_interior : m ∈ interior Q
  mem_line : (conj n * m).re = b
  upper_mem : s ∈ frontier Q
  lower_mem : t ∈ frontier Q
  upper_line : (conj n * s).re = b
  lower_line : (conj n * t).re = b
  lower_lt : (conj n * t).im < (conj n * m).im
  lt_upper : (conj n * m).im < (conj n * s).im

theorem exists_markedLine (hQ : IsPiece Q) (hn : n ≠ 0)
    (hl : ∃ m ∈ interior Q, (conj n * m).re = b) : ∃ m s t, IsMarkedLine Q n b m s t := by
  obtain ⟨m, hm, hmb⟩ := hl
  obtain ⟨s, hs, t, ht, hsb, htb, h1, h2⟩ := exists_lineEnds hQ hn hm hmb
  exact ⟨m, s, t, hn, hm, hmb, hs, ht, hsb, htb, h1, h2⟩

/-- The same line read in the opposite direction. -/
theorem IsMarkedLine.neg (H : IsMarkedLine Q n b m s t) : IsMarkedLine Q (-n) (-b) m t s := by
  obtain ⟨hn, hm, hmb, hs, ht, hsb, htb, h1, h2⟩ := H
  refine ⟨neg_ne_zero.2 hn, hm, ?_, ht, hs, ?_, ?_, ?_, ?_⟩ <;>
    simp [-Complex.mul_re, -Complex.mul_im, *]

theorem IsMarkedLine.ne (H : IsMarkedLine Q n b m s t) : s ≠ t := fun h =>
  (h ▸ H.lower_lt.trans H.lt_upper).false

/-- A point of the lower side comes after the upper end and before the lower one. -/
theorem IsMarkedLine.ccw_lower (H : IsMarkedLine Q n b m s t) {x : ℂ}
    (hx : (conj n * x).re < b) : Ccw m s x t := by
  have := H.lower_lt
  have := H.lt_upper
  refine ccw_of_cross ((cross_pos_iff H.ne_zero).2 ?_) ((cross_pos_iff H.ne_zero).2 ?_) <;>
    rw [H.mem_line] <;> simp only [H.upper_line, H.lower_line, sub_self, zero_mul, mul_zero] <;>
    nlinarith

/-- The points of one side and points of the line between its ends, ascending, are
counterclockwise seen from an interior point of that side. -/
theorem isCcwList_side (hQ : IsPiece Q) (H : IsMarkedLine Q n b m s t) (hm₁ : m₁ ∈ interior Q)
    (hm₁b : (conj n * m₁).re < b) {U X : List ℂ}
    (hU : ∀ x ∈ U, x ∈ frontier Q ∧ (conj n * x).re < b) (hUn : U.Nodup)
    (hUs : U.Pairwise (Ccw m s))
    (hX : ∀ x ∈ X, (conj n * x).re = b ∧ (conj n * t).im < (conj n * x).im ∧
      (conj n * x).im < (conj n * s).im)
    (hXo : X.Pairwise fun x y => (conj n * x).im < (conj n * y).im) :
    IsCcwList m₁ id (U ++ X) := by
  have hmem : ∀ x ∈ U ++ [t], x ∈ frontier Q ∧ s ≠ x := by
    intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact ⟨(hU x hx).1, fun e => (hU x hx).2.ne (e ▸ H.upper_line)⟩
    · obtain rfl := List.mem_singleton.1 hx
      exact ⟨H.lower_mem, H.ne⟩
  have move : ∀ {x y : ℂ}, x ∈ U ++ [t] → y ∈ U ++ [t] → x ≠ y → Ccw m s x y → Ccw m₁ s x y :=
    fun {x y} hx hy hxy h => (ccw_iff_of_interior hQ.convex H.mem_interior hm₁ H.upper_mem
      (hmem x hx).1 (hmem y hy).1 (hmem x hx).2 hxy (hmem y hy).2).1 h
  -- seen from a lower point the line ascends counterclockwise
  have up : ∀ {x y : ℂ}, (conj n * x).re = b → (conj n * y).re = b →
      (conj n * x).im < (conj n * y).im → 0 < cross (x - m₁) (y - m₁) := by
    intro x y hx hy hxy
    rw [cross_pos_iff H.ne_zero, hx, hy]
    nlinarith
  have hXs : ∀ x ∈ X, Ccw m₁ s t x := fun x hx =>
    Or.inr (.inl ⟨up H.lower_line (hX x hx).1 (hX x hx).2.1,
      up (hX x hx).1 H.upper_line (hX x hx).2.2⟩)
  have hXX : X.Pairwise (Ccw m₁ s) := hXo.imp_of_mem fun {x y} hx hy hxy =>
    Or.inr (.inl ⟨up (hX x hx).1 (hX y hy).1 hxy, up (hX y hy).1 H.upper_line (hX y hy).2.2⟩)
  have htU : t ∉ U := fun h => (hU t h).2.ne H.lower_line
  have hUt : ∀ x ∈ U, Ccw m₁ s x t := fun x hx =>
    move (List.mem_append_left _ hx) (List.mem_append_right _ (List.mem_singleton.2 rfl))
      (fun e => htU (e ▸ hx)) (H.ccw_lower (hU x hx).2)
  have key : ((U ++ t :: X) : List ℂ).Pairwise (Ccw m₁ s) := by
    refine List.pairwise_append.2 ⟨?_, List.pairwise_cons.2 ⟨hXs, hXX⟩, fun x hx y hy => ?_⟩
    · exact (hUs.and hUn).imp_of_mem fun {x y} hx hy hxy =>
        move (List.mem_append_left _ hx) (List.mem_append_left _ hy) hxy.2 hxy.1
    · rcases List.mem_cons.1 hy with rfl | hy
      · exact hUt x hx
      · exact (hUt x hx).trans (hXs y hy)
  exact (IsCcwList.of_pairwise (pos := id) key).sublist
    (List.Sublist.cons s ((List.Sublist.refl U).append (List.sublist_cons_self t X)))

end BordismPresentation.StringNets
