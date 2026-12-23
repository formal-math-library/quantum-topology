/-
Periodic domains of two families of curves among several.
-/
import Canon.Lemmas.Manifold3.PointedHeegaardDiagram

/-!
# Periodic domains of a pair among several families

The condition on a periodic domain at a crossing is symmetric in the two sets of curves and is
decided arbitrarily near the crossing.  So a periodic domain of two closed sets of curves also
satisfies it, at the crossings with further curves, for any of the sets against the union of the
others.

## Main results

* `FloerAnalysis.isPeriodicDomain_swap`: the two sets may be exchanged.
* `FloerAnalysis.sum_quarter_eq_zero_of_pair`: the alternating sum of a periodic domain of a pair
  vanishes in every crossing chart of further curves.
-/

open Set Metric Manifold3

namespace FloerAnalysis

variable {M : Type*} [TopologicalSpace M] {A B b X Y : Set M} {φ : M → ℤ} {p : M}

/-- The values of a periodic domain do not depend on the order of the two sets of curves. -/
theorem isPeriodicDomain_swap {S : Set M} (h : IsPeriodicDomain S A B b φ) :
    IsPeriodicDomain S B A b φ := by
  refine ⟨fun x hx y hy => ?_, h.2.1, fun p hp c hc q hq => ?_⟩
  · rw [union_comm] at hx hy
    exact h.1 x hx y hy
  · have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
    have hball : ∀ z : ℂ, Complex.I⁻¹ * z ∈ ball (0 : ℂ) 1 ↔ z ∈ ball (0 : ℂ) 1 := fun z => by
      rw [mem_ball_zero_iff, mem_ball_zero_iff, norm_mul, norm_inv, Complex.norm_I, inv_one,
        one_mul]
    set c' := c.transHomeomorph (Homeomorph.mulLeft₀ Complex.I hI) with hc'
    have hsymm : ∀ z, (c'.symm z : M) = (c.symm (Complex.I⁻¹ * z) : M) := fun z => rfl
    have hchart : IsCrossingChart S A B p c' := by
      refine ⟨?_, ?_, fun z hz => ?_⟩
      · ext z
        rw [hc', OpenPartialHomeomorph.transHomeomorph_target, mem_preimage, hc.1]
        exact hball z
      · rw [hsymm, mul_zero]
        exact hc.2.1
      · have h' := hc.2.2 (Complex.I⁻¹ * z) ((hball z).2 hz)
        have hre : (Complex.I⁻¹ * z).re = z.im := by simp
        have him : (Complex.I⁻¹ * z).im = -z.re := by simp
        rw [hre, him, neg_eq_zero] at h'
        exact ⟨h'.2, h'.1⟩
    obtain ⟨z0, hz0, h0⟩ := hq 0
    obtain ⟨z1, hz1, h1⟩ := hq 1
    obtain ⟨z2, hz2, h2⟩ := hq 2
    obtain ⟨z3, hz3, h3⟩ := hq 3
    rw [mem_sector_zero_iff] at hz0
    rw [mem_sector_one_iff] at hz1
    rw [mem_sector_two_iff] at hz2
    rw [mem_sector_three_iff] at hz3
    have hback : ∀ z, (c'.symm (Complex.I * z) : M) = (c.symm z : M) := fun z => by
      rw [hsymm, ← mul_assoc, inv_mul_cancel₀ hI, one_mul]
    have key := h.2.2 p ⟨hp.2, hp.1⟩ c' hchart ![q 3, q 0, q 1, q 2] fun j => ?_
    · rw [sum_neg_one_pow_mul_quarter fun j => φ (q j)]
      rw [sum_neg_one_pow_mul_quarter fun j => φ (![q 3, q 0, q 1, q 2] j)] at key
      change φ (q 3) - φ (q 0) + φ (q 1) - φ (q 2) = 0 at key
      omega
    · fin_cases j
      · exact ⟨Complex.I * z3, (mem_sector_zero_iff _).2 ⟨by simpa using hz3.1,
          by simpa using hz3.2.2, by simpa using hz3.2.1⟩, (hback z3).trans h3⟩
      · exact ⟨Complex.I * z0, (mem_sector_one_iff _).2 ⟨by simpa using hz0.1,
          by simpa using hz0.2.2, by simpa using hz0.2.1⟩, (hback z0).trans h0⟩
      · exact ⟨Complex.I * z1, (mem_sector_two_iff _).2 ⟨by simpa using hz1.1,
          by simpa using hz1.2.2, by simpa using hz1.2.1⟩, (hback z1).trans h1⟩
      · exact ⟨Complex.I * z2, (mem_sector_three_iff _).2 ⟨by simpa using hz2.1,
          by simpa using hz2.2.2, by simpa using hz2.2.1⟩, (hback z2).trans h2⟩

/-- A periodic domain of the closed sets `A`, `B` has vanishing alternating sum at a crossing of
two sets `X`, `Y` that contain them near the crossing, when near the crossing `A` lies in one of
`X`, `Y` and `B` in one of them, and in different ones or in none at the crossing itself. -/
theorem sum_quarter_eq_zero_of_pair (h : IsPeriodicDomain univ A B b φ) (hA : IsClosed A)
    (hB : IsClosed B) {c : OpenPartialHomeomorph (univ : Set M) ℂ}
    (hc : IsCrossingChart univ X Y p c) (hXY : A ∪ B ⊆ X ∪ Y)
    (hboth : p ∈ A → p ∈ B → ∃ N ∈ nhds p, (∀ x ∈ N, (x ∈ A ↔ x ∈ X) ∧ (x ∈ B ↔ x ∈ Y)) ∨
      ∀ x ∈ N, (x ∈ A ↔ x ∈ Y) ∧ (x ∈ B ↔ x ∈ X))
    (hsideA : p ∈ A → ∃ N ∈ nhds p, A ∩ N ⊆ X ∨ A ∩ N ⊆ Y)
    (hsideB : p ∈ B → ∃ N ∈ nhds p, B ∩ N ⊆ X ∨ B ∩ N ⊆ Y)
    {q : ZMod 4 → M} (hq : ∀ j, q j ∈ HeegaardFloer.cornerSet c j) :
    ∑ j : ZMod 4, (-1) ^ j.val * φ (q j) = 0 := by
  classical
  have hcont : ContinuousAt (fun z => ((c.symm z : (univ : Set M)) : M)) 0 :=
    continuous_subtype_val.continuousAt.comp
      (c.symm.continuousAt (by rw [c.symm_source, hc.1]; exact mem_ball_self one_pos))
  have hp0 : ((c.symm 0 : (univ : Set M)) : M) = p := hc.2.1
  have shrink : ∀ {N : Set M}, N ∈ nhds p → ∃ r, 0 < r ∧ r ≤ 1 ∧
      ∀ z : ℂ, ‖z‖ < r → ((c.symm z : (univ : Set M)) : M) ∈ N := by
    intro N hN
    obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.1 (hcont.preimage_mem_nhds (by rwa [hp0]))
    exact ⟨min r 1, lt_min hr one_pos, min_le_right _ _, fun z hz =>
      hsub (mem_ball_zero_iff.2 (hz.trans_le (min_le_left _ _)))⟩
  obtain ⟨z0, hz0, h0⟩ := hq 0
  obtain ⟨z1, hz1, h1⟩ := hq 1
  obtain ⟨z2, hz2, h2⟩ := hq 2
  obtain ⟨z3, hz3, h3⟩ := hq 3
  rw [mem_sector_zero_iff] at hz0
  rw [mem_sector_one_iff] at hz1
  rw [mem_sector_two_iff] at hz2
  rw [mem_sector_three_iff] at hz3
  set f : ℂ → ℤ := fun z => φ (c.symm z : (univ : Set M)) with hf
  have hconst : ∀ {D : Set ℂ}, Convex ℝ D → D ⊆ ball 0 1 →
      (∀ y ∈ D, ((c.symm y : (univ : Set M)) : M) ∉ A ∪ B) →
      ∀ {z z' : ℂ}, z ∈ D → z' ∈ D → f z' = f z := fun {D} hD hb hT {z z'} hz hz' =>
    h.1 _ ⟨mem_univ _, hT _ hz⟩ _ (hc.mem_connectedComponentIn_of_convex hD hb hT hz hz')
  have hquad : ∀ {s t : ℝ}, s ≠ 0 → t ≠ 0 → ∀ {z z' : ℂ}, ‖z‖ < 1 → ‖z'‖ < 1 →
      0 < s * z.re → 0 < t * z.im → 0 < s * z'.re → 0 < t * z'.im → f z' = f z := by
    intro s t hs ht z z' hz hz' a1 a2 a3 a4
    refine hconst (D := ball (0 : ℂ) 1 ∩ ({y : ℂ | 0 < s * y.re} ∩ {y : ℂ | 0 < t * y.im}))
      ((convex_ball 0 1).inter (.inter ?_ ?_)) inter_subset_left (fun y hy hm => ?_)
      ⟨mem_ball_zero_iff.2 hz, a1, a2⟩ ⟨mem_ball_zero_iff.2 hz', a3, a4⟩
    · exact convex_halfSpace_gt ⟨fun x y => by simp [mul_add], fun a x => by simp; ring⟩ 0
    · exact convex_halfSpace_gt ⟨fun x y => by simp [mul_add], fun a x => by simp; ring⟩ 0
    · rcases hXY hm with hx | hy'
      · have := (hc.mem_lower_iff hy.1).1 hx
        have a := hy.2.2
        simp [this] at a
      · have := (hc.mem_upper_iff hy.1).1 hy'
        have a := hy.2.1
        simp [this] at a
  obtain ⟨N, hN, hcase⟩ : ∃ N ∈ nhds p,
      ((A ∪ B) ∩ N ⊆ X ∨ (A ∪ B) ∩ N ⊆ Y) ∨
      (p ∈ A ∧ p ∈ B ∧ ((∀ x ∈ N, (x ∈ A ↔ x ∈ X) ∧ (x ∈ B ↔ x ∈ Y)) ∨
        ∀ x ∈ N, (x ∈ A ↔ x ∈ Y) ∧ (x ∈ B ↔ x ∈ X))) := by
    by_cases hpA : p ∈ A <;> by_cases hpB : p ∈ B
    · obtain ⟨N, hN, h'⟩ := hboth hpA hpB
      exact ⟨N, hN, .inr ⟨hpA, hpB, h'⟩⟩
    · obtain ⟨N, hN, h'⟩ := hsideA hpA
      refine ⟨N ∩ Bᶜ, Filter.inter_mem hN (hB.isOpen_compl.mem_nhds hpB),
        .inl (h'.imp (fun h'' => ?_) fun h'' => ?_)⟩ <;>
        exact fun x hx => h'' ⟨hx.1.resolve_right hx.2.2, hx.2.1⟩
    · obtain ⟨N, hN, h'⟩ := hsideB hpB
      refine ⟨N ∩ Aᶜ, Filter.inter_mem hN (hA.isOpen_compl.mem_nhds hpA),
        .inl (h'.imp (fun h'' => ?_) fun h'' => ?_)⟩ <;>
        exact fun x hx => h'' ⟨hx.1.resolve_left hx.2.2, hx.2.1⟩
    · exact ⟨(A ∪ B)ᶜ, (hA.union hB).isOpen_compl.mem_nhds (not_or.2 ⟨hpA, hpB⟩),
        .inl (.inl fun x hx => absurd hx.1 hx.2)⟩
  obtain ⟨r, hr, hr1, hN'⟩ := shrink hN
  set a := r / 4 with ha
  have ha0 : 0 < a := by positivity
  have hw : ∀ s t : ℝ, |s| = 1 → |t| = 1 → ‖(⟨s * a, t * a⟩ : ℂ)‖ < r := by
    intro s t hs ht
    refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
    simp [abs_mul, hs, ht, abs_of_pos ha0]
    linarith
  set w0 : ℂ := ⟨a, a⟩ with hw0
  set w1 : ℂ := ⟨-a, a⟩ with hw1
  set w2 : ℂ := ⟨-a, -a⟩ with hw2
  set w3 : ℂ := ⟨a, -a⟩ with hw3
  have n0 : ‖w0‖ < r := by simpa [hw0] using hw 1 1 (by simp) (by simp)
  have n1 : ‖w1‖ < r := by simpa [hw1] using hw (-1) 1 (by simp) (by simp)
  have n2 : ‖w2‖ < r := by simpa [hw2] using hw (-1) (-1) (by simp) (by simp)
  have n3 : ‖w3‖ < r := by simpa [hw3] using hw 1 (-1) (by simp) (by simp)
  have e0 : φ (q 0) = f w0 := by
    rw [← h0]; exact hquad one_ne_zero one_ne_zero (n0.trans_le hr1) hz0.1
      (by simpa [hw0]) (by simpa [hw0]) (by simpa using hz0.2.1) (by simpa using hz0.2.2)
  have e1 : φ (q 1) = f w1 := by
    rw [← h1]; exact hquad (s := -1) (by norm_num) one_ne_zero (n1.trans_le hr1) hz1.1
      (by simpa [hw1]) (by simpa [hw1]) (by simpa using hz1.2.1) (by simpa using hz1.2.2)
  have e2 : φ (q 2) = f w2 := by
    rw [← h2]; exact hquad (s := -1) (t := -1) (by norm_num) (by norm_num) (n2.trans_le hr1) hz2.1
      (by simpa [hw2]) (by simpa [hw2]) (by simpa using hz2.2.1) (by simpa using hz2.2.2)
  have e3 : φ (q 3) = f w3 := by
    rw [← h3]; exact hquad (t := -1) one_ne_zero (by norm_num) (n3.trans_le hr1) hz3.1
      (by simpa [hw3]) (by simpa [hw3]) (by simpa using hz3.2.1) (by simpa using hz3.2.2)
  rw [sum_neg_one_pow_mul_quarter fun j => φ (q j), e0, e1, e2, e3]
  have hball : ball (0 : ℂ) r ⊆ ball 0 1 := ball_subset_ball hr1
  rcases hcase with (hsub | hsub) | ⟨hpA, hpB, hiff⟩
  · have e01 := hconst (D := ball (0 : ℂ) r ∩ {y : ℂ | 0 < y.im})
      ((convex_ball 0 r).inter (convex_halfSpace_im_gt 0)) (inter_subset_left.trans hball)
      (fun y hy hm => hy.2.ne' ((hc.mem_lower_iff (hball hy.1)).1
        (hsub ⟨hm, hN' y (mem_ball_zero_iff.1 hy.1)⟩)))
      (z := w0) (z' := w1) ⟨mem_ball_zero_iff.2 n0, ha0⟩ ⟨mem_ball_zero_iff.2 n1, ha0⟩
    have e23 := hconst (D := ball (0 : ℂ) r ∩ {y : ℂ | y.im < 0})
      ((convex_ball 0 r).inter (convex_halfSpace_im_lt 0)) (inter_subset_left.trans hball)
      (fun y hy hm => hy.2.ne ((hc.mem_lower_iff (hball hy.1)).1
        (hsub ⟨hm, hN' y (mem_ball_zero_iff.1 hy.1)⟩)))
      (z := w2) (z' := w3) ⟨mem_ball_zero_iff.2 n2, neg_neg_iff_pos.2 ha0⟩
      ⟨mem_ball_zero_iff.2 n3, neg_neg_iff_pos.2 ha0⟩
    omega
  · have e03 := hconst (D := ball (0 : ℂ) r ∩ {y : ℂ | 0 < y.re})
      ((convex_ball 0 r).inter (convex_halfSpace_re_gt 0)) (inter_subset_left.trans hball)
      (fun y hy hm => hy.2.ne' ((hc.mem_upper_iff (hball hy.1)).1
        (hsub ⟨hm, hN' y (mem_ball_zero_iff.1 hy.1)⟩)))
      (z := w0) (z' := w3) ⟨mem_ball_zero_iff.2 n0, ha0⟩ ⟨mem_ball_zero_iff.2 n3, ha0⟩
    have e12 := hconst (D := ball (0 : ℂ) r ∩ {y : ℂ | y.re < 0})
      ((convex_ball 0 r).inter (convex_halfSpace_re_lt 0)) (inter_subset_left.trans hball)
      (fun y hy hm => hy.2.ne ((hc.mem_upper_iff (hball hy.1)).1
        (hsub ⟨hm, hN' y (mem_ball_zero_iff.1 hy.1)⟩)))
      (z := w1) (z' := w2) ⟨mem_ball_zero_iff.2 n1, neg_neg_iff_pos.2 ha0⟩
      ⟨mem_ball_zero_iff.2 n2, neg_neg_iff_pos.2 ha0⟩
    omega
  · have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
    set c' := (c.symm.restrOpen (ball 0 r) isOpen_ball).symm.transHomeomorph
      (Homeomorph.mulLeft₀ (r⁻¹ : ℂ) (inv_ne_zero hr')) with hc'
    have hsymm : ∀ z : ℂ, (c'.symm z : M) = (c.symm (r * z) : M) := fun z => by
      show ((c.symm ((r : ℂ)⁻¹⁻¹ * z) : (univ : Set M)) : M) = _
      rw [inv_inv]
    have hmem : ∀ z : ℂ, ‖z‖ < 1 → ‖(r : ℂ) * z‖ < r := fun z hz => by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
      exact mul_lt_of_lt_one_right hr hz
    have htar : c'.target = ball 0 1 := by
      ext z
      rw [hc', OpenPartialHomeomorph.transHomeomorph_target, mem_preimage]
      show (r : ℂ)⁻¹⁻¹ * z ∈ (c.symm.restrOpen (ball 0 r) isOpen_ball).source ↔ _
      rw [OpenPartialHomeomorph.restrOpen_source, c.symm_source, hc.1, inv_inv,
        inter_eq_right.2 hball, mem_ball_zero_iff, mem_ball_zero_iff, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hr.le]
      exact ⟨fun h' => by nlinarith [norm_nonneg z], fun h' => mul_lt_of_lt_one_right hr h'⟩
    have hcorner : ∀ {w : ℂ} {j : ZMod 4}, ((r : ℂ)⁻¹ * w) ∈ HeegaardFloer.sector j →
        ((c.symm w : (univ : Set M)) : M) ∈ HeegaardFloer.cornerSet c' j := fun {w j} hw' =>
      ⟨_, hw', (hsymm _).trans (by rw [← mul_assoc, mul_inv_cancel₀ hr', one_mul])⟩
    have hsec : ∀ w : ℂ, ‖w‖ < r → ‖(r : ℂ)⁻¹ * w‖ < 1 := fun w hw' => by
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hr.le, inv_mul_lt_one₀ hr]
      exact hw'
    have hQ : ∀ j, (![(c.symm w0 : M), (c.symm w1 : M), (c.symm w2 : M), (c.symm w3 : M)] :
        ZMod 4 → M) j ∈ HeegaardFloer.cornerSet c' j := fun j => by
      have hinv : 0 < r⁻¹ := inv_pos.2 hr
      fin_cases j
      · exact hcorner ((mem_sector_zero_iff _).2 ⟨hsec _ n0, by simp [hw0, mul_pos hinv ha0],
          by simp [hw0, mul_pos hinv ha0]⟩)
      · exact hcorner ((mem_sector_one_iff _).2 ⟨hsec _ n1, by simp [hw1, mul_pos hinv ha0],
          by simp [hw1, mul_pos hinv ha0]⟩)
      · exact hcorner ((mem_sector_two_iff _).2 ⟨hsec _ n2, by simp [hw2, mul_pos hinv ha0],
          by simp [hw2, mul_pos hinv ha0]⟩)
      · exact hcorner ((mem_sector_three_iff _).2 ⟨hsec _ n3, by simp [hw3, mul_pos hinv ha0],
          by simp [hw3, mul_pos hinv ha0]⟩)
    have finish : ∀ {A' B' : Set M}, IsPeriodicDomain univ A' B' b φ → p ∈ A' ∩ B' →
        (∀ x ∈ N, (x ∈ A' ↔ x ∈ X) ∧ (x ∈ B' ↔ x ∈ Y)) →
        f w0 - f w1 + f w2 - f w3 = 0 := fun {A' B'} h' hp' hi => by
      have hch : IsCrossingChart univ A' B' p c' := by
        refine ⟨htar, by rw [hsymm, mul_zero]; exact hp0, fun z hz => ?_⟩
        rw [mem_ball_zero_iff] at hz
        have hx := hN' _ (hmem z hz)
        have h1' := hc.2.2 _ (hball (mem_ball_zero_iff.2 (hmem z hz)))
        rw [hsymm, (hi _ hx).1, (hi _ hx).2, h1'.1, h1'.2]
        simp [hr.ne']
      have key := h'.2.2 p hp' c' hch _ hQ
      rw [sum_neg_one_pow_mul_quarter fun j => φ ((![(c.symm w0 : M), (c.symm w1 : M),
        (c.symm w2 : M), (c.symm w3 : M)] : ZMod 4 → M) j)] at key
      exact key
    rcases hiff with hi | hi
    · exact finish h ⟨hpA, hpB⟩ hi
    · exact finish (isPeriodicDomain_swap h) ⟨hpB, hpA⟩ fun x hx => ⟨(hi x hx).2, (hi x hx).1⟩

end FloerAnalysis
