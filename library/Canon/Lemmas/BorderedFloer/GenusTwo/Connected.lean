/-
The complements of the curves of a bordered diagram of genus two.
-/
import Canon.Lemmas.BorderedFloer.GenusTwo.Curves

/-!
# The complements of the curves on a surface of genus two

The complement of the arcs and that of the two circles are connected: each contains all points over
the complement of some rays from the branch points, one branch point put back.

## Main results

* `BorderedFloer.GenusTwo.isConnected_compl_arc`, `BorderedFloer.GenusTwo.isConnected_compl_beta`.
-/

open Set FloerAnalysis.Diag.Hyperelliptic Complex

noncomputable section

namespace BorderedFloer.GenusTwo

/-- The equation in the inverse coordinate. -/
theorem form_inv (τ : ℂ) : form 2 (I - 1 + 1 * τ) (I + 1 + 1 * τ) =
    -((8 / 13) ^ 2 * ∏ j, pole j) * ∏ j, (1 - tip j * τ) := by
  have h : -((8 / 13) ^ 2 * ∏ j, pole j) * ∏ j, (1 - tip j * τ) =
      (8 / 13) ^ 2 * ∏ j, (τ - pole j) := by
    have : ∏ j, (τ - pole j) = ∏ j, (-pole j * (1 - tip j * τ)) :=
      Finset.prod_congr rfl fun j _ => by linear_combination (-τ) * pole_mul_tip j
    rw [this, Finset.prod_mul_distrib, Finset.prod_neg]
    simp
    ring
  obtain ⟨h0, h1, h2, h3, h4⟩ := mark_eq
  rw [h]
  simp only [form, Fintype.prod_prod_type, Fintype.prod_option, Fin.prod_univ_two, root, axisPoint,
    Fin.prod_univ_five, pole, h0, h1, h2, h3, h4]
  norm_num
  ring

theorem one_sub_notMem_slitPlane {s : ℝ} (hs : 1 ≤ s) : 1 - (s : ℂ) ∉ slitPlane := by
  rw [← ofReal_one, ← ofReal_sub, ofReal_mem_slitPlane]
  linarith

/-- **The complement of the arcs** is connected. -/
theorem isConnected_compl_arc : IsConnected (⋃ i, range (arc i))ᶜ := by
  refine isConnected_of_star (κ := tip) (j := 4) (fun h => ?_) form_inv (tip_ne_zero 4)
    (fun i hi => ?_) fun τ hτ Y hY h => ?_
  · exact two_ne_zero (α := ℂ) (by linear_combination -h)
  · refine mem_slitPlane_iff.2 (Or.inr fun him => real_mul_tip_ne hi (tip i / tip 4).re ?_)
    have : ((tip i / tip 4).re : ℂ) = tip i / tip 4 := by
      refine Complex.ext rfl ?_
      rw [sub_im, one_im] at him
      rw [ofReal_im]
      linarith
    rw [this, div_mul_cancel₀ _ (tip_ne_zero 4)]
  · obtain ⟨i, hi⟩ := mem_iUnion.1 h
    obtain ⟨v, Y', hY', e⟩ := exists_pt_of_mem_arc hi
    rw [← e] at hi
    obtain ⟨x, hx, rfl⟩ := (mem_arc_iff hY').1 hi
    have e1 : x * tip i.castSucc * τ = 1 := by
      have := mul_eq_mul_of_point_eq (isWeighted hY') hY e
      linear_combination (-1 / 2) * this
    have hx0 : x ≠ 0 := fun h0 => by
      rw [h0, ofReal_zero, zero_mul, zero_mul] at e1
      exact zero_ne_one e1
    have e2 : tip i.castSucc * τ = (x⁻¹ : ℝ) := by
      rw [ofReal_inv]
      exact eq_inv_of_mul_eq_one_right (by rw [← mul_assoc, e1])
    exact one_sub_notMem_slitPlane ((one_le_inv₀ (lt_of_le_of_ne hx.1 hx0.symm)).2 hx.2)
      (e2 ▸ hτ.1 _ (Fin.castSucc_lt_last i).ne)

/-- The common point of the lines through the ends of the two chords. -/
def apex : ℂ := (-1 + 131 * I) / 106

theorem apex_re_im : apex.re = -1 / 106 ∧ apex.im = 131 / 106 := by
  simp [apex]

/-- The inverses of the branch points seen from the common point of the lines. -/
def apexPole : Option (Fin 5) → ℂ
  | none => (0 - apex)⁻¹
  | some j => (tip j - apex)⁻¹

theorem tip_sub_apex_ne_zero (j : Fin 5) : tip j - apex ≠ 0 := fun h => by
  have h1 := congrArg im h
  rw [sub_im, (tip_re_im j).2, apex_re_im.2, zero_im, sub_eq_zero] at h1
  have h2 : 1 / (1 + mark j ^ 2) ≤ 1 := (div_le_one (by positivity)).2 (by nlinarith)
  rw [h1] at h2
  norm_num at h2

theorem apex_ne_zero : apex ≠ 0 := fun h => by
  have h1 := congrArg re h
  rw [apex_re_im.1, zero_re] at h1
  norm_num at h1

theorem form_apex (τ : ℂ) :
    form 2 (1 + (I - 1) * apex + (I - 1) * τ) (1 + (I + 1) * apex + (I + 1) * τ) =
      poly apex * ∏ i, (1 - apexPole i * τ) := by
  have h : ∏ j, (1 - pole j * (apex + τ)) =
      (∏ j, (1 - pole j * apex)) * ∏ j, (1 - apexPole (some j) * τ) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    have h1 := inv_mul_cancel₀ (tip_sub_apex_ne_zero j)
    show _ = (1 - pole j * apex) * (1 - (tip j - apex)⁻¹ * τ)
    linear_combination pole j * τ * h1 - (tip j - apex)⁻¹ * τ * pole_mul_tip j
  have h0 : apex * (1 - apexPole none * τ) = apex + τ := by
    show apex * (1 - (0 - apex)⁻¹ * τ) = _
    rw [zero_sub, inv_neg]
    linear_combination τ * mul_inv_cancel₀ apex_ne_zero
  rw [add_assoc, add_assoc, ← mul_add, ← mul_add, form_eq, poly, h, Fintype.prod_option, ← h0, poly]
  ring

theorem im_inv_div_inv_ne_zero {a b : ℂ} (h : a.im * b.re - a.re * b.im ≠ 0) :
    (b⁻¹ / a⁻¹).im ≠ 0 := fun h0 => by
  rw [div_inv_eq_mul, mul_comm, ← div_eq_mul_inv, div_im, ← sub_div, div_eq_zero_iff] at h0
  rcases h0 with h0 | h0
  · exact h h0
  · rw [normSq_eq_zero.1 h0] at h
    simp at h

/-- **The complement of the circles** is connected. -/
theorem isConnected_compl_beta : IsConnected ({puncture} ∪ ⋃ j, range (beta j))ᶜ := by
  obtain ⟨m0, m1, m2, m3, m4⟩ := mark_eq
  refine isConnected_of_star (κ := apexPole) (j := some 2) (fun h => ?_) form_apex
    (inv_ne_zero (tip_sub_apex_ne_zero 2)) (fun i hi => ?_) fun τ hτ Y hY h => ?_
  · exact two_ne_zero (α := ℂ) (by linear_combination h)
  · rw [mem_slitPlane_iff, sub_im, one_im, zero_sub, neg_ne_zero]
    refine Or.inr ?_
    rcases i with _ | i
    · refine im_inv_div_inv_ne_zero ?_
      rw [sub_re, sub_im, sub_re, sub_im, (tip_re_im 2).1, (tip_re_im 2).2, m2, apex_re_im.1,
        apex_re_im.2, zero_re, zero_im]
      norm_num
    · have hm : mark i = 0 ∨ mark i = 1 / 25 ∨ mark i = 4 ∨ mark i = 25 := by
        fin_cases i
        exacts [Or.inl m0, Or.inr (Or.inl m1), absurd rfl hi, Or.inr (Or.inr (Or.inl m3)),
          Or.inr (Or.inr (Or.inr m4))]
      refine im_inv_div_inv_ne_zero ?_
      rw [sub_re, sub_im, sub_re, sub_im, (tip_re_im 2).1, (tip_re_im 2).2, m2, apex_re_im.1,
        apex_re_im.2, (tip_re_im i).1, (tip_re_im i).2]
      rcases hm with h | h | h | h <;> rw [h] <;> norm_num
  · have key : ∀ {v Y'}, Y' ^ 2 = poly v →
        pt v Y' = point 2 (1 + (I - 1) * apex + (I - 1) * τ) (1 + (I + 1) * apex + (I + 1) * τ) Y →
        τ = v - apex := fun hY' e => by
      have := mul_eq_mul_of_point_eq (isWeighted hY') hY e
      linear_combination (1 / 2) * this
    rcases h with h | h
    · have e := key (v := 0) (Y' := 0) (by simp [poly]) (mem_singleton_iff.1 h).symm
      refine one_sub_notMem_slitPlane le_rfl ?_
      have h1 := hτ.1 none (by simp)
      rwa [e, apexPole, inv_mul_cancel₀ (by simpa using apex_ne_zero)] at h1
    · obtain ⟨j, hj⟩ := mem_iUnion.1 h
      obtain ⟨v, Y', hY', e⟩ := exists_pt_of_mem_beta hj
      rw [← e] at hj
      obtain ⟨x, hx, ev⟩ := (mem_beta_iff hY').1 hj
      have e1 := key hY' e
      obtain ⟨r, hr, er⟩ : ∃ r : ℝ, 1 ≤ r ∧
          tip (betaEnds j).2 - apex = r * (tip (betaEnds j).1 - apex) := by
        have hext : ∀ (a b : Fin 5) (r : ℝ),
            mark b / (1 + mark b ^ 2) + 1 / 106 = r * (mark a / (1 + mark a ^ 2) + 1 / 106) →
            1 / (1 + mark b ^ 2) - 131 / 106 = r * (1 / (1 + mark a ^ 2) - 131 / 106) →
            tip b - apex = r * (tip a - apex) := fun a b r h1 h2 => by
          refine Complex.ext ?_ ?_
          · rw [re_ofReal_mul, sub_re, sub_re, (tip_re_im a).1, (tip_re_im b).1, apex_re_im.1]
            linear_combination h1
          · rw [im_ofReal_mul, sub_im, sub_im, (tip_re_im a).2, (tip_re_im b).2, apex_re_im.2]
            exact h2
        fin_cases j
        · exact ⟨1638 / 313, by norm_num, hext 0 4 _ (by rw [m0, m4]; norm_num)
            (by rw [m0, m4]; norm_num)⟩
        · exact ⟨2191 / 442, by norm_num, hext 1 3 _ (by rw [m1, m3]; norm_num)
            (by rw [m1, m3]; norm_num)⟩
      have h1 := hτ.1 (some (betaEnds j).1) (by fin_cases j <;> simp [betaEnds])
      have h2 : τ = (x + (1 - x) * r : ℝ) * (tip (betaEnds j).1 - apex) := by
        rw [e1, ev]
        push_cast
        linear_combination (1 - x) * er
      rw [h2, apexPole, mul_left_comm, inv_mul_cancel₀ (tip_sub_apex_ne_zero _), mul_one] at h1
      exact one_sub_notMem_slitPlane (by nlinarith [hx.2]) h1

end BorderedFloer.GenusTwo

end
