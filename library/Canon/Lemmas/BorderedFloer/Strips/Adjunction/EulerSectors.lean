/-
The sectors at the puncture, counterclockwise.
-/
import Canon.Lemmas.BorderedFloer.SectorPoint
import Canon.Lemmas.BorderedFloer.Strips.Adjunction.Basic
import Canon.Lemmas.BorderedFloer.Strips.Adjunction.Spin

/-!
# The circle round the puncture

Counterclockwise from the last end of an arc the ends come in falling order.  The last sector
passes the direction of the basepoint, so that the first and the last sector point lie in one
region.  Weighting each sector by one plus half the increase of the side over it gives the mean
over the two sides of the ends, corrected by the sum over the ends of side one.

## Main definitions

* `BorderedFloer.Strips.Adjunction.ccwEnd`, `BorderedFloer.Strips.Adjunction.ccwAngle`: the ends
  counterclockwise, with their angles.

## Main results

* `BorderedFloer.Strips.Adjunction.exp_ne_exp_angle`: between two of them there is no end.
* `BorderedFloer.Strips.Adjunction.apply_ccwArc`: the value on an arc between them.
* `BorderedFloer.Strips.Adjunction.two_mul_sum_sectors`: the weighted sum.
-/

open scoped Topology Real
open Set Filter HeegaardFloer

noncomputable section

namespace BorderedFloer.Strips.Adjunction

variable {k : ℕ} {Z : PointedMatchedCircle k} (H : AnalyticBorderedDiagram Z)

/-- The end number `j` counterclockwise from the last one. -/
def ccwEnd (hk : 0 < 4 * k) (j : ℕ) : Fin (4 * k) :=
  ⟨4 * k - 1 - j % (4 * k), by omega⟩

/-- Its angle, with a turn added after each round. -/
def ccwAngle (hk : 0 < 4 * k) (j : ℕ) : ℝ :=
  H.angle (ccwEnd hk j) + 2 * π * (j / (4 * k) : ℕ)

/-- It has the direction of its end. -/
theorem exp_ccwAngle (hk : 0 < 4 * k) (j : ℕ) :
    Complex.exp ((ccwAngle H hk j : ℂ) * Complex.I) =
      Complex.exp ((H.angle (ccwEnd hk j) : ℂ) * Complex.I) := by
  rw [ccwAngle, show (((H.angle (ccwEnd hk j) + 2 * π * (j / (4 * k) : ℕ) : ℝ) : ℂ) * Complex.I) =
    (H.angle (ccwEnd hk j) : ℂ) * Complex.I + ((j / (4 * k) : ℕ) : ℂ) * (2 * π * Complex.I) by
      push_cast; ring, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]

/-- Within the first round. -/
theorem ccwAngle_of_lt (hk : 0 < 4 * k) {j : ℕ} (hj : j < 4 * k) :
    ccwAngle H hk j = H.angle ⟨4 * k - 1 - j, by omega⟩ := by
  simp [ccwAngle, ccwEnd, Nat.mod_eq_of_lt hj, Nat.div_eq_of_lt hj]

/-- After a round. -/
theorem ccwAngle_round (hk : 0 < 4 * k) :
    ccwAngle H hk (4 * k) = ccwAngle H hk 0 + 2 * π := by
  simp [ccwAngle, ccwEnd, Nat.div_self hk]

/-- They increase. -/
theorem ccwAngle_lt (hk : 0 < 4 * k) {j : ℕ} (hj : j < 4 * k) :
    ccwAngle H hk j < ccwAngle H hk (j + 1) := by
  rw [ccwAngle_of_lt H hk hj]
  obtain ⟨hanti, hI⟩ := H.angle_spec
  rcases Nat.lt_or_ge (j + 1) (4 * k) with h | h
  · rw [ccwAngle_of_lt H hk h]
    exact hanti (Fin.mk_lt_mk.2 (by omega))
  · rw [show j + 1 = 4 * k by omega, ccwAngle_round H hk, ccwAngle_of_lt H hk hk]
    linarith [(hI ⟨4 * k - 1 - j, by omega⟩).2, (hI ⟨4 * k - 1 - 0, by omega⟩).1]

/-- **Between two neighbours there is no end.** -/
theorem exp_ne_exp_angle (hk : 0 < 4 * k) {j : ℕ} (hj : j < 4 * k) {θ : ℝ}
    (hθ : θ ∈ Ioo (ccwAngle H hk j) (ccwAngle H hk (j + 1))) (q : Fin (4 * k)) :
    Complex.exp ((θ : ℂ) * Complex.I) ≠ Complex.exp ((H.angle q : ℂ) * Complex.I) := by
  obtain ⟨hanti, hI⟩ := H.angle_spec
  intro he
  have he' : Circle.exp θ = Circle.exp (H.angle q) :=
    Subtype.ext (by simpa [Circle.coe_exp] using he)
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 he'
  obtain ⟨hlo, hhi⟩ := hθ
  rw [ccwAngle_of_lt H hk hj] at hlo
  have hπ := Real.pi_pos
  obtain ⟨hq1, hq2⟩ := hI q
  rcases Nat.lt_or_ge (j + 1) (4 * k) with h | h
  · rw [ccwAngle_of_lt H hk h] at hhi
    obtain rfl : m = 0 := by
      have h1 : (m : ℝ) < 1 := by nlinarith [(hI ⟨4 * k - 1 - (j + 1), by omega⟩).2]
      have h2 : (-1 : ℝ) < m := by nlinarith [(hI ⟨4 * k - 1 - j, by omega⟩).1]
      have h1' : m < 1 := by exact_mod_cast h1
      have h2' : -1 < m := by exact_mod_cast h2
      omega
    simp only [Int.cast_zero, zero_mul, add_zero] at hm
    rw [hm, hanti.lt_iff_gt, Fin.lt_def] at hlo hhi
    simp only at hlo hhi
    omega
  · rw [show j + 1 = 4 * k by omega, ccwAngle_round H hk, ccwAngle_of_lt H hk hk] at hhi
    have hfirst : H.angle q ≤ H.angle ⟨4 * k - 1 - j, by omega⟩ :=
      hanti.antitone (Fin.le_def.2 (by simp only; omega))
    have hlast : H.angle ⟨4 * k - 1 - 0, by omega⟩ ≤ H.angle q :=
      hanti.antitone (Fin.le_def.2 (by have := q.2; simp only; omega))
    rcases le_or_gt m 0 with hm0 | hm0
    · have : (m : ℝ) ≤ 0 := by exact_mod_cast hm0
      nlinarith
    · have : (1 : ℝ) ≤ m := by exact_mod_cast hm0
      nlinarith

variable {H} {n : H.Surface → ℤ}

/-- The function has one value on a sector without ends. -/
theorem apply_eq_of_sector
    (hn : ∀ a ∉ H.alphaSet ∪ H.betaSet,
      ∀ b ∈ connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ a, n b = n a)
    {A : Set ℝ} (hA : IsPreconnected A) (hsub : A ⊆ Icc (-(2 * π)) 0)
    (hoff : ∀ q, H.angle q ∉ A) {r r' t t' : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (hr' : r' ∈ Ioo (0 : ℝ) 1)
    (ht : t ∈ A) (ht' : t' ∈ A) :
    n (H.endChart.symm ((r : ℂ) * Complex.exp ((t : ℂ) * Complex.I))) =
      n (H.endChart.symm ((r' : ℂ) * Complex.exp ((t' : ℂ) * Complex.I))) := by
  obtain ⟨hc, hK⟩ := DomainFiniteness.sector_spec H hA hsub hoff
  have h2 : H.endChart.symm ((r' : ℂ) * Complex.exp ((t' : ℂ) * Complex.I)) ∈
      DomainFiniteness.sector H A := ⟨(r', t'), ⟨hr', ht'⟩, rfl⟩
  exact hn _ (hK h2) _ (hc.subset_connectedComponentIn h2 hK ⟨(r, t), ⟨hr, ht⟩, rfl⟩)

/-- A sector point, by the two bounds of its angle. -/
theorem sectorPoint_eq {j : Fin (4 * k + 1)} {U L : ℝ}
    (hU : (if h : (j : ℕ) = 0 then 0 else H.angle ⟨j - 1, by omega⟩) = U)
    (hL : (if h : (j : ℕ) = 4 * k then -(2 * π) else H.angle ⟨j, by omega⟩) = L) :
    H.sectorPoint j = H.endChart.symm
      (((1 / 2 : ℝ) : ℂ) * Complex.exp ((((U + L) / 2 : ℝ) : ℂ) * Complex.I)) := by
  subst hU hL
  simp only [AnalyticBorderedDiagram.sectorPoint]
  norm_num

/-- **The value on an arc.**  It is that at the sector point clockwise after the arc's upper end;
the first and the last sector point have one value. -/
theorem apply_ccwArc
    (hn : ∀ a ∉ H.alphaSet ∪ H.betaSet,
      ∀ b ∈ connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ a, n b = n a)
    (hk : 0 < 4 * k) {j : ℕ} (hj : j < 4 * k) {r θ : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1)
    (hθ : θ ∈ Ioo (ccwAngle H hk j) (ccwAngle H hk (j + 1))) :
    n (H.endChart.symm ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) =
      n (H.sectorPoint ⟨4 * k - 1 - j, by omega⟩) := by
  obtain ⟨hanti, hI⟩ := H.angle_spec
  have hπ := Real.pi_pos
  have hhalf : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  obtain ⟨hlo, hhi⟩ := hθ
  rw [ccwAngle_of_lt H hk hj] at hlo
  rcases Nat.lt_or_ge (j + 1) (4 * k) with h | h
  · rw [ccwAngle_of_lt H hk h] at hhi
    rw [sectorPoint_eq (U := H.angle ⟨4 * k - 1 - (j + 1), by omega⟩)
      (L := H.angle ⟨4 * k - 1 - j, by omega⟩)
      (by rw [dif_neg (by simp only; omega)]; congr 1)
      (by rw [dif_neg (by simp only; omega)])]
    refine apply_eq_of_sector hn isPreconnected_Ioo ?_ (fun q hq => ?_) hr hhalf
      (A := Ioo (H.angle ⟨4 * k - 1 - j, by omega⟩) (H.angle ⟨4 * k - 1 - (j + 1), by omega⟩))
      ⟨hlo, hhi⟩ ⟨by linarith, by linarith⟩
    · exact fun t ht => ⟨(hI _).1.le.trans ht.1.le, ht.2.le.trans (hI _).2.le⟩
    · obtain ⟨h1, h2⟩ := hq
      rw [hanti.lt_iff_gt, Fin.lt_def] at h1 h2
      simp only at h1 h2
      omega
  · rw [show j + 1 = 4 * k by omega, ccwAngle_round H hk, ccwAngle_of_lt H hk hk] at hhi
    have hfirst : ∀ q, H.angle q ≤ H.angle ⟨4 * k - 1 - j, by omega⟩ := fun q =>
      hanti.antitone (Fin.le_def.2 (by simp only; omega))
    rw [sectorPoint_eq (U := 0) (L := H.angle ⟨4 * k - 1 - j, by omega⟩)
      (by rw [dif_pos (by simp only; omega)]) (by rw [dif_neg (by simp only; omega)])]
    have htop : ∀ {s t : ℝ}, s ∈ Ioo (0 : ℝ) 1 →
        t ∈ Ioc (H.angle ⟨4 * k - 1 - j, by omega⟩) 0 →
        n (H.endChart.symm ((s : ℂ) * Complex.exp ((t : ℂ) * Complex.I))) =
          n (H.endChart.symm (((1 / 2 : ℝ) : ℂ) * Complex.exp
            ((((0 + H.angle ⟨4 * k - 1 - j, by omega⟩) / 2 : ℝ) : ℂ) * Complex.I))) :=
      fun hs ht => apply_eq_of_sector hn isPreconnected_Ioc
        (A := Ioc (H.angle ⟨4 * k - 1 - j, by omega⟩) 0)
        (fun t ht => ⟨(hI _).1.le.trans ht.1.le, ht.2⟩) (fun q hq => hq.1.not_ge (hfirst q))
        hs hhalf ht ⟨by linarith [(hI ⟨4 * k - 1 - j, by omega⟩).2],
          by linarith [(hI ⟨4 * k - 1 - j, by omega⟩).2]⟩
    rcases le_or_gt θ 0 with h0 | h0
    · exact htop hr ⟨hlo, h0⟩
    · have hper : ∀ t : ℝ, Complex.exp (((t - 2 * π : ℝ) : ℂ) * Complex.I) =
          Complex.exp ((t : ℂ) * Complex.I) := fun t => by
        push_cast
        rw [sub_mul, Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]
      rw [← hper θ, apply_eq_of_sector hn isPreconnected_Ico
        (A := Ico (-(2 * π)) (H.angle ⟨4 * k - 1 - 0, by omega⟩))
        (fun t ht => ⟨ht.1, ht.2.le.trans (hI _).2.le⟩)
        (fun q hq => hq.2.not_ge (hanti.antitone (Fin.le_def.2 (by
          have := q.2; simp only; omega))))
        hr hr (t' := -(2 * π)) ⟨by linarith, by linarith⟩ ⟨le_rfl, (hI _).1⟩,
        show -(2 * π) = 0 - 2 * π by ring, hper]
      exact htop hr ⟨(hI _).2, le_rfl⟩

/-- The first and the last sector point have one value. -/
theorem apply_sectorPoint_last
    (hn : ∀ a ∉ H.alphaSet ∪ H.betaSet,
      ∀ b ∈ connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ a, n b = n a) :
    n (H.sectorPoint (Fin.last (4 * k))) = n (H.sectorPoint 0) := by
  rcases Nat.eq_zero_or_pos (4 * k) with h0 | hk
  · congr 2
    ext
    simp [h0]
  obtain ⟨hanti, hI⟩ := H.angle_spec
  have hπ := Real.pi_pos
  have hhalf : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  obtain ⟨hl1, hl2⟩ := hI ⟨4 * k - 1, by omega⟩
  obtain ⟨hf1, hf2⟩ := hI ⟨0, hk⟩
  rw [sectorPoint_eq (U := H.angle ⟨4 * k - 1, by omega⟩) (L := -(2 * π))
      (by rw [dif_neg (by simp only [Fin.val_last]; omega)]; rfl) (by rw [dif_pos (by simp)]),
    sectorPoint_eq (j := 0) (U := 0) (L := H.angle ⟨0, hk⟩) (by rw [dif_pos (by simp)])
      (by rw [dif_neg (by simp; omega)]; rfl)]
  rw [apply_eq_of_sector hn isPreconnected_Ico (A := Ico (-(2 * π)) (H.angle ⟨4 * k - 1, by omega⟩))
    (fun t ht => ⟨ht.1, ht.2.le.trans hl2.le⟩)
    (fun q hq => hq.2.not_ge (hanti.antitone (Fin.le_def.2 (by have := q.2; simp only; omega))))
    hhalf hhalf (t' := -(2 * π)) ⟨by linarith, by linarith⟩ ⟨le_rfl, hl1⟩]
  rw [show Complex.exp (((-(2 * π) : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((0 : ℝ) : ℂ) * Complex.I) by
    push_cast
    rw [neg_mul, Complex.exp_neg, Complex.exp_two_pi_mul_I]
    simp]
  exact apply_eq_of_sector hn isPreconnected_Ioc (A := Ioc (H.angle ⟨0, hk⟩) 0)
    (fun t ht => ⟨hf1.le.trans ht.1.le, ht.2⟩)
    (fun q hq => hq.1.not_ge (hanti.antitone (Fin.le_def.2 (Nat.zero_le _))))
    hhalf hhalf ⟨hf2, le_rfl⟩ ⟨by linarith, by linarith⟩

/-- Summing round a circle. -/
theorem sum_round {M : ℕ} (f g : ℕ → ℤ) (hf : f (M + 1) = f 0) :
    ∑ i ∈ Finset.range (M + 1), f i * g (if i = 0 then M else i - 1) =
      ∑ i ∈ Finset.range (M + 1), f (i + 1) * g i := by
  rw [Finset.sum_range_succ', Finset.sum_range_succ, hf]
  simp

/-- **The weighted sum of the sectors.** -/
theorem two_mul_sum_sectors
    (hn : ∀ a ∉ H.alphaSet ∪ H.betaSet,
      ∀ b ∈ connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ a, n b = n a) (hk : 0 < 4 * k) :
    ∑ j ∈ Finset.range (4 * k), n (H.sectorPoint ⟨4 * k - 1 - j, by omega⟩) *
        (2 + endSign Z (ccwEnd hk (j + 1)) - endSign Z (ccwEnd hk j)) =
      (∑ q : Fin (4 * k), (n (H.sectorPoint q.castSucc) + n (H.sectorPoint q.succ))) +
        2 * endSum H n := by
  obtain ⟨M, hM⟩ : ∃ M, 4 * k = M + 1 := ⟨4 * k - 1, by omega⟩
  set s : ℕ → ℤ := fun i => if h : i < 4 * k + 1 then n (H.sectorPoint ⟨i, h⟩) else 0
  set σ : ℕ → ℤ := fun i => if h : i < 4 * k then endSign Z ⟨i, h⟩ else 0
  have hsz : s (M + 1) = s 0 := by
    simp only [s]
    rw [dif_pos (by omega), dif_pos (by omega), Fin.mk_zero', ← apply_sectorPoint_last hn]
    congr 2
    ext
    simp [hM]
  have hlhs : ∑ j ∈ Finset.range (4 * k), n (H.sectorPoint ⟨4 * k - 1 - j, by omega⟩) *
      (2 + endSign Z (ccwEnd hk (j + 1)) - endSign Z (ccwEnd hk j)) =
      ∑ i ∈ Finset.range (M + 1), s i * (2 + σ (if i = 0 then M else i - 1) - σ i) := by
    rw [← Finset.sum_range_reflect (fun i => s i * (2 + σ (if i = 0 then M else i - 1) - σ i))]
    refine Finset.sum_congr (congrArg Finset.range hM) fun j hj => ?_
    rw [Finset.mem_range] at hj
    have h1 : M + 1 - 1 - j < 4 * k + 1 := by omega
    have h2 : (if M + 1 - 1 - j = 0 then M else M + 1 - 1 - j - 1) < 4 * k := by
      split_ifs <;> omega
    have h3 : M + 1 - 1 - j < 4 * k := by omega
    simp only [s, σ, dif_pos h1, dif_pos h2, dif_pos h3]
    have e1 : (⟨4 * k - 1 - j, by omega⟩ : Fin (4 * k + 1)) = ⟨M + 1 - 1 - j, by omega⟩ :=
      Fin.ext (by simp only; omega)
    have e2 : ccwEnd hk (j + 1) = ⟨if M + 1 - 1 - j = 0 then M else M + 1 - 1 - j - 1, by
        split_ifs <;> omega⟩ := by
      refine Fin.ext ?_
      simp only [ccwEnd, hM]
      rcases Nat.lt_or_ge (j + 1) (M + 1) with h | h
      · rw [Nat.mod_eq_of_lt h, if_neg (by omega)]
        omega
      · rw [show j + 1 = M + 1 by omega, Nat.mod_self, if_pos (by omega)]
        omega
    have e3 : ccwEnd hk j = ⟨M + 1 - 1 - j, by omega⟩ := by
      refine Fin.ext ?_
      simp only [ccwEnd, hM, Nat.mod_eq_of_lt hj]
    rw [e1, e2, e3]
  have hsum : ∀ F : ℤ → ℤ → ℤ → ℤ,
      (∑ q : Fin (4 * k), F (n (H.sectorPoint q.castSucc)) (n (H.sectorPoint q.succ))
        (endSign Z q)) = ∑ i ∈ Finset.range (M + 1), F (s i) (s (i + 1)) (σ i) := by
    intro F
    rw [← hM, ← Fin.sum_univ_eq_sum_range (fun i => F (s i) (s (i + 1)) (σ i))]
    refine Finset.sum_congr rfl fun q _ => ?_
    have := q.2
    simp only [s, σ]
    rw [dif_pos (by omega), dif_pos (by omega), dif_pos q.2]
    rfl
  have hend : 2 * endSum H n = ∑ q : Fin (4 * k),
      (1 + endSign Z q) * (n (H.sectorPoint q.succ) - n (H.sectorPoint q.castSucc)) := by
    rw [endSum, Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun q _ => ?_
    rcases endSign_eq (Z := Z) q with h | h <;> rw [h] <;> norm_num
  rw [hlhs, hend, hsum fun a b _ => a + b, hsum fun a b e => (1 + e) * (b - a)]
  have h1 := sum_round s σ hsz
  have h2 : ∑ i ∈ Finset.range (M + 1), s (i + 1) = ∑ i ∈ Finset.range (M + 1), s i := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ' s, hsz]
  simp only [add_mul, mul_add, mul_sub, one_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_mul, mul_comm (σ _) (s _)]
  linarith

end BorderedFloer.Strips.Adjunction

end
