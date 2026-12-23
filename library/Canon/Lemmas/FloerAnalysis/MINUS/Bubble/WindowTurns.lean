/-
Turns of maps to the circle along discs near a chain of windows.
-/
import Canon.Lemmas.FloerAnalysis.CPT.StripPath
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Turns along chains of windows

Let maps to the circle be given on a compact space.  If discs converge in ordered windows, drifting
apart, to discs `v j` off finite sets, and outside the windows their slices are near the common
ends of these, an angle of each map eventually increases from the lower to the upper end of the
discs by the sum of its increases along the `v j`: a line of the strip may avoid the finite sets,
and along it the angle is near a lift of one value in each gap and follows the limit in each
window.

## Main results

* `FloerAnalysis.Bubble.abs_sub_lift_lt`: the angle stays near one lift in each gap.
* `FloerAnalysis.Bubble.abs_sub_end_lt`: the increase along an end of the line.
* `FloerAnalysis.Bubble.exists_radius_eventually_turn_of_eqOn`: the increases along the whole
  line, for maps on parts of the strip.
* `FloerAnalysis.Bubble.exists_radius_eventually_turn`: the increases along the whole line.
* `FloerAnalysis.Bubble.exists_subchain`: the steps that matter.
-/

open Set Filter Metric Topology HeegaardFloer
open scoped Real unitInterval

noncomputable section

namespace FloerAnalysis.Bubble

/-- Angles of nearby points of the circle differ by an angle with positive cosine. -/
theorem cos_sub_pos_of_dist {x y : ℝ} (h : dist (Circle.exp x) (Circle.exp y) < 1) :
    0 < Real.cos (x - y) := by
  change dist (Circle.exp x : ℂ) (Circle.exp y) < 1 at h
  rw [dist_eq_norm, Circle.coe_exp, Circle.coe_exp] at h
  have h2 := Complex.normSq_eq_norm_sq (Complex.exp (x * Complex.I) - Complex.exp (y * Complex.I))
  rw [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_im] at h2
  have h3 := (sq_lt_one_iff₀ (norm_nonneg _)).2 h
  rw [Real.cos_sub]
  nlinarith [Real.sin_sq_add_cos_sq x, Real.sin_sq_add_cos_sq y]

/-- On a connected set an angle with positive cosine that is below a half turn somewhere is below
a quarter turn everywhere. -/
theorem abs_lt_of_cos_pos {D : ℝ → ℝ} {s : Set ℝ} (hs : IsPreconnected s) (hD : ContinuousOn D s)
    (hcos : ∀ t ∈ s, 0 < Real.cos (D t)) {a : ℝ} (ha : a ∈ s) (h : |D a| < π) {t : ℝ}
    (ht : t ∈ s) : |D t| < π / 2 := by
  have hne : ∀ τ ∈ s, |D τ| ≠ π / 2 := fun τ hτ he => by
    have h0 := hcos τ hτ
    rw [← Real.cos_abs, he, Real.cos_pi_div_two] at h0
    exact h0.false
  have hlt : |D a| < π / 2 := by
    by_contra hge
    have h0 := hcos a ha
    rw [← Real.cos_abs] at h0
    exact h0.not_ge (Real.cos_nonpos_of_pi_div_two_le_of_le (not_lt.1 hge) (by linarith))
  by_contra hge
  obtain ⟨τ, hτ, hτ'⟩ := hs.intermediate_value ha ht hD.abs ⟨hlt.le, not_lt.1 hge⟩
  exact hne τ hτ hτ'

/-- An angle on a set of times that contains the windows, near one value in each gap and following
angles `Θ j` in the windows, stays near the lifts `C j` of these values that increase with the
`Θ j`, if it does so at one time below all windows. -/
theorem abs_sub_lift_lt {k : ℕ} {R : ℝ} (hR : 0 ≤ R) {c : Fin k → ℝ}
    (hc : ∀ i j, i < j → c i + R ≤ c j - R) {s : Set ℝ} (hs : s.OrdConnected)
    (hcs : ∀ i, Icc (c i - R) (c i + R) ⊆ s) {Φ : ℝ → ℝ} (hΦ : Continuous Φ)
    {z : Fin (k + 1) → Circle}
    (hgap : ∀ (j : Fin (k + 1)) (t : ℝ), t ∈ s → (∀ i, i.castSucc < j → c i + R ≤ t) →
      (∀ i, j ≤ i.castSucc → t ≤ c i - R) → dist (Circle.exp (Φ t)) (z j) < 1)
    {Θ : Fin k → ℝ → ℝ} (hΘ : ∀ j, Continuous (Θ j)) {a b : Fin k → ℝ}
    (ha : ∀ j, Tendsto (Θ j) atBot (𝓝 (a j))) (hb : ∀ j, Tendsto (Θ j) atTop (𝓝 (b j)))
    (hza : ∀ j, Circle.exp (a j) = z j.castSucc) (hzb : ∀ j, Circle.exp (b j) = z j.succ)
    (hwin : ∀ j, ∀ τ ∈ Icc (-R) R, dist (Circle.exp (Φ (c j + τ))) (Circle.exp (Θ j τ)) < 1)
    (hlow : ∀ j, ∀ τ ≤ -R, dist (Circle.exp (Θ j τ)) (z j.castSucc) < 1)
    (hhigh : ∀ j, ∀ τ ≥ R, dist (Circle.exp (Θ j τ)) (z j.succ) < 1)
    {C : Fin (k + 1) → ℝ} (hC : ∀ j, Circle.exp (C j) = z j)
    (hCs : ∀ j, C j.succ = C j.castSucc + (b j - a j))
    {t₀ : ℝ} (ht₀ : t₀ ∈ s) (hlt₀ : ∀ i, t₀ ≤ c i - R) (h₀ : |Φ t₀ - C 0| < π)
    (j : Fin (k + 1)) {t : ℝ} (ht : t ∈ s) (hlo : ∀ i, i.castSucc < j → c i + R ≤ t)
    (hhi : ∀ i, j ≤ i.castSucc → t ≤ c i - R) : |Φ t - C j| < π / 2 := by
  set gap : Fin (k + 1) → Set ℝ := fun j =>
    s ∩ {t | (∀ i, i.castSucc < j → c i + R ≤ t) ∧ ∀ i, j ≤ i.castSucc → t ≤ c i - R}
  have hconn : ∀ j, IsPreconnected (gap j) := fun j => isPreconnected_iff_ordConnected.2 <|
    hs.inter ⟨fun t ht t' ht' τ hτ => ⟨fun i hi => (ht.1 i hi).trans hτ.1,
      fun i hi => hτ.2.trans (ht'.2 i hi)⟩⟩
  have hprop : ∀ j t₀, t₀ ∈ gap j → |Φ t₀ - C j| < π → ∀ t ∈ gap j, |Φ t - C j| < π / 2 :=
    fun j t₀ h₀ h t ht => abs_lt_of_cos_pos (D := fun t => Φ t - C j) (hconn j)
      (hΦ.sub continuous_const).continuousOn
      (fun τ hτ => cos_sub_pos_of_dist (by rw [hC]; exact hgap j τ hτ.1 hτ.2.1 hτ.2.2)) h₀ h ht
  -- every gap is near its lift
  suffices hnear : ∀ j, ∀ t ∈ gap j, |Φ t - C j| < π / 2 from hnear j t ⟨ht, hlo, hhi⟩
  intro j
  induction j using Fin.induction with
  | zero =>
    exact hprop 0 t₀ ⟨ht₀, fun i hi => absurd hi (Fin.not_lt_zero _), fun i _ => hlt₀ i⟩ h₀
  | succ i ih =>
    have h₁ : c i + -R ∈ gap i.castSucc := ⟨hcs i ⟨by linarith, by linarith⟩, fun l hl => by
      linarith [hc l i (Fin.castSucc_lt_castSucc_iff.1 hl)], fun l hl => by
      rcases (Fin.castSucc_le_castSucc_iff.1 hl).eq_or_lt with rfl | h
      · linarith
      · linarith [hc i l h]⟩
    have h₂ : c i + R ∈ gap i.succ := ⟨hcs i ⟨by linarith, le_rfl⟩, fun l hl => by
      rcases (Fin.castSucc_lt_succ_iff.1 hl).eq_or_lt with rfl | h
      · linarith
      · linarith [hc l i h], fun l hl => hc i l (Fin.succ_le_castSucc_iff.1 hl)⟩
    have hend : ∀ {s : Set ℝ} {l : Filter ℝ} {A : ℝ}, IsPreconnected s → l.NeBot → s ∈ l →
        Tendsto (Θ i) l (𝓝 A) → (∀ τ ∈ s, dist (Circle.exp (Θ i τ)) (Circle.exp A) < 1) →
        ∀ τ ∈ s, |Θ i τ - A| < π / 2 := by
      intro s l A hs hl hsl hA hd τ hτ
      obtain ⟨τ₀, h₀, hs₀⟩ := (((hA.sub_const A).abs).eventually_lt_const (u := π)
        (by simpa using Real.pi_pos) |>.and hsl).exists
      exact abs_lt_of_cos_pos (D := fun τ => Θ i τ - A) hs ((hΘ i).sub continuous_const).continuousOn
        (fun ν hν => cos_sub_pos_of_dist (hd ν hν)) hs₀ h₀ hτ
    have hlo : |Θ i (-R) - a i| < π / 2 := hend isPreconnected_Iic atBot_neBot
      (Iic_mem_atBot (-R)) (ha i) (fun τ hτ => by rw [hza]; exact hlow i τ hτ) _ self_mem_Iic
    have hhi : |Θ i R - b i| < π / 2 := hend isPreconnected_Ici atTop_neBot
      (Ici_mem_atTop R) (hb i) (fun τ hτ => by rw [hzb]; exact hhigh i τ hτ) _ self_mem_Ici
    have hD := abs_lt_of_cos_pos (D := fun τ => Φ (c i + τ) - Θ i τ - (C i.castSucc - a i))
      isPreconnected_Icc
      ((((hΦ.comp (continuous_const.add continuous_id)).sub (hΘ i)).sub continuous_const
        ).continuousOn)
      (fun τ hτ => by
        obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 ((hC i.castSucc).trans (hza i).symm)
        rw [show C i.castSucc - a i = m * (2 * π) by linarith, Real.cos_sub_int_mul_two_pi]
        exact cos_sub_pos_of_dist (hwin i τ hτ))
      (left_mem_Icc.2 (by linarith)) (abs_lt.2 ⟨by
        linarith [(abs_lt.1 (ih _ h₁)).1, (abs_lt.1 hlo).2], by
        linarith [(abs_lt.1 (ih _ h₁)).2, (abs_lt.1 hlo).1]⟩) (right_mem_Icc.2 (by linarith))
    refine hprop _ _ h₂ (abs_lt.2 ⟨?_, ?_⟩) <;> rw [hCs] <;>
      linarith [(abs_lt.1 hD).1, (abs_lt.1 hD).2, (abs_lt.1 hhi).1, (abs_lt.1 hhi).2]

/-- Lifts of the values in the gaps that increase with given angles of the windows. -/
theorem exists_gap_lifts {k : ℕ} {z : Fin (k + 1) → Circle} {a b : Fin k → ℝ}
    (hza : ∀ j, Circle.exp (a j) = z j.castSucc) (hzb : ∀ j, Circle.exp (b j) = z j.succ)
    {L : ℝ} (hL : Circle.exp L = z 0) :
    ∃ C : Fin (k + 1) → ℝ, C 0 = L ∧ (∀ j, Circle.exp (C j) = z j) ∧
      (∀ j, C j.succ = C j.castSucc + (b j - a j)) ∧
      C (Fin.last k) = L + ∑ j, (b j - a j) := by
  let C : Fin (k + 1) → ℝ := Fin.induction L fun j prev => prev + (b j - a j)
  have hC0 : C 0 = L := Fin.induction_zero _ _
  have hCs : ∀ j, C j.succ = C j.castSucc + (b j - a j) := fun j => Fin.induction_succ _ _ j
  refine ⟨C, hC0, fun j => ?_, hCs, ?_⟩
  · induction j using Fin.induction with
    | zero => rw [hC0, hL]
    | succ j ih => rw [hCs, Circle.exp_add, Circle.exp_sub, ih, hza, hzb, mul_div_cancel]
  · have h := (Fin.sum_univ_castSucc C).symm.trans (Fin.sum_univ_succ C)
    simp only [hCs, hC0, Finset.sum_add_distrib] at h
    linarith

/-- Lifts of one point of the circle at distance less than a whole turn are equal. -/
theorem eq_of_exp_eq_of_abs_sub_lt {x y : ℝ} (he : Circle.exp x = Circle.exp y)
    (h : |x - y| < 2 * π) : x = y := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 he
  rcases eq_or_ne m 0 with rfl | h0
  · simpa using hm
  · have h1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs h0
    rw [hm, add_sub_cancel_left, abs_mul, abs_of_pos Real.two_pi_pos] at h
    nlinarith [Real.pi_pos]

/-- An angle that is near one value in each gap between windows and follows angles `Θ j` in the
windows increases by the sum of their increases. -/
theorem increase_eq_sum {k : ℕ} {R : ℝ} (hR : 0 ≤ R) {c : Fin k → ℝ}
    (hc : ∀ i j, i < j → c i + R ≤ c j - R) {Φ : ℝ → ℝ} (hΦ : Continuous Φ) {L L' : ℝ}
    (hbot : Tendsto Φ atBot (𝓝 L)) (htop : Tendsto Φ atTop (𝓝 L')) {z : Fin (k + 1) → Circle}
    (hL : Circle.exp L = z 0) (hL' : Circle.exp L' = z (Fin.last k))
    (hgap : ∀ (j : Fin (k + 1)) (t : ℝ), (∀ i, i.castSucc < j → c i + R ≤ t) →
      (∀ i, j ≤ i.castSucc → t ≤ c i - R) → dist (Circle.exp (Φ t)) (z j) < 1)
    {Θ : Fin k → ℝ → ℝ} (hΘ : ∀ j, Continuous (Θ j)) {a b : Fin k → ℝ}
    (ha : ∀ j, Tendsto (Θ j) atBot (𝓝 (a j))) (hb : ∀ j, Tendsto (Θ j) atTop (𝓝 (b j)))
    (hza : ∀ j, Circle.exp (a j) = z j.castSucc) (hzb : ∀ j, Circle.exp (b j) = z j.succ)
    (hwin : ∀ j, ∀ τ ∈ Icc (-R) R, dist (Circle.exp (Φ (c j + τ))) (Circle.exp (Θ j τ)) < 1)
    (hlow : ∀ j, ∀ τ ≤ -R, dist (Circle.exp (Θ j τ)) (z j.castSucc) < 1)
    (hhigh : ∀ j, ∀ τ ≥ R, dist (Circle.exp (Θ j τ)) (z j.succ) < 1) :
    L' - L = ∑ j, (b j - a j) := by
  obtain ⟨C, hC0, hC, hCs, hClast⟩ := exists_gap_lifts hza hzb hL
  obtain ⟨t₀, h₀, hlt₀⟩ := (((hbot.sub_const L).abs.eventually_lt_const (u := π)
    (by simpa using Real.pi_pos)).and (eventually_all.2 fun i => eventually_le_atBot (c i - R))
    ).exists
  have hnear := abs_sub_lift_lt hR hc (s := univ) ordConnected_univ (fun _ => subset_univ _) hΦ
    (fun j t _ => hgap j t) hΘ ha hb hza hzb hwin hlow hhigh hC hCs (mem_univ t₀) hlt₀
    (by rwa [hC0])
  -- at the upper end
  have hlast : |L' - C (Fin.last k)| ≤ π / 2 :=
    le_of_tendsto ((htop.sub_const _).abs) <| mem_of_superset
      (eventually_all.2 fun i => eventually_ge_atTop (c i + R)) fun t ht => (hnear (Fin.last k)
        (mem_univ t) (fun i _ => ht i)
        fun i hi => absurd hi (not_le.2 (Fin.castSucc_lt_last i))).le
  rw [eq_of_exp_eq_of_abs_sub_lt (hL'.trans (hC _).symm) (by linarith [Real.pi_pos]), hClast]
  ring

/-- On the half line beyond `R₀` in the direction `η = ±1`, an angle as in `increase_eq_sum` with
limit `L` at infinity is near `L - η ∑ (b j - a j)` at the time `η R₀`, if it is near a lift of the
value in the gap there. -/
theorem abs_sub_end_lt {k : ℕ} {R : ℝ} (hR : 0 ≤ R) {c : Fin k → ℝ}
    (hc : ∀ i j, i < j → c i + R ≤ c j - R) {η : ℝ} (hη : η = 1 ∨ η = -1) {R₀ : ℝ}
    (hR₀ : ∀ i, R₀ + R ≤ η * c i) {Φ : ℝ → ℝ} (hΦ : Continuous Φ) {L : ℝ}
    (hlim : Tendsto (fun t => Φ (η * t)) atTop (𝓝 L)) {z : Fin (k + 1) → Circle}
    (hL : η = 1 ∧ Circle.exp L = z (Fin.last k) ∨ η = -1 ∧ Circle.exp L = z 0)
    (hgap : ∀ (j : Fin (k + 1)) (t : ℝ), R₀ ≤ η * t → (∀ i, i.castSucc < j → c i + R ≤ t) →
      (∀ i, j ≤ i.castSucc → t ≤ c i - R) → dist (Circle.exp (Φ t)) (z j) < 1)
    {Θ : Fin k → ℝ → ℝ} (hΘ : ∀ j, Continuous (Θ j)) {a b : Fin k → ℝ}
    (ha : ∀ j, Tendsto (Θ j) atBot (𝓝 (a j))) (hb : ∀ j, Tendsto (Θ j) atTop (𝓝 (b j)))
    (hza : ∀ j, Circle.exp (a j) = z j.castSucc) (hzb : ∀ j, Circle.exp (b j) = z j.succ)
    (hwin : ∀ j, ∀ τ ∈ Icc (-R) R, dist (Circle.exp (Φ (c j + τ))) (Circle.exp (Θ j τ)) < 1)
    (hlow : ∀ j, ∀ τ ≤ -R, dist (Circle.exp (Θ j τ)) (z j.castSucc) < 1)
    (hhigh : ∀ j, ∀ τ ≥ R, dist (Circle.exp (Θ j τ)) (z j.succ) < 1) :
    |Φ (η * R₀) - (L - η * ∑ j, (b j - a j))| < π / 2 := by
  set s : Set ℝ := {t | R₀ ≤ η * t}
  have hs : s.OrdConnected := ⟨fun t (ht : R₀ ≤ η * t) t' (ht' : R₀ ≤ η * t') τ hτ => by
    show R₀ ≤ η * τ
    rcases hη with rfl | rfl <;> linarith [hτ.1, hτ.2]⟩
  have hcs : ∀ i, Icc (c i - R) (c i + R) ⊆ s := fun i τ hτ => by
    show R₀ ≤ η * τ
    have := hR₀ i
    rcases hη with rfl | rfl <;> linarith [hτ.1, hτ.2]
  have hnear := fun C hC hCs t₀ ht₀ hlt₀ h₀ => abs_sub_lift_lt hR hc hs hcs hΦ hgap hΘ ha hb hza
    hzb hwin hlow hhigh (C := C) hC hCs (t₀ := t₀) ht₀ hlt₀ h₀
  rcases hL with ⟨rfl, hL⟩ | ⟨rfl, hL⟩
  · simp only [one_mul] at hlim hR₀ ⊢
    -- the lift of the value in the first gap that is near the angle
    obtain ⟨C₀, hC₀, hd⟩ : ∃ C₀, Circle.exp C₀ = z 0 ∧ |Φ R₀ - C₀| < π := by
      obtain ⟨θ, hθ⟩ := Circle.exp_surjective (z 0)
      have hper := Real.two_pi_pos
      obtain ⟨m, ⟨hm₁, hm₂⟩, -⟩ := existsUnique_add_zsmul_mem_Ico hper θ (Φ R₀ - π)
      have he : Circle.exp (θ + m • (2 * π)) = z 0 := by
        rw [← hθ, Circle.exp_eq_exp]
        exact ⟨m, by rw [zsmul_eq_mul]⟩
      refine ⟨_, he, lt_of_le_of_ne (abs_le.2 ⟨by linarith, by linarith⟩) fun heq => ?_⟩
      have hd := cos_sub_pos_of_dist (x := Φ R₀) (y := θ + m • (2 * π)) (by
        rw [he]
        exact hgap 0 R₀ (by simp) (fun i hi => absurd hi (Fin.not_lt_zero _))
          fun i _ => by linarith [hR₀ i])
      rw [← Real.cos_abs, heq, Real.cos_pi] at hd
      norm_num at hd
    obtain ⟨C, hC0, hC, hCs, hClast⟩ := exists_gap_lifts hza hzb hC₀
    have hR₀s : R₀ ∈ s := (one_mul R₀).ge
    have hn := hnear C hC hCs R₀ hR₀s (fun i => by linarith [hR₀ i]) (by rwa [hC0])
    have hlast : |L - C (Fin.last k)| ≤ π / 2 :=
      le_of_tendsto ((hlim.sub_const _).abs) <| mem_of_superset
        ((eventually_ge_atTop R₀).and (eventually_all.2 fun i => eventually_ge_atTop (c i + R)))
        fun t ht => (hn (Fin.last k) (t := t) (by simpa [s] using ht.1) (fun i _ => ht.2 i)
          fun i hi => absurd hi (not_le.2 (Fin.castSucc_lt_last i))).le
    rw [eq_of_exp_eq_of_abs_sub_lt (hL.trans (hC _).symm) (by linarith [Real.pi_pos]), hClast,
      add_sub_cancel_right, ← hC0]
    exact hn 0 hR₀s (fun i hi => absurd hi (Fin.not_lt_zero _)) fun i _ => by linarith [hR₀ i]
  · obtain ⟨C, hC0, hC, hCs, hClast⟩ := exists_gap_lifts hza hzb hL
    obtain ⟨t, h₀, ht, hlt⟩ := ((hlim.sub_const L).abs.eventually_lt_const (u := π)
      (by simpa using Real.pi_pos) |>.and ((eventually_ge_atTop R₀).and
        (eventually_all.2 fun i => eventually_ge_atTop (-(c i - R))))).exists
    simp only [neg_one_mul] at h₀
    have hn := hnear C hC hCs (-t) (by simpa [s] using ht) (fun i => by linarith [hlt i])
      (by rwa [hC0]) (Fin.last k) (t := -R₀) (by simp [s])
      (fun i _ => by linarith [hR₀ i]) fun i hi => absurd hi (not_le.2 (Fin.castSucc_lt_last i))
    rw [hClast] at hn
    rwa [neg_one_mul, neg_one_mul, sub_neg_eq_add]

/-- Finitely many maps to the circle take nearby values at points whose images are close. -/
theorem exists_radius_dist_lt {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {W : Type*} [MetricSpace W] {e : X → W} (he : IsEmbedding e) {ι : Type*} [Finite ι]
    (h : ι → C(X, Circle)) :
    ∃ ρ > 0, ∀ i x y, dist (e x) (e y) < ρ → dist (h i x) (h i y) < 1 := by
  have : CompactSpace (range e) := isCompact_iff_compactSpace.1 (isCompact_range he.continuous)
  have hev : ∀ i, ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ x y, dist (e x) (e y) < ρ →
      dist (h i x) (h i y) < 1 := fun i => by
    obtain ⟨δ, hδ, hδ'⟩ := Metric.uniformContinuous_iff.1
      (CompactSpace.uniformContinuous_of_continuous
        ((h i).continuous.comp he.toHomeomorph.symm.continuous)) 1 one_pos
    filter_upwards [Ioo_mem_nhdsGT hδ] with ρ hρ x y hxy
    have := @hδ' (he.toHomeomorph x) (he.toHomeomorph y) (hxy.trans hρ.2)
    simpa using this
  obtain ⟨ρ, hρ, hρ'⟩ :=
    ((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)).and (eventually_all.2 hev)).exists
  exact ⟨ρ, hρ, hρ'⟩

/-- **Turns along chains of windows.**  Let maps be given on parts of the strip and maps of the
disc to the circle that agree there with their composites.  Near enough to the common ends in the
gaps, the angles of the latter increase as along the chain of the limits in the windows. -/
theorem exists_radius_eventually_turn_of_eqOn {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {W : Type*} [MetricSpace W] {e : X → W} (he : IsEmbedding e) {ι : Type*} [Finite ι]
    (h : ι → C(X, Circle)) :
    ∃ ρ > 0, ∀ {k : ℕ} {R : ℝ} {c : ℕ → Fin k → ℝ} {B : Fin k → Set (ℝ × ℝ)}
      {u : ℕ → ℝ × ℝ → X} {O : ℕ → Set (ℝ × ℝ)} {G : ℕ → ι → C(closedBall (0 : ℂ) 1, Circle)}
      {v : Fin k → C(closedBall (0 : ℂ) 1, X)} {p : Fin (k + 1) → X},
      (∀ i j, i < j → Tendsto (fun n => c n j - c n i) atTop atTop) → (∀ j, (B j).Finite) →
      (∀ j, TendstoLocallyUniformlyOn (fun n z => e (u n (z.1, z.2 + c n j)))
        (fun z => e (stripForm (v j) z)) atTop (Icc (0 : ℝ) 1 ×ˢ univ \ B j)) →
      (∀ j, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ univ \ B j, ∃ r > 0, ∀ᶠ n in atTop,
        ∀ y ∈ closedBall z r, (y.1, y.2 + c n j) ∈ O n) →
      (∀ n i, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ univ, z ∈ O n → stripForm (G n i) z = h i (u n z)) →
      (∀ n i, G n i StripPath.bottomPoint = h i (p 0) ∧
        G n i StripPath.topPoint = h i (p (Fin.last k))) →
      (∀ j, v j StripPath.bottomPoint = p j.castSucc ∧ v j StripPath.topPoint = p j.succ) →
      (∀ᶠ n in atTop, ∀ (j : Fin (k + 1)) (t : ℝ), (∀ i, i.castSucc < j → c n i + R ≤ t) →
        (∀ i, j ≤ i.castSucc → t ≤ c n i - R) →
          ∀ s ∈ Icc (0 : ℝ) 1, (s, t) ∈ O n ∧ dist (e (u n (s, t))) (e (p j)) < ρ) →
      ∀ᶠ n in atTop, ∀ i (Θ : C(closedBall (0 : ℂ) 1, ℝ))
        (Θ' : Fin k → C(closedBall (0 : ℂ) 1, ℝ)),
        (∀ z, Circle.exp (Θ z) = G n i z) → (∀ j z, Circle.exp (Θ' j z) = h i (v j z)) →
        Θ StripPath.topPoint - Θ StripPath.bottomPoint =
          ∑ j, (Θ' j StripPath.topPoint - Θ' j StripPath.bottomPoint) := by
  obtain ⟨ρ, hρ, hh⟩ := exists_radius_dist_lt he h
  refine ⟨ρ, hρ, fun {k R c B u O G v p} hdrift hB hlim hO hG hends hv hfar => ?_⟩
  -- a line of the strip off the finite sets
  obtain ⟨s₀, hs₀, hs₀B⟩ : ∃ s₀ ∈ Icc (0 : ℝ) 1, ∀ j, ∀ z ∈ B j, z.1 ≠ s₀ := by
    obtain ⟨s₀, hs₀, hs₀'⟩ := ((Icc_infinite zero_lt_one).sdiff
      ((finite_iUnion hB).image Prod.fst)).nonempty
    exact ⟨s₀, hs₀, fun j z hz he' => hs₀' ⟨z, mem_iUnion.2 ⟨j, hz⟩, he'⟩⟩
  let pt : ℝ → closedBall (0 : ℂ) 1 := fun t => StripPath.stripPoint (t, ⟨s₀, hs₀⟩)
  have hpt : Continuous pt := StripPath.stripPoint.continuous.comp (by fun_prop)
  have hbot : Tendsto pt atBot (𝓝 StripPath.bottomPoint) := fun U hU => by
    obtain ⟨R', hR'⟩ := StripPath.exists_forall_mem_bottom hU
    exact mem_map.2 (mem_of_superset (Iic_mem_atBot R') fun t ht => hR' _ ht)
  have htop : Tendsto pt atTop (𝓝 StripPath.topPoint) := fun U hU => by
    obtain ⟨R', hR'⟩ := StripPath.exists_forall_mem_top hU
    exact mem_map.2 (mem_of_superset (Ici_mem_atTop R') fun t ht => hR' _ ht)
  have hval : ∀ (w : C(closedBall (0 : ℂ) 1, X)) t, stripForm w (s₀, t) = w (pt t) := fun w t =>
    (StripPath.stripArc_eq_stripForm w t ⟨s₀, hs₀⟩).symm
  have hvalG : ∀ n i t, (s₀, t) ∈ O n → G n i (pt t) = h i (u n (s₀, t)) := fun n i t ht =>
    (StripPath.stripArc_eq_stripForm (G n i) t ⟨s₀, hs₀⟩).trans
      (hG n i _ ⟨hs₀, mem_univ _⟩ ht)
  -- the limits are near their ends far out
  obtain ⟨R₁, ⟨hR₁, hR₁0⟩, hlo, hhi⟩ : ∃ R₁, (R ≤ R₁ ∧ 0 ≤ R₁) ∧
      (∀ j, ∀ τ ≤ -R₁, dist (e (v j (pt τ))) (e (p j.castSucc)) < ρ) ∧
      ∀ j, ∀ τ ≥ R₁, dist (e (v j (pt τ))) (e (p j.succ)) < ρ := by
    have h1 : ∀ᶠ R₁ : ℝ in atTop, ∀ j, ∀ τ ≤ -R₁,
        dist (e (v j (pt τ))) (e (p j.castSucc)) < ρ := eventually_all.2 fun j => by
      obtain ⟨M, hM⟩ := eventually_atBot.1 ((((he.continuous.comp (v j).continuous).tendsto
        _).comp hbot).eventually (ball_mem_nhds _ hρ))
      filter_upwards [eventually_ge_atTop (-M)] with R₁ hR₁ τ hτ
      simpa [(hv j).1] using hM τ (by linarith)
    have h2 : ∀ᶠ R₁ : ℝ in atTop, ∀ j, ∀ τ ≥ R₁,
        dist (e (v j (pt τ))) (e (p j.succ)) < ρ := eventually_all.2 fun j => by
      obtain ⟨M, hM⟩ := eventually_atTop.1 ((((he.continuous.comp (v j).continuous).tendsto
        _).comp htop).eventually (ball_mem_nhds _ hρ))
      filter_upwards [eventually_ge_atTop M] with R₁ hR₁ τ hτ
      simpa [(hv j).2] using hM τ (hR₁.trans hτ)
    exact (((eventually_ge_atTop R).and (eventually_ge_atTop 0)).and (h1.and h2)).exists
  have hsep : ∀ᶠ n in atTop, ∀ i j : Fin k, i < j → c n i + R₁ ≤ c n j - R₁ :=
    eventually_all.2 fun i => eventually_all.2 fun j => by
      by_cases hij : i < j
      · exact ((hdrift i j hij).eventually_ge_atTop (2 * R₁)).mono fun n hn _ => by linarith
      · exact Eventually.of_forall fun n h' => absurd h' hij
  have hwin : ∀ᶠ n in atTop, ∀ j, ∀ τ ∈ Icc (-R₁) R₁, (s₀, c n j + τ) ∈ O n ∧
      dist (e (u n (s₀, c n j + τ))) (e (v j (pt τ))) < ρ := eventually_all.2 fun j => by
    have hK : IsCompact ((fun τ : ℝ => (s₀, τ)) '' Icc (-R₁) R₁) :=
      isCompact_Icc.image (by fun_prop)
    have hsub : (fun τ : ℝ => (s₀, τ)) '' Icc (-R₁) R₁ ⊆ Icc (0 : ℝ) 1 ×ˢ univ \ B j := by
      rintro _ ⟨τ, -, rfl⟩
      exact ⟨⟨hs₀, mem_univ _⟩, fun hz => hs₀B j _ hz rfl⟩
    choose r hr hrO using fun z hz => hO j z (hsub hz)
    obtain ⟨F, hF⟩ := hK.elim_nhds_subcover' (fun z hz => closedBall z (r z hz))
      fun z hz => closedBall_mem_nhds z (hr z hz)
    filter_upwards [(Finset.eventually_all F).2 fun z _ => hrO z.1 z.2,
      Metric.tendstoUniformlyOn_iff.1
        ((tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).1 ((hlim j).mono hsub))
        ρ hρ] with n hn hn' τ hτ
    obtain ⟨z, hz, hτz⟩ := mem_iUnion₂.1 (hF (mem_image_of_mem _ hτ))
    have h1 := hn z hz _ hτz
    have h2 := hn' _ (mem_image_of_mem _ hτ)
    rw [add_comm] at h1
    rw [hval, dist_comm, add_comm] at h2
    exact ⟨h1, h2⟩
  filter_upwards [hsep, hwin, hfar] with n hsep hwin hfar i Θ Θ' hΘ hΘ'
  refine increase_eq_sum (z := fun j => h i (p j)) hR₁0 hsep (Θ.continuous.comp hpt)
    ((Θ.continuous.tendsto _).comp hbot) ((Θ.continuous.tendsto _).comp htop)
    (by rw [hΘ, (hends n i).1]) (by rw [hΘ, (hends n i).2]) (fun j t h1 h2 => ?_)
    (fun j => (Θ' j).continuous.comp hpt) (fun j => ((Θ' j).continuous.tendsto _).comp hbot)
    (fun j => ((Θ' j).continuous.tendsto _).comp htop) (fun j => by rw [hΘ', (hv j).1])
    (fun j => by rw [hΘ', (hv j).2]) (fun j τ hτ => ?_) (fun j τ hτ => ?_) fun j τ hτ => ?_
  · simp only [Function.comp_apply, hΘ]
    obtain ⟨hO', hd⟩ := hfar j t (fun l hl => le_trans (by linarith) (h1 l hl))
      (fun l hl => le_trans (h2 l hl) (by linarith)) s₀ hs₀
    rw [hvalG n i t hO']
    exact hh i _ _ hd
  · simp only [Function.comp_apply, hΘ, hΘ']
    rw [hvalG n i _ (hwin j τ hτ).1]
    exact hh i _ _ (hwin j τ hτ).2
  · simp only [Function.comp_apply, hΘ']
    exact hh i _ _ (hlo j τ hτ)
  · simp only [Function.comp_apply, hΘ']
    exact hh i _ _ (hhi j τ hτ)

/-- **Turns along chains of windows of discs.**  Near enough to the common ends in the gaps,
angles of maps to the circle increase along the discs as along the chain of their limits. -/
theorem exists_radius_eventually_turn {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {W : Type*} [MetricSpace W] {e : X → W} (he : IsEmbedding e) {ι : Type*} [Finite ι]
    (h : ι → C(X, Circle)) :
    ∃ ρ > 0, ∀ {k : ℕ} {R : ℝ} {c : ℕ → Fin k → ℝ} {B : Fin k → Set (ℝ × ℝ)}
      {u : ℕ → C(closedBall (0 : ℂ) 1, X)} {v : Fin k → C(closedBall (0 : ℂ) 1, X)}
      {p : Fin (k + 1) → X},
      (∀ i j, i < j → Tendsto (fun n => c n j - c n i) atTop atTop) → (∀ j, (B j).Finite) →
      (∀ j, TendstoLocallyUniformlyOn (fun n z => e (stripForm (u n) (z.1, z.2 + c n j)))
        (fun z => e (stripForm (v j) z)) atTop (Icc (0 : ℝ) 1 ×ˢ univ \ B j)) →
      (∀ n, u n StripPath.bottomPoint = p 0 ∧ u n StripPath.topPoint = p (Fin.last k)) →
      (∀ j, v j StripPath.bottomPoint = p j.castSucc ∧ v j StripPath.topPoint = p j.succ) →
      (∀ᶠ n in atTop, ∀ (j : Fin (k + 1)) (t : ℝ), (∀ i, i.castSucc < j → c n i + R ≤ t) →
        (∀ i, j ≤ i.castSucc → t ≤ c n i - R) →
          ∀ s ∈ Icc (0 : ℝ) 1, dist (e (stripForm (u n) (s, t))) (e (p j)) < ρ) →
      ∀ᶠ n in atTop, ∀ i (Θ : C(closedBall (0 : ℂ) 1, ℝ))
        (Θ' : Fin k → C(closedBall (0 : ℂ) 1, ℝ)),
        (∀ z, Circle.exp (Θ z) = h i (u n z)) → (∀ j z, Circle.exp (Θ' j z) = h i (v j z)) →
        Θ StripPath.topPoint - Θ StripPath.bottomPoint =
          ∑ j, (Θ' j StripPath.topPoint - Θ' j StripPath.bottomPoint) := by
  obtain ⟨ρ, hρ, hmain⟩ := exists_radius_eventually_turn_of_eqOn he h
  refine ⟨ρ, hρ, fun {k R c B u v p} hdrift hB hlim hu hv hfar => ?_⟩
  exact hmain (u := fun n => stripForm (u n)) (O := fun _ => univ)
    (G := fun n i => (h i).comp (u n)) hdrift hB hlim
    (fun j z _ => ⟨1, one_pos, Eventually.of_forall fun n y _ => mem_univ _⟩)
    (fun n i z _ _ => by
      simp only [stripForm, diskExtension]
      split_ifs <;> rfl) (fun n i => ⟨congrArg (h i) (hu n).1, congrArg (h i) (hu n).2⟩) hv
    (hfar.mono fun n hn j t h1 h2 s hs => ⟨mem_univ _, hn j t h1 h2 s hs⟩)

/-- Leaving out steps of a chain that neither move nor carry anything keeps ends and sum. -/
theorem exists_subchain {P M : Type*} [AddCommMonoid M] {k : ℕ} (p : Fin (k + 1) → P)
    (keep : Fin k → Prop) (f : Fin k → M)
    (h : ∀ j, ¬ keep j → p j.castSucc = p j.succ ∧ f j = 0) :
    ∃ (l : ℕ) (ι : Fin l → Fin k) (p' : Fin (l + 1) → P), Function.Injective ι ∧ p' 0 = p 0 ∧
      p' (Fin.last l) = p (Fin.last k) ∧
      (∀ i, keep (ι i) ∧ p' i.castSucc = p (ι i).castSucc ∧ p' i.succ = p (ι i).succ) ∧
      ∑ i, f (ι i) = ∑ j, f j := by
  induction k with
  | zero => exact ⟨0, id, p, fun _ _ h => h, rfl, rfl, fun i => i.elim0, rfl⟩
  | succ k ih =>
    obtain ⟨l, ι, p', hinj, h0, h1, hι, hsum⟩ := ih (p ∘ Fin.succ) (keep ∘ Fin.succ)
      (f ∘ Fin.succ) fun j hj => h j.succ hj
    have hstep : ∀ i, keep (ι i).succ ∧ p' i.castSucc = p (ι i).succ.castSucc ∧
        p' i.succ = p (ι i).succ.succ := fun i =>
      ⟨(hι i).1, by rw [← Fin.succ_castSucc]; exact (hι i).2.1, (hι i).2.2⟩
    by_cases hk : keep 0
    · refine ⟨l + 1, Fin.cons 0 (Fin.succ ∘ ι), Fin.cons (p 0) p', Fin.cons_injective_iff.2
        ⟨fun ⟨i, hi⟩ => Fin.succ_ne_zero _ hi, (Fin.succ_injective k).comp hinj⟩,
        rfl, ?_, fun i => ?_, ?_⟩
      · rw [← Fin.succ_last, Fin.cons_succ, h1]
        rfl
      · refine Fin.cases ?_ (fun i => ?_) i
        · exact ⟨hk, rfl, by rw [Fin.cons_zero, Fin.cons_succ, h0]; rfl⟩
        · simpa only [Fin.cons_succ, Fin.castSucc_succ, Function.comp_apply] using hstep i
      · rw [Fin.sum_univ_succ, Fin.sum_univ_succ (f := f), ← Function.comp_def f Fin.succ, ← hsum]
        simp
    · refine ⟨l, Fin.succ ∘ ι, p', (Fin.succ_injective k).comp hinj, ?_, h1, hstep, ?_⟩
      · rw [h0]
        exact (h 0 hk).1.symm
      · rw [Fin.sum_univ_succ (f := f), (h 0 hk).2, zero_add]
        exact hsum

end FloerAnalysis.Bubble
