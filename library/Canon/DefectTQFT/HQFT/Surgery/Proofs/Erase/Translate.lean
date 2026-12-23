/-
Moving the page discs about a family of strands by translations.
-/
import Canon.Braid.Closure
import Canon.Lemmas.IsotopyExtension.Ambient
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Translations of the page discs about moving strands

A family of strands around the axis, one point of each page for each of them, moves smoothly with
time, the points of one page at distance at least `1`.  An ambient isotopy of space keeps every
page and translates the square about each strand with it.  Where the strands stand still on the
line at height `0` it keeps heights and translates every run of strands at distance `1` as one
rectangle.

## Main results

* `ShortProofs.SurgeryHQFT.exists_isotopy_translate_strands`: the isotopy.
-/

open Set Function Metric IsotopyExtension Braid Braid.ClosedBraid
open scoped ContDiff NNReal Topology

noncomputable section

namespace ShortProofs.SurgeryHQFT

/-- A bump whose translates by the integers add up to `1`. -/
private def edge (t : ℝ) : ℝ :=
  Real.smoothTransition (4 * t + 5 / 2) * Real.smoothTransition (5 / 2 - 4 * t)

private theorem edge_eq_one {t : ℝ} (h : |t| ≤ 3 / 8) : edge t = 1 := by
  obtain ⟨h₁, h₂⟩ := abs_le.1 h
  rw [edge, Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.one_of_one_le (by linarith), mul_one]

private theorem edge_eq_zero {t : ℝ} (h : 5 / 8 ≤ |t|) : edge t = 0 := by
  rcases le_abs.1 h with h | h
  · rw [edge, Real.smoothTransition.zero_of_nonpos (x := 5 / 2 - 4 * t) (by linarith), mul_zero]
  · rw [edge, Real.smoothTransition.zero_of_nonpos (x := 4 * t + 5 / 2) (by linarith), zero_mul]

private theorem edge_add_edge_sub_one {t : ℝ} (h₁ : 3 / 8 ≤ t) (h₂ : t ≤ 5 / 8) :
    edge t + edge (t - 1) = 1 := by
  rw [edge, edge, Real.smoothTransition.one_of_one_le (x := 4 * t + 5 / 2) (by linarith),
    Real.smoothTransition.one_of_one_le (x := 5 / 2 - 4 * (t - 1)) (by linarith), one_mul,
    mul_one, show 4 * (t - 1) + 5 / 2 = 1 - (5 / 2 - 4 * t) by ring]
  have hd := Real.smoothTransition.pos_denom (5 / 2 - 4 * t)
  simp only [Real.smoothTransition, sub_sub_cancel]
  rw [add_comm (expNegInvGlue (1 - _)), ← add_div, div_self hd.ne']

private theorem sum_edge_eq_one : ∀ (r : ℕ) {t : ℝ}, -r - 3 / 8 ≤ t → t ≤ 3 / 8 →
    ∑ j : Fin (r + 1), edge (t + j) = 1
  | 0, t, h₁, h₂ => by
    simp [edge_eq_one (abs_le.2 ⟨by push_cast at h₁; linarith, h₂⟩)]
  | r + 1, t, h₁, h₂ => by
    push_cast at h₁
    rw [Fin.sum_univ_castSucc, Fin.val_last]
    simp only [Fin.val_castSucc]
    rcases le_total (5 / 8) (t + (r + 1 : ℕ)) with h | h
    · rw [edge_eq_zero (le_abs.2 (Or.inl h)), add_zero]
      push_cast at h
      exact sum_edge_eq_one r (by linarith) h₂
    push_cast at h ⊢
    rw [Fin.sum_univ_castSucc, Finset.sum_eq_zero fun j _ => edge_eq_zero (le_abs.2 (Or.inr ?_))]
    · simp only [Fin.val_last, zero_add]
      rcases le_total (t + (r + 1)) (3 / 8) with h' | h'
      · rw [edge_eq_one (t := t + (r + 1)) (abs_le.2 ⟨by linarith, h'⟩),
          edge_eq_zero (t := t + r) (le_abs.2 (Or.inr (by linarith))), zero_add]
      · rw [show t + r = t + (r + 1) - 1 by ring, add_comm, edge_add_edge_sub_one h' h]
    · simp only [Fin.val_castSucc]
      have : ((j : ℕ) : ℝ) + 1 ≤ r := by exact_mod_cast j.isLt
      linarith

/-- A bump in the height. -/
private def cap (z : ℝ) : ℝ :=
  Real.smoothTransition (3 - 8 * z) * Real.smoothTransition (3 + 8 * z)

private theorem cap_eq_one {z : ℝ} (h : |z| ≤ 1 / 4) : cap z = 1 := by
  obtain ⟨h₁, h₂⟩ := abs_le.1 h
  rw [cap, Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.one_of_one_le (by linarith), mul_one]

private theorem cap_eq_zero {z : ℝ} (h : 3 / 8 ≤ |z|) : cap z = 0 := by
  rcases le_abs.1 h with h | h
  · rw [cap, Real.smoothTransition.zero_of_nonpos (x := 3 - 8 * z) (by linarith), zero_mul]
  · rw [cap, Real.smoothTransition.zero_of_nonpos (x := 3 + 8 * z) (by linarith), mul_zero]

variable {M : ℕ}

/-- The displacement of the point `p` of the page at the angle `θ` from the time `s₀` to `s`. -/
private def pageShift (P : ℝ → Fin M → ℝ → ℝ × ℝ) (s₀ s θ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  ∑ i, (edge (p.1 - (P s₀ i θ).1) * cap (p.2 - (P s₀ i θ).2)) • (P s i θ - P s₀ i θ)

/-- The same displacement as a vector of space. -/
private def cylShift (P : ℝ → Fin M → ℝ → ℝ × ℝ) (s₀ s θ : ℝ) (p : ℝ × ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  cyl (p + pageShift P s₀ s θ p) θ - cyl p θ

/-- The horizontal part of a point of space, as a complex number. -/
private def planar (x : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  Complex.equivRealProdCLM.symm (x 0, x 1)

/-- The displacement of a point of space. -/
private def shift (P : ℝ → Fin M → ℝ → ℝ × ℝ) (s₀ s : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  cylShift P s₀ s (planar x).arg (‖planar x‖, x 2)

private theorem planar_re (x : EuclideanSpace ℝ (Fin 3)) : (planar x).re = x 0 := by
  simp [planar]

private theorem planar_im (x : EuclideanSpace ℝ (Fin 3)) : (planar x).im = x 1 := by
  simp [planar]

private theorem planar_cyl (p : ℝ × ℝ) (θ : ℝ) :
    planar (cyl p θ) = p.1 * (Complex.cos θ + Complex.sin θ * Complex.I) := by
  refine Complex.ext ?_ ?_ <;>
    simp [planar, cyl, Complex.cos_ofReal_re, Complex.sin_ofReal_re]

private theorem cyl_planar (x : EuclideanSpace ℝ (Fin 3)) :
    cyl (‖planar x‖, x 2) (planar x).arg = x := by
  ext i
  fin_cases i
  · simp [cyl, planar_re]
  · simp [cyl, planar_im]
  · simp [cyl]

section Periodic

variable {π : Equiv.Perm (Fin M)} {P : ℝ → Fin M → ℝ → ℝ × ℝ}
  (hper : ∀ u i θ, P u i (θ + 2 * Real.pi) = P u (π i) θ)
include hper

private theorem periodic_cylShift (s₀ s : ℝ) (p : ℝ × ℝ) :
    Periodic (fun θ => cylShift P s₀ s θ p) (2 * Real.pi) := fun θ => by
  have : pageShift P s₀ s (θ + 2 * Real.pi) p = pageShift P s₀ s θ p := by
    simp only [pageShift, hper]
    exact Equiv.sum_comp π fun i =>
      (edge (p.1 - (P s₀ i θ).1) * cap (p.2 - (P s₀ i θ).2)) • (P s i θ - P s₀ i θ)
  simp only [cylShift, this, cyl, Real.cos_periodic θ, Real.sin_periodic θ]

private theorem cylShift_congr {θ ψ : ℝ} (h : (θ : Real.Angle) = ψ) (s₀ s : ℝ) (p : ℝ × ℝ) :
    cylShift P s₀ s θ p = cylShift P s₀ s ψ p := by
  obtain ⟨m, hm⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 h
  rw [show θ = ψ + m * (2 * Real.pi) by linarith]
  exact (periodic_cylShift hper s₀ s p).int_mul m ψ

/-- The displacement in cylinder coordinates. -/
private theorem shift_cyl {p : ℝ × ℝ} (hp : 0 < p.1) (s₀ s θ : ℝ) :
    shift P s₀ s (cyl p θ) = cyl (p + pageShift P s₀ s θ p) θ - cyl p θ := by
  have hn : ‖planar (cyl p θ)‖ = p.1 := by
    rw [planar_cyl, norm_mul, Complex.norm_cos_add_sin_mul_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hp]
  have ha : ((planar (cyl p θ)).arg : Real.Angle) = θ := by
    rw [planar_cyl]
    simpa using Complex.arg_mul_cos_add_sin_mul_I_coe_angle hp (θ : Real.Angle)
  show cylShift P s₀ s _ _ = cylShift P s₀ s θ p
  rw [hn, cylShift_congr hper ha, show (cyl p θ) 2 = p.2 by simp [cyl]]

end Periodic

/-- Near the axis, high above and far below nothing moves. -/
private theorem pageShift_eq_zero {P : ℝ → Fin M → ℝ → ℝ × ℝ} {s₀ : ℝ} {θ : ℝ} {p : ℝ × ℝ}
    (hfar : ∀ i, 5 / 8 ≤ |p.1 - (P s₀ i θ).1| ∨ 3 / 8 ≤ |p.2 - (P s₀ i θ).2|) (s : ℝ) :
    pageShift P s₀ s θ p = 0 :=
  Finset.sum_eq_zero fun i _ => by
    rcases hfar i with h | h
    · rw [edge_eq_zero h, zero_mul, zero_smul]
    · rw [cap_eq_zero h, mul_zero, zero_smul]

/-- A point moved by nothing. -/
private theorem shift_eq_zero {P : ℝ → Fin M → ℝ → ℝ × ℝ} {s₀ : ℝ}
    {x : EuclideanSpace ℝ (Fin 3)}
    (hfar : ∀ i θ, 5 / 8 ≤ |‖planar x‖ - (P s₀ i θ).1| ∨ 3 / 8 ≤ |x 2 - (P s₀ i θ).2|) (s : ℝ) :
    shift P s₀ s x = 0 := by
  rw [shift, cylShift, pageShift_eq_zero (fun i => hfar i _), add_zero, sub_self]

/-- The displacement is smooth. -/
private theorem contDiff_shift {π : Equiv.Perm (Fin M)} {P : ℝ → Fin M → ℝ → ℝ × ℝ}
    (hP : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => P q.1 i q.2)
    (hper : ∀ u i θ, P u i (θ + 2 * Real.pi) = P u (π i) θ) (hrad : ∀ u i θ, 1 ≤ (P u i θ).1) :
    ContDiff ℝ ∞ fun y : ℝ × ℝ × EuclideanSpace ℝ (Fin 3) => shift P y.1 y.2.1 y.2.2 := by
  have hF : ContDiff ℝ ∞ fun y : ℝ × ℝ × ℝ × ℝ × ℝ => cylShift P y.1 y.2.1 y.2.2.1 y.2.2.2 := by
    have h₀ : ∀ i, ContDiff ℝ ∞ fun y : ℝ × ℝ × ℝ × ℝ × ℝ => P y.1 i y.2.2.1 := fun i =>
      (hP i).comp (contDiff_fst.prodMk (by fun_prop))
    have h₁ : ∀ i, ContDiff ℝ ∞ fun y : ℝ × ℝ × ℝ × ℝ × ℝ => P y.2.1 i y.2.2.1 := fun i =>
      (hP i).comp ((by fun_prop : ContDiff ℝ ∞ fun y : ℝ × ℝ × ℝ × ℝ × ℝ => y.2.1).prodMk
        (by fun_prop))
    have hcyl : ContDiff ℝ ∞ fun y : (ℝ × ℝ) × ℝ => cyl y.1 y.2 :=
      contDiff_euclidean.2 fun i => by fin_cases i <;> simp [cyl] <;> fun_prop
    have hshift : ContDiff ℝ ∞
        fun y : ℝ × ℝ × ℝ × ℝ × ℝ => pageShift P y.1 y.2.1 y.2.2.1 y.2.2.2 := by
      unfold pageShift edge cap
      refine ContDiff.sum fun i _ => ?_
      have := h₀ i
      have := h₁ i
      fun_prop
    exact (hcyl.comp (((contDiff_snd.comp (contDiff_snd.comp contDiff_snd)).add hshift).prodMk
      (by fun_prop))).sub (hcyl.comp ((contDiff_snd.comp (contDiff_snd.comp contDiff_snd)).prodMk
        (by fun_prop)))
  have hp : ContDiff ℝ ∞ fun y : ℝ × ℝ × EuclideanSpace ℝ (Fin 3) => planar y.2.2 := by
    unfold planar
    fun_prop
  refine contDiff_iff_contDiffAt.2 fun y₀ => ?_
  by_cases hz : planar y₀.2.2 = 0
  · refine (contDiffAt_const (c := (0 : EuclideanSpace ℝ (Fin 3)))).congr_of_eventuallyEq ?_
    filter_upwards [(hp.continuous.norm.isOpen_preimage _ isOpen_Iio).mem_nhds
      (show ‖planar y₀.2.2‖ < 3 / 8 by simp [hz])] with y hy
    refine shift_eq_zero (fun i θ => Or.inl (le_abs.2 (Or.inr ?_))) _
    have := hrad y.1 i θ
    simp only [mem_preimage, mem_Iio] at hy
    linarith
  set z₁ := planar y₀.2.2
  have hmem : {y : ℝ × ℝ × EuclideanSpace ℝ (Fin 3) | planar y.2.2 / z₁ ∈ Complex.slitPlane} ∈
      𝓝 y₀ :=
    (Complex.isOpen_slitPlane.preimage (hp.continuous.div_const z₁)).mem_nhds
      (by simp [div_self hz, z₁])
  have hang : ContDiffAt ℝ ∞
      (fun y : ℝ × ℝ × EuclideanSpace ℝ (Fin 3) =>
        (Complex.log (planar y.2.2 / z₁)).im + z₁.arg) y₀ := by
    refine ContDiffAt.add ?_ contDiffAt_const
    have hlog : ContDiffAt ℝ ∞ Complex.log (planar y₀.2.2 / z₁) :=
      (Complex.contDiffAt_log (mem_of_mem_nhds hmem :)).restrict_scalars ℝ
    exact Complex.imCLM.contDiff.contDiffAt.comp y₀
      (hlog.comp y₀ (f := fun y : ℝ × ℝ × EuclideanSpace ℝ (Fin 3) => planar y.2.2 / z₁)
        (hp.div_const z₁).contDiffAt)
  refine (hF.contDiffAt.comp y₀
    (f := fun y : ℝ × ℝ × EuclideanSpace ℝ (Fin 3) => (y.1, y.2.1,
      (Complex.log (planar y.2.2 / z₁)).im + z₁.arg, ‖planar y.2.2‖, y.2.2 2))
    (contDiffAt_fst.prodMk ((contDiffAt_fst.comp y₀ contDiffAt_snd).prodMk (hang.prodMk
      ((hp.contDiffAt.norm ℝ hz).prodMk (by fun_prop)))))).congr_of_eventuallyEq ?_
  filter_upwards [hmem] with y hy
  refine cylShift_congr hper ?_ _ _ _
  dsimp only
  rw [Complex.log_im, Real.Angle.coe_add, ← Complex.arg_mul_coe_angle
    (Complex.slitPlane_ne_zero hy) hz, div_mul_cancel₀ _ hz]

/-- Radii are bounded during the unit time. -/
private theorem exists_radius_bound {π : Equiv.Perm (Fin M)} {P : ℝ → Fin M → ℝ → ℝ × ℝ}
    (hP : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => P q.1 i q.2)
    (hper : ∀ u i θ, P u i (θ + 2 * Real.pi) = P u (π i) θ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ u ∈ Icc (0 : ℝ) 1, ∀ i θ, (P u i θ).1 ≤ B := by
  have hcont : Continuous fun q : ℝ × ℝ => ∑ i, |(P q.1 i q.2).1| :=
    continuous_finsetSum _ fun i _ => (hP i).continuous.fst.abs
  obtain ⟨B, hB⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
    (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi))).bddAbove_image hcont.continuousOn
  refine ⟨max B 0, le_max_right _ _, fun u hu i θ => ?_⟩
  have hp : Periodic (fun θ => ∑ i, |(P u i θ).1|) (2 * Real.pi) := fun θ => by
    simp only [hper]
    exact Equiv.sum_comp π fun i => |(P u i θ).1|
  obtain ⟨θ', hθ', h⟩ := hp.exists_mem_Ico₀ Real.two_pi_pos θ
  calc (P u i θ).1 ≤ |(P u i θ).1| := le_abs_self _
    _ ≤ ∑ i, |(P u i θ).1| :=
      Finset.single_le_sum (f := fun i => |(P u i θ).1|) (fun j _ => abs_nonneg _)
        (Finset.mem_univ i)
    _ = ∑ i, |(P u i θ').1| := h
    _ ≤ max B 0 := (hB ⟨(u, θ'), ⟨hu, Ico_subset_Icc_self hθ'⟩, rfl⟩).trans (le_max_left _ _)

/-- During the unit time nothing moves far away, high above, far below or near the axis. -/
private theorem exists_shift_fixed {π : Equiv.Perm (Fin M)} {P : ℝ → Fin M → ℝ → ℝ × ℝ}
    (hP : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => P q.1 i q.2)
    (hper : ∀ u i θ, P u i (θ + 2 * Real.pi) = P u (π i) θ) (hrad : ∀ u i θ, 1 ≤ (P u i θ).1)
    (hhgt : ∀ u i θ, |(P u i θ).2| ≤ 1 / 2) :
    ∃ R : ℝ, ∀ s₀ ∈ Icc (0 : ℝ) 1, ∀ s, ∀ x : EuclideanSpace ℝ (Fin 3),
      R ≤ ‖x‖ ∨ 1 ≤ |x 2| ∨ x 0 ^ 2 + x 1 ^ 2 ≤ 1 / 9 → shift P s₀ s x = 0 := by
  obtain ⟨B, hB₀, hB⟩ := exists_radius_bound hP hper
  refine ⟨B + 3, fun s₀ hs₀ s x hx => shift_eq_zero (fun i θ => ?_) s⟩
  have hn : ‖planar x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, planar_re, planar_im]
    ring
  have h₂ := hhgt s₀ i θ
  by_cases hz : 1 ≤ |x 2|
  · exact Or.inr (by linarith [abs_sub_abs_le_abs_sub (x 2) (P s₀ i θ).2])
  refine Or.inl (le_abs.2 ?_)
  rcases hx with hx | hx | hx
  · have hle : ‖x‖ ≤ ‖planar x‖ + |x 2| := by
      rw [EuclideanSpace.norm_eq, Real.sqrt_le_left (by positivity)]
      simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
      nlinarith [mul_nonneg (norm_nonneg (planar x)) (abs_nonneg (x 2)), sq_abs (x 2)]
    exact Or.inl (by linarith [hB s₀ hs₀ i θ])
  · exact absurd hx hz
  · have : ‖planar x‖ ^ 2 ≤ (1 / 3) ^ 2 := by linarith
    exact Or.inr (by linarith [hrad s₀ i θ, (sq_le_sq₀ (norm_nonneg _) (by norm_num)).1 this])

/-- An open set about the diagonal of times over a compact set holds all pairs of close times. -/
private theorem exists_near_diagonal {Y : Type*} [PseudoMetricSpace Y] {K : Set Y}
    (hK : IsCompact K) {U : Set ((ℝ × ℝ) × Y)} (hU : IsOpen U)
    (h : ∀ u ∈ Icc (0 : ℝ) 1, ∀ x ∈ K, ((u, u), x) ∈ U) :
    ∃ δ > 0, ∀ s₀ ∈ Icc (0 : ℝ) 1, ∀ u, |u - s₀| ≤ δ → ∀ x ∈ K, ((s₀, u), x) ∈ U := by
  obtain ⟨δ, hδ, hsub⟩ := (((isCompact_Icc (a := (0 : ℝ)) (b := 1)).image
    (f := fun u : ℝ => (u, u)) (continuous_id.prodMk continuous_id)).prod
      hK).exists_cthickening_subset_open hU (by rintro ⟨-, x⟩ ⟨⟨u, hu, rfl⟩, hx⟩; exact h u hu x hx)
  refine ⟨δ, hδ, fun s₀ hs₀ u hu x hx => hsub (mem_cthickening_of_dist_le _ ((s₀, s₀), x) δ _
    ⟨mem_image_of_mem _ hs₀, hx⟩ ?_)⟩
  simpa [Prod.dist_eq, Real.dist_eq, hδ.le] using hu

/-- A displacement that vanishes on the diagonal of times and far away is uniformly small near the
diagonal. -/
private theorem exists_small_near_diagonal
    {G : ℝ → ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hG : ContDiff ℝ ∞ fun y : ℝ × ℝ × EuclideanSpace ℝ (Fin 3) => G y.1 y.2.1 y.2.2)
    (hdiag : ∀ u x, G u u x = 0) {R : ℝ}
    (hfar : ∀ s₀ ∈ Icc (0 : ℝ) 1, ∀ s, ∀ x, R ≤ ‖x‖ → G s₀ s x = 0) :
    ∃ δ > 0, ∀ s₀ ∈ Icc (0 : ℝ) 1, ∀ u, |u - s₀| ≤ δ → ∀ x,
      ‖G s₀ u x‖ < 1 / 4 ∧ ‖fderiv ℝ (fun x => G s₀ u x) x‖ < 1 / 2 := by
  obtain ⟨ψ, hψc, hψ⟩ : ∃ ψ : ℝ × ℝ × EuclideanSpace ℝ (Fin 3) →
      (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)),
      Continuous ψ ∧ ∀ s₀ s x, fderiv ℝ (fun x => G s₀ s x) x = ψ (s₀, s, x) :=
    ⟨fun y => (fderiv ℝ (fun y : ℝ × ℝ × EuclideanSpace ℝ (Fin 3) => G y.1 y.2.1 y.2.2) y).comp
        ((ContinuousLinearMap.inr ℝ ℝ _).comp (ContinuousLinearMap.inr ℝ ℝ _)),
      (hG.continuous_fderiv (by simp)).clm_comp continuous_const, fun s₀ s x =>
      ((hG.differentiable (by simp) (s₀, s, x)).hasFDerivAt.comp x
        ((hasFDerivAt_prodMk_right s₀ (s, x)).comp x (hasFDerivAt_prodMk_right s x))).fderiv⟩
  have hzero : ∀ u x, ψ (u, u, x) = 0 := fun u x => by
    have : (fun x => G u u x) = fun _ => 0 := funext (hdiag u)
    rw [← hψ, this, fderiv_fun_const, Pi.zero_apply]
  have hopen : IsOpen {y : (ℝ × ℝ) × EuclideanSpace ℝ (Fin 3) |
      ‖G y.1.1 y.1.2 y.2‖ < 1 / 4 ∧ ‖ψ (y.1.1, y.1.2, y.2)‖ < 1 / 2} :=
    (isOpen_lt (hG.continuous.comp (f := fun y : (ℝ × ℝ) × EuclideanSpace ℝ (Fin 3) =>
      (y.1.1, y.1.2, y.2)) (by fun_prop)).norm continuous_const).inter
      (isOpen_lt (hψc.comp (by fun_prop)).norm continuous_const)
  obtain ⟨δ, hδ, hsub⟩ := exists_near_diagonal
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) R) hopen
    (fun u _ x _ => ⟨by simp [hdiag u x], by simp [hzero u x]⟩)
  refine ⟨δ, hδ, fun s₀ hs₀ u hu x => ?_⟩
  by_cases hx : ‖x‖ ≤ R
  · rw [hψ]
    exact hsub s₀ hs₀ u hu x (mem_closedBall_zero_iff.2 hx)
  · have : (fun x => G s₀ u x) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds (not_le.1 hx)]
        with y hy
      exact hfar s₀ hs₀ u y (le_of_lt hy)
    simp [this.fderiv_eq, hfar s₀ hs₀ u x (not_le.1 hx).le]

/-- A short displacement of a page keeps to the right of the axis. -/
private theorem pageShift_pos {π : Equiv.Perm (Fin M)} {P : ℝ → Fin M → ℝ → ℝ × ℝ}
    (hper : ∀ u i θ, P u i (θ + 2 * Real.pi) = P u (π i) θ) (hrad : ∀ u i θ, 1 ≤ (P u i θ).1)
    {s₀ s θ : ℝ} {p : ℝ × ℝ} (hp : 0 < p.1) (hd : ‖shift P s₀ s (cyl p θ)‖ < 1 / 4) :
    0 < (p + pageShift P s₀ s θ p).1 := by
  by_cases h : ∀ i, 5 / 8 ≤ |p.1 - (P s₀ i θ).1|
  · simpa [pageShift_eq_zero (fun i => Or.inl (h i))] using hp
  push Not at h
  obtain ⟨i, hi⟩ := h
  have h38 : 3 / 8 < p.1 := by linarith [(abs_lt.1 hi).1, hrad s₀ i θ]
  rw [shift_cyl hper hp] at hd
  have h0 := PiLp.norm_apply_le (cyl (p + pageShift P s₀ s θ p) θ - cyl p θ) 0
  have h1 := PiLp.norm_apply_le (cyl (p + pageShift P s₀ s θ p) θ - cyl p θ) 1
  generalize pageShift P s₀ s θ p = d at *
  generalize hw : cyl (p + d) θ - cyl p θ = w at *
  replace h0 : |d.1| * |Real.cos θ| ≤ ‖w‖ := by simpa [← hw, cyl, ← sub_mul] using h0
  replace h1 : |d.1| * |Real.sin θ| ≤ ‖w‖ := by simpa [← hw, cyl, ← sub_mul] using h1
  generalize ‖w‖ = n at *
  have hcs : |Real.cos θ| + |Real.sin θ| ≤ 3 / 2 := by
    nlinarith [Real.cos_sq_add_sin_sq θ, sq_abs (Real.cos θ), sq_abs (Real.sin θ),
      sq_nonneg (|Real.cos θ| - |Real.sin θ|)]
  have hn : 0 ≤ n := (mul_nonneg (abs_nonneg d.1) (abs_nonneg _)).trans h0
  have habs : |d.1| * (|Real.cos θ| ^ 2 + |Real.sin θ| ^ 2) ≤ n * (3 / 2) :=
    calc _ = |d.1| * |Real.cos θ| * |Real.cos θ| + |d.1| * |Real.sin θ| * |Real.sin θ| := by ring
      _ ≤ n * |Real.cos θ| + n * |Real.sin θ| := by gcongr
      _ = n * (|Real.cos θ| + |Real.sin θ|) := by ring
      _ ≤ n * (3 / 2) := by gcongr
  rw [sq_abs, sq_abs, Real.cos_sq_add_sin_sq, mul_one] at habs
  show 0 < p.1 + d.1
  linarith [neg_abs_le d.1]

/-- The isotopy of one short step. -/
private theorem exists_short_step {π : Equiv.Perm (Fin M)} {P : ℝ → Fin M → ℝ → ℝ × ℝ}
    (hP : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => P q.1 i q.2)
    (hper : ∀ u i θ, P u i (θ + 2 * Real.pi) = P u (π i) θ) (hrad : ∀ u i θ, 1 ≤ (P u i θ).1)
    (hhgt : ∀ u i θ, |(P u i θ).2| ≤ 1 / 2) :
    ∃ R : ℝ, ∃ δ > 0, ∀ s₀ ∈ Icc (0 : ℝ) 1, ∀ s, |s - s₀| ≤ δ →
      ∃ H : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
        IsAmbientIsotopyRel ∅ H ∧
        (∀ u x, R ≤ ‖x‖ ∨ 1 ≤ |x 2| ∨ x 0 ^ 2 + x 1 ^ 2 ≤ 1 / 9 → H u x = x) ∧
        ∀ θ (p : ℝ × ℝ), 0 < p.1 → 0 < (p + pageShift P s₀ s θ p).1 ∧
          H 1 (cyl p θ) = cyl (p + pageShift P s₀ s θ p) θ := by
  obtain ⟨R, hfix⟩ := exists_shift_fixed hP hper hrad hhgt
  have hG := contDiff_shift hP hper hrad
  obtain ⟨δ, hδ, hsmall⟩ := exists_small_near_diagonal (G := shift P) hG
    (fun u x => by simp [shift, cylShift, pageShift])
    (fun s₀ hs₀ s x hx => hfix s₀ hs₀ s x (Or.inl hx))
  refine ⟨R, δ, hδ, fun s₀ hs₀ s hss => ?_⟩
  set τ : ℝ → ℝ := fun u => s₀ + Real.smoothTransition u * (s - s₀) with hτdef
  have hτ : ∀ u, |τ u - s₀| ≤ δ := fun u => by
    rw [hτdef, add_sub_cancel_left, abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg u)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (Real.smoothTransition.le_one u)).trans hss
  have hτ₀ : τ 0 = s₀ := by simp [τ, Real.smoothTransition.zero]
  have hτ₁ : τ 1 = s := by simp [τ, Real.smoothTransition.one]
  refine ⟨fun u x => x + shift P s₀ (τ u) x,
    isAmbientIsotopyRel_id_add (g := fun y : ℝ × EuclideanSpace ℝ (Fin 3) => shift P s₀ y.1 y.2)
      (τ := τ) isClosed_empty (hG.comp (f := fun y : ℝ × EuclideanSpace ℝ (Fin 3) => (s₀, y))
        (contDiff_const.prodMk contDiff_id))
      (contDiff_const.add (Real.smoothTransition.contDiff.mul contDiff_const))
      (fun x => by simp [hτ₀, shift, cylShift, pageShift]) (fun _ _ hx => by simp at hx)
      (fun u x => by
        rw [← NNReal.coe_le_coe, coe_nnnorm]
        exact ((hsmall s₀ hs₀ _ (hτ u) x).2.le).trans (by simp)),
    fun u x hx => by simp [hfix s₀ hs₀ _ x hx],
    fun θ p hp => ⟨pageShift_pos hper hrad hp (hsmall s₀ hs₀ s hss _).1, ?_⟩⟩
  show cyl p θ + shift P s₀ (τ 1) (cyl p θ) = _
  rw [hτ₁, shift_cyl hper hp, add_sub_cancel]

/-- A square about a strand moves with it. -/
private theorem pageShift_strand {P : ℝ → Fin M → ℝ → ℝ × ℝ} {s₀ θ : ℝ}
    (hsep : ∀ i j, i ≠ j →
      1 ≤ ((P s₀ i θ).1 - (P s₀ j θ).1) ^ 2 + ((P s₀ i θ).2 - (P s₀ j θ).2) ^ 2)
    (i : Fin M) {v : ℝ × ℝ} (hv : v.1 ^ 2 + v.2 ^ 2 ≤ 1 / 16) (s : ℝ) :
    pageShift P s₀ s θ (P s₀ i θ + v) = P s i θ - P s₀ i θ := by
  rw [pageShift, Finset.sum_eq_single i]
  · simp only [Prod.fst_add, Prod.snd_add, add_sub_cancel_left]
    rw [edge_eq_one (abs_le.2 ⟨by nlinarith, by nlinarith⟩),
      cap_eq_one (abs_le.2 ⟨by nlinarith, by nlinarith⟩), one_mul, one_smul]
  · intro j _ hj
    by_contra hne
    simp only [smul_eq_zero, mul_eq_zero, not_or] at hne
    obtain ⟨⟨he, hc⟩, -⟩ := hne
    have he' := lt_of_not_ge (mt edge_eq_zero he)
    have hc' := lt_of_not_ge (mt cap_eq_zero hc)
    have hd := hsep i j (Ne.symm hj)
    simp only [Prod.fst_add, Prod.snd_add] at he' hc'
    nlinarith [sq_abs ((P s₀ i θ).1 + v.1 - (P s₀ j θ).1),
      sq_abs ((P s₀ i θ).2 + v.2 - (P s₀ j θ).2),
      sq_nonneg (16 / 3 * v.1 + ((P s₀ i θ).1 - (P s₀ j θ).1)),
      sq_nonneg (16 / 3 * v.2 + ((P s₀ i θ).2 - (P s₀ j θ).2)),
      mul_self_lt_mul_self (abs_nonneg _) he', mul_self_lt_mul_self (abs_nonneg _) hc']
  · exact fun h => absurd (Finset.mem_univ i) h

/-- On a page where the strands stand on the line at height `0`, the rectangle of a run moves as
one piece. -/
private theorem pageShift_run {P : ℝ → Fin M → ℝ → ℝ × ℝ} {ρ : ℝ → Fin M → ℝ} {s₀ s θ : ℝ}
    (hline : ∀ u i, P u i θ = (ρ u i, 0))
    (hsep : ∀ i j, i ≠ j → 1 ≤ (ρ s₀ i - ρ s₀ j) ^ 2) {r : ℕ} (f : Fin (r + 1) → Fin M)
    (hf₀ : ∀ j, ρ s₀ (f j) = ρ s₀ (f 0) - (j : ℕ))
    (hf : ∀ j, ρ s (f j) = ρ s (f 0) - (j : ℕ)) {p : ℝ × ℝ}
    (hp₁ : p.1 ∈ Icc (ρ s₀ (f 0) - r - 3 / 8) (ρ s₀ (f 0) + 3 / 8)) (hp₂ : |p.2| ≤ 1 / 8) :
    pageShift P s₀ s θ p = (ρ s (f 0) - ρ s₀ (f 0), 0) := by
  have hinj : Injective f := fun a b h => by
    have : ((a : ℕ) : ℝ) = (b : ℕ) := by linarith [hf₀ a, hf₀ b, congrArg (ρ s₀) h]
    exact Fin.ext (Nat.cast_injective this)
  simp only [pageShift, hline, sub_zero, cap_eq_one (hp₂.trans (by norm_num)), mul_one]
  rw [← Fintype.sum_of_injective f hinj
    (fun j => edge (p.1 - ρ s₀ (f 0) + (j : ℕ)) • ((ρ s (f 0) - ρ s₀ (f 0), (0 : ℝ)))) _ ?_ ?_,
    ← Finset.sum_smul, sum_edge_eq_one r (by linarith [hp₁.1]) (by linarith [hp₁.2]), one_smul]
  · intro i hi
    rw [edge_eq_zero ?_, zero_smul]
    by_contra h
    obtain ⟨h₁, h₂⟩ := abs_lt.1 (not_le.1 h)
    obtain ⟨j, hj⟩ : ∃ j : Fin (r + 1), |ρ s₀ i - ρ s₀ (f j)| < 1 := by
      rcases le_total (ρ s₀ (f 0)) (ρ s₀ i) with hle | hle
      · exact ⟨0, abs_lt.2 ⟨by linarith, by linarith [hp₁.2]⟩⟩
      rcases le_total (ρ s₀ i) (ρ s₀ (f 0) - r) with hle' | hle'
      · refine ⟨Fin.last r, abs_lt.2 ?_⟩
        rw [hf₀, Fin.val_last]
        exact ⟨by linarith [hp₁.1], by linarith⟩
      set n := ⌊ρ s₀ (f 0) - ρ s₀ i⌋₊
      have hn₁ : (n : ℝ) ≤ _ := Nat.floor_le (sub_nonneg.2 hle)
      have hn₂ := Nat.lt_floor_add_one (ρ s₀ (f 0) - ρ s₀ i)
      have hnr : n < r + 1 := Nat.lt_succ_of_le (Nat.floor_le_of_le (by linarith))
      refine ⟨⟨n, hnr⟩, abs_lt.2 ?_⟩
      rw [hf₀]
      exact ⟨by linarith, by linarith⟩
    have := hsep i (f j) fun e => hi ⟨j, e.symm⟩
    nlinarith [abs_lt.1 hj]
  · intro j
    rw [hf₀ j, hf j, Prod.mk_sub_mk, sub_zero]
    congr 2 <;> ring

/-- **Translations of page discs**: an ambient isotopy, compactly supported and at rest where
`|x 2| ≥ 1` and near the axis, moves the square about each strand with it; where the strands stand
on the line at height `0` it keeps angle and height and moves the rectangle of every run as one
piece. -/
theorem exists_isotopy_translate_strands (π : Equiv.Perm (Fin M))
    (P : ℝ → Fin M → ℝ → ℝ × ℝ) (ρ : ℝ → Fin M → ℝ)
    (hP : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => P q.1 i q.2)
    (hper : ∀ u i θ, P u i (θ + 2 * Real.pi) = P u (π i) θ)
    (hrad : ∀ u i θ, 1 ≤ (P u i θ).1) (hhgt : ∀ u i θ, |(P u i θ).2| ≤ 1 / 2)
    (hsep : ∀ u θ i j, i ≠ j →
      1 ≤ ((P u i θ).1 - (P u j θ).1) ^ 2 + ((P u i θ).2 - (P u j θ).2) ^ 2)
    (hrest : ∀ u i θ, |θ| ≤ Real.pi / 2 → P u i θ = (ρ u i, 0)) :
    ∃ H : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
      IsAmbientIsotopyRel ∅ H ∧
      (∃ R : ℝ, ∀ u x, R ≤ ‖x‖ → H u x = x) ∧
      (∀ u x, 1 ≤ |x 2| → H u x = x) ∧
      (∀ u x, x 0 ^ 2 + x 1 ^ 2 ≤ 1 / 9 → H u x = x) ∧
      (∀ i θ (v : ℝ × ℝ), v.1 ^ 2 + v.2 ^ 2 ≤ 1 / 16 →
        H 1 (cyl (P 0 i θ + v) θ) = cyl (P 1 i θ + v) θ) ∧
      (∀ (r : ℕ) (f : Fin (r + 1) → Fin M), (∀ u j, ρ u (f j) = ρ u (f 0) - (j : ℕ)) →
        ∀ θ (p : ℝ × ℝ), |θ| ≤ Real.pi / 2 →
          p.1 ∈ Icc (ρ 0 (f 0) - r - 3 / 8) (ρ 0 (f 0) + 3 / 8) → |p.2| ≤ 1 / 8 →
          H 1 (cyl p θ) = cyl (p.1 + (ρ 1 (f 0) - ρ 0 (f 0)), p.2) θ) ∧
      (∀ θ (p : ℝ × ℝ), |θ| ≤ Real.pi / 2 → 0 < p.1 →
        ∃ q, 0 < q ∧ H 1 (cyl p θ) = cyl (q, p.2) θ) := by
  obtain ⟨R, δ, hδ, hstep⟩ := exists_short_step hP hper hrad hhgt
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  have hN0 : (0 : ℝ) < N := lt_trans (by positivity) hN
  set t : ℕ → ℝ := fun k => k / N
  have htI : ∀ k, k ≤ N → t k ∈ Icc (0 : ℝ) 1 := fun k hk =>
    ⟨div_nonneg (Nat.cast_nonneg k) hN0.le, (div_le_one hN0).2 (Nat.cast_le.2 hk)⟩
  have htd : ∀ k, |t (k + 1) - t k| ≤ δ := fun k => by
    have e : t (k + 1) - t k = 1 / N := by simp only [t]; push_cast; ring
    rw [e, abs_of_pos (by positivity), div_le_iff₀ hN0]
    rw [div_lt_iff₀ hδ] at hN
    linarith
  suffices h : ∀ k, k ≤ N → ∃ H : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
      IsAmbientIsotopyRel ∅ H ∧
      (∀ u x, R ≤ ‖x‖ ∨ 1 ≤ |x 2| ∨ x 0 ^ 2 + x 1 ^ 2 ≤ 1 / 9 → H u x = x) ∧
      (∀ i θ (v : ℝ × ℝ), v.1 ^ 2 + v.2 ^ 2 ≤ 1 / 16 →
        H 1 (cyl (P 0 i θ + v) θ) = cyl (P (t k) i θ + v) θ) ∧
      (∀ (r : ℕ) (f : Fin (r + 1) → Fin M), (∀ u j, ρ u (f j) = ρ u (f 0) - (j : ℕ)) →
        ∀ θ (p : ℝ × ℝ), |θ| ≤ Real.pi / 2 →
          p.1 ∈ Icc (ρ 0 (f 0) - r - 3 / 8) (ρ 0 (f 0) + 3 / 8) → |p.2| ≤ 1 / 8 →
          H 1 (cyl p θ) = cyl (p.1 + (ρ (t k) (f 0) - ρ 0 (f 0)), p.2) θ) ∧
      (∀ θ (p : ℝ × ℝ), |θ| ≤ Real.pi / 2 → 0 < p.1 →
        ∃ q, 0 < q ∧ H 1 (cyl p θ) = cyl (q, p.2) θ) by
    obtain ⟨H, hH, hfix, h₁, h₂, h₃⟩ := h N le_rfl
    rw [show t N = 1 from div_self hN0.ne'] at h₁ h₂
    exact ⟨H, hH, ⟨R, fun u x hx => hfix u x (Or.inl hx)⟩,
      fun u x hx => hfix u x (Or.inr (Or.inl hx)), fun u x hx => hfix u x (Or.inr (Or.inr hx)),
      h₁, h₂, h₃⟩
  intro k
  induction k with
  | zero =>
    exact fun _ => ⟨_, IsAmbientIsotopyRel.refl ∅, fun _ _ _ => rfl,
      fun i θ v _ => by simp [t], fun r f _ θ p _ _ _ => by simp [t],
      fun θ p _ hp => ⟨p.1, hp, rfl⟩⟩
  | succ k ih =>
    intro hk
    obtain ⟨H, hH, hfix, h₁, h₂, h₃⟩ := ih (by omega)
    obtain ⟨K, hK, hKfix, hKmove⟩ :=
      hstep (t k) (htI k (by omega)) (t (k + 1)) (htd k)
    refine ⟨_, hH.comp hK, fun u x hx => by simp only [hfix u x hx, hKfix u x hx], ?_, ?_, ?_⟩
    · intro i θ v hv
      have hpos : 0 < (P (t k) i θ + v).1 := by
        simp only [Prod.fst_add]
        nlinarith [hrad (t k) i θ]
      show K 1 (H 1 _) = _
      rw [h₁ i θ v hv, (hKmove θ _ hpos).2, pageShift_strand (hsep (t k) θ) i hv]
      congr 1
      abel
    · intro r f hf θ p hθ hp₁ hp₂
      show K 1 (H 1 _) = _
      rw [h₂ r f hf θ p hθ hp₁ hp₂]
      have hlast : 1 ≤ ρ (t k) (f 0) - r := by
        have := hrad (t k) (f (Fin.last r)) θ
        rwa [hrest _ _ θ hθ, hf, Fin.val_last] at this
      rw [(hKmove θ _ (by simp only; linarith [hp₁.1])).2,
        pageShift_run (fun u i => hrest u i θ hθ)
          (fun i j hij => by simpa [hrest _ _ θ hθ] using hsep (t k) θ i j hij) f (hf (t k))
          (hf (t (k + 1))) (p := (p.1 + (ρ (t k) (f 0) - ρ 0 (f 0)), p.2))
          ⟨by simp only; linarith [hp₁.1], by simp only; linarith [hp₁.2]⟩ hp₂]
      congr 1
      exact Prod.ext (by simp only [Prod.fst_add]; ring) (by simp)
    · intro θ p hθ hp
      obtain ⟨q, hq, e⟩ := h₃ θ p hθ hp
      have hz : (pageShift P (t k) (t (k + 1)) θ (q, p.2)).2 = 0 := by
        simp [pageShift, hrest _ _ θ hθ, Prod.snd_sum]
      obtain ⟨hq', e'⟩ := hKmove θ (q, p.2) hq
      refine ⟨_, hq', ?_⟩
      show K 1 (H 1 _) = _
      rw [e, e']
      congr 1
      exact Prod.ext rfl (by simp [hz])

end ShortProofs.SurgeryHQFT

end
