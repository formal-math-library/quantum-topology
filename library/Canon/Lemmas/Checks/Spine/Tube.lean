/-
A tube of a knot retracts to the knot with radial segments attached.
-/
import Canon.Lemmas.Checks.Spine.Retract
import Canon.Lemmas.Knot.TubeBoundary

/-!
# The spine of a tube with radial segments

The closed tube of a knot retracts to the union of the knot and finitely many radii of its meridian
discs, over distinct points of the knot.  Near such a disc the tube is first flattened to a
triangle over the knot, whose altitude is the radius, and then the triangle is retracted to its
base and its altitude.

## Main results

* `Checks.Spine.isRetract_closedTube`: the retraction.
-/

open Set Metric Complex
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace Checks.Spine

section Plane

variable {J : Type*} (a : J → ℝ) (v : J → ℂ) (ε : ℝ)

/-- The height of the triangle over the point with parameter `t` at which the point `(t, w)` of the
tube arrives: zero away from the disc over `a j`, and over this disc the component of `w` along the
radius. -/
def rise (j : J) (p : ℝ × ℂ) : ℝ :=
  max 0 (1 - ‖exp (p.1 * I) - exp (a j * I)‖ / ε) * max 0 (p.2 * conj (v j)).re

/-- The distance from the disc over `a j` along the knot, with a sign, near this disc. -/
def offset (j : J) (t : ℝ) : ℝ := Real.arcsin (Real.sin (t - a j))

/-- The retraction of the tube in terms of its parameters. -/
def retraction [Fintype J] (p : ℝ × ℂ) : ℝ × ℂ :=
  (p.1 - ∑ j, max (-rise a v ε j p) (min (rise a v ε j p) (offset a j p.1)),
    ∑ j, (max 0 (rise a v ε j p - |offset a j p.1|) : ℝ) * v j)

variable {a v ε}

/-- The retraction is continuous. -/
theorem continuous_retraction [Fintype J] : Continuous (retraction a v ε) := by
  have h : ∀ j, Continuous (rise a v ε j) := fun j => by unfold rise; fun_prop
  have h' : ∀ j, Continuous (offset a j) := fun j =>
    Real.continuous_arcsin.comp (by fun_prop)
  unfold retraction
  fun_prop

/-- The distance of two points of the unit circle. -/
theorem norm_exp_sub_exp_sq (s t : ℝ) :
    ‖exp (s * I) - exp (t * I)‖ ^ 2 = 2 - 2 * Real.cos (s - t) := by
  rw [Complex.sq_norm, normSq_apply, sub_re, sub_im, exp_ofReal_mul_I_re, exp_ofReal_mul_I_re,
    exp_ofReal_mul_I_im, exp_ofReal_mul_I_im, Real.cos_sub]
  nlinarith [Real.sin_sq_add_cos_sq s, Real.sin_sq_add_cos_sq t]

/-- Away from the disc over `a j` nothing rises. -/
theorem norm_lt_of_rise_ne_zero (hε : 0 < ε) {j : J} {p : ℝ × ℂ} (h : rise a v ε j p ≠ 0) :
    ‖exp (p.1 * I) - exp (a j * I)‖ < ε := by
  by_contra! hle
  refine h ?_
  rw [rise, max_eq_left, zero_mul]
  rw [sub_nonpos, one_le_div hε]
  exact hle

/-- Points of the triangle lie below its sides. -/
theorem rise_le_one (hε : 0 < ε) (hv : ∀ j, ‖v j‖ = 1) (j : J) {p : ℝ × ℂ} (hp : ‖p.2‖ ≤ 1) :
    rise a v ε j p ≤ 1 := by
  refine mul_le_one₀ (max_le zero_le_one ?_) (le_max_left _ _) (max_le zero_le_one ?_)
  · exact sub_le_self _ (by positivity)
  · refine (re_le_norm _).trans ?_
    rwa [norm_mul, norm_conj, hv, mul_one]

/-- Near the disc over `a j` the offset is the difference of the parameters, up to a period. -/
theorem exists_int_of_rise_ne_zero (hε : 0 < ε) (hε1 : ε ≤ 1) {j : J} {p : ℝ × ℂ}
    (h : rise a v ε j p ≠ 0) : ∃ k : ℤ, p.1 - offset a j p.1 - a j = 2 * Real.pi * k := by
  have h1 := norm_lt_of_rise_ne_zero hε h
  have hcos : 0 ≤ Real.cos (p.1 - a j) := by
    have h2 := norm_exp_sub_exp_sq p.1 (a j)
    nlinarith [norm_nonneg (exp (p.1 * I) - exp (a j * I))]
  have hsin : Real.sin (offset a j p.1) = Real.sin (p.1 - a j) :=
    Real.sin_arcsin (Real.neg_one_le_sin _) (Real.sin_le_one _)
  have hcos' : Real.cos (offset a j p.1) = Real.cos (p.1 - a j) := by
    rw [offset, Real.cos_arcsin, ← Real.cos_sq', Real.sqrt_sq hcos]
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1
    (Real.Angle.cos_sin_inj hcos'.symm hsin.symm)
  exact ⟨k, by linarith⟩

/-- A foot that does not pull contributes nothing. -/
theorem clamp_zero (o : ℝ) : max (-0) (min 0 o) = (0 : ℝ) ∧ max 0 (0 - |o|) = (0 : ℝ) := by
  refine ⟨?_, max_eq_left (by simp)⟩
  rw [neg_zero, max_eq_left (min_le_left _ _)]

/-- Where nothing rises the retraction is the projection to the core. -/
theorem retraction_eq_of_forall [Fintype J] {p : ℝ × ℂ} (h : ∀ j, rise a v ε j p = 0) :
    retraction a v ε p = (p.1, 0) := by
  simp [retraction, h]

/-- Where only one foot is near the retraction has one term. -/
theorem retraction_eq_of_forall_ne [Fintype J] {p : ℝ × ℂ} {j : J}
    (h : ∀ k, k ≠ j → rise a v ε k p = 0) : retraction a v ε p =
      (p.1 - max (-rise a v ε j p) (min (rise a v ε j p) (offset a j p.1)),
        (max 0 (rise a v ε j p - |offset a j p.1|) : ℝ) * v j) := by
  classical
  rw [retraction, Finset.sum_eq_single j, Finset.sum_eq_single j]
  · intro k _ hk
    rw [h k hk, (clamp_zero _).2, ofReal_zero, zero_mul]
  · simp
  · intro k _ hk
    rw [h k hk, (clamp_zero _).1]
  · simp

/-- The retraction ends on the core or on one of the radii. -/
theorem retraction_cases [Fintype J] (hε : 0 < ε) (hε1 : ε ≤ 1) (hv : ∀ j, ‖v j‖ = 1)
    (hdis : ∀ j k, ‖exp (a j * I) - exp (a k * I)‖ < 2 * ε → j = k) {p : ℝ × ℂ} (hp : ‖p.2‖ ≤ 1) :
    (retraction a v ε p).2 = 0 ∨ ∃ j, ∃ k : ℤ, (retraction a v ε p).1 - a j = 2 * Real.pi * k ∧
      ∃ r ∈ Icc (0 : ℝ) 1, (retraction a v ε p).2 = r * v j := by
  by_cases h : ∀ j, rise a v ε j p = 0
  · rw [retraction_eq_of_forall h]
    exact Or.inl rfl
  push Not at h
  obtain ⟨j, hj⟩ := h
  have hne : ∀ k, k ≠ j → rise a v ε k p = 0 := fun k hk => by
    by_contra hk'
    refine hk (hdis k j ?_)
    have h1 := norm_lt_of_rise_ne_zero hε hj
    have h2 := norm_lt_of_rise_ne_zero hε hk'
    have h3 := norm_sub_le_norm_sub_add_norm_sub (exp (a k * I)) (exp (p.1 * I)) (exp (a j * I))
    rw [norm_sub_rev] at h2
    linarith
  rw [retraction_eq_of_forall_ne hne]
  rcases le_or_gt (rise a v ε j p) |offset a j p.1| with hle | hlt
  · left
    show ((max 0 (rise a v ε j p - |offset a j p.1|) : ℝ) : ℂ) * v j = 0
    rw [max_eq_left (sub_nonpos.2 hle), ofReal_zero, zero_mul]
  · right
    obtain ⟨k, hk⟩ := exists_int_of_rise_ne_zero hε hε1 hj
    have hlt' := abs_lt.1 hlt
    refine ⟨j, k, ?_, max 0 (rise a v ε j p - |offset a j p.1|), ⟨le_max_left _ _, ?_⟩, rfl⟩
    · rw [min_eq_right hlt'.2.le, max_eq_right hlt'.1.le]
      exact hk
    · exact max_le zero_le_one ((sub_le_self _ (abs_nonneg _)).trans (rise_le_one hε hv j hp))

/-- The points of the core stay where they are. -/
theorem retraction_core [Fintype J] (t : ℝ) : retraction a v ε (t, 0) = (t, 0) :=
  retraction_eq_of_forall fun j => by simp [rise]

/-- The points of the radii stay where they are. -/
theorem retraction_radius [Fintype J] (hε : 0 < ε) (hv : ∀ j, ‖v j‖ = 1)
    (hdis : ∀ j k, ‖exp (a j * I) - exp (a k * I)‖ < 2 * ε → j = k) {j : J} {t : ℝ} {k : ℤ}
    (ht : t - a j = k * (2 * Real.pi)) {r : ℝ} (hr : 0 ≤ r) :
    retraction a v ε (t, r * v j) = (t, r * v j) := by
  have hexp : exp (t * I) = exp (a j * I) := by
    rw [show t = a j + k * (2 * Real.pi) by linarith]
    push_cast
    rw [add_mul, exp_add, mul_assoc, exp_int_mul_two_pi_mul_I, mul_one]
  have hne : ∀ k, k ≠ j → rise a v ε k (t, r * v j) = 0 := fun k hk => by
    by_contra h
    have h1 := norm_lt_of_rise_ne_zero hε h
    refine hk (hdis j k ?_).symm
    rw [← hexp]
    exact h1.trans (by linarith)
  have ho : offset a j t = 0 := by
    have h : Real.sin (k * (2 * Real.pi)) = 0 := by
      simpa using Real.sin_add_int_mul_two_pi 0 k
    rw [offset, ht, h, Real.arcsin_zero]
  have hrise : rise a v ε j (t, r * v j) = r := by
    have h1 : (r * v j * conj (v j)).re = r := by
      rw [mul_assoc, mul_conj, normSq_eq_norm_sq, hv]
      simp
    simp [rise, hexp, h1, hr]
  rw [retraction_eq_of_forall_ne hne, ho, hrise]
  simp [hr]

/-- The norm of the disc coordinate stays at most one. -/
theorem norm_retraction_le [Fintype J] (hε : 0 < ε) (hε1 : ε ≤ 1) (hv : ∀ j, ‖v j‖ = 1)
    (hdis : ∀ j k, ‖exp (a j * I) - exp (a k * I)‖ < 2 * ε → j = k) {p : ℝ × ℂ} (hp : ‖p.2‖ ≤ 1) :
    ‖(retraction a v ε p).2‖ ≤ 1 := by
  rcases retraction_cases hε hε1 hv hdis hp with h | ⟨j, -, -, r, hr, h⟩
  · rw [h, norm_zero]
    exact zero_le_one
  · rw [h, norm_mul, hv, mul_one, norm_real, Real.norm_of_nonneg hr.1]
    exact hr.2

/-- The retraction respects the period. -/
theorem retraction_add_period [Fintype J] (t : ℝ) (w : ℂ) (k : ℤ) :
    retraction a v ε (t + k * (2 * Real.pi), w) =
      ((retraction a v ε (t, w)).1 + k * (2 * Real.pi), (retraction a v ε (t, w)).2) := by
  have hexp : exp ((t + k * (2 * Real.pi) : ℝ) * I) = exp (t * I) := by
    push_cast
    rw [add_mul, exp_add, mul_assoc, exp_int_mul_two_pi_mul_I, mul_one]
  have h : ∀ j, rise a v ε j (t + k * (2 * Real.pi), w) = rise a v ε j (t, w) := fun j => by
    simp only [rise, hexp]
  have h' : ∀ j, offset a j (t + k * (2 * Real.pi)) = offset a j t := fun j => by
    rw [offset, add_sub_right_comm, Real.sin_add_int_mul_two_pi, offset]
  simp only [retraction, h, h']
  rw [add_sub_right_comm]

end Plane

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {K : Knot.Link (𝓡 3) M 1}

/-- A tube has every integral multiple of the period. -/
theorem tube_add_period (T : Knot.Tube K) (t : ℝ) (w : ℂ) (k : ℤ) :
    T 0 (t + k * (2 * Real.pi), w) = T 0 (t, w) :=
  Function.Periodic.int_mul (f := fun t => T 0 (t, w)) (fun t => T.periodic 0 t w) k t

/-- One period of the parameters covers the closed tube. -/
theorem image_eq_closedTube (T : Knot.Tube K) :
    T 0 '' (Icc 0 (2 * Real.pi) ×ˢ closedBall (0 : ℂ) 1) = T.closedTube := by
  refine subset_antisymm ?_ fun x hx => ?_
  · rintro _ ⟨⟨t, w⟩, ⟨-, hw⟩, rfl⟩
    exact T.apply_mem_closedTube_iff.2 (mem_closedBall_zero_iff.1 hw)
  · obtain ⟨i, ⟨t, w⟩, ⟨-, hw⟩, rfl⟩ := mem_iUnion.1 hx
    obtain rfl : i = 0 := Subsingleton.elim _ _
    refine ⟨(toIcoMod Real.two_pi_pos 0 t, w), ⟨?_, hw⟩, ?_⟩
    · have h := toIcoMod_mem_Ico Real.two_pi_pos 0 t
      rw [zero_add] at h
      exact Ico_subset_Icc_self h
    · have h := tube_add_period T (toIcoMod Real.two_pi_pos 0 t) w (toIcoDiv Real.two_pi_pos 0 t)
      rw [← h, ← zsmul_eq_mul, toIcoMod_add_toIcoDiv_zsmul]

/-- **The spine of a tube with radii**: the closed tube of a knot retracts to the union of the
knot and finitely many radii of meridian discs over distinct points of the knot. -/
theorem isRetract_closedTube [T2Space M] (T : Knot.Tube K) {J : Type*} [Finite J] {a : J → ℝ}
    {v : J → ℂ} (hv : ∀ j, ‖v j‖ = 1)
    (ha : ∀ j j', ∀ k : ℤ, a j - a j' = k * (2 * Real.pi) → j = j') :
    IsRetract (range (K 0) ∪ ⋃ j, (fun r : ℝ => T 0 (a j, r * v j)) '' Icc 0 1) T.closedTube := by
  have := Fintype.ofFinite J
  obtain ⟨ε, hε, hε1, hdis⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧
      ∀ j k, ‖exp (a j * I) - exp (a k * I)‖ < 2 * ε → j = k := by
    rcases isEmpty_or_nonempty {p : J × J // p.1 ≠ p.2} with h | h
    · refine ⟨1, one_pos, le_rfl, fun j k _ => ?_⟩
      by_contra hne
      exact h.false ⟨(j, k), hne⟩
    · obtain ⟨p, hp⟩ := Finite.exists_min fun p : {p : J × J // p.1 ≠ p.2} =>
        ‖exp (a p.1.1 * I) - exp (a p.1.2 * I)‖
      have hpos : 0 < ‖exp (a p.1.1 * I) - exp (a p.1.2 * I)‖ := by
        rw [norm_sub_pos_iff]
        intro h
        obtain ⟨k, hk⟩ := exp_eq_exp_iff_exists_int.1 h
        refine p.2 (ha _ _ k ?_)
        have h' : ((a p.1.1 : ℂ) - a p.1.2) * I = (k * (2 * Real.pi)) * I := by
          linear_combination hk
        exact_mod_cast mul_right_cancel₀ I_ne_zero h'
      refine ⟨min 1 (‖exp (a p.1.1 * I) - exp (a p.1.2 * I)‖ / 2), by positivity,
        min_le_left _ _, fun j k hjk => ?_⟩
      by_contra hne
      have h1 := hp ⟨(j, k), hne⟩
      have h2 := min_le_right 1 (‖exp (a p.1.1 * I) - exp (a p.1.2 * I)‖ / 2)
      simp only at h1
      linarith
  set R := retraction a v ε
  set A := range (K 0) ∪ ⋃ j, (fun r : ℝ => T 0 (a j, r * v j)) '' Icc 0 1
  set H : ℝ × ℝ × ℂ → ℝ × ℂ := fun q => (1 - q.1) • q.2 + q.1 • R q.2
  have hmem : ∀ {p : ℝ × ℂ}, p ∈ Icc 0 (2 * Real.pi) ×ˢ closedBall (0 : ℂ) 1 → ‖p.2‖ ≤ 1 :=
    fun h => mem_closedBall_zero_iff.1 h.2
  have hfix : ∀ p : ℝ × ℂ, T 0 p ∈ A → R p = p := fun ⟨t, w⟩ hp => by
    rcases hp with ⟨s, hs⟩ | hp
    · rw [← T.core 0 s] at hs
      obtain rfl : w = 0 := (T.injective hs).2.1.symm
      exact retraction_core t
    · obtain ⟨j, r, hr, he⟩ := mem_iUnion.1 hp
      obtain ⟨-, rfl, k, hk⟩ := T.injective he.symm
      exact retraction_radius hε hv hdis hk hr.1
  rw [← image_eq_closedTube T]
  refine isRetract_image (H := H) (T.continuous 0)
    (isCompact_Icc.prod (isCompact_closedBall 0 1)) ?_ ?_ (fun s hs p hp => ?_)
      (fun p hp => ⟨?_, ?_⟩) (fun s hs p hp hpA => ?_) fun s hs p hp q hq hpq => ?_
  · rw [image_eq_closedTube]
    rintro _ (⟨t, rfl⟩ | hx)
    · rw [← T.core 0 t]
      exact T.apply_mem_closedTube_iff.2 (by simp)
    · obtain ⟨j, r, hr, rfl⟩ := mem_iUnion.1 hx
      exact T.apply_mem_closedTube_iff.2 (by simpa [hv, abs_of_nonneg hr.1] using hr.2)
  · have := continuous_retraction (a := a) (v := v) (ε := ε)
    exact (by fun_prop : Continuous H).continuousOn
  · rw [image_eq_closedTube]
    refine T.apply_mem_closedTube_iff.2 (mem_closedBall_zero_iff.1 ?_)
    exact convex_closedBall (0 : ℂ) 1 hp.2 (mem_closedBall_zero_iff.2
      (norm_retraction_le hε hε1 hv hdis (hmem hp))) (sub_nonneg.2 hs.2) hs.1 (by ring)
  · simp [H]
  · have h : H (1, p) = R p := by simp [H]
    rw [h]
    rcases retraction_cases hε hε1 hv hdis (hmem hp) with h0 | ⟨j, k, hk, r, hr, he⟩
    · left
      refine ⟨(R p).1, ?_⟩
      rw [← T.core 0, ← h0]
    · right
      refine mem_iUnion.2 ⟨j, r, hr, ?_⟩
      show T 0 (a j, r * v j) = T 0 (R p)
      rw [← tube_add_period T (a j) _ k, ← he]
      congr 1
      refine Prod.ext ?_ rfl
      show a j + k * (2 * Real.pi) = (R p).1
      linarith
  · have h : H (s, p) = p := by
      simp only [H, hfix p hpA, ← add_smul, sub_add_cancel, one_smul]
    rw [h]
  · obtain ⟨t, w⟩ := p
    obtain ⟨u, w'⟩ := q
    obtain ⟨-, rfl, k, hk⟩ := T.injective hpq
    obtain rfl : t = u + k * (2 * Real.pi) := by linarith
    have h : H (s, (u + k * (2 * Real.pi), w)) =
        ((H (s, (u, w))).1 + k * (2 * Real.pi), (H (s, (u, w))).2) := by
      simp only [H, R, retraction_add_period]
      refine Prod.ext ?_ rfl
      simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      ring
    rw [h, tube_add_period]

end Checks.Spine
