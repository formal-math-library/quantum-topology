/-
The Gauss linking integral of a closed curve and the vertical translates of another one.
-/
import Canon.Lemmas.Analysis.GaussLinking.JumpFormula
import Canon.Lemmas.Analysis.GaussLinking.Flatten.Crossings

/-!
# Vertical translates

* `GaussLinking.gaussLinking_add_vertical_eq_zero`: a closed curve and a closed curve lying
  entirely above it have Gauss linking integral `0`.
* `GaussLinking.gaussLinking_add_vertical_eq_sum_filter`: the Gauss linking integral of a closed
  curve and a copy of itself lifted by `u` is `4π` times the signed number of the double points of
  its plane projection whose two branches have heights differing by more than `u`.
* `GaussLinking.gaussLinking_add_vertical_eq_sum`: for a slightly lifted copy this is `4π` times
  the signed number of all the double points.
* `GaussLinking.gaussLinking_add_vertical_eq_of_segment`: the integral of a curve and its lifted
  copy does not change along a segment of curves none of which meets its lifted copy.
* `GaussLinking.sum_sign_crossDet_eq_zero`: the signs of the crossings of the plane projections of
  two closed curves, taken without the heights, add up to zero.
* `GaussLinking.gaussLinking_eq_sum_over`, `GaussLinking.gaussLinking_eq_neg_sum_under`: hence the
  Gauss linking integral of two disjoint closed curves is `4π` times the signed number of the
  crossings at which the first curve is the higher one, and `-4π` times the signed number of those
  at which it is the lower one.
-/

open MeasureTheory Set Filter Topology

open scoped ContDiff

namespace GaussLinking

/-- The Gauss integrand is small when the third vector has a large third coordinate. -/
theorem abs_gaussIntegrand_le_of_le_abs {a b d : ℝ × ℝ × ℝ} {m : ℝ} (hm : 0 < m)
    (hd : m ≤ |d.2.2|) : |gaussIntegrand a b d| ≤ 6 * ‖a‖ * ‖b‖ / m ^ 2 := by
  have h1 : |d.2.2| ≤ ‖d‖ := (abs_coord_le d).2.2
  have h2 : ‖d‖ ≤ Real.sqrt (dot3 d d) := norm_le_sqrt_dot3 d
  set ρ := Real.sqrt (dot3 d d) with hρ
  have hρm : m ≤ ρ := hd.trans (h1.trans h2)
  have hρ0 : 0 < ρ := hm.trans_le hρm
  have h3 : |det3 a b d| ≤ 6 * ‖a‖ * ‖b‖ * ρ :=
    (abs_det3_le a b d).trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  rw [gaussIntegrand, abs_div, abs_of_pos (pow_pos hρ0 3)]
  rw [div_le_div_iff₀ (pow_pos hρ0 3) (pow_pos hm 2)]
  have h4 : m ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ hm.le hρm 2
  calc |det3 a b d| * m ^ 2 ≤ 6 * ‖a‖ * ‖b‖ * ρ * ρ ^ 2 :=
        mul_le_mul h3 h4 (by positivity) (by positivity)
    _ = 6 * ‖a‖ * ‖b‖ * ρ ^ 3 := by ring

/-- The velocity of a periodic curve is bounded. -/
theorem exists_norm_deriv_le {c : ℝ → ℝ × ℝ × ℝ} {T : ℝ} (hT : 0 < T) (h : ContDiff ℝ 1 c)
    (hp : Function.Periodic c T) : ∃ A : ℝ, 0 ≤ A ∧ ∀ s, ‖deriv c s‖ ≤ A := by
  have hb := (periodic_deriv hp).isBounded_of_continuous hT.ne' (h.continuous_deriv le_rfl)
  obtain ⟨A, hA⟩ := isBounded_iff_forall_norm_le.1 hb
  exact ⟨max A 0, le_max_right _ _, fun s => (hA _ (mem_range_self s)).trans (le_max_left _ _)⟩

/-- **Curves separated by a horizontal plane are not linked.**  If every point of the closed curve
`c₁` lies less than `u` above every point of the closed curve `c₂`, then `c₁` and the curve `c₂`
lifted by `u` have Gauss linking integral `0`. -/
theorem gaussLinking_add_vertical_eq_zero {c₁ c₂ : ℝ → ℝ × ℝ × ℝ} {T M u : ℝ} (hT : 0 < T)
    (h₁ : ContDiff ℝ 2 c₁) (h₂ : ContDiff ℝ 2 c₂) (hp₁ : Function.Periodic c₁ T)
    (hp₂ : Function.Periodic c₂ T) (hM : ∀ s t, (c₁ s).2.2 - (c₂ t).2.2 ≤ M) (hu : M < u) :
    gaussLinking T c₁ (fun t => c₂ t + (0, 0, u)) = 0 := by
  obtain ⟨A₁, hA₁0, hA₁⟩ := exists_norm_deriv_le hT (h₁.of_le (by norm_num)) hp₁
  obtain ⟨A₂, hA₂0, hA₂⟩ := exists_norm_deriv_le hT (h₂.of_le (by norm_num)) hp₂
  set g₂ : ℝ → ℝ → ℝ × ℝ × ℝ := fun v t => c₂ t + (0, 0, u + v ^ 2) with hg₂
  -- the integral does not depend on the height
  have hconst : ∀ v, gaussLinking T c₁ (g₂ 0) = gaussLinking T c₁ (g₂ v) := by
    intro v
    refine gaussLinking_eq_of_smooth_family (g₁ := fun _ s => c₁ s) (g₂ := g₂) ?_ ?_ ?_ ?_ ?_ 0 v
    · exact h₁.comp contDiff_snd
    · refine (h₂.comp contDiff_snd).add ?_
      exact contDiff_const.prodMk (contDiff_const.prodMk
        (contDiff_const.add (contDiff_fst.pow 2)))
    · intro _ s; exact hp₁ s
    · intro v t; simp only [hg₂, hp₂ t]
    · intro v s t h
      have h3 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h
      simp only [hg₂, Prod.snd_add] at h3
      nlinarith [hM s t, sq_nonneg v]
  -- the integral is small when the height is large
  have hbound : ∀ v, |gaussLinking T c₁ (g₂ v)| ≤ T * (T * (6 * A₁ * A₂ / (u - M + v ^ 2) ^ 2)) := by
    intro v
    have hm : 0 < u - M + v ^ 2 := by nlinarith [sq_nonneg v]
    have hpt : ∀ s t, |gaussIntegrand (deriv c₁ s) (deriv (g₂ v) t) (c₁ s - g₂ v t)|
        ≤ 6 * A₁ * A₂ / (u - M + v ^ 2) ^ 2 := by
      intro s t
      have hd : deriv (g₂ v) t = deriv c₂ t := by
        simp only [hg₂]
        exact deriv_add_const _
      rw [hd]
      have hz : u - M + v ^ 2 ≤ |(c₁ s - g₂ v t).2.2| := by
        have : (c₁ s - g₂ v t).2.2 = (c₁ s).2.2 - (c₂ t).2.2 - (u + v ^ 2) := by
          simp only [hg₂, Prod.snd_sub, Prod.snd_add]; ring
        rw [this, abs_of_neg (by nlinarith [hM s t, sq_nonneg v])]
        linarith [hM s t]
      refine (abs_gaussIntegrand_le_of_le_abs hm hz).trans ?_
      gcongr
      · exact hA₁ s
      · exact hA₂ t
    have hT' : |T - 0| = T := by rw [sub_zero, abs_of_pos hT]
    unfold gaussLinking
    rw [← Real.norm_eq_abs]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := T)
      (f := fun s => ∫ t in (0:ℝ)..T, gaussIntegrand (deriv c₁ s) (deriv (g₂ v) t) (c₁ s - g₂ v t))
      (C := T * (6 * A₁ * A₂ / (u - M + v ^ 2) ^ 2)) (fun s _ => by
        have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := T)
          (f := fun t => gaussIntegrand (deriv c₁ s) (deriv (g₂ v) t) (c₁ s - g₂ v t))
          (C := 6 * A₁ * A₂ / (u - M + v ^ 2) ^ 2) (fun t _ => by
            rw [Real.norm_eq_abs]; exact hpt s t)
        rw [hT'] at this
        rw [mul_comm]
        exact this)
    rw [hT'] at this
    rw [mul_comm]
    exact this
  -- hence it vanishes
  have h0 : g₂ 0 = fun t => c₂ t + (0, 0, u) := by
    funext t
    simp [hg₂]
  rw [← h0]
  by_contra hne
  have hpos : 0 < |gaussLinking T c₁ (g₂ 0)| := abs_pos.mpr hne
  set C : ℝ := T * (T * (6 * A₁ * A₂)) with hC
  have hC0 : 0 ≤ C := by positivity
  set v : ℝ := C / |gaussLinking T c₁ (g₂ 0)| + 1 with hv
  have hv1 : 1 ≤ v := by
    rw [hv]
    have : 0 ≤ C / |gaussLinking T c₁ (g₂ 0)| := div_nonneg hC0 hpos.le
    linarith
  have hm : 0 < u - M + v ^ 2 := by nlinarith [sq_nonneg v]
  have hvm : v ≤ (u - M + v ^ 2) ^ 2 := by
    have h1 : v ≤ v ^ 2 := by nlinarith
    have h2 : v ^ 2 ≤ u - M + v ^ 2 := by linarith
    have h3 : 1 ≤ u - M + v ^ 2 := by nlinarith
    nlinarith
  have key := hbound v
  rw [← hconst v] at key
  have e : T * (T * (6 * A₁ * A₂ / (u - M + v ^ 2) ^ 2)) = C / (u - M + v ^ 2) ^ 2 := by
    rw [hC]; ring
  rw [e] at key
  have h5 : C / (u - M + v ^ 2) ^ 2 ≤ C / v :=
    div_le_div_of_nonneg_left hC0 (by linarith) hvm
  have h6 : C / v < |gaussLinking T c₁ (g₂ 0)| := by
    rw [div_lt_iff₀ (by linarith)]
    have : C = (C / |gaussLinking T c₁ (g₂ 0)|) * |gaussLinking T c₁ (g₂ 0)| := by
      field_simp
    calc C = (C / |gaussLinking T c₁ (g₂ 0)|) * |gaussLinking T c₁ (g₂ 0)| := this
      _ < |gaussLinking T c₁ (g₂ 0)| * v := by
        rw [hv]; nlinarith
  linarith

/-- **Adding up the jumps at finitely many walls.**  Let `G` be a function of a real parameter and
let finitely many walls `h p` with jumps `J p` be given, such that across every point `u₀` of an
interval `[α, β]` that contains no wall other than `u₀` the function changes by the sum of the jumps
of the walls at `u₀`.  Then between any two points that are not walls the function changes by the
sum of the jumps of the walls between them. -/
theorem sub_eq_sum_of_forall_local {ι : Type*} {G : ℝ → ℝ} (P : Finset ι) (h J : ι → ℝ)
    {lo : ℝ}
    (hloc : ∀ u₀ α β, lo ≤ α → α < u₀ → u₀ < β → (∀ p ∈ P, h p ∈ Icc α β → h p = u₀) →
      G β - G α = ∑ p ∈ P with h p = u₀, J p)
    {α β : ℝ} (hlo : lo ≤ α) (hαβ : α < β) (hα : ∀ p ∈ P, h p ≠ α) (hβ : ∀ p ∈ P, h p ≠ β) :
    G β - G α = ∑ p ∈ P with α < h p ∧ h p < β, J p := by
  classical
  suffices H : ∀ n : ℕ, ∀ α : ℝ, lo ≤ α → α < β → (∀ p ∈ P, h p ≠ α) →
      (P.filter (fun p => α < h p ∧ h p < β)).card = n →
      G β - G α = ∑ p ∈ P with α < h p ∧ h p < β, J p from H _ α hlo hαβ hα rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro α hlo hαβ hα hn
    set F := P.filter (fun p => α < h p ∧ h p < β) with hF
    have hmemF : ∀ p, p ∈ F ↔ p ∈ P ∧ α < h p ∧ h p < β := fun p => Finset.mem_filter
    have hin : ∀ p ∈ P, h p ∈ Icc α β → p ∈ F := fun p hp hmem =>
      (hmemF p).2 ⟨hp, lt_of_le_of_ne hmem.1 (Ne.symm (hα p hp)), lt_of_le_of_ne hmem.2 (hβ p hp)⟩
    rcases F.eq_empty_or_nonempty with hem | hne
    · -- no wall between `α` and `β`
      have key := hloc ((α + β) / 2) α β hlo (by linarith) (by linarith) (fun p hp hmem => by
        have := hin p hp hmem
        rw [hem] at this
        exact absurd this (Finset.notMem_empty _))
      rw [key, hem, Finset.sum_empty]
      refine Finset.sum_eq_zero fun p hp => ?_
      obtain ⟨hpP, hpe⟩ := Finset.mem_filter.1 hp
      have : p ∈ F := (hmemF p).2 ⟨hpP, by rw [hpe]; linarith, by rw [hpe]; linarith⟩
      rw [hem] at this
      exact absurd this (Finset.notMem_empty _)
    · -- the lowest wall between `α` and `β`
      set w := (F.image h).min' (hne.image h) with hw
      obtain ⟨p₀, hp₀F, hp₀⟩ : ∃ p₀ ∈ F, h p₀ = w :=
        Finset.mem_image.1 ((F.image h).min'_mem (hne.image h))
      have hwle : ∀ p ∈ F, w ≤ h p := fun p hp =>
        (F.image h).min'_le _ (Finset.mem_image_of_mem h hp)
      have hαw : α < w := by rw [← hp₀]; exact ((hmemF p₀).1 hp₀F).2.1
      have hwβ : w < β := by rw [← hp₀]; exact ((hmemF p₀).1 hp₀F).2.2
      have hsplit : ∑ p ∈ F, J p = ∑ p ∈ F with h p = w, J p + ∑ p ∈ F with ¬ h p = w, J p :=
        (Finset.sum_filter_add_sum_filter_not F _ _).symm
      have hfirst : F.filter (fun p => h p = w) = P.filter (fun p => h p = w) := by
        ext p
        simp only [Finset.mem_filter, hmemF]
        constructor
        · rintro ⟨⟨hp, -, -⟩, hpw⟩
          exact ⟨hp, hpw⟩
        · rintro ⟨hp, hpw⟩
          exact ⟨⟨hp, by rw [hpw]; exact hαw, by rw [hpw]; exact hwβ⟩, hpw⟩
      set F' := F.filter (fun p => ¬ h p = w) with hF'
      rcases F'.eq_empty_or_nonempty with hem' | hne'
      · -- it is the only wall
        have key := hloc w α β hlo hαw hwβ (fun p hp hmem => by
          by_contra hpw
          have : p ∈ F' := Finset.mem_filter.2 ⟨hin p hp hmem, hpw⟩
          rw [hem'] at this
          exact absurd this (Finset.notMem_empty _))
        rw [key, hsplit, hem', Finset.sum_empty, add_zero, hfirst]
      · -- the next wall, and a point between the two
        set w' := (F'.image h).min' (hne'.image h) with hw'
        obtain ⟨p₁, hp₁F', hp₁⟩ : ∃ p₁ ∈ F', h p₁ = w' :=
          Finset.mem_image.1 ((F'.image h).min'_mem (hne'.image h))
        have hw'le : ∀ p ∈ F', w' ≤ h p := fun p hp =>
          (F'.image h).min'_le _ (Finset.mem_image_of_mem h hp)
        obtain ⟨hp₁F, hp₁w⟩ := Finset.mem_filter.1 hp₁F'
        have hww' : w < w' := by
          rw [← hp₁]
          exact lt_of_le_of_ne (hwle p₁ hp₁F) (Ne.symm hp₁w)
        have hw'β : w' < β := by rw [← hp₁]; exact ((hmemF p₁).1 hp₁F).2.2
        set γ := (w + w') / 2 with hγ
        have hwγ : w < γ := by rw [hγ]; linarith
        have hγw' : γ < w' := by rw [hγ]; linarith
        have hγβ : γ < β := hγw'.trans hw'β
        -- a wall at most `γ` is the wall `w`
        have hlow : ∀ p ∈ P, h p ∈ Icc α γ → h p = w := by
          intro p hp hmem
          by_contra hpw
          have hpF : p ∈ F := hin p hp ⟨hmem.1, hmem.2.trans hγβ.le⟩
          have := hw'le p (Finset.mem_filter.2 ⟨hpF, hpw⟩)
          linarith [hmem.2]
        have hγne : ∀ p ∈ P, h p ≠ γ := by
          intro p hp hpγ
          have := hlow p hp ⟨by rw [hpγ]; exact (hαw.trans hwγ).le, hpγ.le⟩
          linarith
        have key := hloc w α γ hlo hαw hwγ hlow
        have hsecond : F' = P.filter (fun p => γ < h p ∧ h p < β) := by
          ext p
          simp only [hF', Finset.mem_filter, hmemF]
          constructor
          · rintro ⟨⟨hp, h1, h2⟩, hpw⟩
            refine ⟨hp, ?_, h2⟩
            have := hw'le p (Finset.mem_filter.2 ⟨(hmemF p).2 ⟨hp, h1, h2⟩, hpw⟩)
            linarith
          · rintro ⟨hp, h1, h2⟩
            exact ⟨⟨hp, (hαw.trans hwγ).trans h1, h2⟩, fun hpw => by linarith⟩
        have hcard : (P.filter (fun p => γ < h p ∧ h p < β)).card < n := by
          rw [← hsecond, ← hn]
          refine Finset.card_lt_card ⟨Finset.filter_subset _ _, fun hsub => ?_⟩
          have := (Finset.mem_filter.1 (hsub hp₀F)).2
          exact this hp₀
        have key2 := ih _ hcard γ (hlo.trans (hαw.trans hwγ).le) hγβ hγne rfl
        have : G β - G α = (G γ - G α) + (G β - G γ) := by ring
        rw [this, key, key2, hsplit, hfirst, ← hsecond]

/-! ### A periodic function that separates finitely many points -/

/-- Finitely many points of the circle `ℝ / T ℤ` are separated by a smooth `T`-periodic
function. -/
theorem exists_periodic_separating {T : ℝ} (hT : 0 < T) (S : Finset ℝ)
    (hS : ∀ a ∈ S, ∀ b ∈ S, (∃ n : ℤ, a = b + n * T) → a = b) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ Function.Periodic φ T ∧ (∃ B : ℝ, ∀ t, |φ t| ≤ B) ∧
      ∀ a ∈ S, ∀ b ∈ S, φ a = φ b → a = b := by
  classical
  set κ : ℝ := 2 * Real.pi / T with hκ
  have hκT : κ * T = 2 * Real.pi := by rw [hκ]; field_simp
  -- the slopes to avoid
  set bad : Finset ℝ := (S ×ˢ S).image fun q : ℝ × ℝ =>
    -(Real.cos (κ * q.1) - Real.cos (κ * q.2)) / (Real.sin (κ * q.1) - Real.sin (κ * q.2))
    with hbad
  obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset bad
  refine ⟨fun t => Real.cos (κ * t) + x * Real.sin (κ * t), ?_, ?_, ⟨1 + |x|, ?_⟩, ?_⟩
  · fun_prop
  · intro t
    have e : κ * (t + T) = κ * t + 2 * Real.pi := by rw [mul_add, hκT]
    simp only [e, Real.cos_add_two_pi, Real.sin_add_two_pi]
  · intro t
    calc |Real.cos (κ * t) + x * Real.sin (κ * t)|
        ≤ |Real.cos (κ * t)| + |x * Real.sin (κ * t)| := abs_add_le _ _
      _ ≤ 1 + |x| := by
        rw [abs_mul]
        have h1 := Real.abs_cos_le_one (κ * t)
        have h2 := Real.abs_sin_le_one (κ * t)
        nlinarith [abs_nonneg x]
  · intro a ha b hb hab
    have hab' : (Real.cos (κ * a) - Real.cos (κ * b))
        + x * (Real.sin (κ * a) - Real.sin (κ * b)) = 0 := by linarith
    have hsin : Real.sin (κ * a) = Real.sin (κ * b) := by
      by_contra hne
      have hne' : Real.sin (κ * a) - Real.sin (κ * b) ≠ 0 := sub_ne_zero.mpr hne
      apply hx
      rw [hbad, Finset.mem_image]
      refine ⟨(a, b), Finset.mem_product.2 ⟨ha, hb⟩, ?_⟩
      field_simp
      linarith
    have hcos : Real.cos (κ * a) = Real.cos (κ * b) := by
      rw [hsin, sub_self, mul_zero, add_zero] at hab'
      linarith
    have hangle : ((κ * a : ℝ) : Real.Angle) = ((κ * b : ℝ) : Real.Angle) :=
      Real.Angle.cos_sin_inj (by simpa using hcos) (by simpa using hsin)
    obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 hangle
    refine hS a ha b hb ⟨k, ?_⟩
    have hκ0 : κ ≠ 0 := by rw [hκ]; positivity
    have : κ * a = κ * (b + k * T) := by
      rw [mul_add, ← mul_assoc, mul_comm κ (k : ℝ), mul_assoc, hκT]
      linarith
    exact mul_left_cancel₀ hκ0 this

/-! ### A curve and its lifted copy -/

/-- The derivative of a curve with a function added to its third coordinate. -/
theorem hasDerivAt_add_vertical {c : ℝ → ℝ × ℝ × ℝ} {f : ℝ → ℝ} {c' : ℝ × ℝ × ℝ} {f' t : ℝ}
    (hc : HasDerivAt c c' t) (hf : HasDerivAt f f' t) :
    HasDerivAt (fun t => c t + ((0 : ℝ), (0 : ℝ), f t)) (c' + ((0 : ℝ), (0 : ℝ), f')) t :=
  hc.add ((hasDerivAt_const t (0 : ℝ)).prodMk ((hasDerivAt_const t (0 : ℝ)).prodMk hf))

/-- The determinant of two vectors and the downward vertical vector is minus the determinant of
their plane projections; the third coordinate of the second vector does not matter. -/
theorem det3_add_vertical_sub (a b : ℝ × ℝ × ℝ) (β : ℝ) :
    det3 a (b + ((0 : ℝ), (0 : ℝ), β)) (0 - ((0 : ℝ), (0 : ℝ), (1 : ℝ)))
      = -(a.1 * b.2.1 - a.2.1 * b.1) := by
  simp only [det3, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, Prod.fst_zero,
    Prod.snd_zero]
  ring

/-- **The Gauss linking integral of a closed curve and a lifted copy.**  Let `c` be a closed
curve of period `T` and class `C²` in `ℝ × ℝ × ℝ`, and let `P` be a finite set of parameter pairs
`(s, t)` such that the point of parameter `s` lies on the vertical line through the point of
parameter `t`, containing one representative modulo the period of every such pair with the first
point above the second; suppose that different pairs of `P` have different lower points and that
at each pair the plane projections of the two velocities are linearly independent.  Then for every
`u > 0` which is not the difference of heights of a pair, the Gauss linking integral of `c` and
its copy lifted by `u` is `4π` times the sum, over the pairs of `P` whose difference of heights is
larger than `u`, of the signs of the determinants of the projected velocities, upper branch
first. -/
theorem gaussLinking_add_vertical_eq_sum_filter {c : ℝ → ℝ × ℝ × ℝ} {T : ℝ} (hT : 0 < T)
    (hc : ContDiff ℝ 2 c) (hp : Function.Periodic c T) (P : Finset (ℝ × ℝ))
    (hP : ∀ p ∈ P, planeDistSq c c p = 0)
    (hall : ∀ s t, planeDistSq c c (s, t) = 0 → 0 < heightDiff c c (s, t) →
      ∃ p ∈ P, (∃ m : ℤ, s = p.1 + m * T) ∧ ∃ n : ℤ, t = p.2 + n * T)
    (hinj : ∀ p ∈ P, ∀ q ∈ P, (∃ n : ℤ, p.2 = q.2 + n * T) → p = q)
    (htrans : ∀ p ∈ P, crossDet c c p ≠ 0)
    {u : ℝ} (hu0 : 0 < u) (hu : ∀ p ∈ P, heightDiff c c p ≠ u) :
    gaussLinking T c (fun t => c t + (0, 0, u))
      = 4 * Real.pi * ∑ p ∈ P with u < heightDiff c c p, Real.sign (crossDet c c p) := by
  classical
  set h : ℝ × ℝ → ℝ := heightDiff c c with hh
  have hcd : Differentiable ℝ c := hc.differentiable (by norm_num)
  -- a margin between `u` and all the height differences
  obtain ⟨m, hm0, hm⟩ : ∃ m : ℝ, 0 < m ∧ ∀ p ∈ P, m ≤ |h p - u| := by
    set F : Finset ℝ := insert 1 (P.image fun p => |h p - u|) with hF
    have hFne : F.Nonempty := Finset.insert_nonempty _ _
    refine ⟨F.min' hFne, ?_, fun p hp =>
      F.min'_le _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hp))⟩
    rcases Finset.mem_insert.1 (F.min'_mem hFne) with h1 | h1
    · rw [h1]; exact one_pos
    · obtain ⟨p, hp, hpe⟩ := Finset.mem_image.1 h1
      rw [← hpe]
      exact abs_pos.2 (sub_ne_zero.2 (hu p hp))
  -- a periodic function separating the lower parameters
  obtain ⟨φ, hφc, hφp, ⟨B, hB⟩, hφinj⟩ := exists_periodic_separating hT (P.image Prod.snd) (by
    intro a ha b hb hab
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hb
    rw [hinj p hp q hq hab])
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  -- a small generic factor
  set bad : Finset ℝ := (P ×ˢ P).image fun pq : (ℝ × ℝ) × (ℝ × ℝ) =>
    (h pq.1 - h pq.2) / (φ pq.1.2 - φ pq.2.2) with hbad
  set ε₁ : ℝ := min u m / 2 with hε₁
  have hε₁0 : 0 < ε₁ := by rw [hε₁]; exact half_pos (lt_min hu0 hm0)
  have hε₁u : ε₁ < u := by
    rw [hε₁]; linarith [min_le_left u m]
  have hε₁m : ε₁ < m := by
    rw [hε₁]; linarith [min_le_right u m]
  obtain ⟨e, heI, hebad⟩ : ∃ e ∈ Ioo (0 : ℝ) (ε₁ / (B + 1)), e ∉ bad :=
    (Ioo_infinite (div_pos hε₁0 (by linarith))).exists_notMem_finset bad
  set ψ : ℝ → ℝ := fun t => e * φ t with hψ
  have hψc : ContDiff ℝ 2 ψ := contDiff_const.mul (hφc.of_le ENat.LEInfty.out)
  have hψp : Function.Periodic ψ T := fun t => by simp only [hψ, hφp t]
  have hψb : ∀ t, |ψ t| ≤ ε₁ := by
    intro t
    simp only [hψ, abs_mul, abs_of_pos heI.1]
    have h1 : e * |φ t| ≤ e * B := mul_le_mul_of_nonneg_left (hB t) heI.1.le
    have h2 : e * (B + 1) < ε₁ := (lt_div_iff₀ (by linarith)).1 heI.2
    nlinarith [heI.1]
  -- the walls
  set wall : ℝ × ℝ → ℝ := fun p => h p - ψ p.2 with hwall
  have hwall_inj : ∀ p ∈ P, ∀ q ∈ P, wall p = wall q → p = q := by
    intro p hp q hq hpq
    by_contra hne
    have hφne : φ p.2 ≠ φ q.2 := fun hφe =>
      hne (hinj p hp q hq ⟨0, by
        simpa using hφinj p.2 (Finset.mem_image_of_mem _ hp) q.2 (Finset.mem_image_of_mem _ hq) hφe⟩)
    apply hebad
    rw [hbad, Finset.mem_image]
    refine ⟨(p, q), Finset.mem_product.2 ⟨hp, hq⟩, ?_⟩
    have hφne' : φ p.2 - φ q.2 ≠ 0 := sub_ne_zero.mpr hφne
    simp only [hwall, hψ] at hpq
    field_simp
    linarith
  have hwall_gt : ∀ p ∈ P, (u < wall p ↔ u < h p) := by
    intro p hp
    have h1 := hm p hp
    have h2 := abs_le.1 (hψb p.2)
    simp only [hwall]
    constructor
    · intro hw
      by_contra hlt
      rw [abs_of_nonpos (by linarith [not_lt.1 hlt])] at h1
      linarith
    · intro hlt
      rw [abs_of_pos (by linarith)] at h1
      linarith
  have hwall_ne : ∀ p ∈ P, wall p ≠ u := by
    intro p hp hw
    have h1 := hm p hp
    have h2 := hψb p.2
    simp only [hwall] at hw
    rw [show h p - u = ψ p.2 by linarith] at h1
    linarith
  -- the family of lifted and slightly deformed copies
  set c₂ : ℝ → ℝ → ℝ × ℝ × ℝ := fun v t => c t + (0, 0, v + ψ t) with hc₂
  have hc₂c : ContDiff ℝ 2 (fun q : ℝ × ℝ => c₂ q.1 q.2) :=
    (hc.comp contDiff_snd).add (contDiff_const.prodMk (contDiff_const.prodMk
      (contDiff_fst.add (hψc.comp contDiff_snd))))
  have hc₁c : ContDiff ℝ 2 (fun q : ℝ × ℝ => c q.2) := hc.comp contDiff_snd
  have hc₂p : ∀ v t, c₂ v (t + T) = c₂ v t := fun v t => by simp only [hc₂, hp t, hψp t]
  -- a common point of the curve and a copy is a wall
  have hmeet : ∀ v s t, 0 < v + ψ t → c s = c₂ v t →
      ∃ p ∈ P, h p = v + ψ p.2 ∧ (∃ k : ℤ, s = p.1 + k * T) ∧ ∃ n : ℤ, t = p.2 + n * T := by
    intro v s t hv hst
    have e1 : (c s).1 = (c t).1 := by
      have := congrArg Prod.fst hst
      simpa [hc₂] using this
    have e2 : (c s).2.1 = (c t).2.1 := by
      have := congrArg (fun q : ℝ × ℝ × ℝ => q.2.1) hst
      simpa [hc₂] using this
    have e3 : (c s).2.2 = (c t).2.2 + (v + ψ t) := by
      have := congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) hst
      simpa [hc₂] using this
    obtain ⟨p, hpP, ⟨k, hk⟩, ⟨n, hn⟩⟩ := hall s t (planeDistSq_eq_zero_iff.2 ⟨e1, e2⟩) (by
      show 0 < (c s).2.2 - (c t).2.2
      linarith)
    refine ⟨p, hpP, ?_, ⟨k, hk⟩, ⟨n, hn⟩⟩
    have hs : c s = c p.1 := by rw [hk]; exact (hp.int_mul k) p.1
    have ht : c t = c p.2 := by rw [hn]; exact (hp.int_mul n) p.2
    have hψt : ψ t = ψ p.2 := by rw [hn]; exact (hψp.int_mul n) p.2
    simp only [hh, heightDiff]
    rw [← hs, ← ht, ← hψt]
    linarith
  have hmeet_wall : ∀ v, u ≤ v → ∀ s t, c s = c₂ v t →
      ∃ p ∈ P, wall p = v ∧ (∃ k : ℤ, s = p.1 + k * T) ∧ ∃ n : ℤ, t = p.2 + n * T := by
    intro v hv s t hst
    have hpos : 0 < v + ψ t := by
      have := (abs_le.1 (hψb t)).1
      linarith
    obtain ⟨p, hpP, hpv, hk, hn⟩ := hmeet v s t hpos hst
    exact ⟨p, hpP, by simp only [hwall]; linarith, hk, hn⟩
  have hat_wall : ∀ p ∈ P, c p.1 = c₂ (wall p) p.2 := by
    intro p hpP
    obtain ⟨e1, e2⟩ := planeDistSq_eq_zero_iff.1 (hP p hpP)
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simpa [hc₂] using e1
    · simpa [hc₂] using e2
    · simp only [hc₂, hwall, hh, heightDiff, Prod.snd_add]
      ring
  set G : ℝ → ℝ := fun v => gaussLinking T c (c₂ v) with hG
  set J : ℝ × ℝ → ℝ := fun p => -(4 * Real.pi * Real.sign (crossDet c c p)) with hJ
  -- the change of the integral across a wall
  have hloc : ∀ v₀ α β, u ≤ α → α < v₀ → v₀ < β → (∀ p ∈ P, wall p ∈ Icc α β → wall p = v₀) →
      G β - G α = ∑ p ∈ P with wall p = v₀, J p := by
    intro v₀ α β huα hαv hvβ honly
    by_cases hex : ∃ p ∈ P, wall p = v₀
    · obtain ⟨p, hpP, hpv⟩ := hex
      have hfilter : P.filter (fun q => wall q = v₀) = {p} := by
        ext q
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨hq, hqv⟩
          exact hwall_inj q hq p hpP (hqv.trans hpv.symm)
        · rintro rfl
          exact ⟨hpP, hpv⟩
      rw [hfilter, Finset.sum_singleton]
      have hd₂ : HasDerivAt (fun t => c t + ((0 : ℝ), (0 : ℝ), v₀ + 0 + ψ t))
          (deriv c p.2 + ((0 : ℝ), (0 : ℝ), deriv ψ p.2)) p.2 :=
        hasDerivAt_add_vertical (hcd p.2).hasDerivAt
          (((hψc.differentiable (by norm_num)) p.2).hasDerivAt.const_add (v₀ + 0))
      have hdv : HasDerivAt (fun w : ℝ => c p.2 + ((0 : ℝ), (0 : ℝ), v₀ + w + ψ p.2))
          (0 + ((0 : ℝ), (0 : ℝ), (1 : ℝ))) 0 := by
        refine hasDerivAt_add_vertical (hasDerivAt_const _ _) ?_
        simpa using ((hasDerivAt_id (0 : ℝ)).const_add v₀).add_const (ψ p.2)
      have key := gaussLinking_jump (c₁ := fun _ s => c s) (c₂ := fun w t => c₂ (v₀ + w) t)
        (T := T) (a := α - v₀) (b := β - v₀) (s₀ := p.1) (t₀ := p.2) hT (by linarith) (by linarith)
        hc₁c
        (hc₂c.comp ((contDiff_const.add contDiff_fst).prodMk contDiff_snd))
        (fun _ s => hp s) (fun w t => hc₂p _ t)
        (by simp only [add_zero]; rw [← hpv]; exact hat_wall p hpP)
        (by
          intro w hw s t hst
          obtain ⟨q, hqP, hqv, hk, hn⟩ := hmeet_wall (v₀ + w) (by linarith [hw.1]) s t hst
          have hqv₀ : wall q = v₀ := honly q hqP (by
            rw [hqv]; exact ⟨by linarith [hw.1], by linarith [hw.2]⟩)
          have hqp : q = p := hwall_inj q hqP p hpP (hqv₀.trans hpv.symm)
          subst hqp
          exact ⟨by linarith, hk, hn⟩)
        (by
          simp only [hc₂]
          rw [hd₂.deriv, hdv.deriv, deriv_const, zero_add, det3_add_vertical_sub]
          exact neg_ne_zero.mpr (htrans p hpP))
      simp only [hc₂] at key
      rw [hd₂.deriv, hdv.deriv, deriv_const, zero_add, det3_add_vertical_sub] at key
      have e1 : v₀ + (β - v₀) = β := by ring
      have e2 : v₀ + (α - v₀) = α := by ring
      rw [e1, e2] at key
      simp only [hG, hJ, hc₂]
      rw [key]
      have : -((deriv c p.1).1 * (deriv c p.2).2.1 - (deriv c p.1).2.1 * (deriv c p.2).1)
          = -crossDet c c p := rfl
      rw [this, Real.sign_neg]
      ring
    · have hfilter : P.filter (fun q => wall q = v₀) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        exact fun q hq hqv => hex ⟨q, hq, hqv⟩
      rw [hfilter, Finset.sum_empty, sub_eq_zero]
      refine (gaussLinking_eq_of_disjoint_on_uIcc (c₁ := fun _ s => c s) (c₂ := c₂) hc₁c hc₂c
        (fun _ s => hp s) hc₂p ?_).symm
      intro v hv s t hst
      rw [uIcc_of_le (hαv.trans hvβ).le] at hv
      obtain ⟨q, hqP, hqv, -, -⟩ := hmeet_wall v (huα.trans hv.1) s t hst
      exact hex ⟨q, hqP, honly q hqP (by rw [hqv]; exact hv)⟩
  -- a height above all walls and above the curve
  obtain ⟨Z, hZ⟩ : ∃ Z : ℝ, ∀ s, |(c s).2.2| ≤ Z := by
    have hb := hp.isBounded_of_continuous hT.ne' hc.continuous
    obtain ⟨Z, hZ⟩ := isBounded_iff_forall_norm_le.1 hb
    exact ⟨Z, fun s => ((abs_coord_le (c s)).2.2).trans (hZ _ (mem_range_self s))⟩
  obtain ⟨V, hVu, hVZ, hVwall⟩ : ∃ V : ℝ, u < V ∧ 2 * Z + ε₁ < V ∧ ∀ p ∈ P, wall p < V := by
    set F : Finset ℝ := insert (max u (2 * Z + ε₁)) (P.image wall) with hF
    have hFne : F.Nonempty := Finset.insert_nonempty _ _
    refine ⟨F.max' hFne + 1, ?_, ?_, fun p hp => ?_⟩
    · have := F.le_max' _ (Finset.mem_insert_self _ _)
      linarith [le_max_left u (2 * Z + ε₁)]
    · have := F.le_max' _ (Finset.mem_insert_self _ _)
      linarith [le_max_right u (2 * Z + ε₁)]
    · have := F.le_max' _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem wall hp))
      linarith
  have hsum := sub_eq_sum_of_forall_local (G := G) P wall J hloc le_rfl hVu
    hwall_ne (fun p hp => (hVwall p hp).ne)
  have hfilter : P.filter (fun p => u < wall p ∧ wall p < V) = P.filter (fun p => u < h p) :=
    Finset.filter_congr fun p hp =>
      ⟨fun hw => (hwall_gt p hp).1 hw.1, fun hw => ⟨(hwall_gt p hp).2 hw, hVwall p hp⟩⟩
  rw [hfilter] at hsum
  -- far above, the integral vanishes
  have hGV : G V = 0 := by
    have key := gaussLinking_add_vertical_eq_zero (c₁ := c)
      (c₂ := fun t => c t + ((0 : ℝ), (0 : ℝ), ψ t)) (M := 2 * Z + ε₁) (u := V) hT hc
      (hc.add (contDiff_const.prodMk (contDiff_const.prodMk hψc))) hp
      (fun t => by simp only [hp t, hψp t])
      (fun s t => by
        have h1 := (abs_le.1 (hZ s)).2
        have h2 := (abs_le.1 (hZ t)).1
        have h3 := (abs_le.1 (hψb t)).1
        simp only [Prod.snd_add]
        linarith) hVZ
    have e : (fun t => c t + ((0 : ℝ), (0 : ℝ), ψ t) + ((0 : ℝ), (0 : ℝ), V)) = c₂ V := by
      funext t
      simp only [hc₂, add_assoc, Prod.mk_add_mk, add_zero]
      rw [add_comm (ψ t) V]
    rw [e] at key
    exact key
  -- the undeformed copy
  have hGu : G u = gaussLinking T c (fun t => c t + (0, 0, u)) := by
    have key := gaussLinking_eq_of_disjoint_on_uIcc (c₁ := fun _ s => c s)
      (c₂ := fun l t => c t + ((0 : ℝ), (0 : ℝ), u + l * ψ t)) (T := T) (u := 1) (u' := 0) hc₁c
      ((hc.comp contDiff_snd).add (contDiff_const.prodMk (contDiff_const.prodMk
        (contDiff_const.add (contDiff_fst.mul (hψc.comp contDiff_snd))))))
      (fun _ s => hp s) (fun l t => by simp only [hp t, hψp t]) (by
        intro l hl s t hst
        rw [uIcc_of_ge zero_le_one] at hl
        have hlψ : |l * ψ t| ≤ ε₁ := by
          rw [abs_mul, abs_of_nonneg hl.1]
          calc l * |ψ t| ≤ 1 * ε₁ := mul_le_mul hl.2 (hψb t) (abs_nonneg _) zero_le_one
            _ = ε₁ := one_mul _
        have e1 : (c s).1 = (c t).1 := by
          have := congrArg Prod.fst hst
          simpa using this
        have e2 : (c s).2.1 = (c t).2.1 := by
          have := congrArg (fun q : ℝ × ℝ × ℝ => q.2.1) hst
          simpa using this
        have e3 : (c s).2.2 = (c t).2.2 + (u + l * ψ t) := by
          have := congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) hst
          simpa using this
        obtain ⟨p, hpP, ⟨k, hk⟩, ⟨n, hn⟩⟩ := hall s t (planeDistSq_eq_zero_iff.2 ⟨e1, e2⟩) (by
          show 0 < (c s).2.2 - (c t).2.2
          have := (abs_le.1 hlψ).1
          linarith)
        have hs : c s = c p.1 := by rw [hk]; exact (hp.int_mul k) p.1
        have ht : c t = c p.2 := by rw [hn]; exact (hp.int_mul n) p.2
        have h1 := hm p hpP
        have h2 : h p - u = l * ψ t := by
          simp only [hh, heightDiff]
          rw [← hs, ← ht]
          linarith
        rw [h2] at h1
        linarith)
    simp only [one_mul, zero_mul, add_zero] at key
    exact key
  rw [← hGu]
  have : G u = -∑ p ∈ P with u < h p, J p := by linarith
  rw [this, ← Finset.sum_neg_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [hJ, neg_neg]

/-- **The Gauss linking integral of a closed curve and its slightly lifted copy.**  In the
situation of `gaussLinking_add_vertical_eq_sum_filter`, for every `u > 0` smaller than all the
differences of heights of the pairs of `P`, the Gauss linking integral of `c` and its copy lifted
by `u` is `4π` times the sum over `P` of the signs of the determinants of the projected
velocities, upper branch first. -/
theorem gaussLinking_add_vertical_eq_sum {c : ℝ → ℝ × ℝ × ℝ} {T : ℝ} (hT : 0 < T)
    (hc : ContDiff ℝ 2 c) (hp : Function.Periodic c T) (P : Finset (ℝ × ℝ))
    (hP : ∀ p ∈ P, planeDistSq c c p = 0)
    (hall : ∀ s t, planeDistSq c c (s, t) = 0 → 0 < heightDiff c c (s, t) →
      ∃ p ∈ P, (∃ m : ℤ, s = p.1 + m * T) ∧ ∃ n : ℤ, t = p.2 + n * T)
    (hinj : ∀ p ∈ P, ∀ q ∈ P, (∃ n : ℤ, p.2 = q.2 + n * T) → p = q)
    (htrans : ∀ p ∈ P, crossDet c c p ≠ 0)
    {u : ℝ} (hu0 : 0 < u) (hu : ∀ p ∈ P, u < heightDiff c c p) :
    gaussLinking T c (fun t => c t + (0, 0, u))
      = 4 * Real.pi * ∑ p ∈ P, Real.sign (crossDet c c p) := by
  rw [gaussLinking_add_vertical_eq_sum_filter hT hc hp P hP hall hinj htrans hu0
    (fun p hp => (hu p hp).ne'), Finset.filter_true_of_mem hu]

/-- **Lifted copies along a segment of curves.**  Let `c` and `c'` be closed curves of period `T`
and class `C²`.  If no curve `(1 - l) c + l c'` of the segment from `c` to `c'` meets its own copy
lifted by `u`, then the Gauss linking integral of `c` and its copy lifted by `u` is that of `c'`
and its copy lifted by `u`. -/
theorem gaussLinking_add_vertical_eq_of_segment {c c' : ℝ → ℝ × ℝ × ℝ} {T u : ℝ}
    (hc : ContDiff ℝ 2 c) (hc' : ContDiff ℝ 2 c') (hp : Function.Periodic c T)
    (hp' : Function.Periodic c' T)
    (hne : ∀ l ∈ Icc (0 : ℝ) 1, ∀ s t,
      (1 - l) • c s + l • c' s ≠ (1 - l) • c t + l • c' t + ((0 : ℝ), (0 : ℝ), u)) :
    gaussLinking T c (fun t => c t + (0, 0, u)) = gaussLinking T c' (fun t => c' t + (0, 0, u)) := by
  have h₁ : ContDiff ℝ 2 (fun q : ℝ × ℝ => (1 - q.1) • c q.2 + q.1 • c' q.2) :=
    ((contDiff_const.sub contDiff_fst).smul (hc.comp contDiff_snd)).add
      (contDiff_fst.smul (hc'.comp contDiff_snd))
  have key := gaussLinking_eq_of_disjoint_on_uIcc
    (c₁ := fun l s => (1 - l) • c s + l • c' s)
    (c₂ := fun l t => (1 - l) • c t + l • c' t + ((0 : ℝ), (0 : ℝ), u)) (T := T) (u := 0) (u' := 1)
    h₁ (h₁.add contDiff_const) (fun l s => by simp only [hp s, hp' s])
    (fun l t => by simp only [hp t, hp' t]) (by
      intro l hl
      rw [uIcc_of_le zero_le_one] at hl
      exact hne l hl)
  simpa using key

/-! ### Crossings where the first curve is the higher one -/

/-- The differences of the heights of the points of two closed curves are bounded above. -/
theorem exists_height_sub_le {c₁ c₂ : ℝ → ℝ × ℝ × ℝ} {T : ℝ} (hT : 0 < T) (h₁ : Continuous c₁)
    (h₂ : Continuous c₂) (hp₁ : Function.Periodic c₁ T) (hp₂ : Function.Periodic c₂ T) :
    ∃ M : ℝ, ∀ s t, (c₁ s).2.2 - (c₂ t).2.2 ≤ M := by
  obtain ⟨R₁, hR₁⟩ := (hp₁.isBounded_of_continuous hT.ne' h₁).exists_norm_le
  obtain ⟨R₂, hR₂⟩ := (hp₂.isBounded_of_continuous hT.ne' h₂).exists_norm_le
  refine ⟨R₁ + R₂, fun s t => ?_⟩
  have e₁ := ((abs_coord_le (c₁ s)).2.2).trans (hR₁ _ (mem_range_self s))
  have e₂ := ((abs_coord_le (c₂ t)).2.2).trans (hR₂ _ (mem_range_self t))
  linarith [(abs_le.1 e₁).2, (abs_le.1 e₂).1]

/-- **The signed number of the crossings of the projections of two closed curves is zero.**  Let
two closed curves of period `T` and of class `C²` have plane projections that meet, in a period
square of the parameter plane, at finitely many parameter pairs, each time transversally.  Then
the signs of these crossings, taken without regard to the heights, add up to zero: lifting the
second curve above the first does not change them, and then the two curves are not linked. -/
theorem sum_sign_crossDet_eq_zero {c₁ c₂ : ℝ → ℝ × ℝ × ℝ} {T : ℝ} (hT : 0 < T)
    (h₁ : ContDiff ℝ 2 c₁) (h₂ : ContDiff ℝ 2 c₂) (hp₁ : Function.Periodic c₁ T)
    (hp₂ : Function.Periodic c₂ T) {a b : ℝ} {C : Finset (ℝ × ℝ)}
    (hC : ∀ p ∈ C, p ∈ Ioo a (a + T) ×ˢ Ioo b (b + T))
    (hCz : ∀ p ∈ C, planeDistSq c₁ c₂ p = 0)
    (hzero : ∀ p ∈ Icc a (a + T) ×ˢ Icc b (b + T), planeDistSq c₁ c₂ p = 0 → p ∈ C)
    (htrans : ∀ p ∈ C, crossDet c₁ c₂ p ≠ 0) :
    ∑ p ∈ C, (SignType.sign (crossDet c₁ c₂ p) : ℝ) = 0 := by
  obtain ⟨M, hM⟩ := exists_height_sub_le hT h₁.continuous h₂.continuous hp₁ hp₂
  -- the second curve lifted above the first
  set c₂' : ℝ → ℝ × ℝ × ℝ := fun t => c₂ t + (0, 0, M + 1) with hc₂'
  have hd : ∀ t, deriv c₂' t = deriv c₂ t := fun t => deriv_add_const _
  have hpd : ∀ x, planeDistSq c₁ c₂' x = planeDistSq c₁ c₂ x := fun x => by
    simp [planeDistSq, hc₂']
  have hcd : ∀ x, crossDet c₁ c₂' x = crossDet c₁ c₂ x := fun x => by
    simp only [crossDet, hd]
  have hh : ∀ x, heightDiff c₁ c₂' x < 0 := fun x => by
    have := hM x.1 x.2
    simp only [heightDiff, hc₂', Prod.snd_add]
    linarith
  have hne : ∀ s t, c₁ s ≠ c₂' t := fun s t h => by
    have := hh (s, t)
    simp only [heightDiff, h, sub_self, lt_self_iff_false] at this
  have hc : ContDiff ℝ 2 c₂' := h₂.add contDiff_const
  have hp : Function.Periodic c₂' T := fun t => by simp only [hc₂', hp₂ t]
  have key := gaussLinking_eq_sum_crossings hT h₁ hc hp₁ hp hne (a := a) (b := b) (C := C) hC
    (fun p hp => (hpd p).trans (hCz p hp)) (fun p hp hz => hzero p hp ((hpd p).symm.trans hz))
    (fun p hp => by rw [hcd]; exact htrans p hp)
  rw [gaussLinking_add_vertical_eq_zero hT h₁ h₂ hp₁ hp₂ hM (lt_add_one M)] at key
  have hpi : -(2 * Real.pi) ≠ 0 := neg_ne_zero.2 (by positivity)
  have e : ∑ p ∈ C, 2 * Real.pi * (SignType.sign (heightDiff c₁ c₂' p) : ℝ)
      * (SignType.sign (crossDet c₁ c₂' p) : ℝ) =
      -(2 * Real.pi) * ∑ p ∈ C, (SignType.sign (crossDet c₁ c₂ p) : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [sign_neg (hh p), hcd]
    simp
  rw [e] at key
  exact (mul_eq_zero.1 key.symm).resolve_left hpi

/-- **The Gauss linking integral by the crossings where the first curve is the higher one.**  Let
`c₁`, `c₂` be disjoint closed curves of period `T` and of class `C²` whose plane projections meet,
in a period square of the parameter plane, at finitely many parameter pairs, each time
transversally.  Then the Gauss linking integral is `4π` times the signed number of the crossings
at which the first curve is higher than the second. -/
theorem gaussLinking_eq_sum_over {c₁ c₂ : ℝ → ℝ × ℝ × ℝ} {T : ℝ} (hT : 0 < T)
    (h₁ : ContDiff ℝ 2 c₁) (h₂ : ContDiff ℝ 2 c₂) (hp₁ : Function.Periodic c₁ T)
    (hp₂ : Function.Periodic c₂ T) (hne : ∀ s t, c₁ s ≠ c₂ t) {a b : ℝ} {C : Finset (ℝ × ℝ)}
    (hC : ∀ p ∈ C, p ∈ Ioo a (a + T) ×ˢ Ioo b (b + T))
    (hCz : ∀ p ∈ C, planeDistSq c₁ c₂ p = 0)
    (hzero : ∀ p ∈ Icc a (a + T) ×ˢ Icc b (b + T), planeDistSq c₁ c₂ p = 0 → p ∈ C)
    (htrans : ∀ p ∈ C, crossDet c₁ c₂ p ≠ 0) :
    gaussLinking T c₁ c₂ = ∑ p ∈ C with 0 < heightDiff c₁ c₂ p,
      4 * Real.pi * (SignType.sign (crossDet c₁ c₂ p) : ℝ) := by
  have key := gaussLinking_eq_sum_crossings hT h₁ h₂ hp₁ hp₂ hne hC hCz hzero htrans
  have zero := sum_sign_crossDet_eq_zero hT h₁ h₂ hp₁ hp₂ hC hCz hzero htrans
  have e : gaussLinking T c₁ c₂ = ∑ p ∈ C, (2 * Real.pi * (SignType.sign (heightDiff c₁ c₂ p) : ℝ)
      * (SignType.sign (crossDet c₁ c₂ p) : ℝ)
      + 2 * Real.pi * (SignType.sign (crossDet c₁ c₂ p) : ℝ)) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, zero, mul_zero, add_zero, key]
  rw [Finset.sum_filter, e]
  refine Finset.sum_congr rfl fun p hp => ?_
  rcases lt_or_gt_of_ne (heightDiff_ne_zero (hne p.1 p.2) (hCz p hp)) with h | h
  · rw [sign_neg h, if_neg (not_lt.2 h.le)]
    simp
  · rw [sign_pos h, if_pos h]
    simp
    ring

/-- **The Gauss linking integral by the crossings where the first curve is the lower one.**  Under
the hypotheses of `GaussLinking.gaussLinking_eq_sum_over`, the Gauss linking integral is also
`-4π` times the signed number of the crossings at which the first curve is lower than the
second. -/
theorem gaussLinking_eq_neg_sum_under {c₁ c₂ : ℝ → ℝ × ℝ × ℝ} {T : ℝ} (hT : 0 < T)
    (h₁ : ContDiff ℝ 2 c₁) (h₂ : ContDiff ℝ 2 c₂) (hp₁ : Function.Periodic c₁ T)
    (hp₂ : Function.Periodic c₂ T) (hne : ∀ s t, c₁ s ≠ c₂ t) {a b : ℝ} {C : Finset (ℝ × ℝ)}
    (hC : ∀ p ∈ C, p ∈ Ioo a (a + T) ×ˢ Ioo b (b + T))
    (hCz : ∀ p ∈ C, planeDistSq c₁ c₂ p = 0)
    (hzero : ∀ p ∈ Icc a (a + T) ×ˢ Icc b (b + T), planeDistSq c₁ c₂ p = 0 → p ∈ C)
    (htrans : ∀ p ∈ C, crossDet c₁ c₂ p ≠ 0) :
    gaussLinking T c₁ c₂ = -∑ p ∈ C with heightDiff c₁ c₂ p < 0,
      4 * Real.pi * (SignType.sign (crossDet c₁ c₂ p) : ℝ) := by
  have key := gaussLinking_eq_sum_crossings hT h₁ h₂ hp₁ hp₂ hne hC hCz hzero htrans
  have zero := sum_sign_crossDet_eq_zero hT h₁ h₂ hp₁ hp₂ hC hCz hzero htrans
  have e : gaussLinking T c₁ c₂ = ∑ p ∈ C, (2 * Real.pi * (SignType.sign (heightDiff c₁ c₂ p) : ℝ)
      * (SignType.sign (crossDet c₁ c₂ p) : ℝ)
      - 2 * Real.pi * (SignType.sign (crossDet c₁ c₂ p) : ℝ)) := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, zero, mul_zero, sub_zero, key]
  rw [Finset.sum_filter, e, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun p hp => ?_
  rcases lt_or_gt_of_ne (heightDiff_ne_zero (hne p.1 p.2) (hCz p hp)) with h | h
  · rw [sign_neg h, if_pos h]
    simp
    ring
  · rw [sign_pos h, if_neg (not_lt.2 h.le)]
    simp

end GaussLinking
