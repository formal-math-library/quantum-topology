/-
Stretching a circle direction of a disc times a torus.
-/
import Canon.Lemmas.BlobComplex.KirbySiebenmann.Joined

/-!
# Stretching a circle direction

A piecewise-linear homeomorphism of `[0, 1]^j × T^q` that moves a circle direction little is joined
to one that agrees with its own lift to the cover that is double in this direction, near one point
of the circle: it is conjugated with maps that stretch the circle near this point by two.

## Main results

* `KirbySiebenmann.exists_isJoined_eq_toCover`.
-/

open Function Set Topology unitInterval

namespace KirbySiebenmann

/-- A staircase with its steps at the integers: it rises near them and is constant halfway between
them. -/
noncomputable def stair (r : ℝ) : ℝ :=
  2 / 3 * ⌊r⌋ + min (5 / 3 * Int.fract r) (max (1 / 3) (5 / 3 * Int.fract r - 1))

theorem stair_add_intCast (r : ℝ) (n : ℤ) : stair (r + n) = stair r + 2 / 3 * n := by
  simp only [stair, Int.floor_add_intCast, Int.fract_add_intCast, Int.cast_add]
  ring

theorem monotone_stair : Monotone stair := fun r s h => by
  rcases (Int.floor_mono h).eq_or_lt with e | e
  · have h' : Int.fract r ≤ Int.fract s := by
      rw [Int.fract, Int.fract, e]
      exact sub_le_sub_right h _
    rw [stair, stair, e]
    gcongr
  · have e' : (⌊r⌋ : ℝ) + 1 ≤ ⌊s⌋ := mod_cast e
    have h1 : min (5 / 3 * Int.fract r) (max (1 / 3) (5 / 3 * Int.fract r - 1)) ≤ 2 / 3 :=
      (min_le_right _ _).trans (max_le (by norm_num) (by linarith [Int.fract_lt_one r]))
    have h2 : 0 ≤ min (5 / 3 * Int.fract s) (max (1 / 3) (5 / 3 * Int.fract s - 1)) :=
      le_min (mul_nonneg (by norm_num) (Int.fract_nonneg s)) (le_max_of_le_left (by norm_num))
    rw [stair, stair]
    linarith

theorem continuous_stair : Continuous stair := by
  have h : Continuous fun r : ℝ => min (5 / 3 * Int.fract r) (max (1 / 3)
      (5 / 3 * Int.fract r - 1)) - 2 / 3 * Int.fract r :=
    ContinuousOn.comp_fract'' (f := fun r : ℝ => min (5 / 3 * r) (max (1 / 3) (5 / 3 * r - 1)) -
      2 / 3 * r) (by fun_prop) (by norm_num)
  refine (h.add (continuous_const_mul (2 / 3 : ℝ))).congr fun r => ?_
  simp only [Pi.add_apply, stair]
  linarith [Int.floor_add_fract r]

theorem stair_of_abs_sub_le {r : ℝ} {n : ℤ} (h : |r - n| ≤ 1 / 5) : stair r = 5 / 3 * r - n := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  rcases le_or_gt (n : ℝ) r with h' | h'
  · have e : ⌊r⌋ = n := Int.floor_eq_iff.2 ⟨h', by linarith⟩
    rw [stair, Int.fract, e, min_eq_left (le_max_of_le_left (by linarith))]
    ring
  · have e : ⌊r⌋ = n - 1 := Int.floor_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith⟩
    rw [stair, Int.fract, e, max_eq_right (by push_cast; linarith), min_eq_right (by linarith)]
    push_cast
    ring

theorem stair_intCast (n : ℤ) : stair n = 2 / 3 * n := by
  rw [stair_of_abs_sub_le (n := n) (by simp)]
  ring

theorem sub_le_of_le {t : ℝ} (ht : t ∈ I) {r s : ℝ} (h : r ≤ s) :
    s - r ≤ 3 * (s + t * (stair s - 2 / 3 * s) - (r + t * (stair r - 2 / 3 * r))) := by
  have h1 := mul_nonneg ht.1 (sub_nonneg.2 (monotone_stair h))
  have h2 := mul_le_of_le_one_left (sub_nonneg.2 h) ht.2
  linarith

/-- The stretching of the line at the time `t`.  At the end it is by the factor two near the
integers. -/
noncomputable def stretchLine (t : I) : ℝ ≃ₜ ℝ :=
  have h : StrictMono fun r => r + t * (stair r - 2 / 3 * r) := fun r s hrs => by
    linarith [sub_le_of_le t.2 hrs.le]
  have h' := continuous_stair
  (h.orderIsoOfSurjective _ (Continuous.surjective (by fun_prop)
    (h.monotone.tendsto_atTop_atTop fun b => ⟨⌈b⌉, by simp [stair_intCast, Int.le_ceil]⟩)
    (h.monotone.tendsto_atBot_atBot fun b => ⟨⌊b⌋, by
      simp [stair_intCast, Int.floor_le]⟩))).toHomeomorph

theorem stretchLine_apply (t : I) (r : ℝ) :
    stretchLine t r = r + t * (stair r - 2 / 3 * r) := rfl

theorem abs_symm_sub_le (t : I) (r s : ℝ) :
    |(stretchLine t).symm r - s| ≤ 3 * |r - stretchLine t s| := by
  obtain ⟨r, rfl⟩ := (stretchLine t).surjective r
  rw [Homeomorph.symm_apply_apply]
  rcases le_total r s with h | h
  · rw [abs_of_nonpos (sub_nonpos.2 h), abs_sub_comm]
    have := sub_le_of_le t.2 h
    exact (neg_sub r s).trans_le (this.trans (by gcongr; exact le_abs_self _))
  · rw [abs_of_nonneg (sub_nonneg.2 h)]
    exact (sub_le_of_le t.2 h).trans (by gcongr; exact le_abs_self _)

theorem continuous_stretchLine_symm :
    Continuous fun p : I × ℝ => (stretchLine p.1).symm p.2 := by
  refine continuous_iff_continuousAt.2 fun p => tendsto_iff_norm_sub_tendsto_zero.2 ?_
  have h : Continuous fun q : I × ℝ =>
      3 * |q.2 - stretchLine q.1 ((stretchLine p.1).symm p.2)| := by
    simp only [stretchLine_apply]
    fun_prop
  refine squeeze_zero (fun _ => norm_nonneg _) (fun q => abs_symm_sub_le q.1 q.2 _)
    (h.tendsto' _ _ ?_)
  simp

variable {ι : Type*} [DecidableEq ι]

/-- The stretching of one coordinate. -/
noncomputable def stretchAt (i : ι) (t : I) : (ι → ℝ) ≃ₜ (ι → ℝ) where
  toFun x := update x i (stretchLine t (x i))
  invFun x := update x i ((stretchLine t).symm (x i))
  left_inv x := by simp
  right_inv x := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem stretchAt_apply (i : ι) (t : I) (x : ι → ℝ) :
    stretchAt i t x = update x i (stretchLine t (x i)) := rfl

variable [Finite ι] {i : ι} {S : Set ι}

theorem stretchAt_mem (t : I) : stretchAt i t ∈ torusGroup univ := by
  classical
  refine ⟨fun x => ?_, fun v x _ => ?_, fun _ j hj => (hj trivial).elim⟩
  · let a (c d : ℝ) : (ι → ℝ) →ᵃ[ℝ] (ι → ℝ) :=
      .id ℝ _ + ((LinearMap.single ℝ (fun _ => ℝ) i).toAffineMap.comp
        ((c • LinearMap.proj i : (ι → ℝ) →ₗ[ℝ] ℝ).toAffineMap + .const ℝ _ d))
    have ha (y : ι → ℝ) (c d : ℝ) (h : t * (stair (y i) - 2 / 3 * y i) = c * y i + d) :
        stretchAt i t y = a c d y := by
      show update y i (y i + t * (stair (y i) - 2 / 3 * y i)) = y + Pi.single i (c * y i + d)
      rw [h]
      ext j
      by_cases hj : j = i
      · subst hj
        simp
      · simp [hj]
    refine ⟨{y | y i ∈ Ioo (x i - 1) (x i + 1)}, (continuous_apply i).continuousAt
      (Ioo_mem_nhds (by simp) (by simp)), (Finset.Icc (⌊x i⌋ - 1) (⌊x i⌋ + 1)).biUnion fun m =>
        {a t (t * -m), a (t * -(2 / 3)) (t * (2 / 3 * m + 1 / 3)), a t (t * -(m + 1))},
          fun y hy => ?_⟩
    simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
    have h : stair (y i) = 5 / 3 * y i - ⌊y i⌋ ∨ stair (y i) = 2 / 3 * ⌊y i⌋ + 1 / 3 ∨
        stair (y i) = 5 / 3 * y i - (⌊y i⌋ + 1) := by
      have h := Int.floor_add_fract (y i)
      rw [stair]
      rcases min_choice (5 / 3 * Int.fract (y i)) (max (1 / 3) (5 / 3 * Int.fract (y i) - 1))
        with h1 | h1
      · exact .inl (by linarith)
      · rcases max_choice (1 / 3) (5 / 3 * Int.fract (y i) - 1) with h2 | h2
        · exact .inr (.inl (by linarith))
        · exact .inr (.inr (by linarith))
    have hm : ⌊x i⌋ - 1 ≤ ⌊y i⌋ ∧ ⌊y i⌋ ≤ ⌊x i⌋ + 1 := by
      rw [← Int.floor_sub_one, ← Int.floor_add_one]
      exact ⟨Int.floor_mono hy.1.le, Int.floor_mono hy.2.le⟩
    rcases h with h | h | h
    · exact ⟨_, ⟨_, hm, .inl rfl⟩, ha y _ _ (by rw [h]; ring)⟩
    · exact ⟨_, ⟨_, hm, .inr (.inl rfl)⟩, ha y _ _ (by rw [h]; ring)⟩
    · exact ⟨_, ⟨_, hm, .inr (.inr rfl)⟩, ha y _ _ (by rw [h]; ring)⟩
  · show update _ i _ = update x i _ + _
    ext j
    by_cases hj : j = i
    · subst hj
      simp only [Pi.add_apply, update_self, stretchLine_apply, stair_add_intCast]
      ring
    · simp [hj]

omit [DecidableEq ι] in
theorem conj_mem {f k : (ι → ℝ) ≃ₜ (ι → ℝ)} (hf : f ∈ torusGroup S) (hk : k ∈ torusGroup univ)
    (hS : ∀ x, ∀ j ∉ S, k x j = x j) : k⁻¹ * f * k ∈ torusGroup S := by
  have h := inv_mem hk
  refine ⟨fun x => ?_, fun v x hv => ?_, fun x j hj hx => ?_⟩
  · exact (h.1 _).comp (f' := f * k) ((hf.1 (k x)).comp (f' := k) (hk.1 x)
      k.continuous.continuousAt) (f * k).continuous.continuousAt
  · show k⁻¹ (f (k _)) = k⁻¹ (f (k x)) + _
    rw [hk.2.1 v x (by simp), hf.2.1 v _ hv, h.2.1 v _ (by simp)]
  · show k⁻¹ (f (k x)) = x
    rw [hf.2.2 (k x) j hj (by rwa [hS x j hj])]
    exact k.symm_apply_apply x

/-- A homeomorphism that moves the circle direction `i` little is joined to one that agrees with its
own lift to the double cover in this direction, near one point of the circle. -/
theorem exists_isJoined_eq_toCover (hi : i ∈ S) {f : (ι → ℝ) ≃ₜ (ι → ℝ)} (hf : f ∈ torusGroup S)
    (h : ∀ x, |f x i - x i| ≤ 1 / 40) : ∃ g ∈ torusGroup S, IsJoined S f g ∧
      (∀ x, |g x i - x i| ≤ 3 / 40) ∧ ∀ (x : ι → ℝ) (n : ℤ), |x i - n| ≤ 1 / 10 →
        g x = toCover (Pi.mulSingle i (twice i)) f x := by
  have hS (t : I) (x : ι → ℝ) (j : ι) (hj : j ∉ S) : stretchAt i t x j = x j :=
    update_of_ne (fun h : j = i => hj (h ▸ hi)) _ _
  have hm (t : I) := conj_mem hf (stretchAt_mem t) (hS t)
  have he (t : I) (x : ι → ℝ) : ((stretchAt i t)⁻¹ * f * stretchAt i t) x =
      update (f (stretchAt i t x)) i ((stretchLine t).symm (f (stretchAt i t x) i)) := rfl
  refine ⟨_, hm 1, ?_, fun x => ?_, fun x n hx => ?_⟩
  · refine isJoined_iff.2 ⟨fun t => ⇑((stretchAt i t)⁻¹ * f * stretchAt i t), ?_,
      fun t => ⟨_, hm t, fun _ => rfl⟩, fun x => ?_, fun _ => rfl⟩
    · have h1 : Continuous fun q : I × (ι → ℝ) => stretchAt i q.1 q.2 := by
        have := continuous_stair
        simp only [stretchAt_apply, stretchLine_apply]
        exact continuous_snd.update i (by fun_prop)
      have h2 : Continuous fun q : I × (ι → ℝ) => f (stretchAt i q.1 q.2) := f.continuous.comp h1
      have h3 : Continuous fun q : I × (ι → ℝ) =>
          (stretchLine q.1).symm (f (stretchAt i q.1 q.2) i) :=
        continuous_stretchLine_symm.comp (f := fun q : I × (ι → ℝ) =>
          (q.1, f (stretchAt i q.1 q.2) i)) (by fun_prop)
      exact h2.update i h3
    · have h1 : stretchAt i 0 = 1 := by
        ext x j
        simp [stretchAt_apply, stretchLine_apply]
      simp only [h1]
      rfl
  · have h1 := abs_symm_sub_le 1 (f (stretchAt i 1 x) i) (x i)
    have h2 := h (stretchAt i 1 x)
    have h3 : stretchAt i 1 x i = stretchLine 1 (x i) := update_self ..
    rw [h3] at h2
    exact (congrArg (|· - x i|) (update_self ..)).trans_le (h1.trans (by linarith))
  · have h1 (r : ℝ) (hr : |r - n| ≤ 1 / 5) : stretchLine 1 r = 2 * r - n := by
      rw [stretchLine_apply, stair_of_abs_sub_le hr]
      simp
      ring
    have hx' := abs_le.1 hx
    let c : ι → ℝˣ := Pi.mulSingle i (twice i)
    have hc : (c i : ℝ) = 2 := by simp [c, twice]
    have h2 : stretchAt i 1 x = stretch c x + fun j => ((Pi.single i (-n) : ι → ℤ) j : ℝ) := by
      rw [stretchAt_apply, h1 _ (hx.trans (by norm_num))]
      ext j
      by_cases hj : j = i
      · subst hj
        simp [hc, sub_eq_add_neg]
      · simp [hj, c]
    have h3 := abs_le.1 (h (stretch c x))
    rw [stretch_apply, hc] at h3
    rw [he, h2, hf.2.1 _ _ fun j hj => Pi.single_eq_of_ne (fun h : j = i => hj (h ▸ hi)) _,
      toCover_apply]
    ext j
    by_cases hj : j = i
    · subst hj
      have h4 : stretch c⁻¹ (f (stretch c x)) j = f (stretch c x) j / 2 := by
        rw [stretch_apply, Pi.inv_apply, Units.val_inv_eq_inv_val, hc, inv_mul_eq_div]
      rw [update_self, h4, Homeomorph.symm_apply_eq, h1 _ (abs_le.2 (by constructor <;> linarith))]
      simp [mul_div_cancel₀, sub_eq_add_neg]
    · simp [hj, c]

end KirbySiebenmann
