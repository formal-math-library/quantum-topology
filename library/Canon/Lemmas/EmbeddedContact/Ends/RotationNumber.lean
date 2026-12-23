/-
The rotation number of a closed orbit and the Conley–Zehnder indices of its covers.
-/
import Canon.Lemmas.EmbeddedContact.Ends.PlaneFlow
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Subadditive

/-!
# Rotation numbers

The turns of a vector under the linearised flow along a closed orbit grow like a multiple of the
time, and the factor is the rotation number `θ` of the orbit.  If all covers of the orbit are
nondegenerate, then the `k`-fold cover has the Conley–Zehnder index `⌊k θ⌋ + ⌈k θ⌉`.

## Main results

* `EmbeddedContact.Ends.exists_tendsto_turns`: the rotation number.
* `EmbeddedContact.Ends.exists_conleyZehnderIndex_eq_floor_add_ceil`: the indices of the covers.
-/

open Complex Filter Manifold3 Metric Set Topology

noncomputable section

namespace EmbeddedContact.Ends

variable {S : ℝ → ℂ →L[ℝ] ℂ} {Φ : ℝ → ℂ →L[ℝ] ℂ}

/-- The turns depend continuously on the vector. -/
theorem continuousAt_turns (hΦ : Continuous Φ) (hinj : ∀ t, Function.Injective (Φ t)) {T : ℝ}
    (hT : 0 ≤ T) {v : ℂ} (hv : v ≠ 0) : ContinuousAt (turns Φ T) v := by
  have hne {z : ℂ} (hz : z ≠ 0) (t : ℝ) : Φ t z ≠ 0 := fun h =>
    hz (hinj t (h.trans (map_zero _).symm))
  have hq (t : ℝ) : ContinuousAt (fun p : ℂ × ℝ => Φ p.2 p.1 / Φ p.2 v) (v, t) :=
    ((hΦ.comp continuous_snd).clm_apply continuous_fst).continuousAt.div
      ((hΦ.comp continuous_snd).clm_apply continuous_const).continuousAt (hne hv t)
  have harg (t : ℝ) : ContinuousAt (fun w => arg (Φ t w / Φ t v)) v := by
    refine ContinuousAt.comp (g := arg) ?_ (by fun_prop)
    rw [div_self (hne hv t)]
    exact continuousAt_arg one_mem_slitPlane
  obtain ⟨φ, hφ, h⟩ := exists_argument (v := v) hT hΦ.continuousOn fun t _ => hne hv t
  have hev := isCompact_Icc.eventually_forall_of_forall_eventually (x₀ := v) (K := Icc 0 T)
    (P := fun w t => Φ t w / Φ t v ∈ slitPlane) fun t _ =>
      (hq t).eventually_mem (isOpen_slitPlane.mem_nhds (by simp [div_self (hne hv t)]))
  refine ContinuousAt.congr (f := fun w => turns Φ T v +
    (arg (Φ T w / Φ T v) - arg (Φ 0 w / Φ 0 v)) / (2 * Real.pi))
    (continuousAt_const.add (((harg T).sub (harg 0)).div_const _)) ?_
  filter_upwards [hev] with w hw
  rw [turns_eq hT hφ h, turns_eq hT (φ := fun t => φ t + arg (Φ t w / Φ t v)) ?_ fun t ht => ?_]
  · ring
  · refine hφ.add fun t ht => ContinuousAt.continuousWithinAt ?_
    exact (continuousAt_arg (hw t ht)).comp (f := fun t => Φ t w / Φ t v)
      ((hΦ.clm_apply continuous_const).continuousAt.div
        (hΦ.clm_apply continuous_const).continuousAt (hne hv t))
  · obtain ⟨r, hr, e⟩ := h t ht
    refine ⟨‖Φ t w / Φ t v‖ * r, mul_pos (norm_pos_iff.2 (slitPlane_ne_zero (hw t ht))) hr, ?_⟩
    have h1 : Φ t w = ‖Φ t w / Φ t v‖ * exp (arg (Φ t w / Φ t v) * I) * (r * exp (φ t * I)) := by
      rw [norm_mul_exp_arg_mul_I, ← e, div_mul_cancel₀ _ (hne hv t)]
    rw [ofReal_add, add_mul, exp_add, ofReal_mul]
    linear_combination h1

/-- If no vector makes full turns, then all turns lie between two integers. -/
theorem turns_mem_Ioo (hΦ : Continuous Φ) (hinj : ∀ t, Function.Injective (Φ t)) {T : ℝ}
    (hT : 0 ≤ T) (h : ∀ v : ℂ, ‖v‖ = 1 → ∀ n : ℤ, turns Φ T v ≠ n) {v : ℂ} (hv : ‖v‖ = 1) :
    turns Φ T v ∈ Ioo (⌊turns Φ T 1⌋ : ℝ) (⌊turns Φ T 1⌋ + 1) := by
  have hs : IsPreconnected (turns Φ T '' sphere 0 1) :=
    (isPreconnected_sphere (by simp [rank_real_complex]) 0 1).image _ fun v hv =>
      (continuousAt_turns hΦ hinj hT (ne_of_mem_sphere hv one_ne_zero)).continuousWithinAt
  have h1 : turns Φ T 1 ∈ turns Φ T '' sphere 0 1 := ⟨1, by simp, rfl⟩
  have h2 : turns Φ T v ∈ turns Φ T '' sphere 0 1 := ⟨v, mem_sphere_zero_iff_norm.2 hv, rfl⟩
  have hns (n : ℤ) : (n : ℝ) ∉ turns Φ T '' sphere 0 1 := fun ⟨v, hv, hn⟩ =>
    h v (mem_sphere_zero_iff_norm.1 hv) n hn
  refine ⟨?_, ?_⟩
  · by_contra! hle
    exact hns _ (hs.Icc_subset h2 h1 ⟨hle, Int.floor_le _⟩)
  · by_contra! hle
    exact hns (⌊turns Φ T 1⌋ + 1) (hs.Icc_subset h1 h2
      ⟨by push_cast; exact (Int.lt_floor_add_one _).le, by push_cast; exact hle⟩)

variable (hS : IsSymmetricLoop S) (h0 : Φ 0 = ContinuousLinearMap.id ℝ ℂ)
  (hΦ : ∀ t, HasDerivAt Φ (I • (S t).comp (Φ t)) t)
include hS h0 hΦ

/-- The turns over a long time. -/
theorem turns_add (j k : ℕ) {v : ℂ} (hv : v ≠ 0) :
    turns Φ (j + k : ℕ) v = turns Φ k v + turns Φ j (Φ k v) := by
  have hc : Continuous Φ := continuous_iff_continuousAt.2 fun t => (hΦ t).continuousAt
  obtain ⟨φ, hφ, h⟩ := exists_argument (v := v) (j + k).cast_nonneg hc.continuousOn fun t _ h =>
    hv (injective_flow hS h0 hΦ t (h.trans (map_zero _).symm))
  push_cast at hφ h ⊢
  have hj : Icc 0 (k : ℝ) ⊆ Icc 0 (j + k : ℝ) := Icc_subset_Icc_right (by simp)
  have hk (t : ℝ) (ht : t ∈ Icc 0 (j : ℝ)) : t + k ∈ Icc 0 (j + k : ℝ) :=
    ⟨add_nonneg ht.1 k.cast_nonneg, by gcongr; exact ht.2⟩
  rw [turns_eq (by positivity) hφ h, turns_eq k.cast_nonneg (hφ.mono hj) fun t ht => h t (hj ht),
    turns_eq j.cast_nonneg (φ := fun t => φ (t + k)) (hφ.comp (by fun_prop) hk) fun t ht => ?_]
  · simp only [zero_add]
    ring
  · obtain ⟨r, hr, e⟩ := h _ (hk t ht)
    exact ⟨r, hr, (flow_add_intCast hS h0 hΦ t k v).symm.trans e⟩

/-- If all vectors of an invariant set turn between `c` and `d` times in the time `k`, they turn
between `j c` and `j d` times in the time `j k`. -/
theorem turns_mul_mem_Icc {k : ℕ} {c d : ℝ} {P : Set ℂ} (h0P : 0 ∉ P) (hP : MapsTo (Φ k) P P)
    (h : ∀ v ∈ P, turns Φ k v ∈ Icc c d) (j : ℕ) {v : ℂ} (hv : v ∈ P) :
    turns Φ (j * k : ℕ) v ∈ Icc (j * c) (j * d) := by
  induction j generalizing v with
  | zero =>
    have := turns_add hS h0 hΦ 0 0 (ne_of_mem_of_not_mem hv h0P)
    simp only [add_zero, Nat.cast_zero, h0, ContinuousLinearMap.id_apply, left_eq_add] at this
    simp [this]
  | succ j ih =>
    have h1 := ih (hP hv)
    have h2 := h v hv
    rw [Nat.succ_mul, turns_add hS h0 hΦ _ _ (ne_of_mem_of_not_mem hv h0P), Nat.cast_succ, add_mul,
      add_mul, one_mul, one_mul, add_comm (turns Φ k v)]
    exact ⟨add_le_add h1.1 h2.1, add_le_add h1.2 h2.2⟩

/-- **The rotation number.** -/
theorem exists_tendsto_turns :
    ∃ θ : ℝ, ∀ v ≠ 0, Tendsto (fun n : ℕ => turns Φ n v / n) atTop (𝓝 θ) := by
  have hc : Continuous Φ := continuous_iff_continuousAt.2 fun t => (hΦ t).continuousAt
  have hne {z : ℂ} (hz : z ≠ 0) (t : ℝ) : Φ t z ≠ 0 := fun h =>
    hz (injective_flow hS h0 hΦ t (h.trans (map_zero _).symm))
  have hd (n : ℕ) {v : ℂ} (hv : v ≠ 0) : |turns Φ n v - turns Φ n 1| < 1 / 2 :=
    abs_turns_sub_turns_lt n.cast_nonneg hc.continuousOn (fun t _ => injective_flow hS h0 hΦ t)
      hv one_ne_zero
  have hs : Subadditive fun n : ℕ => turns Φ n 1 + 1 / 2 := fun m n => by
    have h := turns_add hS h0 hΦ m n one_ne_zero
    dsimp only
    linarith [(abs_lt.1 (hd m (hne one_ne_zero n))).2]
  have hb : BddBelow (range fun n : ℕ => (turns Φ n 1 + 1 / 2) / n) := by
    refine ⟨min (turns Φ (1 : ℕ) 1 - 1 / 2) 0, ?_⟩
    rintro _ ⟨n, rfl⟩
    rcases n.eq_zero_or_pos with rfl | hn
    · simp
    · have h := turns_mul_mem_Icc (k := 1) (P := {0}ᶜ) hS h0 hΦ (by simp) (fun v hv => hne hv _)
        (fun v hv => ⟨(sub_lt_of_abs_sub_lt_left (hd 1 hv)).le,
          (sub_lt_iff_lt_add.1 (abs_lt.1 (hd 1 hv)).2).le⟩) n (v := 1) (by simp)
      rw [mul_one] at h
      refine min_le_of_left_le ((le_div_iff₀ (mod_cast hn)).2 ?_)
      linarith [h.1]
  refine ⟨hs.lim, fun v hv => ?_⟩
  have h := tendsto_bdd_div_atTop_nhds_zero (l := atTop) (g := fun n : ℕ => (n : ℝ))
    (f := fun n : ℕ => turns Φ n v - (turns Φ n 1 + 1 / 2)) (b := -1) (B := 0)
    (.of_forall fun n => by linarith [(abs_lt.1 (hd n hv)).1])
    (.of_forall fun n => by linarith [(abs_lt.1 (hd n hv)).2]) tendsto_natCast_atTop_atTop
  simpa [← add_div] using (hs.tendsto_lim hb).add h

/-- The rotation number from bounds for the turns of the vectors of an invariant set. -/
theorem mul_mem_Icc_of_tendsto_turns {θ : ℝ} {k : ℕ} (hk : 0 < k) {c d : ℝ} {P : Set ℂ}
    (h0P : 0 ∉ P) (hP : MapsTo (Φ k) P P) (h : ∀ v ∈ P, turns Φ k v ∈ Icc c d) {v : ℂ}
    (hv : v ∈ P) (hθ : Tendsto (fun n : ℕ => turns Φ n v / n) atTop (𝓝 θ)) :
    k * θ ∈ Icc c d := by
  have h1 : Tendsto (fun j : ℕ => k * (turns Φ (j * k : ℕ) v / (j * k : ℕ))) atTop (𝓝 (k * θ)) :=
    (hθ.comp (tendsto_id.atTop_mul_const' hk)).const_mul _
  refine isClosed_Icc.mem_of_tendsto h1 ((eventually_gt_atTop 0).mono fun j hj => ?_)
  have h2 := turns_mul_mem_Icc hS h0 hΦ h0P hP h j hv
  have hj' : (0 : ℝ) < j := mod_cast hj
  have hk' : (0 : ℝ) < k := mod_cast hk
  have h3 : (k : ℝ) * (turns Φ (j * k : ℕ) v / (j * k : ℕ)) = turns Φ (j * k : ℕ) v / j := by
    push_cast
    field_simp
  rw [h3]
  exact ⟨(le_div_iff₀' hj').2 h2.1, (div_le_iff₀' hj').2 h2.2⟩

omit hS hΦ in
/-- A vector that makes full turns is an eigenvector. -/
theorem exists_apply_eq_smul (hc : Continuous Φ) {T : ℝ} (hT : 0 ≤ T) {v : ℂ}
    (hv : ∀ t, Φ t v ≠ 0) {n : ℤ} (hn : turns Φ T v = n) : ∃ l : ℝ, l ≠ 0 ∧ Φ T v = l • v := by
  obtain ⟨φ, hφ, h⟩ := exists_argument hT hc.continuousOn fun t _ => hv t
  obtain ⟨r, hr, er⟩ := h 0 (left_mem_Icc.2 hT)
  obtain ⟨s, hs, es⟩ := h T (right_mem_Icc.2 hT)
  rw [turns_eq hT hφ h, div_eq_iff Real.two_pi_pos.ne', sub_eq_iff_eq_add'] at hn
  have h1 : exp (φ T * I) = exp (φ 0 * I) := by
    rw [hn]
    push_cast
    rw [add_mul, exp_add, mul_assoc, exp_int_mul_two_pi_mul_I, mul_one]
  refine ⟨s / r, (div_pos hs hr).ne', ?_⟩
  have h2 : v = r * exp (φ 0 * I) := by simpa [h0] using er
  have hr' : (r : ℂ) ≠ 0 := ofReal_ne_zero.2 hr.ne'
  rw [es, h1, real_smul, h2, ofReal_div]
  field_simp

/-- **The Conley–Zehnder indices of the covers** of a closed orbit. -/
theorem exists_conleyZehnderIndex_eq_floor_add_ceil
    (hn : ∀ k : ℕ, 0 < k → ∀ v, Φ k v = v → v = 0) :
    ∃ θ : ℝ, ∀ k : ℕ, 0 < k → conleyZehnderIndex Φ k = ⌊k * θ⌋ + ⌈k * θ⌉ := by
  have hc : Continuous Φ := continuous_iff_continuousAt.2 fun t => (hΦ t).continuousAt
  have hinj := injective_flow hS h0 hΦ
  have hne {z : ℂ} (hz : z ≠ 0) (t : ℝ) : Φ t z ≠ 0 := fun h =>
    hz (hinj t (h.trans (map_zero _).symm))
  obtain ⟨θ, hθ⟩ := exists_tendsto_turns hS h0 hΦ
  refine ⟨θ, fun k hk => ?_⟩
  by_cases h : ∃ v : ℂ, ‖v‖ = 1 ∧ ∃ n : ℤ, turns Φ k v = n
  · -- one vector is an eigenvector with a positive eigenvalue
    obtain ⟨v, hv, n, hn'⟩ := h
    have hv0 : v ≠ 0 := norm_ne_zero_iff.1 (by simp [hv])
    rw [conleyZehnderIndex_eq_two_mul k.cast_nonneg hc.continuousOn (fun t _ => hinj t) h0
      (det_flow hS h0 hΦ k) (hn k hk) hv hn']
    obtain ⟨l, hl, h1⟩ := exists_apply_eq_smul h0 hc k.cast_nonneg (hne hv0) hn'
    have h2 := mul_mem_Icc_of_tendsto_turns (P := {w | ∃ c : ℝ, c ≠ 0 ∧ w = c • v}) hS h0 hΦ hk
      (c := n) (d := n) (fun ⟨c, hc, h⟩ => (smul_ne_zero hc hv0) h.symm)
      (fun w ⟨c, hc, h⟩ => ⟨c * l, mul_ne_zero hc hl, by rw [h, map_smul, h1, smul_smul]⟩)
      (fun w ⟨c, hc0, h⟩ => by
        rw [h, turns_smul k.cast_nonneg hc.continuousOn (fun t _ => hne hv0 t) hc0, hn']
        simp) ⟨1, one_ne_zero, (one_smul _ _).symm⟩ (hθ v hv0)
    rw [Icc_self, mem_singleton_iff] at h2
    rw [h2, Int.floor_intCast, Int.ceil_intCast, two_mul]
  · -- all turns lie between two integers
    let s := turns Φ k '' sphere 0 1
    have hs : IsCompact s := (isCompact_sphere 0 1).image_of_continuousOn fun v hv =>
      (continuousAt_turns hc hinj k.cast_nonneg
        (ne_of_mem_sphere hv one_ne_zero)).continuousWithinAt
    have h1 : turns Φ k 1 ∈ s := ⟨1, by simp, rfl⟩
    have hsn : ∀ x ∈ s, x ∈ Ioo (⌊turns Φ k 1⌋ : ℝ) (⌊turns Φ k 1⌋ + 1) := by
      rintro _ ⟨v, hv, rfl⟩
      exact turns_mem_Ioo hc hinj k.cast_nonneg (fun w hw n hn => h ⟨w, hw, n, hn⟩)
        (mem_sphere_zero_iff_norm.1 hv)
    obtain ⟨c, hcs, hc'⟩ := hs.exists_isLeast ⟨_, h1⟩
    obtain ⟨d, hds, hd'⟩ := hs.exists_isGreatest ⟨_, h1⟩
    have h2 := mul_mem_Icc_of_tendsto_turns (P := {0}ᶜ) (c := c) (d := d) hS h0 hΦ hk (by simp)
      (fun v hv => hne hv _) (fun v hv => by
        have hv' : turns Φ k v ∈ s := ⟨(‖v‖⁻¹ : ℝ) • v,
          mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm hv), turns_smul k.cast_nonneg
            hc.continuousOn (fun t _ => hne hv t) (inv_ne_zero (norm_ne_zero_iff.2 hv))⟩
        exact ⟨hc' hv', hd' hv'⟩) one_ne_zero (hθ 1 one_ne_zero)
    have h3 : ⌊k * θ⌋ = ⌊turns Φ k 1⌋ := Int.floor_eq_iff.2
      ⟨(hsn c hcs).1.le.trans h2.1, h2.2.trans_lt (hsn d hds).2⟩
    have h4 : ⌈k * θ⌉ = ⌊turns Φ k 1⌋ + 1 := Int.ceil_eq_iff.2 ⟨by
      push_cast
      linarith [(hsn c hcs).1, h2.1], by
      push_cast
      exact h2.2.trans (hsn d hds).2.le⟩
    rw [conleyZehnderIndex_eq_two_mul_add_one fun v hv =>
      hsn _ ⟨v, mem_sphere_zero_iff_norm.2 hv, rfl⟩, h3, h4]
    ring

end EmbeddedContact.Ends
