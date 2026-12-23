/-
From a disc times a torus to a closed torus.
-/
import Canon.Lemmas.BlobComplex.KirbySiebenmann.Layers
import Canon.Lemmas.BlobComplex.KirbySiebenmann.SlowRun
import Canon.Lemmas.BlobComplex.KirbySiebenmann.Squeeze
import Canon.Lemmas.BlobComplex.KirbySiebenmann.Telescope

/-!
# The closed torus

If the periodic extension of a piecewise-linear homeomorphism in a direction of the disc is isotopic
to the identity, then so is the homeomorphism.  The isotopy is run up and down along this direction
of the universal cover, the second time over one more period than the first time.

## Main results

* `KirbySiebenmann.IsIsotopic.of_wind`: isotopies are unwound.
* `KirbySiebenmann.exists_mem_torusGroup_univ`: homeomorphisms that a continuous path joins to the
  identity, but no isotopy, pass from a disc times a torus to a closed torus.
-/

open Set PL
open scoped NNReal

namespace KirbySiebenmann

/-- The time at the height `r`: it grows from zero to one below `L`, and falls to zero at `b`. -/
noncomputable def hat (L b r : ℝ) : ℝ := max 0 (min 1 (min (r / L) ((b - r) / L)))

/-- The time lies between zero and one. -/
theorem hat_mem (L b r : ℝ) : hat L b r ∈ Icc (0 : ℝ) 1 := ⟨le_max_left _ _, by simp [hat]⟩

/-- The time is zero outside the interval. -/
theorem hat_eq_zero {L b r : ℝ} (hL : 0 < L) (hr : r ∉ Ioo 0 b) : hat L b r = 0 := by
  refine max_eq_left ((min_le_right _ _).trans ?_)
  by_cases h : r ≤ 0
  · exact (min_le_left _ _).trans (div_nonpos_of_nonpos_of_nonneg h hL.le)
  · exact (min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.2 (le_of_not_gt fun h' => hr ⟨lt_of_not_ge h, h'⟩)) hL.le)

/-- The time as long as it grows. -/
theorem hat_of_le {L b r : ℝ} (hL : 0 < L) (h : r ≤ b - L) :
    hat L b r = max 0 (min 1 (r / L)) := by
  rw [hat, min_comm (r / L), ← min_assoc, min_eq_left ((one_le_div₀ hL).2 (by linarith))]

/-- The time from when it is full. -/
theorem hat_of_ge {L b r : ℝ} (hL : 0 < L) (h : L ≤ r) :
    hat L b r = max 0 (min 1 ((b - r) / L)) := by
  rw [hat, ← min_assoc, min_eq_left ((one_le_div₀ hL).2 h)]

/-- The time is one in the middle. -/
theorem hat_eq_one {L b r : ℝ} (hL : 0 < L) (h : L ≤ r) (h' : r ≤ b - L) : hat L b r = 1 := by
  rw [hat_of_le hL h', min_eq_left ((one_le_div₀ hL).2 h), max_eq_right zero_le_one]

/-- The time changes slowly. -/
theorem lipschitzWith_hat {L : ℝ≥0} (b : ℝ) : LipschitzWith L⁻¹ (hat L b) := by
  have h : LipschitzWith 1 fun r : ℝ => b - r := .of_dist_le_mul fun r s => by
    rw [dist_sub_left, NNReal.coe_one, one_mul]
  change LipschitzWith _ fun r : ℝ => max 0 (min 1 (min (r / L) ((b - r) / L)))
  simpa using (((lipschitzWith_div L).min ((lipschitzWith_div L).comp h)).const_min 1).const_max 0

/-- The time is piecewise linear. -/
theorem isAffineSelectionAt_hat {X V : Type*} [TopologicalSpace X] [AddCommGroup V] [Module ℝ V]
    {κ : X → V} {f : X → ℝ} {x : X} (hf : IsAffineSelectionAt κ f x) (L b : ℝ) :
    IsAffineSelectionAt κ (fun y => hat L b (f y)) x := by
  simp only [hat, div_eq_mul_inv]
  exact (isAffineSelectionAt_const 0).max ((isAffineSelectionAt_const 1).min
    ((hf.mul_const _).min (((isAffineSelectionAt_const b).sub hf).mul_const _)))

variable {ι : Type*} [Finite ι] {T : Set ι} {i : ι}

/-- An isotopy read in stretched coordinates. -/
theorem isIsotopic_toCover {k : ι → ℝˣ} {F : ℝ × (ι → ℝ) → ι → ℝ} (hc : Continuous F)
    (hF : ∀ p, IsAffineSelectionAt id F p)
    (hT : ∀ t, ∃ e, toCover k e ∈ torusGroup T ∧ ∀ x, e x = F (t, x)) {g g' : (ι → ℝ) ≃ₜ (ι → ℝ)}
    (h0 : ∀ x, F (0, x) = g x) (h1 : ∀ x, F (1, x) = g' x) :
    IsIsotopic T (toCover k g) (toCover k g') := by
  have hk : Continuous fun p : ℝ × (ι → ℝ) => (p.1, stretch k p.2) :=
    continuous_fst.prodMk ((stretch k).continuous.comp continuous_snd)
  refine isIsotopic_iff.2 ⟨fun p => stretch k⁻¹ (F (p.1, stretch k p.2)),
    (stretch k⁻¹).continuous.comp (hc.comp hk), fun p => ?_, fun t => ?_, fun x => ?_, fun x => ?_⟩
  · have h1 : IsAffineSelectionAt id (fun p : ℝ × (ι → ℝ) => p.1) p :=
      isAffineSelectionAt_affine (ι := id) (AffineMap.fst : ℝ × (ι → ℝ) →ᵃ[ℝ] ℝ)
    have h2 : IsAffineSelectionAt id (fun p : ℝ × (ι → ℝ) => stretch k p.2) p :=
      (isAffineSelectionAt_stretch k p.2).comp (f' := Prod.snd)
        (isAffineSelectionAt_affine (ι := id) (AffineMap.snd : ℝ × (ι → ℝ) →ᵃ[ℝ] ι → ℝ))
        continuousAt_snd
    exact (isAffineSelectionAt_stretch k⁻¹ _).comp (f' := fun p : ℝ × (ι → ℝ) =>
      F (p.1, stretch k p.2)) ((hF _).comp (h1.prodMk h2) hk.continuousAt)
        (hc.comp hk).continuousAt
  · obtain ⟨e, he, h⟩ := hT t
    exact ⟨_, he, fun x => (toCover_apply k e x).trans (congrArg _ (h _))⟩
  · rw [toCover_apply, ← h0]
  · rw [toCover_apply, ← h1]

/-- The homeomorphisms that lie in the group after the direction `i` is squeezed. -/
theorem toCover_mulSingle_mem [DecidableEq ι] {c : ℝˣ} (hc : 0 < (c : ℝ)) (hi : i ∉ T)
    {e : (ι → ℝ) ≃ₜ (ι → ℝ)} (h1 : ∀ x, IsAffineSelectionAt id e x)
    (h2 : ∀ (v : ι → ℤ) (x : ι → ℝ), (∀ j ∉ T, v j = 0) →
      e (x + fun j => (v j : ℝ)) = e x + fun j => (v j : ℝ))
    (h3 : ∀ x, ∀ j ∉ T, j ≠ i → x j ∉ Ioo (0 : ℝ) 1 → e x = x)
    (h4 : ∀ x, x i ∉ Ioo (0 : ℝ) c → e x = x) : toCover (Pi.mulSingle i c) e ∈ torusGroup T := by
  have hT {j : ι} (hj : j ∈ T) : (Pi.mulSingle i c : ι → ℝˣ) j = 1 :=
    Pi.mulSingle_eq_of_ne (ne_of_mem_of_not_mem hj hi) _
  have hv (k : ι → ℝˣ) (hk : ∀ j ∈ T, k j = 1) {v : ι → ℤ} (hv : ∀ j ∉ T, v j = 0) (x : ι → ℝ) :
      stretch k (x + fun j => (v j : ℝ)) = stretch k x + fun j => (v j : ℝ) := funext fun j => by
    by_cases hj : j ∈ T
    · simp [mul_add, hk j hj]
    · simp [hv j hj]
  refine ⟨fun x => ?_, fun v x h => ?_, fun x j hj hx => ?_⟩
  · have h := (h1 (stretch _ x)).comp (f' := stretch (Pi.mulSingle i c))
      (isAffineSelectionAt_stretch _ x) (stretch _).continuous.continuousAt
    exact ((isAffineSelectionAt_stretch (Pi.mulSingle i c)⁻¹ _).comp (f' := e ∘ stretch _) h
      (e.continuous.comp (stretch _).continuous).continuousAt).congr_of_eventuallyEq
        (.of_forall fun y => toCover_apply _ _ y)
  · rw [toCover_apply, toCover_apply, hv _ (fun j hj => hT hj) h, h2 v _ h,
      hv _ (fun j hj => by rw [Pi.inv_apply, hT hj, inv_one]) h]
  · have h : e (stretch (Pi.mulSingle i c) x) = stretch (Pi.mulSingle i c) x := by
      by_cases hji : j = i
      · subst hji
        refine h4 _ fun h => hx ?_
        simpa [hc] using h
      · exact h3 _ j hj hji (by simpa [hji] using hx)
    rw [toCover_apply, h, stretch_inv]
    exact (stretch _).symm_apply_apply x

/-- An isotopy runs up and down along the direction `i`. -/
theorem exists_isIsotopic_run [Fintype ι] [DecidableEq ι] {S : Set ι} {F : ℝ × (ι → ℝ) → ι → ℝ}
    (hc : Continuous F) (hF : ∀ p, IsAffineSelectionAt id F p)
    (hS : ∀ t, ∃ e ∈ torusGroup S, ∀ x, e x = F (t, x)) (h0 : ∀ x, F (0, x) = x) {K : ℝ≥0}
    (hLt : ∀ x, LipschitzOnWith K (fun t => F (t, x)) (Icc 0 1))
    (hLx : ∀ t ∈ Icc (0 : ℝ) 1, AntilipschitzWith K fun x => F (t, x)) {L b q : ℕ} (hL : 0 < L)
    (hK : K * K * (L : ℝ≥0)⁻¹ ≤ 1 / 2) (hb : b ≤ 2 ^ q) : ∃ G : (ι → ℝ) ≃ₜ (ι → ℝ),
      (∀ x, G x = F (hat L b (x i), x)) ∧
        IsIsotopic (S \ {i}) 1 (toCover (Pi.mulSingle i (twice i ^ q)) G) := by
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 hL
  let θ (t : ℝ) (x : ι → ℝ) : ℝ := max 0 (min t (hat L b (x i)))
  have hl (t : ℝ) : LipschitzWith (L : ℝ≥0)⁻¹ (θ t) := by
    simpa using (((lipschitzWith_hat (L := L) b).comp (LipschitzWith.eval i :
      LipschitzWith 1 fun x : ι → ℝ => x i)).const_min t).const_max 0
  have hr (t : ℝ) := exists_homeomorph_run hc (fun t => (hS t).imp fun e he => he.2) hLt hLx hK
    (fun x => ⟨le_max_left _ _, max_le zero_le_one ((min_le_right _ _).trans (hat_mem _ _ _).2)⟩)
    (hl t)
  obtain ⟨G, hG⟩ := hr 1
  have h1 (x : ι → ℝ) : θ 1 x = hat L b (x i) := by
    simp only [θ]
    rw [min_eq_right (hat_mem _ _ _).2, max_eq_right (hat_mem _ _ _).1]
  have hθc : Continuous fun p : ℝ × (ι → ℝ) => (θ p.1 p.2, p.2) :=
    (continuous_const.max (continuous_fst.min ((lipschitzWith_hat (L := L) b).continuous.comp
      ((continuous_apply i).comp continuous_snd)))).prodMk continuous_snd
  have hPL (p : ℝ × (ι → ℝ)) : IsAffineSelectionAt id (fun p => F (θ p.1 p.2, p.2)) p := by
    have h1 : IsAffineSelectionAt id (fun p : ℝ × (ι → ℝ) => p.1) p :=
      isAffineSelectionAt_affine (ι := id) (AffineMap.fst : ℝ × (ι → ℝ) →ᵃ[ℝ] ℝ)
    have h2 : IsAffineSelectionAt id (fun p : ℝ × (ι → ℝ) => p.2) p :=
      isAffineSelectionAt_affine (ι := id) (AffineMap.snd : ℝ × (ι → ℝ) →ᵃ[ℝ] ι → ℝ)
    have h3 := (isAffineSelectionAt_const 0).max (h1.min (isAffineSelectionAt_hat (h2.apply i) L b))
    exact (hF _).comp (f' := fun p : ℝ × (ι → ℝ) => (θ p.1 p.2, p.2)) (h3.prodMk h2)
      hθc.continuousAt
  have h := isIsotopic_toCover (T := S \ {i}) (k := Pi.mulSingle i (twice i ^ q)) (g := 1)
    (g' := G) (hc.comp hθc) hPL (fun t => ?_) (fun x => ?_) fun x => ?_
  · rw [toCover_one] at h
    exact ⟨G, fun x => (hG x).trans (congrArg (fun t => F (t, x)) (h1 x)), h⟩
  · obtain ⟨e, he⟩ := hr t
    refine ⟨e, toCover_mulSingle_mem (by simp [twice]) (fun h => h.2 rfl) (fun x => ?_)
      (fun v x hv => ?_) (fun x j hj hji hx => ?_) fun x hx => ?_, he⟩
    · exact ((hPL (t, x)).comp (f' := fun x => (t, x)) ((isAffineSelectionAt_const t).prodMk
        (isAffineSelectionAt_affine (.id ℝ _))) (by fun_prop)).congr_of_eventuallyEq (.of_forall he)
    · have h2 : θ t (x + fun j => (v j : ℝ)) = θ t x := by simp [θ, hv i]
      obtain ⟨e', he', h⟩ := hS (θ t x)
      rw [he, he]
      change F (θ t _, _) = F (θ t x, x) + _
      rw [h2, ← h, ← h]
      exact he'.2.1 v x fun j hj => hv j fun h => hj h.1
    · obtain ⟨e', he', h⟩ := hS (θ t x)
      exact (he x).trans ((h x).symm.trans (he'.2.2 x j (fun h => hj ⟨h, hji⟩) hx))
    · have h2 : hat L b (x i) = 0 := hat_eq_zero hL0 fun h => hx ⟨h.1, h.2.trans_le (by
        simpa [twice] using (Nat.cast_le (α := ℝ)).2 hb)⟩
      have h3 : θ t x = 0 := by simp [θ, h2]
      exact (he x).trans ((congrArg (fun t => F (t, x)) h3).trans (h0 x))
  · exact (congrArg (fun t => F (t, x)) (max_eq_left (min_le_left _ _))).trans (h0 x)
  · exact (hG x).symm

/-- **The isotopy runs up and down** along the direction `i`, the second time over one more period
than the first time. -/
theorem exists_runs [DecidableEq ι] {S : Set ι} (hi : i ∈ S) {w : (ι → ℝ) ≃ₜ (ι → ℝ)}
    (h : IsIsotopic S 1 w) : ∃ (L q : ℕ) (G G' : (ι → ℝ) ≃ₜ (ι → ℝ)), 0 < L ∧ 2 * L + 1 ≤ 2 ^ q ∧
      IsIsotopic (S \ {i}) 1 (toCover (Pi.mulSingle i (twice i ^ q)) G) ∧
      IsIsotopic (S \ {i}) 1 (toCover (Pi.mulSingle i (twice i ^ q)) G') ∧
      (∀ x : ι → ℝ, x i = L → G x = w x) ∧ (∀ x : ι → ℝ, x i ≤ L → G' x = G x) ∧
      (∀ x : ι → ℝ, x i ∈ Icc (L : ℝ) (L + 1) → G' x = w x) ∧
      ∀ x : ι → ℝ, L + 1 ≤ x i → G' x = shift i 1 G x := by
  cases nonempty_fintype ι
  obtain ⟨F, hc, hF, hS, h0, h1⟩ := isIsotopic_iff.1 h
  obtain ⟨K, hLt, hLx⟩ := exists_lipschitzOnWith hc hF hS
  obtain ⟨L, hL, hK⟩ := exists_nat_mul_inv_le K
  have hq : 2 * L + 1 ≤ 2 ^ (2 * L + 1) := Nat.lt_two_pow_self.le
  obtain ⟨G, hG, hi1⟩ := exists_isIsotopic_run (i := i) hc hF hS h0 hLt hLx hL hK
    ((Nat.le_succ _).trans hq)
  obtain ⟨G', hG', hi2⟩ := exists_isIsotopic_run (i := i) hc hF hS h0 hLt hLx hL hK hq
  push_cast at hG hG'
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 hL
  refine ⟨L, 2 * L + 1, G, G', hL, hq, hi1, hi2, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_,
    fun x hx => ?_⟩
  · rw [hG, hat_eq_one hL0 hx.ge (by linarith), h1]
  · rw [hG, hG', hat_of_le hL0 (by linarith), hat_of_le hL0 (by linarith)]
  · rw [hG', hat_eq_one hL0 hx.1 (by linarith [hx.2]), h1]
  · obtain ⟨e, he, h⟩ := hS (hat L (2 * L) (x i - 1))
    have h2 := he.2.1 (Pi.single i 1) (x - Pi.single i 1) fun j hj => by
      rw [Pi.single_eq_of_ne (ne_of_mem_of_not_mem hi hj).symm]
    have h3 : (fun j => ((Pi.single i (1 : ℤ) : ι → ℤ) j : ℝ)) = Pi.single i 1 := by
      ext j
      by_cases hj : j = i
      · subst hj
        simp
      · simp [hj]
    have h4 : hat L (2 * L + 1) (x i) = hat L (2 * L) (x i - 1) := by
      rw [hat_of_ge hL0 (by linarith), hat_of_ge hL0 (by linarith)]
      ring_nf
    rw [h3, sub_add_cancel, h, h] at h2
    rw [shift_apply, hG, hG', h4, h2]
    simp

/-- The periodic extension of a homeomorphism is isotopic to the identity only if the homeomorphism
is so on a smaller disc. -/
theorem exists_isIsotopic_toCover_of_wind [DecidableEq ι] {S : Set ι} (hi : i ∈ S)
    {f : (ι → ℝ) ≃ₜ (ι → ℝ)} (hf : f ∈ torusGroup (S \ {i}))
    (h : IsIsotopic S 1 (wind i f fun y => hf.2.2 y i fun h => h.2 rfl)) :
    ∃ q : ℕ, IsIsotopic (S \ {i}) 1 (toCover (Pi.mulSingle i (twice i ^ q)) f) := by
  obtain ⟨L, q, G, G', hL, hq, hG, hG', h1, h2, h3, h4⟩ := exists_runs hi h
  have hf' (y : ι → ℝ) : y i ∉ Ioo (0 : ℝ) 1 → f y = y := hf.2.2 y i fun h => h.2 rfl
  have hw {y : ι → ℝ} (hy : y i ∈ Icc (L : ℝ) (L + 1)) : windMap i f y = shift i L f y := by
    have h := windMap_add_single hf' (y := y - Pi.single i (L : ℝ)) (by
      simpa [add_comm] using hy) L
    rwa [Int.cast_natCast, sub_add_cancel, ← shift_apply] at h
  set c : ℝˣ := twice i ^ q
  have hc : (c : ℝ) = 2 ^ q := by simp [c, twice]
  have hc0 : 0 < (c : ℝ) := hc ▸ by positivity
  have hcL : (2 * L + 1 : ℝ) ≤ c := by
    rw [hc]
    exact_mod_cast hq
  have hL' : (0 : ℝ) < L := Nat.cast_pos.2 hL
  have hk (x : ι → ℝ) : stretch (Pi.mulSingle i c) x i = x i * c := by simp [mul_comm]
  have hid {g : (ι → ℝ) ≃ₜ (ι → ℝ)} {x : ι → ℝ}
      (h : g (stretch (Pi.mulSingle i c) x) = stretch (Pi.mulSingle i c) x) :
      toCover (Pi.mulSingle i c) g x = x := by
    rw [toCover_apply, h, stretch_inv]
    exact (stretch _).symm_apply_apply x
  have hcongr {g g' : (ι → ℝ) ≃ₜ (ι → ℝ)} {x : ι → ℝ}
      (h : g (stretch (Pi.mulSingle i c) x) = g' (stretch (Pi.mulSingle i c) x)) :
      toCover (Pi.mulSingle i c) g x = toCover (Pi.mulSingle i c) g' x := by
    rw [toCover_apply, toCover_apply, h]
  refine ⟨q, isIsotopic_one_of_layer (fun h => h.2 rfl)
    (toCover_mem (isCovering_mulSingle _ i q) hf) hG hG' (a := L / c) (ε := 1 / c)
    (by positivity) (by positivity) (by rw [← add_div, div_lt_one hc0]; linarith)
    (fun x hx => hid (hf' _ ?_)) (fun x hx => hid ?_) (fun x hx => hcongr (h2 _ ?_))
    (fun x hx => ?_) fun x hx => ?_⟩
  · rw [div_le_iff₀ hc0] at hx
    rw [hk]
    exact fun h => hx.not_gt h.2
  · have h5 : stretch (Pi.mulSingle i c) x i = L := by rw [hk, hx, div_mul_cancel₀ _ hc0.ne']
    refine (h1 _ h5).trans ((hw ⟨h5.ge, by linarith⟩).trans ?_)
    rw [shift_apply, hf' _ (by simp [h5]), sub_add_cancel]
  · rwa [hk, ← le_div_iff₀ hc0]
  · have h5 : stretch (Pi.mulSingle i c) x i ∈ Icc (L : ℝ) (L + 1) := by
      rw [← add_div] at hx
      rw [hk]
      exact ⟨(div_le_iff₀ hc0).1 hx.1, (le_div_iff₀ hc0).1 hx.2⟩
    rw [← toCover_shift]
    exact hcongr ((h3 _ h5).trans (hw h5))
  · rw [← toCover_shift]
    refine hcongr (h4 _ ?_)
    rwa [hk, ← div_le_iff₀ hc0, add_div]

/-- **Unwinding an isotopy.**  If the periodic extension of a homeomorphism is isotopic to the
identity, then so is the homeomorphism. -/
theorem IsIsotopic.of_wind [DecidableEq ι] {S : Set ι} (hi : i ∈ S) {f : (ι → ℝ) ≃ₜ (ι → ℝ)}
    (hf : f ∈ torusGroup (S \ {i}))
    (h : IsIsotopic S 1 (wind i f fun y => hf.2.2 y i fun h => h.2 rfl)) :
    IsIsotopic (S \ {i}) 1 f := by
  obtain ⟨q, hq⟩ := exists_isIsotopic_toCover_of_wind hi hf h
  exact hq.trans (isIsotopic_squeeze (fun h => h.2 rfl) hf (by simp [twice, one_le_pow₀])).symm

/-- **The closed torus.**  If a continuous path joins a homeomorphism of a disc times a torus to the
identity, but no isotopy does, then there is such a homeomorphism of the torus of the same
dimension. -/
theorem exists_mem_torusGroup_univ {S : Set ι} {f : (ι → ℝ) ≃ₜ (ι → ℝ)} (hf : f ∈ torusGroup S)
    (h : IsJoined S f 1) (h' : ¬ IsIsotopic S 1 f) :
    ∃ g ∈ torusGroup (univ : Set ι), IsJoined univ g 1 ∧ ¬ IsIsotopic univ 1 g := by
  classical
  induction S using WellFoundedGT.induction generalizing f with | ind S ih
  by_cases hS : S = univ
  · subst hS
    exact ⟨f, hf, h, h'⟩
  obtain ⟨i, hi⟩ := (ne_univ_iff_exists_notMem S).1 hS
  have h1 : insert i S \ {i} = S := by simp [hi]
  rw [← h1] at hf h h'
  exact ih (insert i S) (ssubset_insert hi) (wind_mem hf (mem_insert i S))
    (h.of_windMap (mem_insert i S) fun _ => rfl) fun h => h' (h.of_wind (mem_insert i S) hf)

end KirbySiebenmann
