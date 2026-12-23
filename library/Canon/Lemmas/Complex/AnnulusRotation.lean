import Canon.Lemmas.Complex.AnnulusRigidity

/-!
# A holomorphic homeomorphism of the annulus `1/2 ≤ |z| ≤ 2` fixing `1/2` is the identity

A homeomorphism of the closed annulus `1/2 ≤ |z| ≤ 2` onto itself that is holomorphic inside and
maps the open annulus onto itself maps each boundary circle onto a boundary circle. If it fixes
the point `1/2` it maps the inner circle to itself, so `f z / z` has modulus one on both boundary
circles; by the maximum principle for it and for its inverse it is a constant, and the constant
is one.
-/

open Set Metric Filter Topology

namespace Complex

/-- The closed annulus `1/2 ≤ |z| ≤ 2` lies in the closure of the open annulus: move a point
along its ray towards the unit circle. -/
theorem annulus_half_two_subset_closure :
    {z : ℂ | 1 / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 2} ⊆ closure {z : ℂ | 1 / 2 < ‖z‖ ∧ ‖z‖ < 2} := by
  intro z hz
  have hz0 : 0 < ‖z‖ := lt_of_lt_of_le (by norm_num) hz.1
  have ht : Tendsto (fun t : ℝ => (((1 - t) + t / ‖z‖ : ℝ) : ℂ) * z) (𝓝[>] 0) (𝓝 z) := by
    have hc : Continuous (fun t : ℝ => (((1 - t) + t / ‖z‖ : ℝ) : ℂ) * z) := by fun_prop
    have h0 := hc.tendsto 0
    simp only [sub_zero, zero_div, add_zero, ofReal_one, one_mul] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto ht ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
  have hpos : 0 < (1 - t) + t / ‖z‖ := by
    have : 0 < t / ‖z‖ := div_pos ht.1 hz0
    linarith [ht.2]
  have hn : ‖(((1 - t) + t / ‖z‖ : ℝ) : ℂ) * z‖ = (1 - t) * ‖z‖ + t := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hpos.le]
    field_simp
  show 1 / 2 < ‖(((1 - t) + t / ‖z‖ : ℝ) : ℂ) * z‖ ∧ ‖(((1 - t) + t / ‖z‖ : ℝ) : ℂ) * z‖ < 2
  rw [hn]
  have h1 : (1 - t) * (1 / 2) ≤ (1 - t) * ‖z‖ :=
    mul_le_mul_of_nonneg_left hz.1 (by linarith [ht.2])
  have h2 : (1 - t) * ‖z‖ ≤ (1 - t) * 2 := mul_le_mul_of_nonneg_left hz.2 (by linarith [ht.2])
  constructor
  · linarith [ht.1]
  · linarith [ht.1]

/-- A function on the closed annulus `1/2 ≤ |z| ≤ 2` without zeros, continuous, holomorphic
inside, of modulus `1/2` on the inner circle and `2` on the outer circle, is a rotation there:
it is `z ↦ f 1 * z`. -/
theorem eq_mul_of_norm_eq_on_circles {f : ℂ → ℂ}
    (hc : ContinuousOn f {z | 1 / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 2})
    (hd : DifferentiableOn ℂ f {z | 1 / 2 < ‖z‖ ∧ ‖z‖ < 2})
    (hne : ∀ z, 1 / 2 ≤ ‖z‖ → ‖z‖ ≤ 2 → f z ≠ 0)
    (hin : ∀ z, ‖z‖ = 1 / 2 → ‖f z‖ = 1 / 2) (hout : ∀ z, ‖z‖ = 2 → ‖f z‖ = 2)
    {z : ℂ} (hz : 1 / 2 ≤ ‖z‖) (hz' : ‖z‖ ≤ 2) : f z = f 1 * z := by
  set U : Set ℂ := {z | 1 / 2 < ‖z‖ ∧ ‖z‖ < 2} with hU
  set K : Set ℂ := {z | 1 / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 2} with hK
  have hUo : IsOpen U :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hKc : IsClosed K :=
    (isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)
  have hUK : U ⊆ K := fun z hz => ⟨hz.1.le, hz.2.le⟩
  have hcl : closure U ⊆ K := closure_minimal hUK hKc
  have hz0 : ∀ z ∈ K, z ≠ 0 := by
    rintro z hz rfl
    have h1 : (1 : ℝ) / 2 ≤ ‖(0 : ℂ)‖ := hz.1
    rw [norm_zero] at h1
    norm_num at h1
  have hfr : ∀ z ∈ frontier U, ‖z‖ = 1 / 2 ∨ ‖z‖ = 2 := by
    intro z hz
    rw [frontier, hUo.interior_eq] at hz
    have hzK := hcl hz.1
    by_contra hcon
    rw [not_or] at hcon
    exact hz.2 ⟨lt_of_le_of_ne hzK.1 (Ne.symm hcon.1), lt_of_le_of_ne hzK.2 hcon.2⟩
  have hUb : Bornology.IsBounded U :=
    (isBounded_closedBall (x := (0 : ℂ)) (r := 2)).subset fun z hz =>
      mem_closedBall_zero_iff.2 hz.2.le
  -- the quotient `f z / z` and its inverse have modulus one on the boundary circles
  have hcq : ContinuousOn (fun z => f z / z) K := hc.div continuousOn_id hz0
  have hd1 : DiffContOnCl ℂ (fun z => f z / z) U :=
    ⟨hd.div differentiableOn_id fun z hz => hz0 z (hUK hz), hcq.mono hcl⟩
  have hd2 : DiffContOnCl ℂ (fun z => z / f z) U :=
    ⟨differentiableOn_id.div hd fun z hz => hne z (hUK hz).1 (hUK hz).2,
      (continuousOn_id.div hc fun z hz => hne z hz.1 hz.2).mono hcl⟩
  have hb1 : ∀ z ∈ frontier U, ‖f z / z‖ ≤ 1 := by
    intro z hz
    rw [norm_div]
    rcases hfr z hz with h | h
    · rw [hin z h, h]; norm_num
    · rw [hout z h, h]; norm_num
  have hb2 : ∀ z ∈ frontier U, ‖z / f z‖ ≤ 1 := by
    intro z hz
    rw [norm_div]
    rcases hfr z hz with h | h
    · rw [hin z h, h]; norm_num
    · rw [hout z h, h]; norm_num
  have hone : ∀ z ∈ U, ‖f z / z‖ = 1 := by
    intro z hz
    have h1 := norm_le_of_forall_mem_frontier_norm_le hUb hd1 hb1 (subset_closure hz)
    have h2 := norm_le_of_forall_mem_frontier_norm_le hUb hd2 hb2 (subset_closure hz)
    have hf0 : 0 < ‖f z‖ := norm_pos_iff.2 (hne z (hUK hz).1 (hUK hz).2)
    have hq0 : 0 < ‖z‖ := norm_pos_iff.2 (hz0 z (hUK hz))
    rw [norm_div] at h1 h2 ⊢
    rw [div_le_one hq0] at h1
    rw [div_le_one hf0] at h2
    rw [div_eq_one_iff_eq hq0.ne']
    exact le_antisymm h1 h2
  have h1U : (1 : ℂ) ∈ U := by
    show 1 / 2 < ‖(1 : ℂ)‖ ∧ ‖(1 : ℂ)‖ < 2
    rw [norm_one]; norm_num
  have hmax : IsMaxOn (norm ∘ fun z => f z / z) U 1 := fun z hz => by
    show ‖f z / z‖ ≤ ‖f 1 / 1‖
    rw [hone z hz, hone 1 h1U]
  have heq := eqOn_of_isPreconnected_of_isMaxOn_norm isPreconnected_annulus_half_two hUo
    hd1.differentiableOn h1U hmax
  -- the quotient is constant on the closed annulus too
  have heqK : EqOn (fun z => f z / z) (Function.const ℂ (f 1 / 1)) K :=
    heq.of_subset_closure hcq continuousOn_const hUK annulus_half_two_subset_closure
  have h := heqK (show z ∈ K from ⟨hz, hz'⟩)
  simp only [Function.const_apply, div_one] at h
  exact (div_eq_iff (hz0 z ⟨hz, hz'⟩)).1 h

/-- A homeomorphism of the closed annulus `1/2 ≤ |z| ≤ 2` onto itself that is holomorphic inside,
maps the open annulus onto itself and fixes the point `1/2` is the identity. -/
theorem eq_self_of_bijOn_annulus_half_two (f : ℂ → ℂ)
    (hb : BijOn f {z | 1 / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 2} {z | 1 / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 2})
    (hc : ContinuousOn f {z | 1 / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 2})
    (hbi : BijOn f {z | 1 / 2 < ‖z‖ ∧ ‖z‖ < 2} {z | 1 / 2 < ‖z‖ ∧ ‖z‖ < 2})
    (hd : DifferentiableOn ℂ f {z | 1 / 2 < ‖z‖ ∧ ‖z‖ < 2}) (hfix : f (1 / 2) = 1 / 2)
    {z : ℂ} (hz : 1 / 2 ≤ ‖z‖) (hz' : ‖z‖ ≤ 2) : f z = z := by
  set K : Set ℂ := {z | 1 / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 2} with hK
  set U : Set ℂ := {z | 1 / 2 < ‖z‖ ∧ ‖z‖ < 2} with hU
  have hUK : U ⊆ K := fun z hz => ⟨hz.1.le, hz.2.le⟩
  have hne : ∀ z, 1 / 2 ≤ ‖z‖ → ‖z‖ ≤ 2 → f z ≠ 0 := by
    intro z h1 h2 h0
    have h := (hb.mapsTo (show z ∈ K from ⟨h1, h2⟩)).1
    rw [h0, norm_zero] at h
    norm_num at h
  -- the boundary circles are mapped into the boundary circles
  have hbd : ∀ z ∈ K, z ∉ U → ‖f z‖ = 1 / 2 ∨ ‖f z‖ = 2 := by
    intro z hz hzU
    have h := hb.mapsTo hz
    by_contra hcon
    rw [not_or] at hcon
    obtain ⟨z', hz', he⟩ := hbi.surjOn (show f z ∈ U from
      ⟨lt_of_le_of_ne h.1 (Ne.symm hcon.1), lt_of_le_of_ne h.2 hcon.2⟩)
    rw [hb.injOn (hUK hz') hz he] at hz'
    exact hzU hz'
  -- on each boundary circle the modulus is constant
  have hconst : ∀ r : ℝ, r = 1 / 2 ∨ r = 2 →
      (∀ z, ‖z‖ = r → ‖f z‖ = 1 / 2) ∨ (∀ z, ‖z‖ = r → ‖f z‖ = 2) := by
    intro r hr
    have hsub : ∀ z : ℂ, ‖z‖ = r → z ∈ K ∧ z ∉ U := by
      intro z hz
      rcases hr with rfl | rfl
      · exact ⟨⟨hz.ge, by rw [hz]; norm_num⟩, fun h => h.1.ne' hz⟩
      · exact ⟨⟨by rw [hz]; norm_num, hz.le⟩, fun h => h.2.ne hz⟩
    by_contra hcon
    rw [not_or] at hcon
    push Not at hcon
    obtain ⟨⟨z₁, hz₁, h₁⟩, ⟨z₂, hz₂, h₂⟩⟩ := hcon
    have h₁' : ‖f z₁‖ = 2 := (hbd z₁ (hsub z₁ hz₁).1 (hsub z₁ hz₁).2).resolve_left h₁
    have h₂' : ‖f z₂‖ = 1 / 2 := (hbd z₂ (hsub z₂ hz₂).1 (hsub z₂ hz₂).2).resolve_right h₂
    have hsph : IsPreconnected (sphere (0 : ℂ) r) :=
      isPreconnected_sphere (Complex.rank_real_complex ▸ Nat.one_lt_ofNat) 0 r
    have hcn : ContinuousOn (fun z => ‖f z‖) (sphere (0 : ℂ) r) :=
      (hc.mono fun z hz => (hsub z (mem_sphere_zero_iff_norm.1 hz)).1).norm
    obtain ⟨z, hz, hz'⟩ := hsph.intermediate_value (mem_sphere_zero_iff_norm.2 hz₂)
      (mem_sphere_zero_iff_norm.2 hz₁) hcn
      (show (1 : ℝ) ∈ Icc ‖f z₂‖ ‖f z₁‖ by rw [h₁', h₂']; norm_num)
    have hz'' : ‖f z‖ = 1 := hz'
    rcases hbd z (hsub z (mem_sphere_zero_iff_norm.1 hz)).1
      (hsub z (mem_sphere_zero_iff_norm.1 hz)).2 with h | h <;> rw [h] at hz'' <;>
      norm_num at hz''
  have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by
    rw [norm_div, norm_one, Complex.norm_two]
  have htwo : ‖(2 : ℂ)‖ = 2 := Complex.norm_two
  -- the inner circle is mapped to the inner circle
  have hin : ∀ z, ‖z‖ = 1 / 2 → ‖f z‖ = 1 / 2 := by
    rcases hconst (1 / 2) (Or.inl rfl) with h | h
    · exact h
    · have h2 := h (1 / 2) hhalf
      rw [hfix, hhalf] at h2
      norm_num at h2
  -- so the outer circle is mapped to the outer circle: the value `2` is taken
  have hout : ∀ z, ‖z‖ = 2 → ‖f z‖ = 2 := by
    rcases hconst 2 (Or.inr rfl) with h | h
    · obtain ⟨w, hw, he⟩ := hb.surjOn (show (2 : ℂ) ∈ K from ⟨by rw [htwo]; norm_num, htwo.le⟩)
      have hwn : ‖f w‖ = 2 := by rw [he, htwo]
      have hwU : w ∉ U := fun hwU => (hbi.mapsTo hwU).2.ne hwn
      have hw' : ‖w‖ = 1 / 2 ∨ ‖w‖ = 2 := by
        by_contra hcon
        rw [not_or] at hcon
        exact hwU ⟨lt_of_le_of_ne hw.1 (Ne.symm hcon.1), lt_of_le_of_ne hw.2 hcon.2⟩
      rcases hw' with hw' | hw'
      · rw [hin w hw'] at hwn; norm_num at hwn
      · rw [h w hw'] at hwn; norm_num at hwn
    · exact h
  have hrot : ∀ w : ℂ, 1 / 2 ≤ ‖w‖ → ‖w‖ ≤ 2 → f w = f 1 * w := fun w hw hw' =>
    eq_mul_of_norm_eq_on_circles hc hd hne hin hout hw hw'
  have h1 : f 1 = 1 := by
    have h := hrot (1 / 2) hhalf.ge (by rw [hhalf]; norm_num)
    rw [hfix] at h
    have h' : (1 : ℂ) / 2 * 1 = 1 / 2 * f 1 := by rw [mul_one, mul_comm]; exact h
    exact (mul_left_cancel₀ (by norm_num : (1 : ℂ) / 2 ≠ 0) h').symm
  rw [hrot z hz hz', h1, one_mul]

end Complex
