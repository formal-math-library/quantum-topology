import Canon.Lemmas.DiscEmbedding.Grope.FramedNull.StageCharts

/-!
# Meridian discs at the sockets

A dual disc at a kept point of a disc is slid along the disc to the foot of a tube, piped round
the corner to a meridian disc of the tube, turned along the tube to a dual disc, and piped round
the corner at the top to a meridian disc of the torus, which slides to either socket.

## Main results

* `DiscEmbedding.TubedDiscs.hasMeridianDiscs_torus`: meridian discs beside the top of a tube.
* `DiscEmbedding.TubedDiscs.hasMeridianDiscs_socket`: meridian discs at points of the sockets.
-/

open Set Metric Function Filter Complex
open scoped Manifold ContDiff Topology

noncomputable section

namespace DiscEmbedding.TubedDiscs

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold J ∞ M] [T2Space M]
  {ι : Type*} [Finite ι] (T : TubedDiscs J M ι) {pq : (ι × ℂ) × (ι × ℂ)} {W : Set M}

/-- **Round a tube.**  A dual disc at a kept point of a disc gives meridian discs of the torus
just beside the top of each of its tubes. -/
theorem hasMeridianDiscs_torus (hW : IsOpen W) (hWi : W ⊆ J.interior M) (h : pq ∈ T.pairs)
    (hkept : ∀ x ∈ T.kept pq.1.1, ‖x‖ < 1 → T.toFun pq.1.1 (x, 0) ∈ W) (htube : T.tube pq ⊆ W)
    {x : ℂ} (hx : x ∈ T.inner pq.1.1)
    (hd : HasDualDiscs J (W \ ⋃ j, T.stage j) (T.toFun pq.1.1) x) :
    ∀ᶠ d in 𝓝[>] (0 : ℝ), ∀ U, IsSheetChart J (W \ ⋃ j, T.stage j) (T.torus pq) U →
      (((T.tubeRadius * Real.exp d : ℝ) : ℂ), (0 : ℂ)) ∈ U →
        HasMeridianDiscs J (W \ ⋃ j, T.stage j) (T.torus pq)
          ((T.tubeRadius * Real.exp d : ℝ) : ℂ) := by
  have hρ : ‖(T.tubeRadius : ℂ)‖ = T.tubeRadius := by simp [T.tubeRadius_pos.1.le]
  obtain ⟨V, hV, hVmem⟩ := T.exists_isSheetChart_kept hW hWi pq.1.1
  obtain ⟨F, hF, hF0⟩ := T.exists_isCornerChart_foot hW hWi h
    (hkept _ (T.foot_mem_kept h hρ) (T.foot_norm_lt h hρ))
  obtain ⟨B, hB, hBmem⟩ := T.exists_isSheetChart_tube hW hWi h htube
  obtain ⟨G, hG, hG0⟩ := T.exists_isCornerChart_top hW hWi h (htube ⟨((T.tubeRadius : ℂ), T.height),
    ⟨mem_sphere_zero_iff_norm.2 hρ, T.height_pos.1.le, le_rfl⟩, by
      show T.toFun pq.1.1 _ = _
      rw [T.torus_eq pq h _ 0 hρ.le (by simpa using T.tubeRadius_pos.1.le), add_zero]⟩)
  have hm : ∀ U : Set (ℂ × ℂ), IsOpen U → ((0 : ℂ), (0 : ℂ)) ∈ U → ∀ c : ℝ,
      ∀ᶠ d in 𝓝[>] (0 : ℝ), (((c * d : ℝ) : ℂ), ((d : ℝ) : ℂ)) ∈ U := fun U hU h0 c =>
    eventually_nhdsWithin_of_eventually_nhds
      (((by fun_prop : Continuous fun d : ℝ => (((c * d : ℝ) : ℂ), (d : ℂ))).continuousAt
        (x := 0)).eventually_mem (hU.mem_nhds (by simpa using h0)))
  filter_upwards [hF.eventually_meridianDiscs hF0, hG.eventually_meridianDiscs hG0,
    hm F hF.isOpen hF0 (-1), hm F hF.isOpen hF0 1, hm G hG.isOpen hG0 (-1), hm G hG.isOpen hG0 1,
    Ioo_mem_nhdsGT (lt_min (half_pos T.height_pos.1) T.tubeRadius_pos.1),
    eventually_nhdsWithin_of_eventually_nhds (((by fun_prop : Continuous fun d : ℝ =>
      T.tubeRadius * Real.exp d).tendsto' 0 T.tubeRadius (by simp)).eventually
        (eventually_lt_nhds T.tubeRadius_lt_radius))]
    with d hcF hcG hFl hFr hGl hGr ⟨hd0, hdlt⟩ hdr U hU hdU
  simp only [neg_one_mul, one_mul] at hFl hFr hGl hGr
  obtain ⟨hdh, hdρ⟩ := lt_min_iff.1 hdlt
  have hlt : T.tubeRadius < T.tubeRadius * Real.exp d :=
    lt_mul_of_one_lt_right T.tubeRadius_pos.1 (Real.one_lt_exp_iff.2 hd0)
  set x₁ : ℂ := pq.1.2 + ((T.tubeRadius * Real.exp d : ℝ) : ℂ)
  have hnorm : ‖((T.tubeRadius * Real.exp d : ℝ) : ℂ)‖ = T.tubeRadius * Real.exp d := by
    rw [norm_real, Real.norm_of_nonneg (T.tubeRadius_pos.1.trans hlt).le]
  have hx₁ : x₁ ∈ T.inner pq.1.1 := by
    refine ⟨by linarith [norm_add_le pq.1.2 ((T.tubeRadius * Real.exp d : ℝ) : ℂ),
      (T.norm_pairs pq h).1], fun pq' h' hi => ?_⟩
    rcases eq_or_ne pq' pq with rfl | hne
    · rw [add_sub_cancel_left, hnorm]; exact hlt
    · by_contra hle
      exact hne (PlumbedDiscs.eq_of_norm_sub_lt h' h hi (x := x₁)
        ((not_lt.1 hle).trans_lt T.tubeRadius_lt_radius)
        (by rw [add_sub_cancel_left, hnorm]; exact hdr))
  have hVin : ∀ y ∈ T.inner pq.1.1, (y, (0 : ℂ)) ∈ V := fun y hy =>
    hVmem y hy (hkept y (T.inner_subset_kept _ hy) hy.1)
  have hFl' : ((-d : ℝ) : ℂ).re < 0 := by simpa using hd0
  have hzl : (shearMap (fun t => -t) (((-d : ℝ) : ℂ), (0 : ℂ))) = (((-d : ℝ) : ℂ), (d : ℂ)) := by
    simp [shearMap]
  have hzr : (shearMap id ((d : ℂ), (0 : ℂ))) = ((d : ℂ), (d : ℂ)) := by simp [shearMap]
  -- the foot
  have h1 := (hd.slide hV (T.isOpen_inner _) (T.isPreconnected_inner _) hVin hx hx₁).transfer hV
    hF.isSheetChart_left (hVin x₁ hx₁) (z' := ((-d : ℝ) : ℂ))
    ⟨by rwa [mem_preimage, hzl], hFl'⟩ (by
      simp only [hzl]
      simp [polarShift, footAxes, x₁, Complex.mk_eq_add_mul_I, ← ofReal_exp])
  -- along the tube
  have hBd : ∀ t ∈ Icc d (T.height - d), ((t : ℂ), (0 : ℂ)) ∈ B := fun t ht =>
    hBmem t ⟨hd0.trans_le ht.1, by linarith [ht.2]⟩
  have h2 := (hcF h1).transfer hF.isSheetChart_right hB
    ⟨by rwa [mem_preimage, hzr], by simpa using hd0⟩ (hBd d ⟨le_rfl, by linarith⟩) (by
      simp only [hzr]
      simp [polarShift, footAxes, tubeAxes, Complex.mk_eq_add_mul_I])
  have h3 := h2.turn (b := T.height - d) (by linarith) hB fun t ht => hBd t (by
    rwa [uIcc_of_le (by linarith)] at ht)
  -- the top
  have h4 := h3.transfer hB hG.isSheetChart_left (hBd _ ⟨by linarith, le_rfl⟩)
    (z' := ((-d : ℝ) : ℂ)) ⟨by rwa [mem_preimage, hzl], hFl'⟩ (by
      rw [hzl, show polarShift 0 T.tubeRadius (topAxes (((-d : ℝ) : ℂ), (d : ℂ))) =
          ((T.tubeRadius : ℂ), -(d : ℂ)) by
        simp [polarShift, topAxes, Complex.mk_eq_add_mul_I]; ring]
      show T.torus pq _ = _
      rw [T.torus_eq pq h _ _ hρ.le (by simpa [abs_of_pos hd0] using hdρ.le)]
      simp [polarShift, tubeAxes, Complex.mk_eq_add_mul_I, sub_eq_add_neg])
  exact (hcG h4).transfer hG.isSheetChart_right hU
    ⟨by rwa [mem_preimage, hzr], by simpa using hd0⟩ hdU (by
      simp only [hzr]
      simp [polarShift, topAxes, Complex.mk_eq_add_mul_I, ← ofReal_exp])

/-- **Meridian discs at the sockets.**  A dual disc at a kept point of a disc gives meridian
discs of the stages at the points over three quarters of each socket of its tori. -/
theorem hasMeridianDiscs_socket (hW : IsOpen W) (hWi : W ⊆ J.interior M) (s : Bool)
    (a : {pq // pq ∈ T.pairs})
    (hkept : ∀ x ∈ T.kept a.1.1.1, ‖x‖ < 1 → T.toFun a.1.1.1 (x, 0) ∈ W)
    (htube : T.tube a.1 ⊆ W)
    (htorus : ∀ z, (∀ l ∈ gaussLattice, T.tubeRadius ≤ ‖z - l‖) →
      (∀ m : ℤ, (if s then z.re else z.im) ≠ 1 / 2 + m) → T.torus a.1 (z, 0) ∈ W)
    {x : ℂ} (hx : x ∈ T.inner a.1.1.1)
    (hd : HasDualDiscs J (W \ ⋃ j, T.stage j) (T.toFun a.1.1.1) x) (r : ℝ) :
    HasMeridianDiscs J (W \ ⋃ j, T.stage j) (T.socket s a) ⟨3 / 4, r⟩ := by
  have hρ := T.tubeRadius_pos
  set η := OpenPartialHomeomorph.univBall (0 : ℝ) (1 / 4) r with hηdef
  have hη : |η| < 1 / 4 := by
    have := (OpenPartialHomeomorph.univBall (0 : ℝ) (1 / 4)).map_source
      (x := r) (by simp [OpenPartialHomeomorph.univBall_source])
    rw [OpenPartialHomeomorph.univBall_target _ (by norm_num), mem_ball_zero_iff,
      Real.norm_eq_abs] at this
    exact this
  obtain ⟨hη1, hη2⟩ := abs_lt.1 hη
  set b : ℝ := if s then 1 / 2 else 3 / 4 with hb
  set c : ℝ := if s then -(1 / 4) else -(1 / 2) with hc
  set A : Set ℂ := Ioo T.tubeRadius b ×ℂ Ioo c (c + 1) with hA
  have hbb : b ≤ 3 / 4 := by cases s <;> norm_num [hb]
  have hfar : ∀ z ∈ A, ∀ l ∈ gaussLattice, T.tubeRadius < ‖z - l‖ := by
    intro z hz l hl
    obtain ⟨⟨m, hm⟩, -⟩ := mem_gaussLattice.1 hl
    obtain ⟨⟨h1, h2⟩, -⟩ := hz
    refine lt_of_lt_of_le ?_ (abs_re_le_norm (z - l))
    rw [sub_re, hm]
    rcases le_or_gt m 0 with h0 | h0
    · have : (m : ℝ) ≤ 0 := by exact_mod_cast h0
      exact lt_of_lt_of_le (by linarith) (le_abs_self _)
    · have : (1 : ℝ) ≤ m := by exact_mod_cast h0
      exact lt_of_lt_of_le (by linarith [hρ.2.2]) (neg_le_abs _)
  have hline : ∀ z ∈ A, ∀ m : ℤ, (if s then z.re else z.im) ≠ 1 / 2 + m := by
    intro z ⟨⟨h1, h2⟩, h3, h4⟩ m hm
    cases s <;> simp [hb, hc] at h2 h3 h4 hm
    · have h5 : (-1 : ℝ) < (m : ℤ) := by linarith
      have h6 : ((m : ℤ) : ℝ) < (0 : ℤ) := by push_cast; linarith
      have h5' : (-1 : ℤ) < m := by exact_mod_cast h5
      have h6' : m < 0 := by exact_mod_cast h6
      omega
    · have h5 : (-1 : ℝ) < (m : ℤ) := by linarith [hρ.1]
      have h6 : ((m : ℤ) : ℝ) < (0 : ℤ) := by push_cast; linarith
      have h5' : (-1 : ℤ) < m := by exact_mod_cast h5
      have h6' : m < 0 := by exact_mod_cast h6
      omega
  obtain ⟨U, hU, hUmem⟩ := T.exists_isSheetChart_torus hW hWi a.2 (A := A)
    (isOpen_Ioo.reProdIm isOpen_Ioo) (fun z hz z' hz' => by
      rw [sub_re, sub_im, abs_lt, abs_lt]
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hz
      obtain ⟨⟨h5, h6⟩, h7, h8⟩ := hz'
      exact ⟨⟨by linarith [hρ.1], by linarith [hρ.1]⟩, by linarith, by linarith⟩)
    hfar fun z hz => htorus z (fun l hl => (hfar z hz l hl).le) (hline z hz)
  obtain ⟨d, hdd, hdr, hd0⟩ := ((T.hasMeridianDiscs_torus hW hWi a.2 hkept htube hx hd).and
    ((eventually_nhdsWithin_of_eventually_nhds (((by fun_prop : Continuous fun d : ℝ =>
      T.tubeRadius * Real.exp d).tendsto' 0 T.tubeRadius (by simp)).eventually
        (eventually_lt_nhds (show T.tubeRadius < 1 / 4 from hρ.2.2)))).and
      self_mem_nhdsWithin)).exists
  have hlt : T.tubeRadius < T.tubeRadius * Real.exp d :=
    lt_mul_of_one_lt_right hρ.1 (Real.one_lt_exp_iff.2 hd0)
  have hp : ((T.tubeRadius * Real.exp d : ℝ) : ℂ) ∈ A := by
    refine ⟨?_, ?_⟩
    · rw [mem_preimage, ofReal_re]
      exact ⟨hlt, by cases s <;> simp [hb] <;> linarith⟩
    · rw [mem_preimage, ofReal_im]
      constructor <;> cases s <;> simp [hc] <;> norm_num
  -- the point of the socket, a period back
  set l₀ : ℂ := if s then 1 else I with hl₀def
  set q : ℂ := (1 + I) / 2 + (if s then 1 else I) * (((3 / 4 : ℝ) : ℂ) + η * I) with hqdef
  have hl₀ : l₀ ∈ gaussLattice := by
    cases s <;> exact AddSubgroup.subset_closure (by simp [hl₀def])
  have hq : q - l₀ ∈ A := by
    cases s <;> refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp [hqdef, hl₀def, hb, hc] <;> linarith [hρ.2.2]
  have hper : T.torus a.1 (q, 0) = T.torus a.1 (q - l₀, 0) := by
    have := (T.isTube_torus a.1 a.2).apply_add hl₀ (q - l₀) 0
    rwa [sub_add_cancel] at this
  have hsock : T.socket s a ((⟨3 / 4, r⟩ : ℂ), 0) = T.torus a.1 (q - l₀, 0) := by
    rw [T.socket_apply, mul_zero, ← hper]
  obtain ⟨U', hU', hzU'⟩ := T.exists_isSheetChart_socket hW hWi s a (z := ⟨3 / 4, r⟩)
    (by constructor <;> norm_num) (fun l hl => by
      have h1 := hfar _ hq (l - l₀) (sub_mem hl hl₀)
      rwa [sub_sub_sub_cancel_right] at h1)
    (by rw [hsock]; exact htorus _ (fun l hl => (hfar _ hq l hl).le) (hline _ hq))
  refine ((hdd U hU (hUmem _ hp)).slide hU (isOpen_Ioo.reProdIm isOpen_Ioo)
    (((convex_Ioo T.tubeRadius b).linear_preimage Complex.reLm).inter
      ((convex_Ioo c (c + 1)).linear_preimage Complex.imLm)).isPreconnected hUmem hp hq).transfer
    hU hU' (hUmem _ hq) hzU' hsock

end DiscEmbedding.TubedDiscs
