/-
The Euler measure of a region function from the zeros and turns of a vector field.
-/
import Canon.Lemmas.FloerAnalysis.CLS.ClassFromDomainOne
import Canon.Lemmas.FloerAnalysis.CLS.SectionDegree
import Canon.Lemmas.FloerAnalysis.IND.IndexFormula
import Canon.Lemmas.Topology.DiscBoundary
import Canon.Lemmas.Topology.PoleDegree

/-!
# The Euler measure from a vector field

Let a function be constant on the regions of two crossing families of smooth circles on a closed
surface, with jump `A i` across the circle `a i` and `B i` across `b i`, and let a field without
zeros off finitely many points off the circles have index `j q` at `q`, with respect to which the
velocities of the circles turn `Ta i` and `Tb i` times.  The quartic section, divided by the
fourth power of the field, is a function that turns four times as often along the circles and
winds the sign less four times the index round the zeros.  So the Euler measure of the function
is the sum of the indices times its values plus those of the jumps times the turns.

## Main results

* `FloerAnalysis.hasWinding_of_winds`: turns of a loop as a winding along the unit circle.
* `FloerAnalysis.eulerMeasure_eq_sum_of_field`: the Euler measure from a field.
-/

noncomputable section

namespace FloerAnalysis

open Set Filter Topology Metric HeegaardFloer HeegaardFloer.CurveFamily HeegaardFloer.ModelDisk
  PoleDegree
open scoped Manifold ContDiff Real

/-- A loop round the unit circle that turns `n` times winds `n` times. -/
theorem hasWinding_of_winds {G : ℂ → ℂ} {n : ℤ} (h : Winds (fun θ => G (rim θ)) n) :
    HasWinding G n := by
  obtain ⟨ℓ, hℓ, he, hn⟩ := h
  have hp := congrArg Complex.im
    (log_sub_eq (hℓ.comp (continuous_add_const (2 * π))) hℓ (fun θ => by
      simp only [Function.comp_apply]
      rw [he, he]
      simp only [rim]
      push_cast
      rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]) (-(π / 2)))
  have hn' := congrArg Complex.im hn
  simp only [Function.comp_apply, zero_add, Complex.sub_im] at hp hn'
  rw [show -(π / 2) + 2 * π = 3 * π / 2 by ring] at hp
  have hc : Continuous fun θ => (ℓ θ).im := Complex.continuous_im.comp hℓ
  have hang : ∀ t : ℝ, Complex.exp ((ℓ t).im * Complex.I) =
      G (Complex.exp (t * Complex.I)) / ‖G (Complex.exp (t * Complex.I))‖ := fun t => by
    rw [← Complex.exp_div_norm_exp, he]
    rfl
  refine ⟨_, _, hc.continuousOn, hc.continuousOn, fun t _ => hang t, fun t _ => hang t, ?_⟩
  simp at hn'
  linarith

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]
  {d : ℕ} {a b : Fin d → Circle → S}

open scoped Classical in
/-- **The Euler measure from a field.**  For a function that is constant on the regions of two
crossing families of smooth circles and jumps by `A i` across `a i` and by `B i` across `b i`,
and a field without zeros off finitely many points off the circles, the Euler measure is the sum
of the indices times the values, plus the sum of the jumps times the turns of the velocities
against the field. -/
theorem eulerMeasure_eq_sum_of_field (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hab : Crosses a b)
    (hsa : ∀ i, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => a i (Circle.exp θ))
    (hsb : ∀ i, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => b i (Circle.exp θ)) {g : S → ℤ}
    (hg : ∀ R ∈ regions (range ∘ a) (range ∘ b), ∀ s ∈ R, g s = regionValue g R)
    {Z : Finset S} (hZ : ↑Z ⊆ offCurves (range ∘ a) (range ∘ b)) {Y : S → ℂ}
    (hY : ∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S,
      ContinuousOn (TransverseField.component Y φ) (φ.source \ ↑Z))
    (hY0 : ∀ p ∉ Z, Y p ≠ 0) {j : S → ℤ}
    (hj : ∀ q ∈ Z, ∀ᶠ r : ℝ in 𝓝[>] 0, Winds (fun θ => TransverseField.component Y (chartAt ℂ q)
      ((chartAt ℂ q).symm (chartAt ℂ q q + r * rim θ))) (j q))
    {Ta Tb A B : Fin d → ℤ}
    (hTa : ∀ i, Winds (fun θ => velocity (a i) (Circle.exp θ) / Y (a i (Circle.exp θ))) (Ta i))
    (hTb : ∀ i, Winds (fun θ => velocity (b i) (Circle.exp θ) / Y (b i (Circle.exp θ))) (Tb i))
    (hA : ∀ i θ, (∀ k, a i (Circle.exp θ) ∉ range (b k)) → HasJump g (a i) θ (A i))
    (hB : ∀ i θ, (∀ k, b i (Circle.exp θ) ∉ range (a k)) → HasJump g (b i) θ (B i)) :
    eulerMeasure (range ∘ a) (range ∘ b) g =
      ((∑ q ∈ Z, j q * g q + ∑ i, A i * Ta i + ∑ i, B i * Tb i : ℤ) : ℚ) := by
  obtain ⟨σ, Zσ, sgn, ψ, hσ, hzero, hsgn, hσa, hψ, hσb, -, hsum⟩ :=
    RegionIndex.exists_quarticSection ha hb hab hsa hsb
  have hZσ := IND.zeros_subset_offCurves ha hb hzero hσa hσb
  set P := Z ∪ Zσ
  have hPoff : ↑P ⊆ offCurves (range ∘ a) (range ∘ b) := by
    rw [Finset.coe_union]
    exact union_subset hZ hZσ
  have hopen : IsOpen (offCurves (range ∘ a) (range ∘ b)) :=
    isOpen_offCurves ha.isClosed_range hb.isClosed_range
  obtain ⟨O, hO, hOdisj⟩ := P.finite_toSet.t2_separation
  have hrad : ∀ q : S, ∃ r : ℝ, q ∈ P → 0 < r ∧
      closedBall (chartAt ℂ q q) r ⊆ (chartAt ℂ q).target ∩
        (chartAt ℂ q).symm ⁻¹' (O q ∩ offCurves (range ∘ a) (range ∘ b)) ∧
      (q ∈ Z → Winds (fun θ => TransverseField.component Y (chartAt ℂ q)
        ((chartAt ℂ q).symm (chartAt ℂ q q + r * rim θ))) (j q)) := by
    intro q
    by_cases hq : q ∈ P
    · obtain ⟨ρ, hρ, hρs⟩ := nhds_basis_closedBall.mem_iff.1 (inter_mem
        ((chartAt ℂ q).open_target.mem_nhds (mem_chart_target ℂ q))
        (((chartAt ℂ q).continuousAt_symm (mem_chart_target ℂ q)).preimage_mem_nhds
          ((((hO q).2.inter hopen).mem_nhds
            (by rw [(chartAt ℂ q).left_inv (mem_chart_source ℂ q)]; exact ⟨(hO q).1, hPoff hq⟩)))))
      have hev : ∀ᶠ r : ℝ in 𝓝[>] 0, q ∈ Z →
          Winds (fun θ => TransverseField.component Y (chartAt ℂ q)
            ((chartAt ℂ q).symm (chartAt ℂ q q + r * rim θ))) (j q) := by
        by_cases hqZ : q ∈ Z
        · exact (hj q hqZ).mono fun r hr _ => hr
        · exact Eventually.of_forall fun r h => absurd h hqZ
      obtain ⟨r, hr, hw⟩ :=
        (Filter.Eventually.and (p := fun r => r ∈ Ioc 0 ρ) (Ioc_mem_nhdsGT hρ) hev).exists
      exact ⟨r, fun _ => ⟨hr.1, (closedBall_subset_closedBall hr.2).trans hρs, hw⟩⟩
    · exact ⟨0, fun h => absurd h hq⟩
  choose r hr using hrad
  have hball : ∀ q ∈ P, 0 < r q ∧ closedBall (chartAt ℂ q q) (r q) ⊆ (chartAt ℂ q).target :=
    fun q hq => ⟨(hr q hq).1, (hr q hq).2.1.trans inter_subset_left⟩
  have hdisc : ∀ q ∈ P, (chartAt ℂ q).symm '' closedBall (chartAt ℂ q q) (r q) ⊆
      O q ∩ offCurves (range ∘ a) (range ∘ b) :=
    fun q hq => image_subset_iff.2 ((hr q hq).2.1.trans inter_subset_right)
  have honly : ∀ q ∈ P, ∀ p ∈ P,
      p ∈ (chartAt ℂ q).symm '' closedBall (chartAt ℂ q q) (r q) → p = q := by
    intro q hq p hp hpq
    by_contra hne
    exact Set.disjoint_left.1 (hOdisj hp hq hne) (hO p).1 (hdisc q hq hpq).1
  set h : S → ℂ := fun p => σ p / Y p ^ 4 with hh_def
  have hh : ContinuousOn h (P : Set S)ᶜ := fun p hp => by
    refine ContinuousAt.continuousWithinAt ?_
    set c := chartAt ℂ p
    have hs : c.source ∈ 𝓝 p := c.open_source.mem_nhds (mem_chart_source ℂ p)
    have hpZ : p ∉ Z := fun e => hp (Finset.mem_union_left _ e)
    have hsY : c.source \ ↑Z ∈ 𝓝 p := (c.open_source.sdiff Z.finite_toSet.isClosed).mem_nhds
      ⟨mem_chart_source ℂ p, hpZ⟩
    have hd : ∀ x ∈ c.source, deriv (c ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) ≠ 0 := fun x hx =>
      ChartChange.deriv_ne_zero (IsManifold.chart_mem_maximalAtlas x)
        (IsManifold.chart_mem_maximalAtlas p) (mem_chart_source ℂ x) hx
    refine ((((hσ c (IsManifold.chart_mem_maximalAtlas p)).continuousAt hs).div
      (((hY c (IsManifold.chart_mem_maximalAtlas p)).continuousAt hsY).pow 4) ?_)).congr ?_
    · exact pow_ne_zero _ (mul_ne_zero (hd p (mem_chart_source ℂ p)) (hY0 p hpZ))
    · filter_upwards [hs] with x hx
      simp only [h, IND.quarticComponent, TransverseField.component, Pi.div_apply, Pi.pow_apply,
        mul_pow]
      exact mul_div_mul_left _ _ (pow_ne_zero _ (hd x hx))
  have h0 : ∀ p ∉ P, h p ≠ 0 := fun p hp => div_ne_zero
    (fun e => hp (Finset.mem_union_right _ ((hzero p).1 e)))
    (pow_ne_zero _ (hY0 p fun e => hp (Finset.mem_union_left _ e)))
  have hwind : ∀ q ∈ P, HasWinding
      (fun z => h ((chartAt ℂ q).symm (chartAt ℂ q q + r q * z)))
      ((if q ∈ Zσ then sgn q else 0) - 4 * if q ∈ Z then j q else 0) := by
    intro q hq
    set c := chartAt ℂ q
    obtain ⟨hr0, hb'⟩ := hball q hq
    have hw := hasWinding_quarticComponent hσ hzero hsgn hr0 hb' fun p hp hpq =>
      honly q hq p (Finset.mem_union_right _ hp) hpq
    have hm : MapsTo (fun z : ℂ => c q + r q * z) (closedBall 0 1) (closedBall (c q) (r q)) :=
      fun z hz => by
        rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos hr0]
        exact mul_le_of_le_one_right hr0.le (mem_closedBall_zero_iff.1 hz)
    have hoff : ∀ z : ℂ, ‖z‖ = 1 → c.symm (c q + r q * z) ∉ P := fun z hz hP => by
      have hz1 : z ∈ closedBall (0 : ℂ) 1 := by simp [hz]
      have := congrArg c (honly q hq _ hP ⟨_, hm hz1, rfl⟩)
      rw [c.right_inv (hb' (hm hz1)), add_eq_left, mul_eq_zero,
        or_iff_right (Complex.ofReal_ne_zero.2 hr0.ne')] at this
      simp [this] at hz
    set G : ℂ → ℂ := fun z => TransverseField.component Y c (c.symm (c q + r q * z)) with hG
    have hwY : HasWinding G (if q ∈ Z then j q else 0) := by
      split_ifs with hqZ
      · exact hasWinding_of_winds ((hr q hq).2.2 hqZ)
      · have hnZ : ∀ z ∈ closedBall (0 : ℂ) 1, c.symm (c q + r q * z) ∉ Z := fun z hz hzZ => hqZ
          (honly q hq _ (Finset.mem_union_left _ hzZ) ⟨_, hm hz, rfl⟩ ▸ hzZ)
        refine hasWinding_zero_of_forall_ne_zero
          ((hY c (IsManifold.chart_mem_maximalAtlas q)).comp
            ((c.continuousOn_symm.mono hb').comp (by fun_prop) hm)
            fun z hz => ⟨c.map_target (hb' (hm hz)), hnZ z hz⟩) fun z hz => ?_
        exact mul_ne_zero (ChartChange.deriv_ne_zero (IsManifold.chart_mem_maximalAtlas _)
          (IsManifold.chart_mem_maximalAtlas q) (mem_chart_source ℂ _)
          (c.map_target (hb' (hm hz)))) (hY0 _ (hnZ z hz))
    obtain ⟨n, hn⟩ := exists_hasWinding (g := fun z => h (c.symm (c q + r q * z)))
      (hh.comp ((c.continuousOn_symm.mono hb').comp (by fun_prop)
        fun z hz => hm (sphere_subset_closedBall hz))
        fun z hz => hoff z (mem_sphere_zero_iff_norm.1 hz))
      fun z hz => h0 _ (hoff z hz)
    have he := ((((hwY.mul hwY).mul (hwY.mul hwY)).mul hn).congr fun z hz => ?_).unique hw
    · convert hn using 1
      linarith
    · have key : ∀ D y s : ℂ, y ≠ 0 →
          D * y * (D * y) * (D * y * (D * y)) * (s / y ^ 4) = D ^ 4 * s :=
        fun D y s hy => by field_simp
      exact key _ _ _ (hY0 _ fun e => hoff z hz (Finset.mem_union_left _ e))
  have hgoff : ∀ p ∈ offCurves (range ∘ a) (range ∘ b), ∀ᶠ z in 𝓝 p, g z = g p := fun p hp => by
    have : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace ℂ S
    filter_upwards [(hopen.connectedComponentIn (x := p)).mem_nhds
      (mem_connectedComponentIn hp)] with z hz
    rw [hg _ ⟨p, hp, rfl⟩ z hz, hg _ ⟨p, hp, rfl⟩ p (mem_connectedComponentIn hp)]
  have hjump : ∀ k θ, (∀ k', k' ≠ k → Sum.elim a b k (Circle.exp θ) ∉ range (Sum.elim a b k')) →
      HasJump g (Sum.elim a b k) θ (Sum.elim A B k) := by
    rintro (k | k) θ hk
    exacts [hA k θ fun i => hk (Sum.inr i) Sum.inr_ne_inl,
      hB k θ fun i => hk (Sum.inl i) Sum.inl_ne_inr]
  have hN : ∀ k, ∃ ϑ : ℝ → ℝ, Continuous ϑ ∧ (∀ θ, Complex.exp (ϑ θ * Complex.I) =
      h (Sum.elim a b k (Circle.exp θ)) / ‖h (Sum.elim a b k (Circle.exp θ))‖) ∧
      ϑ (2 * π) - ϑ 0 = 2 * π * (4 * Sum.elim Ta Tb k : ℤ) := by
    have key : ∀ {c : Circle → S} {T : ℤ} (χ : Circle → ℝ), Continuous χ →
        Winds (fun θ => velocity c (Circle.exp θ) / Y (c (Circle.exp θ))) T →
        (∀ t, ∃ ρ : ℝ, 0 < ρ ∧ σ (c t) = ρ * velocity c t ^ 4 * Complex.exp (χ t * Complex.I)) →
        ∃ ϑ : ℝ → ℝ, Continuous ϑ ∧ (∀ θ, Complex.exp (ϑ θ * Complex.I) =
          h (c (Circle.exp θ)) / ‖h (c (Circle.exp θ))‖) ∧
          ϑ (2 * π) - ϑ 0 = 2 * π * (4 * T : ℤ) := by
      intro c T χ hχ ⟨ℓ, hℓ, he, hn⟩ hσc
      refine ⟨fun θ => 4 * (ℓ θ).im + χ (Circle.exp θ), by fun_prop, fun θ => ?_, ?_⟩
      · obtain ⟨ρ, hρ, e⟩ := hσc (Circle.exp θ)
        have hv : h (c (Circle.exp θ)) = Complex.exp (Real.log ρ + (4 : ℕ) * ℓ θ +
            χ (Circle.exp θ) * Complex.I) := by
          rw [Complex.exp_add, Complex.exp_add, Complex.exp_nat_mul, he, ← Complex.ofReal_exp,
            Real.exp_log hρ, div_pow, hh_def]
          simp only [e]
          ring
        rw [hv, Complex.exp_div_norm_exp]
        congr 3
        simp
      · have hn' := congrArg Complex.im hn
        simp at hn'
        simp only [Circle.exp_two_pi, Circle.exp_zero]
        push_cast
        linarith
    rintro (k | k)
    · exact key (fun _ => 0) continuous_const (hTa k) fun t => by simpa using hσa k t
    · exact key (fun t => ψ (b k t)) (hψ.comp (hb.continuous k)) (hTb k) (hσb k)
  have hoffcurves : ∀ p, p ∉ ⋃ k, range (Sum.elim a b k) →
      p ∈ offCurves (range ∘ a) (range ∘ b) := by
    rintro p hp (h | h) <;> obtain ⟨k, hk⟩ := mem_iUnion.1 h
    exacts [hp (mem_iUnion.2 ⟨Sum.inl k, hk⟩), hp (mem_iUnion.2 ⟨Sum.inr k, hk⟩)]
  have hdc : ∀ q ∈ P, ∀ k, Disjoint ((chartAt ℂ q).symm '' closedBall (chartAt ℂ q q) (r q))
      (range (Sum.elim a b k)) := by
    refine fun q hq k => Set.disjoint_left.2 fun p hp hk => (hdisc q hq hp).2 ?_
    rcases k with k | k
    exacts [Or.inl (mem_iUnion.2 ⟨k, hk⟩), Or.inr (mem_iUnion.2 ⟨k, hk⟩)]
  have hmain := sum_winding_mul_eq_sum_turn (isArrangement_sum_elim ha hb hab)
    (fun p hp => hgoff p (hoffcurves p hp)) hjump hh h0 hball
    (fun p hp q hq hne => (hOdisj hp hq hne).mono (fun z hz => (hdisc p hp hz).1)
      fun z hz => (hdisc q hq hz).1) hdc hwind hN
  have h4 := IND.sum_mul_eq_four_mul_eulerMeasure hg hZσ hsum
  simp only [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum, ite_mul, zero_mul,
    Finset.sum_ite_mem, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    mul_left_comm (b := (4 : ℤ))]
    at hmain
  rw [Finset.inter_eq_right.2 Finset.subset_union_right,
    Finset.inter_eq_right.2 Finset.subset_union_left] at hmain
  rw [show (∑ q ∈ Zσ, sgn q * g q) =
    4 * (∑ q ∈ Z, j q * g q + ∑ i, A i * Ta i + ∑ i, B i * Tb i) by linarith] at h4
  push_cast at h4 ⊢
  linarith

end FloerAnalysis
