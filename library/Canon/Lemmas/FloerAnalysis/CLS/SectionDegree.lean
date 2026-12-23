/-
The signed zeros of a section of the fourth power of the tangent lines of a closed surface.
-/
import Canon.Lemmas.FloerAnalysis.CLS.SurfaceWindings
import Canon.Lemmas.FloerAnalysis.IND.EulerMeasureSum
import Canon.Lemmas.FloerAnalysis.IND.RegionSection
import Canon.Lemmas.FurtherNotions.BoundaryCrossing

/-!
# The degree of the fourth power of the tangent lines

The quotient of two sections of the fourth power of the tangent lines of a closed surface is a
function without zeros and poles off their zeros, and round a zero it winds by the difference of
the two signs.  So all sections with simple zeros have the same signed number of zeros.  The
quartic section of no curves has four times the Euler characteristic of them, so this is the
number for every section, and the Euler measure of the function one is the Euler characteristic
whatever the curves.

## Main results

* `FloerAnalysis.sum_sgn_eq_sum_sgn`: two sections have equally many zeros, counted with signs.
* `FloerAnalysis.sum_sgn_eq_four_mul_eulerCharacteristic`: their number.
* `FloerAnalysis.eulerMeasure_add_const`: the Euler measure and constants.
-/

noncomputable section

namespace FloerAnalysis

open Set Filter Topology Metric HeegaardFloer HeegaardFloer.CurveFamily HeegaardFloer.ModelDisk
open scoped Manifold ContDiff

section Local

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {σ : S → ℂ}
  {Z : Finset S} {sgn : S → ℤ}
  (hσ : ∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S,
    ContinuousOn (IND.quarticComponent σ φ) φ.source)
  (hzero : ∀ p, σ p = 0 ↔ p ∈ Z)
  (hsgn : ∀ q ∈ Z, (sgn q = 1 ∨ sgn q = -1) ∧ ∃ L : ℂ →L[ℝ] ℂ,
    HasFDerivAt (fun z => IND.quarticComponent σ (chartAt ℂ q) ((chartAt ℂ q).symm z)) L
      (chartAt ℂ q q) ∧ 0 < sgn q * L.det)

include hσ hzero hsgn in
open scoped Classical in
/-- Along a coordinate circle that encloses no zero but possibly its centre a section winds by
the sign of the centre. -/
theorem hasWinding_quarticComponent {q : S} {r : ℝ} (hr : 0 < r)
    (hball : closedBall (chartAt ℂ q q) r ⊆ (chartAt ℂ q).target)
    (hZ : ∀ p ∈ Z, p ∈ (chartAt ℂ q).symm '' closedBall (chartAt ℂ q q) r → p = q) :
    HasWinding (fun z => IND.quarticComponent σ (chartAt ℂ q)
        ((chartAt ℂ q).symm (chartAt ℂ q q + r * z)))
      (if q ∈ Z then sgn q else 0) := by
  set c := chartAt ℂ q
  set g : ℂ → ℂ := fun z => IND.quarticComponent σ c (c.symm (c q + r * z)) with hg
  have hm : MapsTo (fun z : ℂ => c q + r * z) (closedBall 0 1) (closedBall (c q) r) := fun z hz => by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hr]
    exact mul_le_of_le_one_right hr.le (mem_closedBall_zero_iff.1 hz)
  have hc : ContinuousOn g (closedBall 0 1) :=
    (hσ c (IsManifold.chart_mem_maximalAtlas q)).comp
      ((c.continuousOn_symm.mono hball).comp (by fun_prop) hm)
      fun z hz => c.map_target (hball (hm hz))
  have hg0 : ∀ z ∈ closedBall (0 : ℂ) 1, g z = 0 ↔ q ∈ Z ∧ z = 0 := by
    intro z hz
    have hs : c.symm (c q + r * z) ∈ c.source := c.map_target (hball (hm hz))
    have hd := ChartChange.deriv_ne_zero (IsManifold.chart_mem_maximalAtlas _)
      (IsManifold.chart_mem_maximalAtlas q) (mem_chart_source ℂ _) hs
    simp only [hg, IND.quarticComponent]
    rw [mul_eq_zero, pow_eq_zero_iff four_ne_zero, or_iff_right hd, hzero]
    constructor
    · intro h
      have he := hZ _ h ⟨_, hm hz, rfl⟩
      have := congrArg c he
      rw [c.right_inv (hball (hm hz)), add_eq_left, mul_eq_zero,
        or_iff_right (Complex.ofReal_ne_zero.2 hr.ne')] at this
      exact ⟨he ▸ h, this⟩
    · rintro ⟨h, rfl⟩
      rwa [mul_zero, add_zero, c.left_inv (mem_chart_source ℂ q)]
  have hsum := hasWinding_sum_of_transverse hc (Z := if q ∈ Z then {0} else ∅)
    (ε := fun _ => sgn q) (fun z hz => by rw [hg0 z hz]; split_ifs with h <;> simp [h])
    fun z₀ hz₀ => by
      by_cases h : q ∈ Z
      · rw [if_pos h, Finset.mem_singleton] at hz₀
        subst hz₀
        obtain ⟨he, L, hL, hdet⟩ := hsgn q h
        refine ⟨by simp, (r : ℂ) • L, ?_, he, ?_⟩
        · have hA : HasFDerivAt (fun z : ℂ => c q + r * z)
              ((r : ℂ) • ContinuousLinearMap.id ℝ ℂ) 0 :=
            ((hasFDerivAt_id (0 : ℂ)).const_mul (r : ℂ)).const_add (c q)
          have hL' : HasFDerivAt (fun w => IND.quarticComponent σ c (c.symm w)) L
              (c q + r * 0) := by simpa using hL
          refine (hL'.comp 0 hA).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
          show L ((r : ℂ) * v) = (r : ℂ) * L v
          rw [← Complex.real_smul, ← Complex.real_smul, map_smul]
        · rw [clm_det_smul, mul_left_comm]
          exact mul_pos (Complex.normSq_pos.2 (Complex.ofReal_ne_zero.2 hr.ne')) hdet
      · simp [h] at hz₀
  by_cases h : q ∈ Z <;> simpa [h, hg] using hsum

end Local

section Global

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]
  {σ σ' : S → ℂ} {Z Z' : Finset S} {sgn sgn' : S → ℤ}
  (hσ : ∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S,
    ContinuousOn (IND.quarticComponent σ φ) φ.source)
  (hzero : ∀ p, σ p = 0 ↔ p ∈ Z)
  (hsgn : ∀ q ∈ Z, (sgn q = 1 ∨ sgn q = -1) ∧ ∃ L : ℂ →L[ℝ] ℂ,
    HasFDerivAt (fun z => IND.quarticComponent σ (chartAt ℂ q) ((chartAt ℂ q).symm z)) L
      (chartAt ℂ q q) ∧ 0 < sgn q * L.det)
  (hσ' : ∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S,
    ContinuousOn (IND.quarticComponent σ' φ) φ.source)
  (hzero' : ∀ p, σ' p = 0 ↔ p ∈ Z')
  (hsgn' : ∀ q ∈ Z', (sgn' q = 1 ∨ sgn' q = -1) ∧ ∃ L : ℂ →L[ℝ] ℂ,
    HasFDerivAt (fun z => IND.quarticComponent σ' (chartAt ℂ q) ((chartAt ℂ q).symm z)) L
      (chartAt ℂ q q) ∧ 0 < sgn' q * L.det)

include hσ hzero hsgn hσ' hzero' hsgn' in
/-- Two sections with simple zeros have equally many zeros, counted with signs. -/
theorem sum_sgn_eq_sum_sgn : ∑ q ∈ Z, sgn q = ∑ q ∈ Z', sgn' q := by
  classical
  set P := Z ∪ Z'
  obtain ⟨O, hO, hOdisj⟩ := P.finite_toSet.t2_separation
  have hrad : ∀ q : S, ∃ r > 0, closedBall (chartAt ℂ q q) r ⊆
      (chartAt ℂ q).target ∩ (chartAt ℂ q).symm ⁻¹' O q := fun q =>
    nhds_basis_closedBall.mem_iff.1 (inter_mem ((chartAt ℂ q).open_target.mem_nhds
      (mem_chart_target ℂ q)) (((chartAt ℂ q).continuousAt_symm
        (mem_chart_target ℂ q)).preimage_mem_nhds ((hO q).2.mem_nhds
          (by rw [(chartAt ℂ q).left_inv (mem_chart_source ℂ q)]; exact (hO q).1))))
  choose r hr0 hr using hrad
  have hball : ∀ q, closedBall (chartAt ℂ q q) (r q) ⊆ (chartAt ℂ q).target :=
    fun q => (hr q).trans inter_subset_left
  have hdisc : ∀ q, (chartAt ℂ q).symm '' closedBall (chartAt ℂ q q) (r q) ⊆ O q :=
    fun q => image_subset_iff.2 ((hr q).trans inter_subset_right)
  have honly : ∀ q ∈ P, ∀ p ∈ P,
      p ∈ (chartAt ℂ q).symm '' closedBall (chartAt ℂ q q) (r q) → p = q := by
    intro q hq p hp hpq
    by_contra hne
    exact Set.disjoint_left.1 (hOdisj hp hq hne) (hO p).1 (hdisc q hpq)
  set h : S → ℂ := fun p => σ' p / σ p
  have hh : ContinuousOn h (P : Set S)ᶜ := fun p hp => by
    refine ContinuousAt.continuousWithinAt ?_
    set c := chartAt ℂ p
    have hs : c.source ∈ 𝓝 p := c.open_source.mem_nhds (mem_chart_source ℂ p)
    have hd : ∀ x ∈ c.source, deriv (c ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) ≠ 0 := fun x hx =>
      ChartChange.deriv_ne_zero (IsManifold.chart_mem_maximalAtlas x)
        (IsManifold.chart_mem_maximalAtlas p) (mem_chart_source ℂ x) hx
    refine ((((hσ' c (IsManifold.chart_mem_maximalAtlas p)).continuousAt hs).div
      ((hσ c (IsManifold.chart_mem_maximalAtlas p)).continuousAt hs) ?_)).congr ?_
    · exact mul_ne_zero (pow_ne_zero _ (hd p (mem_chart_source ℂ p)))
        fun e => hp (Finset.mem_union_left _ ((hzero p).1 e))
    · filter_upwards [hs] with x hx
      exact mul_div_mul_left _ _ (pow_ne_zero _ (hd x hx))
  have h0 : ∀ p ∉ P, h p ≠ 0 := fun p hp => div_ne_zero
    (fun e => hp (Finset.mem_union_right _ ((hzero' p).1 e)))
    fun e => hp (Finset.mem_union_left _ ((hzero p).1 e))
  have hwind : ∀ q ∈ P, HasWinding
      (fun z => h ((chartAt ℂ q).symm (chartAt ℂ q q + r q * z)))
      ((if q ∈ Z' then sgn' q else 0) - if q ∈ Z then sgn q else 0) := by
    intro q hq
    set c := chartAt ℂ q
    have hw := hasWinding_quarticComponent hσ hzero hsgn (hr0 q) (hball q) fun p hp hpq =>
      honly q hq p (Finset.mem_union_left _ hp) hpq
    have hw' := hasWinding_quarticComponent hσ' hzero' hsgn' (hr0 q) (hball q) fun p hp hpq =>
      honly q hq p (Finset.mem_union_right _ hp) hpq
    have hmem : ∀ z : ℂ, ‖z‖ = 1 → c q + r q * z ∈ closedBall (c q) (r q) := fun z hz => by
      simp [dist_eq_norm, hz, abs_of_pos (hr0 q)]
    have hoff : ∀ z : ℂ, ‖z‖ = 1 → c.symm (c q + r q * z) ∉ P := fun z hz hP => by
      have := congrArg c (honly q hq _ hP ⟨_, hmem z hz, rfl⟩)
      rw [c.right_inv (hball q (hmem z hz)), add_eq_left, mul_eq_zero,
        or_iff_right (Complex.ofReal_ne_zero.2 (hr0 q).ne')] at this
      simp [this] at hz
    obtain ⟨n, hn⟩ := exists_hasWinding (g := fun z => h (c.symm (c q + r q * z)))
      (hh.comp ((c.continuousOn_symm.mono (hball q)).comp (by fun_prop)
        fun z hz => hmem z (mem_sphere_zero_iff_norm.1 hz))
        fun z hz => hoff z (mem_sphere_zero_iff_norm.1 hz))
      fun z hz => h0 _ (hoff z hz)
    have he := ((hw.mul hn).congr fun z hz => ?_).unique hw'
    · rwa [show n = (if q ∈ Z' then sgn' q else 0) - if q ∈ Z then sgn q else 0 by linarith] at hn
    · simp only [h, IND.quarticComponent]
      rw [mul_assoc, mul_div_cancel₀ _ fun e => hoff z hz (Finset.mem_union_left _ ((hzero _).1 e))]
  have hP := sum_winding_eq_zero hh h0 (fun q _ => ⟨hr0 q, hball q⟩)
    (fun p hp q hq hne => (hOdisj hp hq hne).mono (hdisc p) (hdisc q)) hwind
  rw [Finset.sum_sub_distrib, Finset.sum_ite_mem, Finset.sum_ite_mem,
    Finset.inter_eq_right.2 Finset.subset_union_left,
    Finset.inter_eq_right.2 Finset.subset_union_right] at hP
  linarith

include hσ hzero hsgn in
/-- A section of the fourth power of the tangent lines of a connected closed surface has four
times the Euler characteristic of zeros, counted with signs. -/
theorem sum_sgn_eq_four_mul_eulerCharacteristic [ConnectedSpace S] :
    ∑ q ∈ Z, sgn q = 4 * AlgebraicTopology.eulerCharacteristic S := by
  classical
  set e : Fin 0 → Circle → S := fun k => k.elim0
  obtain ⟨τ, Y, sg, -, hτ, hτ0, hτsg, -, -, -, -, hsum⟩ :=
    RegionIndex.exists_quarticSection (a := e) (b := e)
      ⟨fun k => k.elim0, fun k => k.elim0, fun k => k.elim0, fun k => k.elim0⟩
      ⟨fun k => k.elim0, fun k => k.elim0, fun k => k.elim0, fun k => k.elim0⟩
      (fun i => i.elim0) (fun i => i.elim0) fun i => i.elim0
  obtain ⟨o⟩ := (inferInstance : Nonempty S)
  have hoff : offCurves (range ∘ e) (range ∘ e) = univ := by
    simp [offCurves, curveUnion]
  have hR : (univ : Set S) ∈ regions (range ∘ e) (range ∘ e) :=
    ⟨o, by simp [hoff], by rw [hoff, connectedComponentIn_univ, PreconnectedSpace.connectedComponent_eq_univ]⟩
  have hno : cornerCount (range ∘ e) (range ∘ e) (univ : Set S) = 0 := by
    have : IsEmpty {p : S // IsCrossing (range ∘ e) (range ∘ e) p} := ⟨fun p => by
      obtain ⟨c, -, h0, hax⟩ := p.2
      obtain ⟨k, -⟩ := mem_iUnion.1 ((hax 0 (mem_ball_self one_pos)).1.2 Complex.zero_im)
      exact k.elim0⟩
    simp [FurtherNotions.cornerCount_eq_ncard_crossings, eq_empty_of_isEmpty]
  have h1 := hsum univ hR
  rw [hno, AlgebraicTopology.eulerCharacteristic_eq_of_homeomorph (Homeomorph.Set.univ S)] at h1
  simp only [mem_univ, Finset.filter_true, Nat.cast_zero, sub_zero] at h1
  rw [sum_sgn_eq_sum_sgn hσ hzero hsgn hτ hτ0 hτsg, h1]

variable [ConnectedSpace S] {d : ℕ} {a b : Fin d → Circle → S}

/-- Adding a constant to a function that is constant on the regions of two crossing families of
smooth circles adds to its Euler measure the constant times the Euler characteristic of the
surface. -/
theorem eulerMeasure_add_const (ha : IsCurveFamily a) (hb : IsCurveFamily b) (hab : Crosses a b)
    (hsa : ∀ i, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => a i (Circle.exp θ))
    (hsb : ∀ i, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => b i (Circle.exp θ)) {f : S → ℤ}
    (hf : ∀ R ∈ regions (range ∘ a) (range ∘ b), ∀ s ∈ R, f s = regionValue f R) (n : ℤ) :
    eulerMeasure (range ∘ a) (range ∘ b) (fun p => f p + n) =
      eulerMeasure (range ∘ a) (range ∘ b) f + n * AlgebraicTopology.eulerCharacteristic S := by
  classical
  obtain ⟨τ, Y, sg, ψ, hτ, hτ0, hτsg, hτa, -, hτb, -, hsum⟩ :=
    RegionIndex.exists_quarticSection ha hb hab hsa hsb
  have hY : ↑Y ⊆ offCurves (range ∘ a) (range ∘ b) := by
    rintro q hq (h | h)
    · obtain ⟨k, t, rfl⟩ := mem_iUnion.1 h
      obtain ⟨ρ, hρ, e⟩ := hτa k t
      rw [(hτ0 _).2 hq] at e
      simp [hρ.ne', ha.velocity_ne_zero k t] at e
    · obtain ⟨k, t, rfl⟩ := mem_iUnion.1 h
      obtain ⟨ρ, hρ, e⟩ := hτb k t
      rw [(hτ0 _).2 hq] at e
      simp [hρ.ne', hb.velocity_ne_zero k t, Complex.exp_ne_zero] at e
  have hfn : ∀ R ∈ regions (range ∘ a) (range ∘ b), ∀ s ∈ R,
      f s + n = regionValue (fun p => f p + n) R := fun R hR s hs => by
    have hne : R.Nonempty := ⟨s, hs⟩
    rw [regionValue, dif_pos hne, hf R hR s hs, hf R hR _ hne.some_mem]
  have e1 := IND.sum_mul_eq_four_mul_eulerMeasure hf hY hsum
  have e2 := IND.sum_mul_eq_four_mul_eulerMeasure hfn hY hsum
  have e3 := congrArg (fun k : ℤ => (k : ℚ))
    (sum_sgn_eq_four_mul_eulerCharacteristic hτ hτ0 hτsg)
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul] at e2
  push_cast at e1 e2 e3
  rw [e3] at e2
  linarith

end Global

end FloerAnalysis
