/-
The jump of a function across a curve, read at the ends of a path that crosses it.
-/
import Canon.Lemmas.FloerAnalysis.CLS.Sides
import Canon.Lemmas.FloerAnalysis.CLS.Straightening

/-!
# Paths across a curve

A function is constant on the components of the complement of a closed set of curves.  A path
that meets these curves once, at a point of the curve `c` where it has no others near it, and
crosses `c` there finds at its two ends the jump of the function across `c`, with the sign of
the crossing.  In a straightening chart of two curves this gives the differences of the values at
the four points `(± 1 ± i) / 2`.

## Main results

* `FloerAnalysis.HS.sub_eq_of_crossing_path`: the two ends of a crossing path.
* `FloerAnalysis.HS.sub_eq_of_vertical`: the vertical paths in a straightening chart.
-/

noncomputable section

open Set Filter Topology Metric Function HeegaardFloer HeegaardFloer.CurveFamily
open scoped Manifold ContDiff ComplexConjugate

namespace FloerAnalysis.HS

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

omit [RiemannSurface S] in
/-- A function constant on the components of the complement of a closed set is locally constant
there. -/
theorem eventually_eq_of_components {C : Set S} (hC : IsClosed C) {f : S → ℤ}
    (hf : ∀ u ∈ Cᶜ, ∀ v ∈ connectedComponentIn Cᶜ u, f v = f u) {y : S} (hy : y ∉ C) :
    ∀ᶠ z in 𝓝 y, f z = f y := by
  have : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace ℂ S
  exact mem_of_superset (hC.isOpen_compl.connectedComponentIn.mem_nhds
    (mem_connectedComponentIn hy)) fun z hz => hf y hy z hz

/-- **A crossing path.**  The path `σ` on `[-τ, τ]` meets `C` only at time zero, at a point of `c`
near which `C` is `c`.  If it crosses `c` there from the right to the left, its ends differ by the
jump; if from the left to the right, by the opposite. -/
theorem sub_eq_of_crossing_path {C : Set S} (hC : IsClosed C) {f : S → ℤ}
    (hf : ∀ u ∈ Cᶜ, ∀ v ∈ connectedComponentIn Cᶜ u, f v = f u) {c : Circle → S}
    (hinj : Injective c) (hc : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => c (Circle.exp θ))
    (hv : ∀ s, velocity c s ≠ 0) {θ : ℝ} {n : ℤ} (hn : HasJump f c θ n)
    (hloc : ∀ᶠ y in 𝓝 (c (Circle.exp θ)), y ∈ C → y ∈ range c) {x₀ : S}
    (hθ : c (Circle.exp θ) ∈ (chartAt ℂ x₀).source) {τ : ℝ} (hτ : 0 < τ) {σ : ℝ → S}
    (hσc : ContinuousOn σ (Icc (-τ) τ)) (hσ0 : σ 0 = c (Circle.exp θ))
    (hσC : ∀ t ∈ Icc (-τ) τ, t ≠ 0 → σ t ∉ C) {w : ℂ}
    (hw : HasDerivAt (fun t => chartAt ℂ x₀ (σ t)) w 0) :
    (0 < (conj (coordVelocity c x₀ (Circle.exp θ)) * w).im → f (σ τ) - f (σ (-τ)) = n) ∧
      ((conj (coordVelocity c x₀ (Circle.exp θ)) * w).im < 0 → f (σ τ) - f (σ (-τ)) = -n) := by
  have hloc' : ∀ᶠ y in 𝓝 (c (Circle.exp θ)), y ∉ range c → ∀ᶠ z in 𝓝 y, f z = f y :=
    hloc.mono fun y hy hyc => eventually_eq_of_components hC hf fun h => hyc (hy h)
  obtain ⟨m, -, hev⟩ := exists_eventually_hasJump hinj hc hv hθ hloc'
  obtain ⟨hjump, hpath⟩ := hev.self_of_nhds
  obtain rfl : n = m := hn.unique hjump
  have h0 : (0 : ℝ) ∈ Icc (-τ) τ := ⟨by linarith, hτ.le⟩
  obtain ⟨hp, hq⟩ := hpath σ hσ0 (hσc.continuousAt (Icc_mem_nhds (by linarith) hτ)) w hw
  have key : ∀ ε, 0 < ε → ε ≤ τ → f (σ ε) = f (σ τ) ∧ f (σ (-ε)) = f (σ (-τ)) := by
    intro ε hε hετ
    have hconst : ∀ I ⊆ Icc (-τ) τ, IsPreconnected I → (∀ t ∈ I, t ≠ 0) → ∀ s ∈ I, ∀ t ∈ I,
        f (σ s) = f (σ t) := by
      intro I hI hIc hI0 s hs t ht
      refine hf _ (hσC t (hI ht) (hI0 t ht)) _ ?_
      exact (hIc.image σ (hσc.mono hI)).subset_connectedComponentIn ⟨t, ht, rfl⟩
        (by rintro _ ⟨r, hr, rfl⟩; exact hσC r (hI hr) (hI0 r hr)) ⟨s, hs, rfl⟩
    exact ⟨hconst (Icc ε τ) (Icc_subset_Icc (by linarith) le_rfl) isPreconnected_Icc
        (fun t ht => (hε.trans_le ht.1).ne') _ (left_mem_Icc.2 hετ) _ (right_mem_Icc.2 hετ),
      hconst (Icc (-τ) (-ε)) (Icc_subset_Icc le_rfl (by linarith)) isPreconnected_Icc
        (fun t ht => (ht.2.trans_lt (neg_neg_of_pos hε)).ne) _ (right_mem_Icc.2 (by linarith)) _
        (left_mem_Icc.2 (by linarith))⟩
  have hsmall : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε ∧ ε ≤ τ :=
    inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds hτ))
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨ε, h1, h2, h3⟩ := ((hp h).and hsmall).exists
    rw [← (key ε h2 h3).1, ← (key ε h2 h3).2, h1]
  · obtain ⟨ε, h1, h2, h3⟩ := ((hq h).and hsmall).exists
    rw [← (key ε h2 h3).1, ← (key ε h2 h3).2, h1]

/-- In a straightening chart in which the curve `c` is the real axis with positive speed, the
ends of the vertical path through `x` differ by the jump of `c` there. -/
theorem sub_eq_of_vertical {C : Set S} (hC : IsClosed C) {f : S → ℤ}
    (hf : ∀ u ∈ Cᶜ, ∀ v ∈ connectedComponentIn Cᶜ u, f v = f u) {c : Circle → S}
    (hinj : Injective c) (hc : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => c (Circle.exp θ))
    (hv : ∀ s, velocity c s ≠ 0) {m : ℕ∞} (hm : m ≠ 0) {p : S}
    {Ψ : OpenPartialHomeomorph S ℂ} (hΨ : IsStraightening m p Ψ) {θ r x τ : ℝ} (hr : 0 < r)
    (hcΨ : ∀ u : ℝ, |u| < 1 → Ψ.symm u = c (Circle.exp (θ + r * u))) (hτ : 0 < τ)
    (hxτ : x ^ 2 + τ ^ 2 < 1) {n : ℤ} (hn : HasJump f c (θ + r * x) n)
    (hloc : ∀ᶠ y in 𝓝 (Ψ.symm x), y ∈ C → y ∈ range c)
    (hoff : ∀ t ∈ Icc (-τ) τ, t ≠ 0 → Ψ.symm ((x : ℂ) + t * Complex.I) ∉ C) :
    f (Ψ.symm ((x : ℂ) + τ * Complex.I)) - f (Ψ.symm ((x : ℂ) + (-τ : ℝ) * Complex.I)) = n := by
  have hball : ∀ t ∈ Icc (-τ) τ, (x : ℂ) + t * Complex.I ∈ ball (0 : ℂ) 1 := fun t ht => by
    refine mem_ball_zero_iff.2 ((sq_lt_sq₀ (norm_nonneg _) zero_le_one).1 ?_)
    rw [Complex.sq_norm, Complex.normSq_add_mul_I, one_pow]
    have := sq_le_sq.2 (show |t| ≤ |τ| from (abs_le.2 ht).trans (le_abs_self τ))
    linarith
  have hx' : |x| < 1 := (sq_lt_one_iff_abs_lt_one x).1 (by nlinarith)
  have hx : (x : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 (by
    rwa [Complex.norm_real, Real.norm_eq_abs])
  have hpx : Ψ.symm x = c (Circle.exp (θ + r * x)) := hcΨ x hx'
  have hsrc : c (Circle.exp (θ + r * x)) ∈ (chartAt ℂ p).source :=
    hpx ▸ hΨ.source_subset (Ψ.map_target (hΨ.target_eq ▸ hx))
  set Φ := chartAt ℂ p ∘ Ψ.symm with hΦ
  have hΦd : HasFDerivAt Φ (fderiv ℝ Φ x) x :=
    ((hΨ.contDiffOn.contDiffAt (isOpen_ball.mem_nhds hx)).differentiableAt
      (by exact_mod_cast hm)).hasFDerivAt
  set D := fderiv ℝ Φ x with hD
  -- the velocity of the curve and of the vertical path
  have hu : HasDerivAt (fun u : ℝ => Φ u) (D 1) x := by
    simpa [Function.comp_def] using hΦd.comp_hasDerivAt x Complex.ofRealCLM.hasDerivAt
  have hcu : HasDerivAt (fun u : ℝ => Φ u)
      ((r : ℂ) * coordVelocity c p (Circle.exp (θ + r * x))) x := by
    have h2 := (hasDerivAt_coordVelocity hc hsrc).scomp (h := fun u : ℝ => θ + r * u) x
      (by simpa using ((hasDerivAt_id x).const_mul r).const_add θ)
    rw [Complex.real_smul] at h2
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [(continuous_abs.continuousAt (x := x)).preimage_mem_nhds
      (Iio_mem_nhds hx')] with u (hu : |u| < 1)
    simp only [hΦ, Function.comp_apply, hcΨ u hu]
  have hw : HasDerivAt (fun t : ℝ => chartAt ℂ p (Ψ.symm ((x : ℂ) + t * Complex.I)))
      (D Complex.I) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => (x : ℂ) + t * Complex.I) Complex.I 0 := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const
        Complex.I).const_add (x : ℂ)
    exact hΦd.comp_hasDerivAt_of_eq (0 : ℝ) h1 (by simp)
  have hdet : 0 < D.det := hΨ.det_pos _ hx
  rw [show D = Complex.reCLM.smulRight (D 1) + Complex.imCLM.smulRight (D Complex.I) from
      ContinuousLinearMap.ext fun z => by
        conv_lhs => rw [← Complex.re_add_im z]
        rw [map_add, ← Complex.real_smul, ← mul_one (z.re : ℂ), ← Complex.real_smul,
          map_smul, map_smul]
        simp,
    det_reCLM_smulRight_add, hcu.unique hu |>.symm, map_mul, mul_assoc, Complex.conj_ofReal,
    Complex.im_ofReal_mul] at hdet
  refine (sub_eq_of_crossing_path hC hf hinj hc hv hn (hpx ▸ hloc) hsrc hτ
    (σ := fun t => Ψ.symm ((x : ℂ) + t * Complex.I)) ?_ (by simpa using hpx) hoff hw).1
    (pos_of_mul_pos_right hdet hr.le)
  exact Ψ.continuousOn_symm.comp (by fun_prop) fun t ht => hΨ.target_eq ▸ hball t ht

end FloerAnalysis.HS
