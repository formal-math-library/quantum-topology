/-
The directions of the sides of a triangle between the core and two graphs, and its index.
-/
import Canon.Lemmas.FloerAnalysis.HS.Proofs.StrandTriangle
import Canon.Lemmas.FloerAnalysis.HS.SmallTriangles
import Canon.Lemmas.FloerAnalysis.IND.Maslov
import Canon.Lemmas.FloerAnalysis.ISO.Proofs.BandTriangle
import Canon.Lemmas.Jordan.Arc

/-!
# The directions along a triangle in a band

Where a curve of a family contains the graph of a function in a band, its direction is that of
the graph; where two curves cross, the graphs have different slopes.  So along the sides of a
triangle between the core and two graphs the directions have continuous arguments in one chart,
and at the three vertices they differ as for a triangle with straight sides.  A product of such
triangles has index zero.

## Main results

* `FloerAnalysis.Isotopy.IsBand.turn_chartVelocity_of_graph_mem`: the direction of the curve.
* `FloerAnalysis.Isotopy.IsBand.deriv_ne_of_crosses`: the slopes at a crossing.
* `FloerAnalysis.isTriangleIndex_of_edgeTurns`: index zero.
* `FloerAnalysis.Isotopy.IsBand.exists_edgeTurns`: the triangle in a band.
-/

open Set Filter Topology Metric Function HeegaardFloer HeegaardFloer.ClassMaslov
  HeegaardFloer.CurveFamily
open scoped Manifold ContDiff Real ComplexConjugate

noncomputable section

namespace FloerAnalysis

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]

/-- **The index of a product of triangles is zero** when every factor turns as a triangle with
straight sides. -/
theorem isTriangleIndex_of_edgeTurns [RiemannSurface S] [Nonempty S] {d : ℕ}
    {α β γ : Fin d → Circle → S} {φ : Fin d → OpenPartialHomeomorph S ℂ} {K A B : Fin d → Set S}
    {Φ : Fin d → S → ℂ} {Ψ : Fin d → ℂ → S}
    (hR : ∀ k, IsTriangleRegion (K k) (A k) (B k) (Φ k) (Ψ k))
    (hdisj : Pairwise (Function.onFun Disjoint K))
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    {x y v : SymmetricProductSpace S d} (hu : ∀ z, u z = SymmetricProductSpace.mk fun k => Ψ k z)
    (h : IsWhitneyTriangle (torus fun k => range (α k)) (torus fun k => range (β k))
      (torus fun k => range (γ k)) x y v u)
    (hφ : ∀ k, φ k ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) (hK : ∀ k, K k ⊆ (φ k).source)
    (hα : IsCurveFamily α) (hβ : IsCurveFamily β) (hγ : IsCurveFamily γ)
    {σa σb σc : Fin d → ℝ → Circle} {La Lb Lc : Fin d → ℝ → ℝ}
    (he : ∀ k, Isotopy.IsEdgeTurns (φ k) (Ψ k) (α k) (β k) (γ k) (σa k) (σb k) (σc k) (La k) (Lb k)
      (Lc k)) :
    IsTriangleIndex (fun k => range (α k)) (fun k => range (β k)) (fun k => range (γ k))
      (Quot.mk _ ⟨u, h⟩) 0 := by
  exact isTriangleIndex_smallTriangle hR hdisj hu h hφ hK hα hβ hγ 1 1 1
    (σa := fun t k => σa k t) (σb := fun t k => σb k t) (σc := fun t k => σc k t)
    (La := fun t k => La k t) (Lb := fun t k => Lb k t) (Lc := fun t k => Lc k t)
    (fun t ht k => (he k).param_a t ht) (fun t ht k => (he k).param_c t ht)
    (fun t ht k => (he k).param_b t ht) (fun k => (he k).cont_a) (fun k => (he k).cont_c)
    (fun k => (he k).cont_b) (fun t ht k => (he k).turn_a t ht) (fun t ht k => (he k).turn_c t ht)
    (fun t ht k => (he k).turn_b t ht) (mx := 0) (my := 0) (mv := 0)
    (fun k => by simpa using (he k).vertex_x) (fun k => by simpa using (he k).vertex_y)
    (fun k => by simpa using (he k).vertex_v) fun k => by simp

namespace Isotopy

/-- The derivative at a zero of a function that is at most zero to the left is not negative. -/
theorem nonneg_deriv_of_left {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x)
    (h : ∀ᶠ t in 𝓝[<] x, f t ≤ f x) : 0 ≤ f' := by
  refine ge_of_tendsto ((hf.tendsto_slope).mono_left (nhdsLT_le_nhdsNE x)) ?_
  filter_upwards [h, self_mem_nhdsWithin] with t ht htx
  rw [slope_def_field]
  exact div_nonneg_of_nonpos (sub_nonpos.2 ht) (sub_nonpos.2 (le_of_lt htx))

/-- The derivative at a zero of a function that is at least zero to the right is not negative. -/
theorem nonneg_deriv_of_right {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x)
    (h : ∀ᶠ t in 𝓝[>] x, f x ≤ f t) : 0 ≤ f' := by
  refine ge_of_tendsto ((hf.tendsto_slope).mono_left (nhdsGT_le_nhdsNE x)) ?_
  filter_upwards [h, self_mem_nhdsWithin] with t ht htx
  rw [slope_def_field]
  exact div_nonneg (sub_nonneg.2 ht) (sub_nonneg.2 (le_of_lt htx))

namespace IsBand

variable [RiemannSurface S] {G : ℝ × ℝ → S} (hG : IsBand G)
include hG

/-- **A curve through the graph has its direction.**  The curve `c` contains the graph of `w`
near `s` in the band, so in the chart at the point the vector `(1, w')` is carried to a non-zero
real multiple of the velocity of `c`. -/
theorem exists_velocity_of_graph_mem (hpos : IsPositiveAt G 0) {c : Circle → S}
    (hc : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => c (Circle.exp θ)) (hinj : Injective c)
    (hv : ∀ σ, velocity c σ ≠ 0) {w : ℝ → ℝ} {w' s : ℝ} (hs : |w s| < 1) {σ : Circle}
    (hσ : c σ = G (s, w s)) (hmem : ∀ᶠ t in 𝓝 s, G (t, w t) ∈ range c)
    (hw : HasDerivAt w w' s) :
    ∃ r : ℝ, r ≠ 0 ∧ fderiv ℝ (fun q => chartAt ℂ (G (s, w s)) (G q)) (s, w s) (1, w') =
      r * velocity c σ := by
  classical
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hmem
  set D := fderiv ℝ (fun q => chartAt ℂ (G (s, w s)) (G q)) (s, w s)
  have hD : HasFDerivAt (fun q => chartAt ℂ (G (s, w s)) (G q)) D (s, w s) :=
    ((HS.contDiffAt_chart_band hG (mem_chart_source ℂ _)).differentiableAt one_ne_zero).hasFDerivAt
  set P : ℝ → S := fun t => G (s + t, w (s + t)) with hP
  set P' : ℝ → S := fun t => if |t| < ε then P t else c σ with hP'
  have hev : P' =ᶠ[𝓝 0] P := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hε] with t ht
    exact if_pos (by simpa using ht)
  have hl : HasDerivAt (fun t : ℝ => (s + t, w (s + t))) ((1 : ℝ), w') 0 := by
    have h0 : HasDerivAt (fun t : ℝ => s + t) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add s
    exact h0.prodMk ((HasDerivAt.comp_const_add (f := w) s 0 (by simpa using hw)))
  have hτ : HasDerivAt (fun t => chartAt ℂ (c σ) (P' t)) (D (1, w')) 0 := by
    rw [hσ]
    refine (hD.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)).congr_of_eventuallyEq ?_
    filter_upwards [hev] with t ht
    simp [ht, hP]
  have htan : IsTangentVector (range c) (c σ) (D (1, w')) := by
    refine ⟨P', by simp [hP', hP, hε, hσ], fun t => ?_, ?_, hτ⟩
    · simp only [hP']
      split_ifs with ht
      · exact hball (by simpa [Real.dist_eq] using ht)
      · exact mem_range_self σ
    · exact ((hG.contMDiff.continuous.continuousAt.comp_of_eq hl.continuousAt rfl)).congr hev.symm
  obtain ⟨r, hr⟩ := (isTangentVector_range_iff hc hinj hv).1 htan
  refine ⟨r, fun h0 => ?_, hr⟩
  have h := hG.bandArea_pos hpos (p := (s, w s)) hs
  have hsplit : D (1, w') = D (1, 0) + w' • D (0, 1) := by
    rw [← map_smul, ← map_add]
    simp
  rw [h0, Complex.ofReal_zero, zero_mul, hsplit, add_eq_zero_iff_eq_neg] at hr
  change 0 < signedArea (D (1, 0)) (D (0, 1)) at h
  rw [hr] at h
  simp [signedArea] at h
  nlinarith

/-- **The direction in a chart.** -/
theorem turn_chartVelocity_of_graph_mem (hpos : IsPositiveAt G 0) {c : Circle → S}
    (hc : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => c (Circle.exp θ)) (hinj : Injective c)
    (hv : ∀ σ, velocity c σ ≠ 0) {φ : OpenPartialHomeomorph S ℂ}
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) {w : ℝ → ℝ} {w' s : ℝ} (hs : |w s| < 1)
    {σ : Circle} (hσ : c σ = G (s, w s)) (hsrc : G (s, w s) ∈ φ.source)
    (hmem : ∀ᶠ t in 𝓝 s, G (t, w t) ∈ range c) (hw : HasDerivAt w w' s) :
    turn (chartVelocity φ c σ) = turn (fderiv ℝ (fun q => φ (G q)) (s, w s) (1, w')) := by
  obtain ⟨r, hr0, hr⟩ := hG.exists_velocity_of_graph_mem hpos hc hinj hv hs hσ hmem hw
  obtain ⟨-, hcv⟩ := chartVelocity_eq hφ hc (s := σ) (hσ ▸ hsrc)
  set e := chartAt ℂ (G (s, w s))
  have he : G (s, w s) ∈ e.source := mem_chart_source ℂ _
  obtain ⟨hd, -⟩ := SymmetricProductSpace.differentiableAt_and_deriv_ne_zero_of_mem_maximalAtlas
    (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) (G (s, w s))) hφ he hsrc
  set k := deriv (φ ∘ e.symm) (e (G (s, w s)))
  have hΓ : DifferentiableAt ℝ (fun q => e (G q)) (s, w s) :=
    (HS.contDiffAt_chart_band hG he).differentiableAt one_ne_zero
  have hd' : HasFDerivAt (fun q => φ (G q)) (k • fderiv ℝ (fun q => e (G q)) (s, w s))
      (s, w s) := by
    refine (((hd.hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp (s, w s)
      hΓ.hasFDerivAt).congr_fderiv (by ext <;> simp [mul_comm, k, e])).congr_of_eventuallyEq ?_
    filter_upwards [hG.contMDiff.continuous.continuousAt.preimage_mem_nhds
      (e.open_source.mem_nhds he)] with q hq
    simp only [Function.comp_apply]
    rw [e.left_inv hq]
  rw [hd'.fderiv]
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  rw [hr, mul_left_comm, Index.turn_real_mul hr0, hcv, hσ]

/-- **Curves that cross have different slopes.** -/
theorem deriv_ne_of_crosses (hpos : IsPositiveAt G 0) {d : ℕ} {a b : Fin d → Circle → S}
    (ha : IsCurveFamily a) (hb : IsCurveFamily b) (hx : Crosses a b) {i j : Fin d}
    {w u : ℝ → ℝ} {w' u' s : ℝ} (hs : |w s| < 1) (he : w s = u s)
    (hmw : ∀ᶠ t in 𝓝 s, G (t, w t) ∈ range (a i)) (hmu : ∀ᶠ t in 𝓝 s, G (t, u t) ∈ range (b j))
    (hw : HasDerivAt w w' s) (hu : HasDerivAt u u' s) : w' ≠ u' := by
  intro hslope
  obtain ⟨σ, hσ⟩ := hmw.self_of_nhds
  obtain ⟨τ, hτ⟩ := hmu.self_of_nhds
  obtain ⟨r, hr0, hr⟩ := hG.exists_velocity_of_graph_mem hpos (ha.contMDiff i) (ha.injective i)
    (ha.velocity_ne_zero i) hs hσ hmw hw
  obtain ⟨r', hr0', hr'⟩ := hG.exists_velocity_of_graph_mem hpos (hb.contMDiff j) (hb.injective j)
    (hb.velocity_ne_zero j) (he ▸ hs) hτ hmu hu
  rw [← he, ← hslope, hr] at hr'
  refine hx i j σ τ (by rw [hσ, hτ, he]) ?_
  have : velocity (b j) τ = ((r / r' : ℝ) : ℂ) * velocity (a i) σ := by
    push_cast
    rw [div_mul_eq_mul_div, eq_div_iff (Complex.ofReal_ne_zero.2 hr0'), hr', mul_comm]
  rw [this]
  simp [Complex.mul_im]
  ring

end IsBand

variable [RiemannSurface S] [PreconnectedSpace S]
  {G : ℝ × ℝ → S} {L m R : ℝ} {g h : ℝ → ℝ}

/-- **The sides of a triangle in a band turn as straight sides.**  The curves `a i`, `b j` and
`c l` contain the core and the parts in the strip of the graphs of `g` and `h`, and the families
cross in pairs. -/
theorem IsBand.exists_edgeTurns (hG : IsBand G) (hpos : IsPositiveAt G 0)
    (hs : IsStrand L m R g h) (hg : ContDiff ℝ 1 g) (hh : ContDiff ℝ 1 h) {d : ℕ}
    {a b c : Fin d → Circle → S} (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hc : IsCurveFamily c) (hab : Crosses a b) (hbc : Crosses b c) (hac : Crosses a c)
    {i j l : Fin d} (hma : ∀ t, G (t, 0) ∈ range (a i))
    (hmb : ∀ t, |g t| < 1 → G (t, g t) ∈ range (b j))
    (hmc : ∀ t, |h t| < 1 → G (t, h t) ∈ range (c l)) {Ψ : ℂ → S}
    (hΨ : ContinuousOn Ψ (closedBall 0 1)) (hx : Ψ (-Complex.I) = G (L, 0))
    (hv : Ψ Complex.I = G (m, 0)) (hy : Ψ (-1) = G (R, g R))
    (hsa : ∀ z : ℂ, ‖z‖ = 1 → 0 ≤ z.re → Ψ z ∈ strandSide G L m)
    (hsc : ∀ z : ℂ, ‖z‖ = 1 → z.re ≤ 0 → 0 ≤ z.im →
      Ψ z ∈ (fun t => G (t, h t)) '' Icc m R)
    (hsb : ∀ z : ℂ, ‖z‖ = 1 → z.re ≤ 0 → z.im ≤ 0 →
      Ψ z ∈ (fun t => G (t, g t)) '' Icc L R) :
    ∃ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S, strandRegion G L m R g h ⊆ φ.source ∧
      ∃ (σa σb σc : ℝ → Circle) (La Lb Lc : ℝ → ℝ),
        IsEdgeTurns φ Ψ (a i) (b j) (c l) σa σb σc La Lb Lc := by
  have hLR : L < R := hs.lt_left.trans hs.lt_right
  -- the rectangles
  obtain ⟨t₁, ht₁, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hLR.le)
    (continuous_max.comp_continuousOn (hs.continuous_upper.abs.prodMk hs.continuous_lower.abs))
  set M := max |g t₁| |h t₁| with hM
  have hM1 : M < 1 := max_lt (hs.small t₁ ht₁).1 (hs.small t₁ ht₁).2
  have hM0 : 0 ≤ M := le_max_of_le_left (abs_nonneg _)
  set ε := (2 * π - (R - L)) / 4 with hε
  have hε0 : 0 < ε := by linarith [hs.turn]
  set P : Set (ℝ × ℝ) := Icc L R ×ˢ Icc (-M) M
  set K' : Set (ℝ × ℝ) := Icc (L - ε) (R + ε) ×ˢ Icc (-((1 + M) / 2)) ((1 + M) / 2)
  set O : Set (ℝ × ℝ) := Ioo (L - ε) (R + ε) ×ˢ Ioo (-((1 + M) / 2)) ((1 + M) / 2)
  have hO : interior K' = O := by rw [interior_prod_eq, interior_Icc, interior_Icc]
  have hPO : P ⊆ O := fun p hp => ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩,
    ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩⟩
  have hK'1 : ∀ p ∈ K', |p.2| < 1 := fun p hp => by
    rw [abs_lt]
    constructor <;> linarith [hp.2.1, hp.2.2]
  have hinj' : InjOn G K' := hG.injOn hK'1 fun p hp q hq => by
    rw [abs_lt]
    constructor <;> linarith [hp.1.1, hp.1.2, hq.1.1, hq.1.2]
  obtain ⟨φ, hφ, hsrc⟩ := exists_chart_of_injOn (isCompact_Icc.prod isCompact_Icc)
    ((convex_Icc _ _).prod (convex_Icc _ _))
    ⟨((L + R) / 2, 0), hO.ge (hPO ⟨⟨by linarith, by linarith⟩, by linarith, hM0⟩)⟩
    hG.contMDiff.continuous.continuousOn hinj'
  rw [hO] at hsrc
  have hGφ : MapsTo G O φ.source := fun p hp => hsrc (mem_image_of_mem G hp)
  have hPc : IsCompact P := isCompact_Icc.prod isCompact_Icc
  have : IsManifold 𝓘(ℝ, ℂ) ∞ S := HeegaardFloer.SmoothEmbedding.isManifold_real _
  obtain ⟨Λ, hΛc, hΛ, hΛlt⟩ := exists_directions hφ (isOpen_Ioo.prod isOpen_Ioo) hPO hPc
    ((convex_Icc _ _).prod (convex_Icc _ _))
    ((hG.contMDiff.of_le (by simp)).contMDiffOn) hGφ
    fun p hp => hG.bandArea_pos hpos (hK'1 p (interior_subset (hO.ge (hPO hp))))
  -- the bounds on the sides
  have hgP : ∀ t ∈ Icc L R, (t, g t) ∈ P := fun t ht =>
    ⟨ht, abs_le.1 ((le_max_left |g t| |h t|).trans (isMaxOn_iff.1 hmax t ht))⟩
  have hhP : ∀ t ∈ Icc L R, (t, h t) ∈ P := fun t ht =>
    ⟨ht, abs_le.1 ((le_max_right |g t| |h t|).trans (isMaxOn_iff.1 hmax t ht))⟩
  have h0P : ∀ t ∈ Icc L R, (t, (0 : ℝ)) ∈ P := fun t ht => ⟨ht, by linarith, hM0⟩
  have hLI : L ∈ Icc L R := left_mem_Icc.2 hLR.le
  have hRI : R ∈ Icc L R := right_mem_Icc.2 hLR.le
  have hmI : m ∈ Icc L R := ⟨hs.lt_left.le, hs.lt_right.le⟩
  refine ⟨φ, hφ, ?_, ?_⟩
  · rintro _ ⟨⟨t, y⟩, ⟨ht, h1, h2⟩, rfl⟩
    refine hGφ (hPO ⟨ht, ?_, h2.trans (hgP t ht).2.2⟩)
    refine le_trans ?_ h1
    simp only [strandFloor]
    split_ifs
    exacts [neg_nonpos.2 hM0, (hhP t ht).2.1]
  -- the coordinates along the sides
  set π' : S → ℝ × ℝ := invFunOn G P
  have hinjP : InjOn G P := hinj'.mono fun p hp => interior_subset (hO.ge (hPO hp))
  have hinv : ∀ {p}, p ∈ P → π' (G p) = p := fun hp => hinjP.leftInvOn_invFunOn hp
  have hedge : ∀ {w : ℝ → ℝ} {a' b' : ℝ} {T : Set ℝ}, Icc a' b' ⊆ Icc L R →
      (∀ t ∈ Icc L R, (t, w t) ∈ P) →
      (∀ t ∈ T, Ψ (Complex.exp (t * Complex.I)) ∈ (fun s => G (s, w s)) '' Icc a' b') →
      ContinuousOn (fun t : ℝ => π' (Ψ (Complex.exp (t * Complex.I)))) T ∧
      ∀ t ∈ T, ∃ s ∈ Icc L R, π' (Ψ (Complex.exp (t * Complex.I))) = (s, w s) ∧
        Ψ (Complex.exp (t * Complex.I)) = G (s, w s) := by
    intro w a' b' T hsub hwP hT
    have hpt : ∀ t ∈ T, ∃ s ∈ Icc L R, π' (Ψ (Complex.exp (t * Complex.I))) = (s, w s) ∧
        Ψ (Complex.exp (t * Complex.I)) = G (s, w s) := fun t ht => by
      obtain ⟨s, hs', he⟩ := hT t ht
      exact ⟨s, hsub hs', by rw [← he, hinv (hwP s (hsub hs'))], he.symm⟩
    refine ⟨(Jordan.continuousOn_invFunOn hPc hG.contMDiff.continuous.continuousOn hinjP).comp
      (hΨ.comp (by fun_prop) fun t _ => mem_closedBall_zero_iff.2
        (Complex.norm_exp_ofReal_mul_I t).le) fun t ht => ?_, hpt⟩
    obtain ⟨s, hs', -, he⟩ := hpt t ht
    exact ⟨(s, w s), hwP s hs', he.symm⟩
  have hnorm : ∀ t : ℝ, ‖Complex.exp (t * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I
  obtain ⟨hpa, hta⟩ := hedge (w := fun _ => 0) (T := Icc (-(π / 2)) (π / 2))
    (a' := L) (b' := m) (Icc_subset_Icc_right hs.lt_right.le) h0P fun t ht => hsa _ (hnorm t) <| by
      rw [Complex.exp_ofReal_mul_I_re]
      exact Real.cos_nonneg_of_mem_Icc ht
  obtain ⟨hpb, htb⟩ := hedge (w := g) (T := Icc π (3 * π / 2)) (a' := L) (b' := R) Subset.rfl hgP
    fun t ht => hsb _ (hnorm t)
      (by
        rw [Complex.exp_ofReal_mul_I_re]
        exact Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith [ht.1, Real.pi_pos])
          (by linarith [ht.2]))
      (by
        rw [Complex.exp_ofReal_mul_I_im, ← Real.sin_sub_two_pi]
        exact Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith [ht.2, Real.pi_pos])
          (by linarith [ht.1]))
  obtain ⟨hpc, htc⟩ := hedge (w := h) (T := Icc (π / 2) π) (a' := m) (b' := R)
    (Icc_subset_Icc_left hs.lt_left.le) hhP fun t ht => hsc _ (hnorm t)
      (by
        rw [Complex.exp_ofReal_mul_I_re]
        exact Real.cos_nonpos_of_pi_div_two_le_of_le ht.1 (by linarith [ht.2, Real.pi_pos]))
      (by
        rw [Complex.exp_ofReal_mul_I_im]
        exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1, Real.pi_pos]) ht.2)
  -- the slopes
  have hdg : ∀ t, HasDerivAt g (deriv g t) t := fun t =>
    (hg.differentiable one_ne_zero t).hasDerivAt
  have hdh : ∀ t, HasDerivAt h (deriv h t) t := fun t =>
    (hh.differentiable one_ne_zero t).hasDerivAt
  have hema : ∀ t, ∀ᶠ s in 𝓝 t, G (s, (fun _ => (0 : ℝ)) s) ∈ range (a i) := fun t =>
    Eventually.of_forall hma
  have hemb : ∀ t ∈ Icc L R, ∀ᶠ s in 𝓝 t, G (s, g s) ∈ range (b j) := fun t ht =>
    ((hg.continuous.abs.continuousAt).eventually (gt_mem_nhds (hs.small t ht).1)).mono hmb
  have hemc : ∀ t ∈ Icc L R, ∀ᶠ s in 𝓝 t, G (s, h s) ∈ range (c l) := fun t ht =>
    ((hh.continuous.abs.continuousAt).eventually (gt_mem_nhds (hs.small t ht).2)).mono hmc
  have hgL : 0 < deriv g L := by
    refine lt_of_le_of_ne (nonneg_deriv_of_right (hdg L) ?_) ?_
    · filter_upwards [Ioc_mem_nhdsGT hs.lt_left] with t ht
      linarith [hs.zero_left, hs.pos t ht]
    · exact hG.deriv_ne_of_crosses hpos ha hb hab (by simp) hs.zero_left.symm (hema L) (hemb L hLI)
        (hasDerivAt_const L 0) (hdg L)
  have hhm : 0 < deriv h m := by
    refine lt_of_le_of_ne (nonneg_deriv_of_left (hdh m) ?_) ?_
    · filter_upwards [Ico_mem_nhdsLT hs.lt_left] with t ht
      linarith [hs.zero_middle, hs.neg t ht]
    · exact hG.deriv_ne_of_crosses hpos ha hc hac (by simp) hs.zero_middle.symm (hema m)
        (hemc m hmI) (hasDerivAt_const m 0) (hdh m)
  have hghR : deriv g R < deriv h R := by
    refine lt_of_le_of_ne (sub_nonneg.1 (nonneg_deriv_of_left ((hdh R).sub (hdg R)) ?_)) ?_
    · filter_upwards [Ico_mem_nhdsLT hs.lt_right] with t ht
      simp only [Pi.sub_apply]
      linarith [hs.meet_right, hs.lt t ht]
    · exact hG.deriv_ne_of_crosses hpos hb hc hbc (hs.small R hRI).1 hs.meet_right (hemb R hRI)
        (hemc R hRI) (hdg R) (hdh R)
  -- the arguments
  set p : ℝ → ℝ × ℝ := fun t => π' (Ψ (Complex.exp (t * Complex.I)))
  have hturn : ∀ {e : Circle → S}, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 (fun θ : ℝ => e (Circle.exp θ)) →
      Injective e → (∀ σ, velocity e σ ≠ 0) → ∀ {w : ℝ → ℝ}, (∀ t ∈ Icc L R, (t, w t) ∈ P) →
      (∀ t, HasDerivAt w (deriv w t) t) →
      (∀ t ∈ Icc L R, ∀ᶠ s in 𝓝 t, G (s, w s) ∈ range e) → ∀ t : ℝ,
      (∃ s ∈ Icc L R, p t = (s, w s) ∧ Ψ (Complex.exp (t * Complex.I)) = G (s, w s)) →
      e (invFun e (Ψ (Complex.exp (t * Complex.I)))) = Ψ (Complex.exp (t * Complex.I)) ∧
      turn (chartVelocity φ e (invFun e (Ψ (Complex.exp (t * Complex.I))))) =
        Complex.exp ((2 * Λ (p t) (deriv w (p t).1) : ℝ) * Complex.I) := by
    rintro e he hei hev w hwP hw hm t ⟨s, hs', hp, hΨs⟩
    have hσ : e (invFun e (Ψ (Complex.exp (t * Complex.I)))) = G (s, w s) := by
      rw [hΨs]
      exact invFun_eq (hm s hs').self_of_nhds
    refine ⟨hσ.trans hΨs.symm, ?_⟩
    rw [hG.turn_chartVelocity_of_graph_mem hpos he hei hev hφ
        (hK'1 _ (interior_subset (hO.ge (hPO (hwP s hs'))))) hσ (hGφ (hPO (hwP s hs'))) (hm s hs')
        (hw s), hΛ _ (hwP s hs'), hp]
  have ra := fun t ht => hturn (ha.contMDiff i) (ha.injective i) (ha.velocity_ne_zero i)
    (w := fun _ => 0) h0P (fun t => by simpa using hasDerivAt_const t (0 : ℝ))
    (fun t _ => hema t) t (hta t ht)
  have rb := fun t ht => hturn (hb.contMDiff j) (hb.injective j) (hb.velocity_ne_zero j) hgP hdg
    hemb t (htb t ht)
  have rc := fun t ht => hturn (hc.contMDiff l) (hc.injective l) (hc.velocity_ne_zero l) hhP hdh
    hemc t (htc t ht)
  refine ⟨fun t => invFun (a i) (Ψ (Complex.exp (t * Complex.I))),
    fun t => invFun (b j) (Ψ (Complex.exp (t * Complex.I))),
    fun t => invFun (c l) (Ψ (Complex.exp (t * Complex.I))),
    fun t => Λ (p t) 0, fun t => Λ (p t) (deriv g (p t).1), fun t => Λ (p t) (deriv h (p t).1),
    fun t ht => (ra t ht).1, fun t ht => (rc t ht).1, fun t ht => (rb t ht).1, ?_, ?_, ?_,
    fun t ht => by simpa using (ra t ht).2, fun t ht => (rc t ht).2, fun t ht => (rb t ht).2,
    ?_, ?_, ?_⟩
  · exact hΛc.comp (hpa.prodMk continuousOn_const) fun t ht => by
      obtain ⟨s, hs', hp, -⟩ := hta t ht
      exact ⟨show π' (Ψ (Complex.exp (t * Complex.I))) ∈ P from hp.symm ▸ h0P s hs', mem_univ _⟩
  · exact hΛc.comp (hpc.prodMk ((hh.continuous_deriv le_rfl).comp_continuousOn
      (continuous_fst.comp_continuousOn hpc))) fun t ht => by
      obtain ⟨s, hs', hp, -⟩ := htc t ht
      exact ⟨show π' (Ψ (Complex.exp (t * Complex.I))) ∈ P from hp.symm ▸ hhP s hs', mem_univ _⟩
  · exact hΛc.comp (hpb.prodMk ((hg.continuous_deriv le_rfl).comp_continuousOn
      (continuous_fst.comp_continuousOn hpb))) fun t ht => by
      obtain ⟨s, hs', hp, -⟩ := htb t ht
      exact ⟨show π' (Ψ (Complex.exp (t * Complex.I))) ∈ P from hp.symm ▸ hgP s hs', mem_univ _⟩
  · have e1 : Complex.exp ((-(π / 2) : ℝ) * Complex.I) = -Complex.I := by
      rw [Complex.ofReal_neg, neg_mul, Complex.exp_neg]
      push_cast
      rw [Complex.exp_pi_div_two_mul_I, Complex.inv_I]
    have e2 : Complex.exp ((3 * π / 2 : ℝ) * Complex.I) = -Complex.I := by
      rw [show ((3 * π / 2 : ℝ) : ℂ) * Complex.I = π * Complex.I + (π / 2) * Complex.I by
        push_cast; ring, Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_pi_div_two_mul_I,
        neg_one_mul]
    simp only [p, e1, e2, hx, hinv (h0P L hLI)]
    exact hΛlt _ (h0P L hLI) _ _ hgL
  · have e3 : Complex.exp ((π : ℝ) * Complex.I) = -1 := Complex.exp_pi_mul_I
    simp only [p, e3, hy, hinv (hgP R hRI)]
    exact hΛlt _ (hgP R hRI) _ _ hghR
  · have e4 : Complex.exp ((π / 2 : ℝ) * Complex.I) = Complex.I := by
      push_cast
      exact Complex.exp_pi_div_two_mul_I
    simp only [p, e4, hv, hinv (h0P m hmI)]
    exact hΛlt _ (h0P m hmI) _ _ hhm

end Isotopy

end FloerAnalysis

end
