/-
The points at which a holomorphic strip meets the divisor of a point: their number, and their
persistence.
-/
import Canon.Lemmas.FloerAnalysis.CLS.DivisorCoordinates
import Canon.Lemmas.FloerAnalysis.CLS.Representative
import Canon.Lemmas.FloerAnalysis.CPT.Setting
import Canon.Lemmas.FloerAnalysis.EN.DiscCount
import Canon.Lemmas.FloerAnalysis.MINUS.Bubble.HolomorphicIn
import Canon.Lemmas.FloerAnalysis.REG.StripDisc
import Canon.Lemmas.FloerAnalysis.TRI.Positivity
import Canon.Lemmas.FloerAnalysis.TRI.TriangleStrip

/-!
# Points on the divisor of a point

Where the structures are the complex structure near the divisor of a point `p` off the curves, a
holomorphic strip meets the divisor at finitely many points, no more than the multiplicity of its
class at `p`.  Such a point persists: maps near the given one, holomorphic near the divisor, meet
the divisor of every point near `p` at a point near it, by the minimum modulus.  So along a
connected set of points whose divisors a map avoids on the boundary of a compact set of the
plane, either all divisors are met inside or none.

## Main results

* `FloerAnalysis.Bubble.finite_and_ncard_preimage_le`: the number of the points.
* `FloerAnalysis.Bubble.eventually_exists_mem_points`: persistence.
* `FloerAnalysis.Bubble.forall_exists_mem_points_of_nhds`, `forall_exists_mem_points`: the
  dichotomy along a connected set.
-/

open Set Filter Metric
open HeegaardFloer
open scoped Manifold ContDiff Topology

noncomputable section

namespace FloerAnalysis.Bubble

/-- A property that holds eventually near each point of a compact set holds eventually on all of
the set. -/
theorem eventually_forall_mem_of_isCompact {ι Y : Type*} [TopologicalSpace Y] {l : Filter ι}
    {K : Set Y} (hK : IsCompact K) {P : ι → Y → Prop}
    (h : ∀ y ∈ K, ∀ᶠ a : ι × Y in l ×ˢ 𝓝[K] y, P a.1 a.2) : ∀ᶠ i in l, ∀ y ∈ K, P i y := by
  refine hK.induction_on (p := fun s => ∀ᶠ i in l, ∀ y ∈ s, P i y) ?_ ?_ ?_ fun y hy => ?_
  · simp
  · exact fun s t hst ht => ht.mono fun i hi y hy => hi y (hst hy)
  · exact fun s t hs ht => (hs.and ht).mono fun i hi y hy => hy.elim (hi.1 y) (hi.2 y)
  · obtain ⟨s, hs, t, ht, hst⟩ := mem_prod_iff.1 (h y hy)
    exact ⟨t, ht, mem_of_superset hs fun i hi z hz => @hst (i, z) ⟨hi, hz⟩⟩

/-- A function holomorphic in a disc, continuous up to the circle and smaller at the centre than
on the circle, has a zero in the disc. -/
theorem exists_eq_zero_of_norm_lt {h : ℂ → ℂ} {c : ℂ} {r δ : ℝ} (hr : 0 < r)
    (hd : DiffContOnCl ℂ h (ball c r)) (hδ : ∀ z ∈ sphere c r, δ ≤ ‖h z‖) (hc : ‖h c‖ < δ) :
    ∃ z ∈ ball c r, h z = 0 := by
  by_contra hno
  push Not at hno
  have hne : ∀ z ∈ closure (ball c r), h z ≠ 0 := fun z hz h0 => by
    rw [closure_ball c hr.ne', mem_closedBall] at hz
    rcases hz.lt_or_eq with hlt | heq
    · exact hno z hlt h0
    · exact absurd ((hδ z heq).trans (by simp [h0])) ((norm_nonneg (h c)).trans_lt hc).not_ge
  have hpos : 0 < δ := (norm_nonneg (h c)).trans_lt hc
  have := Complex.norm_le_of_forall_mem_frontier_norm_le (f := h⁻¹) isBounded_ball (hd.inv hne)
    (C := δ⁻¹) (fun z hz => ?_) (subset_closure (mem_ball_self hr))
  · rw [Pi.inv_apply, norm_inv,
      inv_le_inv₀ (norm_pos_iff.2 (hne c (subset_closure (mem_ball_self hr)))) hpos] at this
    linarith
  · rw [frontier_ball c hr.ne'] at hz
    rw [Pi.inv_apply, norm_inv]
    exact inv_anti₀ hpos (hδ z hz)

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ}

/-- A map of the plane that satisfies the Cauchy-Riemann equations at a point is complex
differentiable there in every chart. -/
theorem differentiableAt_chartAt_comp_of_mfderiv {f : ℂ → SymmetricProductSpace S d} {z : ℂ}
    (hmd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) f z)
    (hCR : planeDeriv f z Complex.I = Complex.I • planeDeriv f z 1)
    {c : SymmetricProductSpace S d} (hc : f z ∈ (chartAt (Fin d → ℂ) c).source) :
    DifferentiableAt ℂ (fun w => chartAt (Fin d → ℂ) c (f w)) z := by
  set L : ℂ →L[ℝ] (Fin d → ℂ) := planeDeriv f z with hL
  have hd := StandardDisk.hasFDerivAt_chartAt_comp hmd hL
  have hg : DifferentiableAt ℂ (fun w => chartAt (Fin d → ℂ) (f z) (f w)) z :=
    differentiableAt_complex_iff_differentiableAt_real.2
      ⟨hd.differentiableAt, by rw [hd.fderiv]; exact hCR⟩
  refine ((ComplexStructurePath.differentiableAt_chartAt_comp_symm hc).comp z
    hg).congr_of_eventuallyEq ?_
  filter_upwards [hmd.continuousAt.eventually
    ((chartAt (Fin d → ℂ) (f z)).open_source.mem_nhds (mem_chart_source _ _))] with w hw
  simp only [Function.comp_apply, (chartAt (Fin d → ℂ) (f z)).left_inv hw]

/-- **Persistence.**  If `g` meets the divisor of `p` at an isolated point and takes its value
there in an open set `O`, then maps that converge to `g` uniformly near the point and are
holomorphic where their values lie in `O` eventually meet, near the point, the divisors of points
that converge to `p`. -/
theorem eventually_exists_mem_points {ι : Type*} {l : Filter ι}
    {f : ι → ℂ → SymmetricProductSpace S d} {g : ℂ → SymmetricProductSpace S d} {q : ι → S}
    {p : S} {O : Set (SymmetricProductSpace S d)} (hO : IsOpen O) {z₀ : ℂ} {r : ℝ} (hr : 0 < r)
    (hgO : g z₀ ∈ O) (hp : p ∈ SymmetricProductSpace.points (g z₀))
    (hiso : ∀ z ∈ closedBall z₀ r, p ∈ SymmetricProductSpace.points (g z) → z = z₀)
    (hg : ContinuousOn g (closedBall z₀ r))
    (hlim : ∀ z ∈ closedBall z₀ r, Tendsto (fun a : ι × ℂ => f a.1 a.2)
      (l ×ˢ 𝓝[closedBall z₀ r] z) (𝓝 (g z)))
    (hq : Tendsto q l (𝓝 p))
    (hhol : ∀ᶠ i in l, ∀ z ∈ ball z₀ r, MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) (f i) z ∧
      (f i z ∈ O → planeDeriv (f i) z Complex.I = Complex.I • planeDeriv (f i) z 1)) :
    ∀ᶠ i in l, ∃ z ∈ ball z₀ r, q i ∈ SymmetricProductSpace.points (f i z) := by
  classical
  set c := g z₀ with hc
  set e := chartAt (Fin d → ℂ) c with he
  set φ := Classical.choose (SymmetricProductSpace.exists_mem_maximalAtlas_forall_mem_source c)
  have hpφ : p ∈ φ.source := (mem_chart_source (Fin d → ℂ) c) p hp
  obtain ⟨r₁, hr₁, hr₁sub⟩ := nhdsWithin_basis_ball.mem_iff.1
    ((hg z₀ (mem_closedBall_self hr.le)).preimage_mem_nhdsWithin
      (inter_mem (hO.mem_nhds hgO) (e.open_source.mem_nhds (mem_chart_source _ c))))
  set r' := min r r₁ / 2 with hr'
  have hr'0 : 0 < r' := by positivity
  have hr'r : r' < r := by linarith [min_le_left r r₁]
  have hsub : closedBall z₀ r' ⊆ closedBall z₀ r := closedBall_subset_closedBall hr'r.le
  have hgsrc : ∀ z ∈ closedBall z₀ r', g z ∈ O ∧ g z ∈ e.source := fun z hz =>
    hr₁sub ⟨mem_ball.2 ((mem_closedBall.1 hz).trans_lt (by linarith [min_le_right r r₁])), hsub hz⟩
  -- the value at the point of the polynomial of the tuple
  set F : S → SymmetricProductSpace S d → ℂ := fun s x => CLS.value (φ s) (e x) with hF
  have hval : Continuous fun a : ℂ × (Fin d → ℂ) => CLS.value a.1 a.2 := by
    unfold CLS.value
    fun_prop
  have hzero : ∀ s ∈ φ.source, ∀ x ∈ e.source,
      (s ∈ SymmetricProductSpace.points x ↔ F s x = 0) := fun s hs x hx =>
    CLS.mem_points_iff hx hs
  have hFc : ∀ s ∈ φ.source, ∀ x ∈ e.source,
      ContinuousAt (fun a : S × SymmetricProductSpace S d => F a.1 a.2) (s, x) := fun s hs x hx =>
    hval.continuousAt.comp (((φ.continuousAt hs).comp continuousAt_fst).prodMk
      ((e.continuousAt hx).comp continuousAt_snd))
  obtain ⟨δ, hδ, hδle⟩ : ∃ δ > 0, ∀ z ∈ sphere z₀ r', δ ≤ ‖F p (g z)‖ := by
    obtain ⟨z₁, hz₁, hmin⟩ := (isCompact_sphere z₀ r').exists_isMinOn
      (NormedSpace.sphere_nonempty.2 hr'0.le) (f := fun z => ‖F p (g z)‖) (fun z hz =>
        ((hFc p hpφ _ (hgsrc z (sphere_subset_closedBall hz)).2).tendsto.comp
          (tendsto_const_nhds.prodMk_nhds
            ((hg z (hsub (sphere_subset_closedBall hz))).mono
              (sphere_subset_closedBall.trans hsub)))).norm)
    refine ⟨_, norm_pos_iff.2 fun h0 => ?_, fun z hz => hmin hz⟩
    have := hiso z₁ (hsub (sphere_subset_closedBall hz₁))
      ((hzero p hpφ _ (hgsrc z₁ (sphere_subset_closedBall hz₁)).2).2 h0)
    rw [this, mem_sphere, dist_self] at hz₁
    exact hr'0.ne hz₁
  have hev : ∀ z ∈ closedBall z₀ r', Tendsto (fun a : ι × ℂ => f a.1 a.2)
      (l ×ˢ 𝓝[closedBall z₀ r'] z) (𝓝 (g z)) := fun z hz =>
    (hlim z (hsub hz)).mono_left (prod_mono le_rfl (nhdsWithin_mono _ hsub))
  have hmem := eventually_forall_mem_of_isCompact (isCompact_closedBall z₀ r')
    (P := fun i z => f i z ∈ O ∩ e.source) fun z hz =>
      (hev z hz).eventually ((hO.inter e.open_source).mem_nhds (hgsrc z hz))
  have hbig := eventually_forall_mem_of_isCompact (isCompact_sphere z₀ r')
    (P := fun i z => δ / 2 < ‖F (q i) (f i z)‖) fun z hz => by
      have hz' := sphere_subset_closedBall hz
      have h1 : Tendsto (fun a : ι × ℂ => (q a.1, f a.1 a.2)) (l ×ˢ 𝓝[sphere z₀ r'] z)
          (𝓝 (p, g z)) := (hq.comp tendsto_fst).prodMk_nhds
        ((hev z hz').mono_left (prod_mono le_rfl (nhdsWithin_mono _ sphere_subset_closedBall)))
      exact (((hFc p hpφ _ (hgsrc z hz').2).tendsto.comp h1).norm).eventually_const_lt
        (lt_of_lt_of_le (half_lt_self hδ) (hδle z hz))
  have hsmall : ∀ᶠ i in l, ‖F (q i) (f i z₀)‖ < δ / 2 := by
    have h1 : Tendsto (fun i => f i z₀) l (𝓝 c) :=
      (hlim z₀ (mem_closedBall_self hr.le)).comp (tendsto_id.prodMk
        (tendsto_const_pure.mono_right (pure_le_nhdsWithin (mem_closedBall_self hr.le))))
    refine (((hFc p hpφ c (mem_chart_source _ c)).tendsto.comp
      (hq.prodMk_nhds h1)).norm).eventually_lt_const ?_
    have h0 : F p c = 0 := (hzero p hpφ c (mem_chart_source _ c)).1 hp
    simpa [h0] using half_pos hδ
  filter_upwards [hmem, hbig, hsmall, hhol, hq.eventually (φ.open_source.mem_nhds hpφ)]
    with i h1 h2 h3 h4 h5
  have hd : ∀ z ∈ closedBall z₀ r', DifferentiableAt ℂ (fun w => F (q i) (f i w)) z := by
    intro z hz
    have hzb : z ∈ ball z₀ r := mem_ball.2 ((mem_closedBall.1 hz).trans_lt hr'r)
    obtain ⟨hmd, hCR⟩ := h4 z hzb
    have hch := differentiableAt_chartAt_comp_of_mfderiv hmd (hCR (h1 z hz).1) (h1 z hz).2
    exact (differentiableAt_const _).add (DifferentiableAt.fun_sum fun j _ =>
      (differentiableAt_pi.1 hch j).mul_const _)
  have hcl : DiffContOnCl ℂ (fun w => F (q i) (f i w)) (ball z₀ r') := by
    refine DifferentiableOn.diffContOnCl ?_
    rw [closure_ball z₀ hr'0.ne']
    exact fun z hz => (hd z hz).differentiableWithinAt
  obtain ⟨z, hz, hz0⟩ := exists_eq_zero_of_norm_lt hr'0 hcl (fun z hz => (h2 z hz).le) h3
  exact ⟨z, ball_subset_ball hr'r.le hz,
    (hzero _ h5 _ (h1 z (ball_subset_closedBall hz)).2).2 hz0⟩

omit [Nonempty S] in
/-- **All or none.**  If a map `f` is continuous on a compact set of the plane and, wherever one
of its points lies in the connected set `P`, the time is interior and every nearby point is a
point of `f` at an interior time, then it has all the points of `P` if it has one. -/
theorem forall_exists_mem_points_of_nhds [CompactSpace S] {f : ℂ → SymmetricProductSpace S d}
    {Q : Set ℂ} {P : Set S} (hQ : IsCompact Q) (hP : IsPreconnected P) (hfc : ContinuousOn f Q)
    (hPf : ∀ p ∈ P, ∀ z ∈ Q, p ∈ SymmetricProductSpace.points (f z) → z ∈ interior Q ∧
      ∀ᶠ p' in 𝓝 p, ∃ w ∈ interior Q, p' ∈ SymmetricProductSpace.points (f w))
    {p₁ : S} (hp₁ : p₁ ∈ P) {z₁ : ℂ} (hz₁ : z₁ ∈ Q)
    (h₁ : p₁ ∈ SymmetricProductSpace.points (f z₁)) :
    ∀ p ∈ P, ∃ z ∈ interior Q, p ∈ SymmetricProductSpace.points (f z) := by
  set A : Set S := {p | ∃ z ∈ Q, p ∈ SymmetricProductSpace.points (f z)} with hA
  -- this set is closed
  have hAc : IsClosed A := by
    have hK : IsCompact (SymmetricProductSpace.mk ⁻¹' (f '' Q) : Set (Fin d → S)) :=
      ((hQ.image_of_continuousOn hfc).isClosed.preimage
        SymmetricProductSpace.isQuotientMap_mk.continuous).isCompact
    have he : A = ⋃ k : Fin d, (fun t : Fin d → S => t k) ''
        (SymmetricProductSpace.mk ⁻¹' (f '' Q)) := by
      ext p
      simp only [hA, mem_ofPred_eq, mem_iUnion, mem_image, mem_preimage]
      constructor
      · rintro ⟨z, hz, hpz⟩
        obtain ⟨t, ht⟩ := SymmetricProductSpace.mk_surjective (f z)
        obtain ⟨k, hk⟩ := SymmetricProductSpace.mem_points_mk.1 (ht.symm ▸ hpz)
        exact ⟨k, t, ⟨z, hz, ht.symm⟩, hk⟩
      · rintro ⟨k, t, ⟨z, hz, ht⟩, rfl⟩
        exact ⟨z, hz, ht ▸ SymmetricProductSpace.mem_points_mk.2 ⟨k, rfl⟩⟩
    rw [he]
    exact isClosed_iUnion_of_finite fun k => (hK.image (continuous_apply k)).isClosed
  -- near a point of the set that lies in `P` all points lie in the set
  have hAo : ∀ p ∈ P, p ∈ A → A ∈ 𝓝 p := by
    rintro p hp ⟨z, hz, hpz⟩
    filter_upwards [(hPf p hp z hz hpz).2] with p' ⟨w, hw, hpw⟩
    exact ⟨w, interior_subset hw, hpw⟩
  intro p hp
  have hsub : P ⊆ interior A := by
    refine hP.subset_of_closure_inter_subset isOpen_interior
      ⟨p₁, hp₁, mem_interior_iff_mem_nhds.2 (hAo p₁ hp₁ ⟨z₁, hz₁, h₁⟩)⟩ ?_
    rintro y ⟨hy, hyP⟩
    exact mem_interior_iff_mem_nhds.2
      (hAo y hyP (hAc.closure_subset (closure_mono interior_subset hy)))
  obtain ⟨z, hz, hpz⟩ := interior_subset (hsub hp)
  exact ⟨z, (hPf p hp z hz hpz).1, hpz⟩

/-- **All divisors or none.**  A map of a compact set of the plane, holomorphic in its interior
where the values lie in an open set `O` that contains the divisors of a connected set `P` of
points, that meets these divisors only in the interior and at isolated points, meets all of them
if it meets one. -/
theorem forall_exists_mem_points [CompactSpace S] {f : ℂ → SymmetricProductSpace S d}
    {Q : Set ℂ} {P : Set S} {O : Set (SymmetricProductSpace S d)} (hQ : IsCompact Q)
    (hP : IsPreconnected P) (hO : IsOpen O) (hfc : ContinuousOn f Q)
    (hPO : ∀ p ∈ P, ∀ z ∈ Q, p ∈ SymmetricProductSpace.points (f z) →
      z ∈ interior Q ∧ f z ∈ O ∧
        ∀ᶠ w in 𝓝[≠] z, p ∉ SymmetricProductSpace.points (f w))
    (hhol : ∀ z ∈ interior Q, MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) f z ∧
      (f z ∈ O → planeDeriv f z Complex.I = Complex.I • planeDeriv f z 1))
    {p₁ : S} (hp₁ : p₁ ∈ P) {z₁ : ℂ} (hz₁ : z₁ ∈ Q)
    (h₁ : p₁ ∈ SymmetricProductSpace.points (f z₁)) :
    ∀ p ∈ P, ∃ z ∈ interior Q, p ∈ SymmetricProductSpace.points (f z) := by
  refine forall_exists_mem_points_of_nhds hQ hP hfc (fun p hp z hz hpz => ?_) hp₁ hz₁ h₁
  obtain ⟨hzi, hzO, hiso⟩ := hPO p hp z hz hpz
  obtain ⟨r, hr, hrsub⟩ := nhds_basis_closedBall.mem_iff.1
    (inter_mem (isOpen_interior.mem_nhds hzi) (eventually_nhdsWithin_iff.1 hiso))
  have hfK : ContinuousOn f (closedBall z r) :=
    hfc.mono fun w hw => interior_subset (hrsub hw).1
  have := eventually_exists_mem_points (l := 𝓝 p) (f := fun _ => f) (g := f) (q := id) hO hr
    hzO hpz (fun w hw hpw => by_contra fun hne => (hrsub hw).2 hne hpw) hfK
    (fun w hw => (hfK w hw).tendsto.comp tendsto_snd) tendsto_id
    (Eventually.of_forall fun _ w hw => hhol w (hrsub (ball_subset_closedBall hw)).1)
  exact ⟨hzi, this.mono fun p' ⟨w, hw, hpw⟩ =>
    ⟨w, (hrsub (ball_subset_closedBall hw)).1, hpw⟩⟩

/-- In the complex coordinate of the strip a solution satisfies the Cauchy-Riemann equations
where its structure is multiplication by `i`. -/
theorem mdifferentiableAt_comp_equivRealProd {T₀ T₁ : Set (SymmetricProductSpace S d)}
    {J : ℝ × ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
    {D : Set (ℝ × ℝ)} {v : ℝ × ℝ → SymmetricProductSpace S d}
    (hv : IsStripSolution T₀ T₁ J D v) {w : ℂ}
    (hw : Complex.equivRealProdCLM w ∈ D ∩ Ioo (0 : ℝ) 1 ×ˢ univ) :
    MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) (v ∘ Complex.equivRealProdCLM) w ∧
      ((∀ ξ : Fin d → ℂ, J (Complex.equivRealProdCLM w) (v (Complex.equivRealProdCLM w)) ξ =
          Complex.I • ξ) →
        planeDeriv (v ∘ Complex.equivRealProdCLM) w Complex.I =
          Complex.I • planeDeriv (v ∘ Complex.equivRealProdCLM) w 1) := by
  have hmem : D ∩ Icc (0 : ℝ) 1 ×ˢ univ ∈ 𝓝 (Complex.equivRealProdCLM w) :=
    inter_mem (hv.isOpen.mem_nhds hw.1)
      (mem_of_superset ((isOpen_Ioo.prod isOpen_univ).mem_nhds hw.2)
        (prod_mono Ioo_subset_Icc_self Subset.rfl))
  have hvd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) v (Complex.equivRealProdCLM w) :=
    ((hv.contMDiffOn _ (mem_of_mem_nhds hmem)).contMDiffAt hmem).mdifferentiableAt (by simp)
  have hed : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × ℝ) Complex.equivRealProdCLM w :=
    Complex.equivRealProdCLM.differentiableAt.mdifferentiableAt
  refine ⟨hvd.comp w hed, fun hJ => ?_⟩
  have hfd : ∀ a : ℂ, planeDeriv (v ∘ Complex.equivRealProdCLM) w a =
      mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) v (Complex.equivRealProdCLM w)
        (Complex.equivRealProdCLM a) := fun a => by
    rw [planeDeriv, mfderiv_comp w hvd hed, mfderiv_eq_fderiv, ContinuousLinearEquiv.fderiv]
    rfl
  have heq := hv.equation _ hw
  erw [hJ] at heq
  have h10 : Complex.equivRealProdCLM (1 : ℂ) = ((1 : ℝ), (0 : ℝ)) := by simp
  have h01 : Complex.equivRealProdCLM Complex.I = ((0 : ℝ), (1 : ℝ)) := by simp
  rw [hfd, hfd, h10, h01]
  set vs : Fin d → ℂ :=
    mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) v (Complex.equivRealProdCLM w) ((1 : ℝ), (0 : ℝ))
  set vt : Fin d → ℂ :=
    mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) v (Complex.equivRealProdCLM w) ((0 : ℝ), (1 : ℝ))
  have h : vs + Complex.I • vt = 0 := heq
  rw [eq_neg_of_add_eq_zero_left h, smul_neg, smul_smul, Complex.I_mul_I, neg_smul, one_smul,
    neg_neg]

variable {a b : Fin d → Set S} {x y : SymmetricProductSpace S d}
  {V : Set (SymmetricProductSpace S d)}

/-- **The number of points on a divisor, local form.**  A disc whose section of the divisor of a
point off the curves is, near each zero, a holomorphic function times a function without zeros
meets the divisor at finitely many points of the open strip, no more than the multiplicity of its
class at the point. -/
theorem finite_and_ncard_preimage_le_of_local_factor {p : S}
    (hpa : ∀ k, p ∉ a k) (hpb : ∀ k, p ∉ b k)
    {φ : WhitneyClass (torus a) (torus b) x y} {n : ℤ}
    (hn : HasClassMultiplicity SymmetricProductSpace.mk a b p φ n)
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (hwd : IsWhitneyDisk (torus a) (torus b) x y u) (hcls : Quot.mk _ ⟨u, hwd⟩ = φ)
    (hfac : ∀ G : ℂ → Fin (d + 1) → ℂ, ContinuousOn G (closedBall 0 1) →
      (∀ z ∈ closedBall (0 : ℂ) 1, ∀ t, SymmetricProductSpace.mk t = diskExtension u z →
        ∃ c : ℂ, c ≠ 0 ∧ G z = c • DivisorLift.coordVec p t) →
      ∀ z ∈ ball (0 : ℂ) 1, G z 0 = 0 → p ∈ SymmetricProductSpace.points (diskExtension u z) →
        ∃ h c : ℂ → ℂ, AnalyticAt ℂ h z ∧ h z = 0 ∧ ContinuousAt c z ∧ c z ≠ 0 ∧
          ∀ᶠ w in 𝓝 z, G w 0 = h w * c w) :
    {z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) |
        p ∈ SymmetricProductSpace.points (stripForm u z)}.Finite ∧
      ({z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) |
        p ∈ SymmetricProductSpace.points (stripForm u z)}.ncard : ℤ) ≤ n := by
  obtain ⟨G, hG, hGl, hwind⟩ :=
    (CLS.hasClassMultiplicity_iff_exists_hasWinding hpa hpb hwd).1 (hcls ▸ hn)
  have hbd : ∀ ζ : closedBall (0 : ℂ) 1, ‖(ζ : ℂ)‖ = 1 →
      u ζ ∉ SymmetricProductSpace.mk '' {t | ∃ l, t l = p} := by
    rintro ζ hζ ⟨t, ⟨l, hl⟩, ht⟩
    rcases le_total 0 (ζ : ℂ).re with hre | hre
    · obtain ⟨t', ht', htt'⟩ := hwd.2.2.1 ζ hζ hre
      obtain ⟨σ, rfl⟩ := (SymmetricProductSpace.mk_eq_mk_iff t' t).1 (htt'.trans ht.symm)
      exact hpa (σ l) (hl ▸ ht' (σ l))
    · obtain ⟨t', ht', htt'⟩ := hwd.2.2.2 ζ hζ hre
      obtain ⟨σ, rfl⟩ := (SymmetricProductSpace.mk_eq_mk_iff t' t).1 (htt'.trans ht.symm)
      exact hpb (σ l) (hl ▸ ht' (σ l))
  obtain ⟨hfin, hcard⟩ :=
    Polygon.finite_and_ncard_le_of_local_factor hbd hG hGl (hfac G hG hGl) hwind
  set A := {z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) |
    p ∈ SymmetricProductSpace.points (stripForm u z)}
  set F : ℝ × ℝ → ℂ := stripMap ∘ Complex.equivRealProdCLM.symm
  have hre : ∀ z ∈ A, (Complex.equivRealProdCLM.symm z).re ∈ Ioo (0 : ℝ) 1 := fun z hz => by
    rw [StripDisc.re_equivRealProdCLM_symm]
    exact hz.1.1
  have hmaps : MapsTo F A
      {z ∈ ball (0 : ℂ) 1 | p ∈ SymmetricProductSpace.points (diskExtension u z)} :=
    fun z hz => ⟨StripDisc.stripMap_mem_ball (hre z hz), by
      have := hz.2
      rw [StripDisc.stripForm_eq] at this
      exact this⟩
  have hinj : InjOn F A := fun z hz z' hz' h => by
    refine Complex.equivRealProdCLM.symm.injective ?_
    rw [← stripInv_stripMap (Ioo_subset_Icc_self (hre z hz)),
      ← stripInv_stripMap (Ioo_subset_Icc_self (hre z' hz'))]
    exact congrArg stripInv h
  exact ⟨Set.Finite.of_finite_image (hfin.subset hmaps.image_subset) hinj,
    le_trans (by exact_mod_cast ncard_le_ncard_of_injOn F hmaps hinj hfin) hcard⟩

/-- **The number of points on a divisor.**  A disc that is holomorphic near the divisor of a
point off the curves meets it at finitely many points of the open strip, no more than the
multiplicity of its class at the point. -/
theorem finite_and_ncard_preimage_le (hV : IsOpen V) {p : S}
    (hpa : ∀ k, p ∉ a k) (hpb : ∀ k, p ∉ b k)
    (hpV : ∀ t : Fin d → S, (∃ j, t j = p) → SymmetricProductSpace.mk t ∈ V)
    {φ : WhitneyClass (torus a) (torus b) x y} {n : ℤ}
    (hn : HasClassMultiplicity SymmetricProductSpace.mk a b p φ n)
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (hwd : IsWhitneyDisk (torus a) (torus b) x y u) (hcls : Quot.mk _ ⟨u, hwd⟩ = φ)
    (hhol : IsHolomorphicIn V u) :
    {z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) |
        p ∈ SymmetricProductSpace.points (stripForm u z)}.Finite ∧
      ({z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) |
        p ∈ SymmetricProductSpace.points (stripForm u z)}.ncard : ℤ) ≤ n :=
  finite_and_ncard_preimage_le_of_local_factor hpa hpb hn hwd hcls fun G hG hGl z hz h hp => by
    obtain ⟨t, ht⟩ := SymmetricProductSpace.mk_surjective (diskExtension u z)
    exact Polygon.exists_analytic_factor
      (J := fun _ _ => Complex.I • ContinuousLinearMap.id ℝ (Fin d → ℂ)) hV (fun _ _ _ _ _ => rfl)
      hhol.contMDiffOn hhol.equation hG hGl hz h
      (ht ▸ hpV t (SymmetricProductSpace.mem_points_mk.1 (ht ▸ hp)))

end FloerAnalysis.Bubble
