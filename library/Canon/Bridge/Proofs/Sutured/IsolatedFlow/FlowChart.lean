/-
Charts with vertical orbits at the crossings of two curves on a hypersurface across a field.
-/
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.FunctionChart
import Canon.Manifold.Orientation
import Canon.Other.Proofs.Lemmas.Manifold.MorseDynamics.ChartCurve
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Equivariant

/-!
# Charts with vertical orbits

A chart whose first coordinate vanishes on a hypersurface across a field gives, at every point of
the orbit through its centre, a chart in which the orbits are vertical and whose first two
coordinates are the last two of the first chart at the point where the orbit crossed the
hypersurface.  So where two curves on the hypersurface cross transversally, the sets swept out by
them are, at every point of the orbit, two coordinate planes of a positive chart with vertical
orbits.

## Main results

* `Canon.Sutured.exists_flowChart`
* `Canon.Sutured.exists_positive_flip`
* `Canon.Sutured.exists_crossingChart`
-/

noncomputable section

open Set Filter Function Topology Module
open scoped Manifold ContDiff

namespace Canon.Sutured

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {Z : N → EuclideanSpace ℝ (Fin 3)} {ψ : ℝ → N → N}

/-- The orbit of a flow read in a chart has the differential of the field as velocity. -/
theorem hasDerivAt_chart_orbit (hψ : IsFlowOf ψ Z)
    {c : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin 3))}
    (hc : c ∈ IsManifold.maximalAtlas (𝓡 3) ∞ N) {x : N} {t : ℝ} (ht : ψ t x ∈ c.source) :
    HasDerivAt (fun r => c (ψ r x)) (mfderiv (𝓡 3) (𝓡 3) c (ψ t x) (Z (ψ t x))) t := by
  have h := ((MorseDynamics.mdifferentiable_chart hc).mdifferentiableAt ht).hasMFDerivAt.comp t
    (hψ.isIntegralCurve x t)
  rw [hasMFDerivAt_iff_hasFDerivAt] at h
  let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    mfderiv (𝓡 3) (𝓡 3) c (ψ t x)
  have h1 : HasFDerivAt (fun r => c (ψ r x))
      (L.comp ((1 : ℝ →L[ℝ] ℝ).smulRight (Z (ψ t x)))) t := h
  exact (by simpa using h1.hasDerivAt : HasDerivAt (fun r => c (ψ r x)) (L (Z (ψ t x))) t)

/-- If an orbit read in a chart moves at unit speed up the last axis, the field is vertical
there. -/
theorem mfderiv_field_eq_single (hψ : IsFlowOf ψ Z)
    {c : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin 3))}
    (hc : c ∈ IsManifold.maximalAtlas (𝓡 3) ∞ N) {y : N} (hy : y ∈ c.source)
    (h : ∀ᶠ r in 𝓝 (0 : ℝ), c (ψ r y) = c y + r • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) :
    mfderiv (𝓡 3) (𝓡 3) c y (Z y) = EuclideanSpace.single 2 (1 : ℝ) := by
  have h1 := hasDerivAt_chart_orbit hψ hc (x := y) (t := 0) (by rwa [hψ.map_zero])
  have h2 : HasDerivAt (fun r : ℝ => c y + r • EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
      (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)))
      |>.const_add (c y)
  have h3 := h1.unique (h2.congr_of_eventuallyEq h)
  rwa [hψ.map_zero] at h3

/-- **A chart with vertical orbits.**  At every point of the orbit through the centre of a chart
whose first coordinate has non-zero rate there, a chart has vertical orbits and, as first two
coordinates, the third and the second coordinate of the first chart where the orbit has first
coordinate zero; its last coordinate is the time since then. -/
theorem exists_flowChart (hψ : IsFlowOf ψ Z)
    {c : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin 3))}
    (hc : c ∈ IsManifold.maximalAtlas (𝓡 3) ∞ N) {x : N} (hx : x ∈ c.source) (hx0 : c x = 0)
    (hZ : (show EuclideanSpace ℝ (Fin 3) from mfderiv (𝓡 3) (𝓡 3) c x (Z x)) 0 ≠ 0) (t₀ : ℝ) :
    ∃ e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ N, ψ t₀ x ∈ e.source ∧ e (ψ t₀ x) = 0 ∧
      (∀ y ∈ e.source, mfderiv (𝓡 3) (𝓡 3) e y (Z y) = EuclideanSpace.single 2 (1 : ℝ)) ∧
      ∀ y ∈ e.source, ∃ z ∈ c.source, c z 0 = 0 ∧ ψ (t₀ + e y 2) z = y ∧
        e y 0 = c z 2 ∧ e y 1 = c z 1 := by
  let π : Fin 3 → E3 →L[ℝ] ℝ := fun k => EuclideanSpace.proj k
  let A : E3 →L[ℝ] E3 := (π 1).smulRight (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) +
    (π 0).smulRight (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
  have hA : ∀ p : E3, A p 0 = 0 ∧ A p 1 = p 1 ∧ A p 2 = p 0 := fun p => by simp [A, π]
  set G : E3 → N := fun p => ψ (p 2) (c.symm (A p)) with hG
  set W : Set E3 := A ⁻¹' c.target with hW
  have hWo : IsOpen W := c.open_target.preimage A.continuous
  have hGs : ContMDiffOn (𝓡 3) (𝓡 3) ∞ G W :=
    hψ.contMDiff.comp_contMDiffOn ((π 2).contDiff.contMDiff.contMDiffOn.prodMk
      ((contMDiffOn_symm_of_mem_maximalAtlas hc).comp A.contDiff.contMDiff.contMDiffOn
        fun p hp => hp))
  have hG0 : G 0 = x := by
    show ψ ((0 : E3) 2) (c.symm (A 0)) = x
    have h1 : c.symm 0 = x := by rw [← hx0, c.left_inv hx]
    rw [map_zero, h1]
    simpa using hψ.map_zero x
  set V : Set E3 := W ∩ G ⁻¹' c.source with hV
  have hVo : IsOpen V := hGs.continuousOn.isOpen_inter_preimage hWo c.open_source
  have h0V : (0 : E3) ∈ V := ⟨by show A 0 ∈ c.target; rw [map_zero, ← hx0]; exact c.map_source hx,
    by show G 0 ∈ c.source; rw [hG0]; exact hx⟩
  set M : E3 → E3 := fun p => c (G p) with hM
  have hMs : ContDiffOn ℝ ∞ M V := contMDiffOn_iff_contDiffOn.1
    ((contMDiffOn_of_mem_maximalAtlas hc).comp (hGs.mono inter_subset_left) fun p hp => hp.2)
  have hd : HasFDerivAt M (fderiv ℝ M 0) 0 :=
    ((hMs.differentiableOn (by simp)).differentiableAt (hVo.mem_nhds h0V)).hasFDerivAt
  set v : E3 := mfderiv (𝓡 3) (𝓡 3) c x (Z x) with hv
  -- along the plane the map is linear, along the axis it follows the orbit
  have hplane : ∀ w : E3, w 2 = 0 → fderiv ℝ M 0 w = A w := fun w hw => by
    have h1 := hd.comp_hasDerivAt_of_eq (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).smul_const w) (by simp)
    have h2 : HasDerivAt (fun r : ℝ => A (r • w)) (A w) 0 := by
      simpa [Function.comp_def] using
        A.hasFDerivAt.comp_hasDerivAt (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).smul_const w)
    have h1' : HasDerivAt (fun r : ℝ => M (r • w)) (fderiv ℝ M 0 w) 0 := by
      simpa [Function.comp_def] using h1
    refine h1'.unique (h2.congr_of_eventuallyEq ?_)
    have ht : ∀ᶠ r : ℝ in 𝓝 0, r • w ∈ W :=
      ((continuous_id.smul continuous_const).continuousAt).eventually_mem
        (hWo.mem_nhds (by simpa using h0V.1))
    filter_upwards [ht] with r hr
    show c (ψ ((r • w) 2) (c.symm (A (r • w)))) = A (r • w)
    rw [show (r • w) 2 = 0 by simp [hw], hψ.map_zero, c.right_inv hr]
  have haxis : fderiv ℝ M 0 (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) = v := by
    set w : E3 := EuclideanSpace.single (2 : Fin 3) (1 : ℝ)
    have h1 := hd.comp_hasDerivAt_of_eq (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).smul_const w) (by simp)
    have h2 := hasDerivAt_chart_orbit hψ hc (x := x) (t := 0) (by rwa [hψ.map_zero])
    rw [hψ.map_zero] at h2
    have h1' : HasDerivAt (fun r : ℝ => M (r • w)) (fderiv ℝ M 0 w) 0 := by
      simpa [Function.comp_def] using h1
    refine h1'.unique (h2.congr_of_eventuallyEq ?_)
    refine Eventually.of_forall fun r => ?_
    have hAw : A (r • w) = 0 := PiLp.ext fun k => by fin_cases k <;> simp [A, π, w]
    show c (ψ ((r • w) 2) (c.symm (A (r • w)))) = c (ψ r x)
    rw [hAw, ← hx0, c.left_inv hx]
    simp [w]
  have hb : Bijective (fderiv ℝ M 0) := by
    have hinj : Injective (fderiv ℝ M 0) := by
      refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
      set w' : E3 := w - w 2 • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) with hw'
      have h1 : fderiv ℝ M 0 w = A w' + w 2 • v := by
        rw [← hplane w' (by simp [w']), ← haxis, ← map_smul, ← map_add, sub_add_cancel]
      rw [hw] at h1
      obtain ⟨hw0, hw1⟩ : w' 0 = w 0 ∧ w' 1 = w 1 := by simp [w']
      have e : ∀ k, A w' k + w 2 * v k = 0 := fun k => by
        simpa using (congrArg (fun u : E3 => u k) h1).symm
      have h20 : w 2 = 0 := by
        have e0 := e 0
        rw [(hA w').1, zero_add] at e0
        exact (mul_eq_zero.1 e0).resolve_right hZ
      have e1 := e 1
      have e2 := e 2
      rw [(hA w').2.1, h20, zero_mul, add_zero, hw1] at e1
      rw [(hA w').2.2, h20, zero_mul, add_zero, hw0] at e2
      ext k
      fin_cases k <;> simp [e1, e2, h20]
    exact ⟨hinj, (LinearMap.injective_iff_surjective
      (f := (fderiv ℝ M 0).toLinearMap)).1 hinj⟩
  obtain ⟨d, h0d, hdV, hdM, hd1, hd2⟩ :=
    Manifold.exists_openPartialHomeomorph_of_bijective_fderiv (J := 𝓘(ℝ, E3)) hVo h0V
      hMs.contMDiffOn hb
  have hdV' : ∀ p ∈ d.source, p ∈ V := fun p hp => (hdV hp).1
  set T := hψ.timeDiffeo (-t₀)
  have hT : ∀ y, T y = ψ (-t₀) y := fun y => rfl
  set K := c.trans d.symm with hK
  set e := T.toHomeomorph.toOpenPartialHomeomorph.trans K with he
  have hsrc : ∀ y ∈ e.source, ψ (-t₀) y ∈ c.source ∧ c (ψ (-t₀) y) ∈ d.target := fun y hy =>
    hy.2
  have hat : e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ N := by
    refine e.mem_maximalAtlas_of_contMDiffOn ?_ ?_
    · exact hd2.comp ((contMDiffOn_of_mem_maximalAtlas hc).comp
        (hψ.contMDiff_time (-t₀)).contMDiffOn fun y hy => (hsrc y hy).1) fun y hy => (hsrc y hy).2
    · exact T.symm.contMDiff.comp_contMDiffOn (((contMDiffOn_symm_of_mem_maximalAtlas hc).comp
        (hd1.mono (s := d.source) (t := K.target) fun p hp => hp.1)
        fun p hp => hp.2).mono fun p hp => hp.1)
  have hval : ∀ y ∈ e.source, d.symm (c (ψ (-t₀) y)) ∈ d.source ∧
      G (d.symm (c (ψ (-t₀) y))) = ψ (-t₀) y := fun y hy => by
    obtain ⟨h1, h2⟩ := hsrc y hy
    have h3 := d.map_target h2
    refine ⟨h3, c.injOn (hdV' _ h3).2 h1 ?_⟩
    exact (hdM _ h3).symm.trans (d.right_inv h2)
  have hev : ∀ y, e y = d.symm (c (ψ (-t₀) y)) := fun y => rfl
  have hback : ψ (-t₀) (ψ t₀ x) = x := by rw [← hψ.map_add, neg_add_cancel, hψ.map_zero]
  have hdx : d 0 = c x := by rw [hdM 0 h0d]; exact congrArg c hG0
  refine ⟨e, hat, ⟨trivial, ?_, ?_⟩, ?_, fun y hy => ?_, fun y hy => ?_⟩
  · show ψ (-t₀) (ψ t₀ x) ∈ c.source
    rw [hback]; exact hx
  · show c (ψ (-t₀) (ψ t₀ x)) ∈ d.target
    rw [hback, ← hdx]; exact d.map_source h0d
  · rw [hev, hback, ← hdx, d.left_inv h0d]
  · refine mfderiv_field_eq_single hψ hat hy ?_
    obtain ⟨hp, hGp⟩ := hval y hy
    set p := d.symm (c (ψ (-t₀) y))
    have ht : ∀ᶠ r : ℝ in 𝓝 0, p + r • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) ∈ d.source :=
      ((continuous_const.add (continuous_id.smul continuous_const)).continuousAt).eventually_mem
        (d.open_source.mem_nhds (by simpa using hp))
    filter_upwards [ht] with r hr
    set q := p + r • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) with hq
    have hAq : A q = A p := PiLp.ext fun k => by fin_cases k <;> simp [A, π, q]
    have hGq : G q = ψ (-t₀) (ψ r y) := by
      show ψ (q 2) (c.symm (A q)) = _
      rw [hAq, ← hψ.map_add, show -t₀ + r = r + -t₀ from add_comm _ _, hψ.map_add, ← hGp]
      show _ = ψ r (ψ (p 2) (c.symm (A p)))
      rw [← hψ.map_add, show q 2 = r + p 2 by simp [q, add_comm]]
    rw [hev, ← hGq]
    refine (congrArg d.symm (hdM q hr).symm).trans ?_
    rw [d.left_inv hr]
    rfl
  · obtain ⟨hp, hGp⟩ := hval y hy
    set p := d.symm (c (ψ (-t₀) y)) with hpdef
    have hAp : A p ∈ c.target := (hdV' p hp).1
    refine ⟨c.symm (A p), c.map_target hAp, by rw [c.right_inv hAp]; exact (hA p).1, ?_,
      by rw [c.right_inv hAp, (hA p).2.2, hev], by rw [c.right_inv hAp, (hA p).2.1, hev]⟩
    rw [hev, ← hpdef, hψ.map_add]
    show ψ t₀ (G p) = y
    rw [hGp, ← hψ.map_add, add_neg_cancel, hψ.map_zero]

/-- A chart or its reflection in the first coordinate is positive at a point. -/
theorem exists_positive_flip (o : Manifold.Orientation (𝓡 3) N)
    {e : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin 3))}
    (he : e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ N) {p : N} (hp : p ∈ e.source) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∃ e' ∈ IsManifold.maximalAtlas (𝓡 3) ∞ N, e'.source = e.source ∧
      (∀ q, e' q 0 = σ * e q 0 ∧ e' q 1 = e q 1 ∧ e' q 2 = e q 2) ∧
      (∀ q ∈ e.source, ∀ w, mfderiv (𝓡 3) (𝓡 3) e q w = EuclideanSpace.single 2 (1 : ℝ) →
        mfderiv (𝓡 3) (𝓡 3) e' q w = EuclideanSpace.single 2 (1 : ℝ)) ∧
      ∃ b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ (TangentSpace (𝓡 3) p),
        (∀ k, mfderiv (𝓡 3) (𝓡 3) e' p (b k) =
          EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin k) (1 : ℝ)) ∧
        b.orientation = o.toFun p := by
  let ε := finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3))
  let D : E3 ≃L[ℝ] E3 := ContinuousLinearEquiv.ofBijective
    (mfderiv (𝓡 3) (𝓡 3) e p : E3 →L[ℝ] E3)
    (LinearMap.ker_eq_bot.2 ((MorseDynamics.mdifferentiable_chart he).mfderiv_bijective hp).1)
    (LinearMap.range_eq_top.2 ((MorseDynamics.mdifferentiable_chart he).mfderiv_bijective hp).2)
  let b₀ : Basis (Fin (finrank ℝ E3)) ℝ (TangentSpace (𝓡 3) p) :=
    ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.map D.symm.toLinearEquiv).reindex ε.symm
  have hb₀ : ∀ k, mfderiv (𝓡 3) (𝓡 3) e p (b₀ k) =
      EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin k) (1 : ℝ) := fun k => by
    have h1 : (show E3 from b₀ k) =
        D.symm (EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin k) (1 : ℝ)) := by
      show (((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.map D.symm.toLinearEquiv).reindex
        ε.symm) k = _
      rw [Basis.reindex_apply, Basis.map_apply]
      simp [ε]
    show D (show E3 from b₀ k) = _
    rw [h1, D.apply_symm_apply]
  rcases Basis.orientation_eq_or_eq_neg b₀ (o.toFun p) with h | h
  · exact ⟨1, Or.inl rfl, e, he, rfl, fun q => ⟨(one_mul _).symm, rfl, rfl⟩,
      fun q _ w hw => hw, b₀, hb₀, h.symm⟩
  let a : E3 →ₗ[ℝ] E3 := LinearMap.id -
    (2 : ℝ) • ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) : E3 →L[ℝ] ℝ) : E3 →ₗ[ℝ] ℝ).smulRight
      (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
  have ha : ∀ u, a u 0 = -u 0 ∧ a u 1 = u 1 ∧ a u 2 = u 2 := fun u => by
    simp [a]; ring
  have haa : ∀ u, a (a u) = u := fun u => PiLp.ext fun k => by
    fin_cases k <;> simp [(ha (a u)).1, (ha (a u)).2.1, (ha (a u)).2.2, (ha u).1, (ha u).2.1,
      (ha u).2.2]
  let L : E3 ≃L[ℝ] E3 := (LinearEquiv.ofLinearMap a a (LinearMap.ext haa)
    (LinearMap.ext haa)).toContinuousLinearEquiv
  have hL : ∀ u, L u = a u := fun u => rfl
  let e' := e.transHomeomorph L.toHomeomorph
  have he' : e' ∈ IsManifold.maximalAtlas (𝓡 3) ∞ N := by
    refine e'.mem_maximalAtlas_of_contMDiffOn ?_ ?_
    · exact L.contDiff.contMDiff.comp_contMDiffOn (contMDiffOn_of_mem_maximalAtlas he)
    · exact (contMDiffOn_symm_of_mem_maximalAtlas he).comp L.symm.contDiff.contMDiff.contMDiffOn
        fun _ hu => hu
  have hd : ∀ q ∈ e.source, ∀ w, mfderiv (𝓡 3) (𝓡 3) e' q w =
      L (mfderiv (𝓡 3) (𝓡 3) e q w) := fun q hq w => by
    have h1 : mfderiv (𝓡 3) (𝓡 3) (L ∘ e) q w =
        mfderiv (𝓡 3) (𝓡 3) L (e q) (mfderiv (𝓡 3) (𝓡 3) e q w) :=
      mfderiv_comp_apply q L.differentiableAt.mdifferentiableAt
        ((MorseDynamics.mdifferentiable_chart he).mdifferentiableAt hq) w
    rw [mfderiv_eq_fderiv (f := L), L.fderiv] at h1
    exact h1
  refine ⟨-1, Or.inr rfl, e', he', rfl,
    fun q => ⟨(ha (e q)).1.trans (neg_one_mul _).symm, (ha (e q)).2.1, (ha (e q)).2.2⟩,
    fun q hq w hw => ?_, b₀.unitsSMul (Function.update 1 (ε.symm 0) (-1)), fun k => ?_, ?_⟩
  · rw [hd q hq, hw, hL]
    exact PiLp.ext fun l => by
      fin_cases l <;> simp [(ha _).1, (ha _).2.1, (ha _).2.2]
  · rw [hd p hp, Basis.unitsSMul_apply, Units.smul_def]
    let w : E3 := b₀ k
    show L (D (((Function.update (1 : Fin (finrank ℝ E3) → ℝˣ) (ε.symm 0) (-1) k : ℝˣ) : ℝ) • w))
      = _
    rw [map_smul, show D w = _ from hb₀ k, map_smul, hL]
    obtain ⟨k, rfl⟩ := ε.symm.surjective k
    ext l
    fin_cases k <;> fin_cases l <;> simp [ε, (ha _).1, (ha _).2.1, (ha _).2.2]
  · rw [Basis.orientation_neg_single, h]

/-- **A crossing.**  Two curves on a hypersurface across a field, given as zero sets of functions
there, cross transversally.  Then at every point of the orbit through the crossing a positive
chart has vertical orbits and the sets swept out by the two curves as two coordinate planes. -/
theorem exists_crossingChart (hψ : IsFlowOf ψ Z) (o : Manifold.Orientation (𝓡 3) N)
    {h₀ g g' : N → ℝ} {x : N} {c : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin 3))}
    (hc : c ∈ IsManifold.maximalAtlas (𝓡 3) ∞ N) (hxc : x ∈ c.source) (hcx : c x = 0) 
    (hc0 : ∀ z ∈ c.source, c z 0 = h₀ z ∧ c z 1 = g z ∧ c z 2 = g' z)
    (hZ : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h₀ x (Z x) ≠ 0) (t₀ : ℝ) :
    ∃ e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ N, ψ t₀ x ∈ e.source ∧ e (ψ t₀ x) = 0 ∧
      (∃ b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ
          (TangentSpace (𝓡 3) (ψ t₀ x)),
        (∀ k, mfderiv (𝓡 3) (𝓡 3) e (ψ t₀ x) (b k) =
          EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin k) (1 : ℝ)) ∧
        b.orientation = o.toFun (ψ t₀ x)) ∧
      (∀ y ∈ e.source, mfderiv (𝓡 3) (𝓡 3) e y (Z y) = EuclideanSpace.single 2 (1 : ℝ)) ∧
      ∀ y ∈ e.source, ∃ z ∈ c.source, h₀ z = 0 ∧ ψ (t₀ + e y 2) z = y ∧
        (e y 1 = 0 ↔ g z = 0) ∧ (e y 0 = 0 ↔ g' z = 0) := by
  have hrate : (show EuclideanSpace ℝ (Fin 3) from mfderiv (𝓡 3) (𝓡 3) c x (Z x)) 0 ≠ 0 := by
    have hcd : MDifferentiableAt (𝓡 3) (𝓡 3) c x :=
      (MorseDynamics.mdifferentiable_chart hc).mdifferentiableAt hxc
    let π : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj 0
    have h1 := mfderiv_comp_apply (I'' := 𝓘(ℝ, ℝ)) x π.differentiableAt.mdifferentiableAt hcd (Z x)
    have h2 : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (π ∘ c) x = mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h₀ x :=
      Filter.EventuallyEq.mfderiv_eq (Filter.eventuallyEq_of_mem (c.open_source.mem_nhds hxc)
        fun z hz => (hc0 z hz).1)
    rw [h2, mfderiv_eq_fderiv (f := π), π.fderiv] at h1
    exact fun h0 => hZ (h1.trans h0)
  obtain ⟨e, he, hxe, hex, hvert, hread⟩ := exists_flowChart hψ hc hxc hcx hrate t₀
  obtain ⟨σ, hσ, e', he', hsrc, hcoord, hd, hb⟩ := exists_positive_flip o he hxe
  refine ⟨e', he', hsrc.symm ▸ hxe, ?_, hb, fun y hy => ?_, fun y hy => ?_⟩
  · ext k
    fin_cases k <;> simp [(hcoord _).1, (hcoord _).2.1, (hcoord _).2.2, hex]
  · rw [hsrc] at hy
    exact hd y hy _ (hvert y hy)
  · rw [hsrc] at hy
    obtain ⟨z, hz, hz0, hzy, h0, h1⟩ := hread y hy
    refine ⟨z, hz, by rwa [← (hc0 z hz).1], by rwa [(hcoord y).2.2], ?_, ?_⟩
    · rw [(hcoord y).2.1, h1, (hc0 z hz).2.1]
    · rw [(hcoord y).1, h0, (hc0 z hz).2.2]
      rcases hσ with rfl | rfl <;> simp

end Canon.Sutured

end
