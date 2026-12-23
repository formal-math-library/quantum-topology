/-
Discs at zeros near their points, and where two of them cross.
-/
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.FlowChart
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Reverse
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Trace

/-!
# Transversality of discs at zeros

When no orbit inside the side runs into a zero with one falling direction, near each of its points
the disc out of it is the zero set of a function with nonzero differential that is constant along
the orbits, and meets no other disc out of a zero.  So two discs of different kinds cross
transversally along an orbit as soon as, on a hypersurface across the orbit, one lies in a
coordinate line of a chart and the other contains the second one; then at every point of the orbit
a positive chart has them as coordinate planes with vertical orbits.

## Main results

* `Canon.Sutured.IsEdgeFlow.exists_discFun`, `Canon.Sutured.IsEdgeFlow.exists_discFun_stable`
* `Canon.Sutured.IsEdgeFlow.exists_transverse_chart`
-/

noncomputable section

open Set Filter Function Topology Module
open scoped Manifold ContDiff

namespace Canon.Sutured

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {N : Type} [TopologicalSpace N] [T2Space N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {h s : N → ℝ} {X : N → EuclideanSpace ℝ (Fin 3)} {φ : ℝ → N → N}
  {p q : N}

namespace IsEdgeFlow

omit [T2Space N] in
/-- A segment of an orbit in the open side stays there for nearby points. -/
theorem eventually_orbit_pos (hE : IsEdgeFlow h s X φ) {I : Set ℝ} {x : N} (hI : IsCompact I)
    (hpos : ∀ u ∈ I, 0 < h (φ u x)) : ∀ᶠ y in 𝓝 x, ∀ u ∈ I, 0 < h (φ u y) :=
  hI.eventually_forall_of_forall_eventually fun u hu =>
    (hE.side.contMDiff.continuous.comp (hE.isFlow.continuous.comp
      (continuous_snd.prodMk continuous_fst))).continuousAt.eventually
        (Ioi_mem_nhds (hpos u hu))

/-- **A disc out of a zero near its points.**  It is the zero set of a function constant along the
orbits, with nonzero differential, and no other disc out of a zero comes close. -/
theorem exists_discFun (hE : IsEdgeFlow h s X φ) (hp : 0 < h p) (hp1 : IsLinearZero X p 1)
    (hno : ∀ w, w ≠ p → (∀ t, 0 < h (φ t w)) → ¬ Tendsto (fun t => φ t w) atTop (𝓝 p))
    {x : N} (hx : x ∈ unstableIn h X p) :
    ∃ (U : Set N) (g : N → ℝ), IsOpen U ∧ x ∈ U ∧ g x = 0 ∧
      ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ g U ∧ mfderiv (𝓡 3) 𝓘(ℝ, ℝ) g x ≠ 0 ∧
      rateAlong X g x = 0 ∧ ∀ y ∈ U, (y ∈ unstableIn h X p ↔ g y = 0) ∧
        ∀ r, y ∈ unstableIn h X r → r = p := by
  have hX := hE.contMDiff_field
  obtain ⟨hpos, hlim⟩ := (mem_unstableIn_iff hX hE.isFlow).1 hx
  obtain ⟨t₀, ht₀, V, g, hV, hxV, hgx, hgs, hgne, hXg, hval⟩ :=
    hE.exists_backwardFun hp hp1 hno hlim
  obtain ⟨W, hWsub, hW, hxW⟩ := mem_nhds_iff.1
    (hE.eventually_orbit_pos isCompact_Icc fun u (hu : u ∈ Icc t₀ 0) => hpos u hu.2)
  refine ⟨V ∩ W, g, hV.inter hW, ⟨hxV, hxW⟩, hgx, hgs.mono inter_subset_left, hgne, hXg,
    fun y hy => ?_⟩
  have hout : g y ≠ 0 → ∀ r, y ∉ unstableIn h X r := fun h0 r hr => by
    obtain ⟨u, hu, hneg⟩ := (hval y hy.1).1 h0
    exact (((mem_unstableIn_iff hX hE.isFlow).1 hr).1 u (hu.trans ht₀.le)).not_gt hneg
  have hon : g y = 0 → y ∈ unstableIn h X p := fun h0 => by
    obtain ⟨hfar, hl⟩ := (hval y hy.1).2 h0
    refine (mem_unstableIn_iff hX hE.isFlow).2 ⟨fun u hu => ?_, hl⟩
    rcases le_total u t₀ with h' | h'
    · exact hfar u h'
    · exact hWsub hy.2 u ⟨h', hu⟩
  refine ⟨⟨fun hu => by_contra fun h0 => hout h0 p hu, hon⟩, fun r hr => ?_⟩
  by_cases h0 : g y = 0
  · exact tendsto_nhds_unique ((mem_unstableIn_iff hX hE.isFlow).1 hr).2 ((hval y hy.1).2 h0).2
  · exact absurd hr (hout h0 r)

/-- **A disc into a zero near its points.**  It is the zero set of a function constant along the
orbits, with nonzero differential, and no other disc into a zero comes close. -/
theorem exists_discFun_stable (hE : IsEdgeFlow h s X φ) (hq : 0 < h q) (hq2 : IsLinearZero X q 2)
    (hno : ∀ w, w ≠ q → (∀ t, 0 < h (φ t w)) → ¬ Tendsto (fun t => φ t w) atBot (𝓝 q))
    {x : N} (hx : x ∈ stableIn h X q) :
    ∃ (U : Set N) (g : N → ℝ), IsOpen U ∧ x ∈ U ∧ g x = 0 ∧
      ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ g U ∧ mfderiv (𝓡 3) 𝓘(ℝ, ℝ) g x ≠ 0 ∧
      rateAlong X g x = 0 ∧ ∀ y ∈ U, (y ∈ stableIn h X q ↔ g y = 0) ∧
        ∀ r, y ∈ stableIn h X r → r = q := by
  obtain ⟨U, g, hU, hxU, hgx, hgs, hgne, hXg, hval⟩ :=
    hE.reverse.exists_discFun hq hq2.neg (fun w hw hin hl => hno w hw
      (fun t => by simpa using hin (-t))
      ((hl.comp tendsto_neg_atBot_atTop).congr fun t => by simp))
      (x := x) (by rwa [unstableIn_neg])
  refine ⟨U, g, hU, hxU, hgx, hgs, hgne, ?_, fun y hy => ?_⟩
  · let L : E3 →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) g x
    have h1 : L (-(X x)) = 0 := hXg
    rwa [map_neg, neg_eq_zero] at h1
  · have h1 := hval y hy
    simp only [unstableIn_neg] at h1
    exact h1

/-- A continuously differentiable function whose zeros on a plane lie on one of its lines has
that line for its zero set to first order. -/
theorem fderiv_apply_ne_zero_of_zero_subset {G : E3 → ℝ} {D : E3 →L[ℝ] ℝ}
    (hG : HasFDerivAt G D 0) (hcont : ∀ᶠ p in 𝓝 (0 : E3), ContinuousAt G p) (hG0 : G 0 = 0)
    (hzero : ∀ᶠ p in 𝓝 (0 : E3), p 0 = 0 → G p = 0 → p 1 = 0)
    (hD : D (EuclideanSpace.single 1 1) ≠ 0 ∨ D (EuclideanSpace.single 2 1) ≠ 0) :
    D (EuclideanSpace.single 1 1) ≠ 0 := by
  by_contra h1
  have h2 := hD.resolve_left fun h => h h1
  set b : E3 := EuclideanSpace.single 2 1
  set a : E3 := EuclideanSpace.single 1 1
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.1 (hzero.and hcont)
  have hin : ∀ δ σ : ℝ, |δ| + |σ| < ρ → dist (δ • a + σ • b) 0 < ρ := fun δ σ hlt => by
    rw [dist_zero_right]
    refine (norm_add_le _ _).trans_lt ?_
    simpa [a, b, norm_smul] using hlt
  have hline : HasDerivAt (fun σ : ℝ => G (σ • b)) (D b) 0 :=
    hG.comp_hasDerivAt_of_eq (0 : ℝ) (by simpa using (hasDerivAt_id (0 : ℝ)).smul_const b) (by simp)
  -- the function changes sign along the second line
  obtain ⟨σ, hσ0, hσρ, hsign⟩ : ∃ σ > 0, σ < ρ / 2 ∧ G ((-σ) • b) * G (σ • b) < 0 := by
    have ht := hline.tendsto_slope_zero
    simp only [zero_add, zero_smul, hG0, sub_zero, smul_eq_mul] at ht
    have hev : ∀ᶠ σ in 𝓝[≠] (0 : ℝ), 0 < σ⁻¹ * G (σ • b) * D b :=
      (ht.mul_const (D b)).eventually (lt_mem_nhds (mul_self_pos.2 h2))
    obtain ⟨η, hη, hηp⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hev)
    set σ := min η ρ / 4 with hσdef
    have hσ : 0 < σ := by positivity
    have hσl : σ < η := by linarith [min_le_left η ρ]
    have hp := hηp (y := σ) (by simpa [abs_of_pos hσ] using hσl) hσ.ne'
    have hm := hηp (y := -σ) (by simpa [abs_of_pos hσ] using hσl) (neg_ne_zero.2 hσ.ne')
    refine ⟨σ, hσ, by linarith [min_le_right η ρ], ?_⟩
    have hp' : 0 < G (σ • b) * D b := by
      have h := mul_pos hσ hp
      rwa [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hσ.ne', one_mul] at h
    have hm' : G ((-σ) • b) * D b < 0 := by
      have h := mul_neg_of_neg_of_pos (neg_neg_of_pos hσ) hm
      rwa [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ (neg_ne_zero.2 hσ.ne'), one_mul] at h
    nlinarith [mul_neg_of_pos_of_neg hp' hm', mul_self_pos.2 h2]
  have hat : ∀ τ : ℝ, |τ| < ρ → ContinuousAt G (τ • b) := fun τ hτ =>
    (hball (show dist (τ • b) 0 < ρ by simpa using hin 0 τ (by simpa using hτ))).2
  have hev : ∀ᶠ δ in 𝓝 (0 : ℝ), G (δ • a + (-σ) • b) * G (δ • a + σ • b) < 0 ∧ |δ| < ρ / 2 := by
    have hc : ∀ τ : ℝ, |τ| < ρ → ContinuousAt (fun δ : ℝ => G (δ • a + τ • b)) 0 := fun τ hτ => by
      refine ContinuousAt.comp (g := G) ?_ (by fun_prop)
      simpa using hat τ hτ
    refine (((hc (-σ) (by rw [abs_neg, abs_of_pos hσ0]; linarith)).mul
      (hc σ (by rw [abs_of_pos hσ0]; linarith))).eventually (gt_mem_nhds ?_)).and
        (Metric.eventually_nhds_iff.2 ⟨ρ / 2, by positivity, fun δ hδ => by simpa using hδ⟩)
    simpa using hsign
  obtain ⟨δ, hne, hδ⟩ := (hev.filter_mono nhdsWithin_le_nhds |>.and
    (self_mem_nhdsWithin (s := ({0}ᶜ : Set ℝ)))).exists
  have hseg : ∀ τ ∈ Icc (-σ) σ, dist (δ • a + τ • b) 0 < ρ := fun τ hτ =>
    hin δ τ (by linarith [abs_le.2 hτ, hne.2])
  have hcont' : ContinuousOn (fun τ : ℝ => G (δ • a + τ • b)) (uIcc (-σ) σ) := fun τ hτ => by
    rw [uIcc_of_le (by linarith)] at hτ
    exact ((hball (hseg τ hτ)).2.comp (f := fun τ : ℝ => δ • a + τ • b)
      (by fun_prop)).continuousWithinAt
  have h0mem : (0 : ℝ) ∈ uIcc (G (δ • a + (-σ) • b)) (G (δ • a + σ • b)) := by
    rcases mul_neg_iff.1 hne.1 with ⟨hl, hr⟩ | ⟨hl, hr⟩
    · exact mem_uIcc.2 (Or.inr ⟨hr.le, hl.le⟩)
    · exact mem_uIcc.2 (Or.inl ⟨hl.le, hr.le⟩)
  obtain ⟨τ, hτ, hτ0⟩ := intermediate_value_uIcc hcont' h0mem
  rw [uIcc_of_le (by linarith)] at hτ
  refine hδ ?_
  simpa [a, b] using (hball (hseg τ hτ)).1 (by simp [a, b]) hτ0

/-- **Where two discs cross.**  On a hypersurface `f = 0` across an orbit the disc out of `p` lies
in the first line of a chart and the disc into `q` contains the second one.  Then at every point
that the orbit reaches inside the side a positive chart has vertical orbits and the two discs as
coordinate planes, and no other disc of either kind comes into it. -/
theorem exists_transverse_chart (hE : IsEdgeFlow h s X φ) (o : Manifold.Orientation (𝓡 3) N)
    (hp : 0 < h p) (hp1 : IsLinearZero X p 1)
    (hpno : ∀ w, w ≠ p → (∀ t, 0 < h (φ t w)) → ¬ Tendsto (fun t => φ t w) atTop (𝓝 p))
    (hq : 0 < h q) (hq2 : IsLinearZero X q 2)
    (hqno : ∀ w, w ≠ q → (∀ t, 0 < h (φ t w)) → ¬ Tendsto (fun t => φ t w) atBot (𝓝 q))
    {y : N} (hy : y ∈ unstableIn h X p ∩ stableIn h X q) {f : N → ℝ}
    (hf : rateAlong X f y ≠ 0)
    {c : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin 3))}
    (hc : c ∈ IsManifold.maximalAtlas (𝓡 3) ∞ N) (hyc : y ∈ c.source) (hcy : c y = 0)
    (hc0 : ∀ z ∈ c.source, c z 0 = f z)
    (hout : ∀ z ∈ c.source, f z = 0 → z ∈ unstableIn h X p → c z 1 = 0)
    (hline : ∀ z ∈ c.source, f z = 0 → c z 2 = 0 → z ∈ stableIn h X q)
    {t₀ : ℝ} (hseg : ∀ u ∈ uIcc 0 t₀, 0 < h (φ u y)) :
    ∃ e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ N, φ t₀ y ∈ e.source ∧ e (φ t₀ y) = 0 ∧
      (∃ b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ
          (TangentSpace (𝓡 3) (φ t₀ y)),
        (∀ k, mfderiv (𝓡 3) (𝓡 3) e (φ t₀ y) (b k) =
          EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin k) (1 : ℝ)) ∧
        b.orientation = o.toFun (φ t₀ y)) ∧
      (∀ x ∈ e.source, 0 < h x ∧
        mfderiv (𝓡 3) (𝓡 3) e x (X x) = EuclideanSpace.single 2 (1 : ℝ)) ∧
      ∀ x ∈ e.source, (x ∈ unstableIn h X p ↔ e x 1 = 0) ∧ (x ∈ stableIn h X q ↔ e x 0 = 0) ∧
        (∀ r, x ∈ unstableIn h X r → r = p) ∧ ∀ r, x ∈ stableIn h X r → r = q := by
  obtain ⟨U, g, hU, hyU, hgy, hgs, hgne, hXg, hgval⟩ := hE.exists_discFun hp hp1 hpno hy.1
  obtain ⟨U', g', hU', hyU', hgy', hgs', hgne', hXg', hgval'⟩ :=
    hE.exists_discFun_stable hq hq2 hqno hy.2
  -- the three functions read in the chart
  set P : Set E3 := c.target ∩ c.symm ⁻¹' (U ∩ U') with hP
  have hPo : IsOpen P := c.isOpen_inter_preimage_symm (hU.inter hU')
  have hsymm0 : c.symm 0 = y := by rw [← hcy, c.left_inv hyc]
  have h0P : (0 : E3) ∈ P :=
    ⟨hcy ▸ c.map_source hyc, by rw [mem_preimage, hsymm0]; exact ⟨hyU, hyU'⟩⟩
  have hread : ∀ {w : N → ℝ} {O : Set N}, IsOpen O → y ∈ O →
      ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ w O → (∀ z ∈ P, c.symm z ∈ O) →
      ContDiffOn ℝ ∞ (w ∘ c.symm) P ∧ ∀ v : E3,
        fderiv ℝ (w ∘ c.symm) 0 (show E3 from mfderiv (𝓡 3) (𝓡 3) c y v) =
          mfderiv (𝓡 3) 𝓘(ℝ, ℝ) w y v := by
    intro w O hO hyO hw hPO
    have hsm : ContDiffOn ℝ ∞ (w ∘ c.symm) P := contMDiffOn_iff_contDiffOn.1
      (hw.comp ((contMDiffOn_symm_of_mem_maximalAtlas hc).mono inter_subset_left) hPO)
    refine ⟨hsm, fun v => ?_⟩
    have hd : DifferentiableAt ℝ (w ∘ c.symm) (c y) := by
      rw [hcy]; exact (hsm.differentiableOn (by simp)).differentiableAt (hPo.mem_nhds h0P)
    have h1 := mfderiv_comp_apply (I'' := 𝓘(ℝ, ℝ)) y hd.mdifferentiableAt
      ((MorseDynamics.mdifferentiable_chart hc).mdifferentiableAt hyc) v
    have h2 : (w ∘ c.symm) ∘ c =ᶠ[𝓝 y] w :=
      Filter.eventuallyEq_of_mem (c.open_source.mem_nhds hyc)
        fun z hz => by simp [c.left_inv hz]
    rw [h2.mfderiv_eq, mfderiv_eq_fderiv, hcy] at h1
    exact h1.symm
  obtain ⟨hGs, hGd⟩ := hread hU hyU hgs fun z hz => hz.2.1
  obtain ⟨hG's, hG'd⟩ := hread hU' hyU' hgs' fun z hz => hz.2.2
  set G := g ∘ c.symm with hGdef
  set G' := g' ∘ c.symm with hG'def
  set D := fderiv ℝ G 0
  set D' := fderiv ℝ G' 0
  have hDat : HasFDerivAt G D 0 :=
    ((hGs.differentiableOn (by simp)).differentiableAt (hPo.mem_nhds h0P)).hasFDerivAt
  have hD'at : HasFDerivAt G' D' 0 :=
    ((hG's.differentiableOn (by simp)).differentiableAt (hPo.mem_nhds h0P)).hasFDerivAt
  set v : E3 := mfderiv (𝓡 3) (𝓡 3) c y (X y) with hv
  have hv0 : v 0 ≠ 0 := by
    let π : E3 →L[ℝ] ℝ := EuclideanSpace.proj 0
    have h1 := mfderiv_comp_apply (I'' := 𝓘(ℝ, ℝ)) y π.differentiableAt.mdifferentiableAt
      ((MorseDynamics.mdifferentiable_chart hc).mdifferentiableAt hyc) (X y)
    have h2 : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (π ∘ c) y = mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f y :=
      Filter.EventuallyEq.mfderiv_eq (Filter.eventuallyEq_of_mem (c.open_source.mem_nhds hyc)
        fun z hz => hc0 z hz)
    rw [h2, mfderiv_eq_fderiv (f := π), π.fderiv] at h1
    exact fun h0 => hf (h1.trans h0)
  have hsum : ∀ w : E3, w = w 0 • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
      w 1 • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
      w 2 • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := fun w => by
    ext k; fin_cases k <;> simp
  -- the differentials on the plane
  have hplane : ∀ {w : N → ℝ} {A : E3 →L[ℝ] ℝ}, A v = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) w y ≠ 0 →
      (∀ u, A (show E3 from mfderiv (𝓡 3) (𝓡 3) c y u) = mfderiv (𝓡 3) 𝓘(ℝ, ℝ) w y u) →
      A (EuclideanSpace.single 1 1) ≠ 0 ∨ A (EuclideanSpace.single 2 1) ≠ 0 := by
    intro w A hAv hne hAu
    by_contra! hall
    refine hne (ContinuousLinearMap.ext fun u => ?_)
    have hA0 : A (EuclideanSpace.single 0 1) = 0 := by
      rw [hsum v] at hAv
      simpa [hall.1, hall.2, hv0] using hAv
    rw [← hAu u, hsum (show E3 from mfderiv (𝓡 3) (𝓡 3) c y u)]
    simp [hA0, hall.1, hall.2]
    rfl
  have hD'1 : D' (EuclideanSpace.single 1 1) = 0 := by
    have h1 : HasDerivAt (fun r : ℝ => G' (r • EuclideanSpace.single (1 : Fin 3) (1 : ℝ)))
        (D' (EuclideanSpace.single 1 1)) 0 := by
      have hl : HasDerivAt (fun r : ℝ => r • EuclideanSpace.single (1 : Fin 3) (1 : ℝ))
          (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
          (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)))
      exact hD'at.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)
    refine h1.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_)
    filter_upwards [(continuous_id.smul continuous_const).continuousAt.eventually_mem
      (hPo.mem_nhds (show (0 : ℝ) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) ∈ P by
        simpa using h0P))] with r hr
    refine (hgval' _ hr.2.2).1.1 (hline _ (c.map_target hr.1) ?_ ?_)
    · rw [← hc0 _ (c.map_target hr.1), c.right_inv hr.1]; simp
    · rw [c.right_inv hr.1]; simp
  have hD1 : D (EuclideanSpace.single 1 1) ≠ 0 := by
    refine fderiv_apply_ne_zero_of_zero_subset hDat ?_ ?_ ?_
      (hplane ((hGd (X y)).trans hXg) hgne hGd)
    · exact (hPo.eventually_mem h0P).mono fun z hz =>
        hGs.continuousOn.continuousAt (hPo.mem_nhds hz)
    · show g (c.symm 0) = 0
      rw [hsymm0, hgy]
    · filter_upwards [hPo.mem_nhds h0P] with z hz hz0 hGz
      have h1 := hout _ (c.map_target hz.1)
        (by rw [← hc0 _ (c.map_target hz.1), c.right_inv hz.1]; exact hz0)
        ((hgval _ hz.2.1).1.2 hGz)
      rwa [c.right_inv hz.1] at h1
  have hD'2 : D' (EuclideanSpace.single 2 1) ≠ 0 :=
    (hplane ((hG'd (X y)).trans hXg') hgne' hG'd).resolve_left fun h => h hD'1
  -- the chart with the three functions as coordinates
  set M : E3 → E3 := fun z => (EuclideanSpace.equiv (Fin 3) ℝ).symm ![z 0, G z, G' z] with hM
  have hMs : ContDiffOn ℝ ∞ M P := by
    refine ((EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff).comp_contDiffOn ?_
    refine contDiffOn_pi.2 fun k => ?_
    fin_cases k
    · exact (EuclideanSpace.proj (0 : Fin 3) : E3 →L[ℝ] ℝ).contDiff.contDiffOn
    · exact hGs
    · exact hG's
  have hMd : HasFDerivAt M (((EuclideanSpace.equiv (Fin 3) ℝ).symm :
      (Fin 3 → ℝ) →L[ℝ] E3).comp (ContinuousLinearMap.pi ![(EuclideanSpace.proj (0 : Fin 3) :
        E3 →L[ℝ] ℝ), D, D'])) 0 := by
    refine ((EuclideanSpace.equiv (Fin 3) ℝ).symm.hasFDerivAt).comp (0 : E3) ?_
    refine hasFDerivAt_pi.2 fun k => ?_
    fin_cases k
    · exact (EuclideanSpace.proj (0 : Fin 3) : E3 →L[ℝ] ℝ).hasFDerivAt
    · exact hDat
    · exact hD'at
  have hb : Bijective (fderiv ℝ M 0) := by
    rw [hMd.fderiv]
    have hinj : Injective (((EuclideanSpace.equiv (Fin 3) ℝ).symm :
        (Fin 3 → ℝ) →L[ℝ] E3).comp (ContinuousLinearMap.pi ![(EuclideanSpace.proj (0 : Fin 3) :
          E3 →L[ℝ] ℝ), D, D'])) := by
      refine (injective_iff_map_eq_zero _).2 fun u hu => ?_
      have e0 : u 0 = 0 := by simpa using congrArg (fun z : E3 => z 0) hu
      have e1 : D u = 0 := by simpa using congrArg (fun z : E3 => z 1) hu
      have e2 : D' u = 0 := by simpa using congrArg (fun z : E3 => z 2) hu
      rw [hsum u] at e1 e2
      simp only [e0, zero_smul, zero_add, map_add, map_smul, smul_eq_mul, hD'1, mul_zero] at e1 e2
      have h2 : u 2 = 0 := (mul_eq_zero.1 e2).resolve_right hD'2
      simp only [h2, zero_mul, add_zero] at e1
      have h1 : u 1 = 0 := (mul_eq_zero.1 e1).resolve_right hD1
      ext k; fin_cases k <;> simp [e0, h1, h2]
    exact ⟨hinj, (LinearMap.injective_iff_surjective
      (f := ((((EuclideanSpace.equiv (Fin 3) ℝ).symm : (Fin 3 → ℝ) →L[ℝ] E3).comp
        (ContinuousLinearMap.pi ![(EuclideanSpace.proj (0 : Fin 3) : E3 →L[ℝ] ℝ), D, D']) :
          E3 →L[ℝ] E3) : E3 →ₗ[ℝ] E3))).1 hinj⟩
  obtain ⟨d, h0d, hdP, hdM, hd1, hd2⟩ :=
    Manifold.exists_openPartialHomeomorph_of_bijective_fderiv (J := 𝓘(ℝ, E3)) hPo h0P
      hMs.contMDiffOn hb
  -- the segment stays inside for nearby points and times
  have hseg' : ∀ r ∈ Icc (0 : ℝ) 1, 0 < h (φ (r * t₀) y) := fun r hr => hseg _ (by
    rcases le_total 0 t₀ with h' | h'
    · exact mem_uIcc.2 (Or.inl ⟨mul_nonneg hr.1 h', mul_le_of_le_one_left h' hr.2⟩)
    · exact mem_uIcc.2 (Or.inr ⟨by nlinarith [hr.2], mul_nonpos_of_nonneg_of_nonpos hr.1 h'⟩))
  have hnear : ∀ᶠ w in 𝓝 ((0 : ℝ), y), ∀ r ∈ Icc (0 : ℝ) 1, 0 < h (φ (r * (t₀ + w.1)) w.2) :=
    isCompact_Icc.eventually_forall_of_forall_eventually fun r hr =>
      (hE.side.contMDiff.continuous.comp (hE.isFlow.continuous.comp (((continuous_snd.mul
        (continuous_const.add (continuous_fst.comp continuous_fst)))).prodMk
          (continuous_snd.comp continuous_fst)))).continuousAt.eventually
        (Ioi_mem_nhds (by simpa using hseg' r hr))
  obtain ⟨I, hI, W, hW, hIW⟩ := mem_nhds_prod_iff.1 hnear
  obtain ⟨δ, hδ, hδI⟩ := Metric.mem_nhds_iff.1 hI
  obtain ⟨W', hW'sub, hW'o, hyW'⟩ := mem_nhds_iff.1 hW
  set c₂ := (c.trans d).restrOpen W' hW'o with hc₂
  have hc₂at : c₂ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ N := by
    refine c₂.mem_maximalAtlas_of_contMDiffOn ?_ ?_
    · exact hd1.comp ((contMDiffOn_of_mem_maximalAtlas hc).mono fun z hz => hz.1.1)
        fun z hz => hz.1.2
    · exact (contMDiffOn_symm_of_mem_maximalAtlas hc).comp
        (hd2.mono fun z hz => hz.1.1) fun z hz => hz.1.2
  have hcoord : ∀ z ∈ c₂.source, c₂ z 0 = f z ∧ c₂ z 1 = g z ∧ c₂ z 2 = g' z := fun z hz => by
    have hz' : c z ∈ d.source := hz.1.2
    have hcz : c₂ z = M (c z) := hdM _ hz'
    rw [hcz]
    refine ⟨by simpa [M] using hc0 z hz.1.1, ?_, ?_⟩ <;> simp [M, G, G', c.left_inv hz.1.1]
  have hyc₂ : y ∈ c₂.source :=
    ⟨⟨hyc, show c y ∈ d.source by rw [hcy]; exact h0d⟩, hyW'⟩
  have hc₂y : c₂ y = 0 := by
    obtain ⟨a0, a1, a2⟩ := hcoord y hyc₂
    ext k
    fin_cases k
    · simpa [← hc0 y hyc, hcy] using a0
    · simpa [hgy] using a1
    · simpa [hgy'] using a2
  obtain ⟨e, he, hxe, hex, hor, hvert, hsets⟩ :=
    exists_crossingChart hE.isFlow o hc₂at hyc₂ hc₂y hcoord hf t₀
  set D₂ := e.source ∩ e ⁻¹' {z | z 2 ∈ Metric.ball 0 δ}
  have hD₂ : IsOpen D₂ := e.isOpen_inter_preimage
    (Metric.isOpen_ball.preimage (EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ).continuous)
  set e₂ := e.restrOpen D₂ hD₂
  refine ⟨e₂, e₂.mem_maximalAtlas_of_contMDiffOn
      ((contMDiffOn_of_mem_maximalAtlas he).mono fun z hz => hz.1)
      ((contMDiffOn_symm_of_mem_maximalAtlas he).mono fun z hz => hz.1),
    ⟨hxe, hxe, by simp [hex, hδ]⟩, hex, hor, ?_, ?_⟩
  all_goals
    rintro x ⟨hx, -, hx2⟩
    obtain ⟨z, hz, -, hzx, h1, h0⟩ := hsets x hx
    have hzP : c z ∈ P := (hdP hz.1.2).1
    have hzU : z ∈ U ∩ U' := by simpa [c.left_inv hz.1.1] using hzP.2
    have hpos : ∀ u ∈ uIcc 0 (t₀ + e x 2), 0 < h (φ u z) := fun u hu => by
      have hin : ∀ r ∈ Icc (0 : ℝ) 1, 0 < h (φ (r * (t₀ + e x 2)) z) :=
        hIW (show (e x 2, z) ∈ I ×ˢ W from ⟨hδI hx2, hW'sub hz.2⟩)
      rcases eq_or_ne (t₀ + e x 2) 0 with hT | hT
      · rw [hT, uIcc_self, mem_singleton_iff] at hu
        simpa [hu] using hin 0 ⟨le_rfl, zero_le_one⟩
      · have := hin (u / (t₀ + e x 2)) (by
          rcases mem_uIcc.1 hu with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · exact ⟨div_nonneg ha (ha.trans hb),
              (div_le_one ((ha.trans hb).lt_of_ne' hT)).2 hb⟩
          · exact ⟨div_nonneg_of_nonpos hb (ha.trans hb),
              (div_le_one_of_neg ((ha.trans hb).lt_of_ne hT)).2 ha⟩)
        rwa [div_mul_cancel₀ u hT] at this
  · refine ⟨?_, hvert x hx⟩
    rw [← hzx]
    exact hpos _ right_mem_uIcc
  · rw [← hzx]
    simp only [flow_mem_unstableIn_iff hE.contMDiff_field hE.isFlow hpos,
      flow_mem_stableIn_iff hE.contMDiff_field hE.isFlow hpos]
    rw [hzx, show e₂ x = e x from rfl, h1, h0]
    exact ⟨(hgval z hzU.1).1, (hgval' z hzU.2).1, (hgval z hzU.1).2, (hgval' z hzU.2).2⟩

end IsEdgeFlow

end Canon.Sutured

end
