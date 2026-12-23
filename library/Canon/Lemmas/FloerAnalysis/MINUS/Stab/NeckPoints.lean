/-
A holomorphic strip passes a long neck only near the preimages of one divisor.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Bubble.DivisorCount
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.NeckFrames
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.PointEnergy
import Canon.Lemmas.FloerAnalysis.REG.StripDisc

/-!
# The points at which a strip is in the neck

Let `ψ ≥ 0` be a function supported in a chart of the maximal atlas and off the curves whose Dirichlet integral is
small, the case in mind being a bump of the logarithm of a long cylinder, and let a strip in the
symmetric product, at each time with a point in the support, either be holomorphic or have there
only the values of one holomorphic function, meeting each divisor there at most `k` times.  Every
time at which one of its points lies in a connected set where `ψ ≥ 1` is within `δ` of a time at
which it meets the divisor of one fixed point of that set.

## Main definitions

* `FloerAnalysis.IsSingleComponent`: near a time the points in a set are the values of one
  holomorphic function.

## Main results

* `FloerAnalysis.exists_near_divisor_time_of_component`: that statement.
* `FloerAnalysis.exists_near_divisor_time`: the case of a strip holomorphic near the divisors.
-/

open MeasureTheory Set Function Filter Metric SymmetricProductSpace HeegaardFloer
open scoped ENNReal Topology Manifold ContDiff

noncomputable section

namespace FloerAnalysis

/-- The gradient square of a function on the plane in the complex coordinate. -/
theorem sqGrad_comp_equivRealProd (G : ℝ × ℝ → ℝ) (w : ℂ) :
    sqGrad (G ∘ Complex.equivRealProdCLM) w =
      fderiv ℝ G (Complex.equivRealProdCLM w) (1, 0) ^ 2 +
        fderiv ℝ G (Complex.equivRealProdCLM w) (0, 1) ^ 2 := by
  rw [sqGrad, ContinuousLinearEquiv.comp_right_fderiv]
  simp [Complex.equivRealProdCLM_apply]

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [CompactSpace S] {d : ℕ} {a b : Fin d → Set S} {V : Set (SymmetricProductSpace S d)}
  {J : ℝ × ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  {v : ℝ × ℝ → SymmetricProductSpace S d}

omit [RiemannSurface S] [Nonempty S] [CompactSpace S] [ChartedSpace ℂ S] in
/-- A function that vanishes on the curves has sum zero on the torus. -/
theorem pointSum_eq_zero_of_mem_torus {ψ : S → ℝ} {c : Fin d → Set S}
    (h : ∀ j, ∀ p ∈ c j, ψ p = 0) {x : SymmetricProductSpace S d} (hx : x ∈ torus c) :
    pointSum ψ x = 0 := by
  obtain ⟨t, ht, rfl⟩ := hx
  refine pointSum_eq_zero fun p hp => ?_
  obtain ⟨j, rfl⟩ := mem_points_mk.1 hp
  exact h j _ (ht j)

/-- Near `z` the points of `u` that lie in `U` are the values of one function, which is continuous
at `z` and complex differentiable near it in the coordinate `φ`. -/
def IsSingleComponent (φ : OpenPartialHomeomorph S ℂ) (U : Set S)
    (u : ℂ → SymmetricProductSpace S d) (z : ℂ) : Prop :=
  ∃ f : ℂ → S, ContinuousAt f z ∧ ∀ᶠ w in 𝓝 z,
    f w ∈ points (u w) ∧ (∀ p ∈ points (u w), p ∈ U → p = f w) ∧
      DifferentiableAt ℂ (fun y => φ (f y)) w

omit [CompactSpace S] in
/-- The entry in `U` of a lift is complex differentiable at a single component. -/
theorem IsSingleComponent.differentiableAt_lift {φ : OpenPartialHomeomorph S ℂ} {U : Set S}
    {u : ℂ → SymmetricProductSpace S d} {z : ℂ} (h : IsSingleComponent φ U u z) (hU : IsOpen U)
    {W : Set ℂ} {P : ℂ → Fin d → S} (hP : IsLocalLift u W P) (hz : z ∈ W) {k : Fin d}
    (hk : P z k ∈ U) : DifferentiableAt ℂ (fun w => φ (P w k)) z := by
  obtain ⟨f, -, hf⟩ := h
  refine hf.self_of_nhds.2.2.congr_of_eventuallyEq ?_
  filter_upwards [hf, hP.1.mem_nhds hz,
    ((hP.2 z hz).2.2.1 k).continuousAt.eventually (hU.mem_nhds hk)] with w hw hwW hwU
  exact congrArg φ (hw.2.1 _ ((hP.2 w hwW).1 ▸ mem_points_mk.2 ⟨k, rfl⟩) hwU)

omit [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] [CompactSpace S] in
/-- **The open image.**  A point of `U` that a single component takes at an isolated time is
surrounded by points of `u` at nearby times. -/
theorem IsSingleComponent.eventually_exists_mem_points {φ : OpenPartialHomeomorph S ℂ}
    {U : Set S} {u : ℂ → SymmetricProductSpace S d} {z : ℂ} (h : IsSingleComponent φ U u z)
    (hU : IsOpen U) (hUc : U ⊆ φ.source) {p : S} (hp : p ∈ points (u z)) (hpU : p ∈ U)
    (hiso : ∀ᶠ w in 𝓝[≠] z, p ∉ points (u w)) {Q : Set ℂ} (hQ : Q ∈ 𝓝 z) :
    ∀ᶠ p' in 𝓝 p, ∃ w ∈ Q, p' ∈ points (u w) := by
  obtain ⟨f, hfc, hf⟩ := h
  obtain rfl : p = f z := hf.self_of_nhds.2.1 p hp hpU
  have hfU : ∀ᶠ w in 𝓝 z, f w ∈ U := hfc.eventually (hU.mem_nhds hpU)
  have han : AnalyticAt ℂ (fun y => φ (f y)) z :=
    Complex.analyticAt_iff_eventually_differentiableAt.2 (hf.mono fun w hw => hw.2.2)
  rcases han.eventually_constant_or_nhds_le_map_nhds with hc | hop
  · obtain ⟨w, hw⟩ := ((hiso.and (eventually_nhdsWithin_of_eventually_nhds
      (hc.and (hfU.and hf)))).exists)
    obtain ⟨hne, heq, hwU, hwp, -⟩ := hw
    exact absurd ((φ.injOn (hUc hwU) (hUc hpU) heq) ▸ hwp) hne
  · have hmem : (fun y => φ (f y)) '' (Q ∩ {w | f w ∈ points (u w) ∧ f w ∈ U}) ∈
        𝓝 (φ (f z)) :=
      hop (image_mem_map (inter_mem hQ ((hf.mono fun w hw => hw.1).and hfU)))
    filter_upwards [(φ.continuousAt (hUc hpU)).preimage_mem_nhds hmem, hU.mem_nhds hpU]
      with p' hp' hp'U
    obtain ⟨w, ⟨hwQ, hwp, hwU⟩, hw⟩ := hp'
    exact ⟨w, hwQ, φ.injOn (hUc hwU) (hUc hp'U) hw ▸ hwp⟩

/-- **The points of the neck.**  Let `v` be a solution on the strip such that at every time with a
point in the open set `U` of one chart of the maximal atlas, off the curves, either the tuple lies
in an open set `V` where the structure is `i` or the points in `U` are a single component, and let
at most `k` times go to the divisor of each point of `U`.  Let `ψ ≥ 0` have support in `U` and `ψ ≥ 1` on
the connected set `P`.  If `16 d k I < δ`, with `I` the Dirichlet integral of `ψ` in the chart,
then every time at which a point of `v` lies in `P` is within `δ` of a time of the open strip at
which `v` meets the divisor of a given `q ∈ P`. -/
theorem exists_near_divisor_time_of_component (hv : IsStripSolution (torus b) (torus a) J univ v)
    (hV : IsOpen V)
    (hJ : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ∀ x ∈ V, ∀ ξ : Fin d → ℂ,
      J z x ξ = Complex.I • ξ)
    (hdiag : {z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) |
      ¬ (points (v z)).Nodup}.Countable)
    {φ : OpenPartialHomeomorph S ℂ} (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S)
    {U : Set S} (hU : IsOpen U) (hUc : U ⊆ φ.source)
    (hUV : ∀ z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ), (∃ p ∈ points (v z), p ∈ U) →
      v z ∈ V ∨ IsSingleComponent φ U (v ∘ Complex.equivRealProdCLM)
        (Complex.equivRealProdCLM.symm z))
    (hUab : ∀ p ∈ U, ∀ j, p ∉ a j ∧ p ∉ b j) {k : ℕ}
    (hcount : ∀ p ∈ U,
      {z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) | p ∈ points (v z)}.Finite ∧
        {z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) | p ∈ points (v z)}.ncard ≤ k)
    {ψ : S → ℝ} (hψ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ ψ) (hψ0 : ∀ p, 0 ≤ ψ p)
    (hψU : tsupport ψ ⊆ U) {I δ : ℝ} (hI0 : 0 ≤ I)
    (hI : ∫⁻ y in φ '' U, ENNReal.ofReal (sqGrad (ψ ∘ φ.symm) y) ≤ ENNReal.ofReal I)
    (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hIδ : 16 * (d * k * I) < δ)
    {P : Set S} (hP : IsPreconnected P) (hPψ : ∀ p ∈ P, 1 ≤ ψ p) {q : S} (hq : q ∈ P)
    {z : ℝ × ℝ} (hz : z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))
    (hzP : ∃ p ∈ points (v z), p ∈ P) :
    ∃ w ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ), q ∈ points (v w) ∧ dist z w ≤ δ := by
  set e := Complex.equivRealProdCLM with he
  set T : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ univ with hT
  set O : Set (ℝ × ℝ) := Ioo (0 : ℝ) 1 ×ˢ univ with hO
  have hPU : P ⊆ U := fun p hp =>
    hψU (subset_tsupport ψ (fun h => by linarith [hPψ p hp]))
  -- the strip in the complex coordinate
  set Ω : Set ℂ := e ⁻¹' O with hΩdef
  have hΩ : IsOpen Ω := (isOpen_Ioo.prod isOpen_univ).preimage e.continuous
  have hsm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ (v ∘ e) Ω :=
    hv.contMDiffOn.comp e.toContinuousLinearMap.contMDiff.contMDiffOn fun w hw =>
      ⟨mem_univ _, prod_mono Ioo_subset_Icc_self Subset.rfl hw⟩
  have hCR : ∀ w ∈ Ω, v (e w) ∈ V → MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) (v ∘ e) w ∧
      planeDeriv (v ∘ e) w Complex.I = Complex.I • planeDeriv (v ∘ e) w 1 := fun w hw hwV => by
    obtain ⟨hd', hCR⟩ := Bubble.mdifferentiableAt_comp_equivRealProd hv (w := w) ⟨mem_univ _, hw⟩
    exact ⟨hd', hCR fun ξ => hJ _ (prod_mono Ioo_subset_Icc_self Subset.rfl hw) _ hwV ξ⟩
  have hcase : ∀ w ∈ Ω, (∃ p ∈ points ((v ∘ e) w), p ∈ U) →
      v (e w) ∈ V ∨ IsSingleComponent φ U (v ∘ e) w := fun w hw h =>
    (hUV (e w) hw h).imp_right fun h' => e.symm_apply_apply w ▸ h'
  have hdiag' : {w ∈ Ω | ¬ (points ((v ∘ e) w)).Nodup}.Countable := hdiag.preimage e.injective
  -- the Dirichlet integral of the sum
  set G : ℝ × ℝ → ℝ := fun w => pointSum ψ (v w) with hGdef
  have hGE : ∫⁻ w in O, ENNReal.ofReal (fderiv ℝ G w (1, 0) ^ 2 + fderiv ℝ G w (0, 1) ^ 2) ≤
      ENNReal.ofReal (d * k * I) := by
    rw [← Complex.volume_preserving_equiv_real_prod.setLIntegral_comp_preimage_emb
      Complex.measurableEquivRealProd.measurableEmbedding]
    refine le_trans (le_of_eq (lintegral_congr fun w => ?_))
      ((lintegral_sqGrad_pointSum_le (u := v ∘ e) hφ hψ hU hψU hUc hΩ hsm
        (fun W P hWP w hw j hj => ?_) hdiag' (k := k) fun p hp => ?_).trans ?_)
    · rw [show Complex.measurableEquivRealProd w = e w from rfl, ← sqGrad_comp_equivRealProd]
      rfl
    · rcases hcase w hw.2 ⟨_, (hWP.2 w hw.1).1 ▸ mem_points_mk.2 ⟨j, rfl⟩, hj⟩ with hwV | hw'
      · exact hWP.differentiableAt_chart hw.1 (hCR w hw.2 hwV).2 j hφ (hUc hj)
      · exact hw'.differentiableAt_lift hU hWP hw.1 hj
    · refine le_trans (Eq.le ?_) ((hcount p hp).1.cast_ncard_eq.symm.le.trans
        (by exact_mod_cast (hcount p hp).2))
      rw [← Function.Injective.encard_image e.injective]
      congr 1
      ext x
      exact ⟨fun ⟨w, hw, hx⟩ => hx ▸ hw, fun hx => ⟨e.symm x, by simpa [Ω] using hx, by simp⟩⟩
    · rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul d.cast_nonneg,
        ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
      exact mul_le_mul' le_rfl hI
  have hGc : ContinuousOn G T := (continuous_pointSum hψ.continuous).comp_continuousOn
    (hv.contMDiffOn.continuousOn.mono fun w hw => ⟨mem_univ _, hw⟩)
  have hedge : ∀ (c' : Fin d → Set S), (∀ j, ∀ p ∈ c' j, p ∉ U) → ∀ w, v w ∈ torus c' →
      G w = 0 := fun c' hc' w hw => pointSum_eq_zero_of_mem_torus
    (fun j p hp => image_eq_zero_of_notMem_tsupport fun h => hc' j p hp (hψU h)) hw
  have hb : ∀ j, ∀ p ∈ b j, p ∉ U := fun j p hp hpU => (hUab p hpU j).2 hp
  have ha : ∀ j, ∀ p ∈ a j, p ∉ U := fun j p hp hpU => (hUab p hpU j).1 hp
  have h₀ : ∀ t, G (0, t) = 0 := fun t => hedge b hb _ (hv.edge_zero t (mem_univ _))
  have h₁ : ∀ t, G (1, t) = 0 := fun t => hedge a ha _ (hv.edge_one t (mem_univ _))
  have hGd : ∀ w ∈ O, w ∉ {z ∈ O | ¬ (points (v z)).Nodup} → DifferentiableAt ℝ G w := by
    intro w hw hnd
    have hn : (points ((v ∘ e) (e.symm w))).Nodup := by simpa [hw] using hnd
    obtain ⟨W, Q, hwW, hQ⟩ := exists_isLocalLift hΩ hsm (z := e.symm w) (by simpa [Ω] using hw) hn
    have hd' : DifferentiableAt ℝ (G ∘ e) (e.symm w) := by
      have hsum : DifferentiableAt ℝ (fun y => ∑ j, ψ (Q y j)) (e.symm w) :=
        DifferentiableAt.fun_sum fun j _ => mdifferentiableAt_iff_differentiableAt.1
          ((hψ.contMDiffAt.mdifferentiableAt (by simp)).comp _ ((hQ.2 _ hwW).2.2.1 j))
      refine hsum.congr_of_eventuallyEq ?_
      filter_upwards [hQ.1.mem_nhds hwW] with y hy
      simp only [comp_apply, hGdef]
      rw [← show SymmetricProductSpace.mk (Q y) = v (e y) from (hQ.2 y hy).1, pointSum_mk]
    simpa [Function.comp_def] using hd'.comp w e.symm.differentiableAt
  obtain ⟨p, hp, hpP⟩ := hzP
  obtain ⟨Q, hQc, hzQ, hQsub, hQfr⟩ := exists_interior_frame hGc hdiag hGd h₀ h₁ hGE
    (by positivity) one_pos hδ hδ₁ (by simpa using hIδ) hz
    (((hPψ p hpP).trans (le_pointSum hψ0 hp)).trans (le_abs_self _))
  have hQint : interior Q ⊆ O := fun w hw => by
    have := interior_mono (hQsub.trans inter_subset_right) hw
    rw [interior_prod_eq, interior_Icc, interior_univ] at this
    exact this
  set Q' : Set ℂ := e ⁻¹' Q with hQ'def
  have hint : interior Q' = e ⁻¹' interior Q := (e.toHomeomorph.preimage_interior Q).symm
  have hfin : ∀ p' ∈ U, ∀ w : ℂ, ∀ᶠ y in 𝓝[≠] w, y ∈ Ω → p' ∉ points (v (e y)) := by
    intro p' hp' w
    set A := {y ∈ Ω | p' ∈ points (v (e y))}
    have hA : A.Finite := ((hcount p' hp').1.preimage e.injective.injOn).subset fun y hy => hy
    have hAw : (A \ {w})ᶜ ∈ 𝓝 w := (hA.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds
      fun h => h.2 rfl
    filter_upwards [nhdsWithin_le_nhds hAw, self_mem_nhdsWithin] with y hy hyw hyΩ hyp
    exact hy ⟨⟨hyΩ, hyp⟩, hyw⟩
  obtain ⟨w, hw, hqw⟩ := Bubble.forall_exists_mem_points_of_nhds (f := v ∘ e) (Q := Q')
    (e.toHomeomorph.isCompact_preimage.2 hQc) hP
    (hv.contMDiffOn.continuousOn.comp e.continuous.continuousOn fun w hw =>
      ⟨mem_univ _, (hQsub hw).2⟩)
    (fun p' hp' w hwQ hpw => by
      have hwi : e w ∈ interior Q := by
        by_contra hni
        have hlt := hQfr _ hwQ hni
        have hle : ψ p' ≤ G (e w) := le_pointSum hψ0 hpw
        linarith [le_abs_self (G (e w)), hPψ p' hp']
      have hwO : w ∈ Ω := hQint hwi
      have hiso : ∀ᶠ y in 𝓝[≠] w, p' ∉ points ((v ∘ e) y) := by
        filter_upwards [hfin p' (hPU hp') w, nhdsWithin_le_nhds (hΩ.mem_nhds hwO)]
          with y hy hyΩ using hy hyΩ
      have hQw : interior Q' ∈ 𝓝 w := isOpen_interior.mem_nhds (hint ▸ hwi)
      refine ⟨hint ▸ hwi, ?_⟩
      rcases hcase w hwO ⟨p', hpw, hPU hp'⟩ with hwV | hw'
      · obtain ⟨r, hr, hrsub⟩ := nhds_basis_closedBall.mem_iff.1
          (inter_mem hQw (eventually_nhdsWithin_iff.1 hiso))
        have hfK : ContinuousOn (v ∘ e) (closedBall w r) :=
          hsm.continuousOn.mono fun y hy => hQint (hint.subset (hrsub hy).1)
        refine (Bubble.eventually_exists_mem_points (l := 𝓝 p') (f := fun _ => v ∘ e)
          (g := v ∘ e) (q := id) hV hr hwV hpw
          (fun y hy hpy => by_contra fun hne => (hrsub hy).2 hne hpy) hfK
          (fun y hy => (hfK y hy).tendsto.comp tendsto_snd) tendsto_id
          (Eventually.of_forall fun _ y hy => ?_)).mono
            fun p'' ⟨y, hy, hpy⟩ => ⟨y, (hrsub (ball_subset_closedBall hy)).1, hpy⟩
        have hyO : y ∈ Ω := hQint (hint.subset (hrsub (ball_subset_closedBall hy)).1)
        exact ⟨(Bubble.mdifferentiableAt_comp_equivRealProd hv (w := y) ⟨mem_univ _, hyO⟩).1,
          fun hyV => (hCR y hyO hyV).2⟩
      · exact hw'.eventually_exists_mem_points hU hUc hpw (hPU hp') hiso hQw)
    hpP (z₁ := e.symm z) (by simpa [Q'] using interior_subset hzQ) (by simpa using hp) q hq
  refine ⟨e w, hQint (hint.subset hw), hqw, ?_⟩
  rw [dist_comm]
  exact (mem_closedBall.1 (hQsub (interior_subset (hint.subset hw))).1)

/-- **The points of the neck, holomorphic case.**  As `exists_near_divisor_time_of_component`
when all tuples with a point in `U` lie in `V`. -/
theorem exists_near_divisor_time (hv : IsStripSolution (torus b) (torus a) J univ v)
    (hV : IsOpen V)
    (hJ : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ∀ x ∈ V, ∀ ξ : Fin d → ℂ,
      J z x ξ = Complex.I • ξ)
    (hdiag : {z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) |
      ¬ (points (v z)).Nodup}.Countable)
    {φ : OpenPartialHomeomorph S ℂ} (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S)
    {U : Set S} (hU : IsOpen U) (hUc : U ⊆ φ.source)
    (hUV : ∀ p ∈ U, ∀ t : Fin d → S, (∃ j, t j = p) → SymmetricProductSpace.mk t ∈ V)
    (hUab : ∀ p ∈ U, ∀ j, p ∉ a j ∧ p ∉ b j) {k : ℕ}
    (hcount : ∀ p ∈ U,
      {z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) | p ∈ points (v z)}.Finite ∧
        {z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) | p ∈ points (v z)}.ncard ≤ k)
    {ψ : S → ℝ} (hψ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ ψ) (hψ0 : ∀ p, 0 ≤ ψ p)
    (hψU : tsupport ψ ⊆ U) {I δ : ℝ} (hI0 : 0 ≤ I)
    (hI : ∫⁻ y in φ '' U, ENNReal.ofReal (sqGrad (ψ ∘ φ.symm) y) ≤ ENNReal.ofReal I)
    (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hIδ : 16 * (d * k * I) < δ)
    {P : Set S} (hP : IsPreconnected P) (hPψ : ∀ p ∈ P, 1 ≤ ψ p) {q : S} (hq : q ∈ P)
    {z : ℝ × ℝ} (hz : z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))
    (hzP : ∃ p ∈ points (v z), p ∈ P) :
    ∃ w ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ), q ∈ points (v w) ∧ dist z w ≤ δ :=
  exists_near_divisor_time_of_component hv hV hJ hdiag hφ hU hUc
    (fun w _ ⟨p, hp, hpU⟩ => by
      obtain ⟨t, ht⟩ := mk_surjective (v w)
      exact Or.inl (ht ▸ hUV p hpU t (mem_points_mk.1 (ht ▸ hp))))
    hUab hcount hψ hψ0 hψU hI0 hI hδ hδ₁ hIδ hP hPψ hq hz hzP

end FloerAnalysis
