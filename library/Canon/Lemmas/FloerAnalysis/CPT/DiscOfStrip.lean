/-
Strip solutions and holomorphic discs.
-/
import Canon.Lemmas.FloerAnalysis.CPT.Setting
import Canon.Lemmas.FloerAnalysis.CPT.StripPath

/-!
# Strip solutions and holomorphic discs

A continuous map of the closed strip with uniform limits at its two ends is the strip form of one
map of the disc.  If it solves the equation `∂v/∂s + J_s ∂v/∂t = 0` and sends the edges into the
two sets, the disc is a holomorphic Whitney disc; conversely the strip form of such a disc,
smooth up to the boundary, is a strip solution.  Convergence of discs is uniform convergence of
their strip forms, measured by any embedding of the target in a metric space.

## Main results

* `FloerAnalysis.exists_disc_of_strip`, `FloerAnalysis.exists_whitneyDisk_of_strip`.
* `FloerAnalysis.isHolomorphicDisk_of_strip`, `FloerAnalysis.isStripSolution_stripForm`.
* `FloerAnalysis.tendsto_iff_forall_dist_stripForm`.
-/

open Complex Set Filter
open scoped Manifold ContDiff Topology Real unitInterval
open HeegaardFloer (IsWhitneyDisk IsHolomorphicDisk diskExtension stripMap stripInv stripCoordinate)

noncomputable section

namespace FloerAnalysis

open StripPath (stripArc bottomPoint topPoint)

/-- A continuous map of the closed strip with uniform limits at the ends is the strip form of a
map of the disc with those values at `-i` and `i`. -/
theorem exists_disc_of_strip {X : Type*} [TopologicalSpace X] {v : ℝ × ℝ → X} {x y : X}
    (hv : ContinuousOn v (Icc (0 : ℝ) 1 ×ˢ univ))
    (hx : ∀ U ∈ 𝓝 x, ∃ R : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Iic R, v z ∈ U)
    (hy : ∀ U ∈ 𝓝 y, ∃ R : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Ici R, v z ∈ U) :
    ∃ u : C(Metric.closedBall (0 : ℂ) 1, X), u bottomPoint = x ∧ u topPoint = y ∧
      ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ univ, stripForm u z = v z := by
  let w : C(ℝ × I, X) := ⟨fun p => v ((p.2 : ℝ), p.1),
    hv.comp_continuous (by fun_prop) fun p => ⟨p.2.2, mem_univ _⟩⟩
  obtain ⟨u, hu, hub, hut⟩ := StripPath.exists_stripArc_eq w.curry (x := x) (y := y)
    (ContinuousMap.tendsto_nhds_compactOpen.2 fun K _ U hU hKU => by
      rcases K.eq_empty_or_nonempty with rfl | ⟨s₀, hs₀⟩
      · simp [mapsTo_empty]
      obtain ⟨R, hR⟩ := hx U (hU.mem_nhds (hKU hs₀))
      filter_upwards [eventually_le_atBot R] with t ht s _ using hR ((s : ℝ), t) ⟨s.2, ht⟩)
    (ContinuousMap.tendsto_nhds_compactOpen.2 fun K _ U hU hKU => by
      rcases K.eq_empty_or_nonempty with rfl | ⟨s₀, hs₀⟩
      · simp [mapsTo_empty]
      obtain ⟨R, hR⟩ := hy U (hU.mem_nhds (hKU hs₀))
      filter_upwards [eventually_ge_atTop R] with t ht s _ using hR ((s : ℝ), t) ⟨s.2, ht⟩)
  refine ⟨u, hub, hut, fun z hz => ?_⟩
  have h := DFunLike.congr_fun (DFunLike.congr_fun hu z.2) (⟨z.1, hz.1⟩ : I)
  rwa [StripPath.stripArc_eq_stripForm] at h

/-- A continuous map of the closed strip whose edges lie in the two sets and which converges,
in an embedding `e`, uniformly to common points at the ends, is the strip form of a Whitney
disc. -/
theorem exists_whitneyDisk_of_strip {X W : Type*} [TopologicalSpace X] [PseudoMetricSpace W]
    {e : X → W} (he : Topology.IsInducing e) {T₀ T₁ : Set X} {v : ℝ × ℝ → X} {x y : X}
    (hx : x ∈ T₁ ∩ T₀) (hy : y ∈ T₁ ∩ T₀) (hv : ContinuousOn v (Icc (0 : ℝ) 1 ×ˢ univ))
    (h₀ : ∀ t : ℝ, v (0, t) ∈ T₀) (h₁ : ∀ t : ℝ, v (1, t) ∈ T₁)
    (hbot : ∀ ε > 0, ∃ R : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Iic (-R), dist (e (v z)) (e x) < ε)
    (htop : ∀ ε > 0, ∃ R : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Ici R, dist (e (v z)) (e y) < ε) :
    ∃ u : C(Metric.closedBall (0 : ℂ) 1, X), IsWhitneyDisk T₁ T₀ x y u ∧
      ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ univ, stripForm u z = v z := by
  have hbasis : ∀ (p : X) (U : Set X), U ∈ 𝓝 p → ∃ ε > 0, ∀ q, dist (e q) (e p) < ε → q ∈ U := by
    intro p U hU
    rw [he.nhds_eq_comap] at hU
    obtain ⟨V, hV, hVU⟩ := hU
    obtain ⟨ε, hε, hεV⟩ := Metric.mem_nhds_iff.1 hV
    exact ⟨ε, hε, fun q hq => hVU (hεV hq)⟩
  obtain ⟨u, hub, hut, hu⟩ := exists_disc_of_strip hv
    (fun U hU => by
      obtain ⟨ε, hε, h⟩ := hbasis x U hU
      obtain ⟨R, hR⟩ := hbot ε hε
      exact ⟨-R, fun z hz => h _ (hR z hz)⟩)
    (fun U hU => by
      obtain ⟨ε, hε, h⟩ := hbasis y U hU
      obtain ⟨R, hR⟩ := htop ε hε
      exact ⟨R, fun z hz => h _ (hR z hz)⟩)
  refine ⟨u, StripPath.isWhitneyDisk_of_stripArc hub hut hx hy (fun t => ?_) (fun t => ?_), hu⟩
  · rw [StripPath.stripArc_eq_stripForm, hu _ ⟨(0 : I).2, mem_univ _⟩]
    exact h₀ t
  · rw [StripPath.stripArc_eq_stripForm, hu _ ⟨(1 : I).2, mem_univ _⟩]
    exact h₁ t

/-- If `a + j b = 0` for an endomorphism `j` of square `-1`, then `b = j a`. -/
theorem eq_apply_of_add_apply_eq_zero {F : Type*} [AddCommGroup F] [Module ℝ F]
    [TopologicalSpace F] (j : F →L[ℝ] F) (hj : ∀ c, j (j c) = -c) {a b : F} (h : a + j b = 0) :
    b = j a := by
  rw [eq_neg_of_add_eq_zero_left h, map_neg, hj, neg_neg]

section Holomorphic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {J : ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}

omit [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- A disc whose strip form is a smooth solution of `∂v/∂s + J_s ∂v/∂t = 0` on the open strip is
holomorphic. -/
theorem isHolomorphicDisk_of_strip
    (hJ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ (x : X) (a : TangentSpace 𝓘(ℝ, E) x), J s x (J s x a) = -a)
    {v : ℝ × ℝ → X} {u : C(Metric.closedBall (0 : ℂ) 1, X)}
    (hu : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ univ, stripForm u z = v z)
    (hv : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) ∞ v (Ioo (0 : ℝ) 1 ×ˢ univ))
    (heq : ∀ z ∈ Ioo (0 : ℝ) 1 ×ˢ univ, mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) v z (1, 0) +
      J z.1 (v z) (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) v z (0, 1)) = 0) :
    IsHolomorphicDisk 𝓘(ℝ, E) J u := by
  set f : ℂ → X := v ∘ Complex.equivRealProdCLM with hf
  have hstrip : ∀ {z : ℂ}, z ∈ Metric.ball (0 : ℂ) 1 →
      Complex.equivRealProdCLM (stripInv z) ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) := by
    intro z hz
    rw [mem_ball_zero_iff] at hz
    exact ⟨by simpa using ⟨HeegaardFloer.re_stripInv_pos hz,
      HeegaardFloer.re_stripInv_lt_one hz⟩, mem_univ _⟩
  have hloc : ∀ z ∈ Metric.ball (0 : ℂ) 1, diskExtension u z = (f ∘ stripInv) z := by
    intro z hz
    have hn := mem_ball_zero_iff.1 hz
    have h := hu _ (prod_mono Ioo_subset_Icc_self subset_rfl (hstrip hz))
    rwa [StripDisc.stripForm_eq, ContinuousLinearEquiv.symm_apply_apply,
      HeegaardFloer.stripMap_stripInv hn] at h
  have hslit : ∀ {z : ℂ}, z ∈ Metric.ball (0 : ℂ) 1 → ContDiffAt ℝ ∞ stripInv z := by
    intro z hz
    rw [mem_ball_zero_iff] at hz
    exact StripDisc.contDiffAt_stripInv (fun h => by simp [h] at hz)
      (mem_slitPlane_iff.2 (Or.inr (HeegaardFloer.im_halfPlanePoint_pos hz).ne'))
  refine ⟨fun z hz => ?_, fun z hz => ?_⟩
  · have hg : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × ℝ) ∞ (Complex.equivRealProdCLM ∘ stripInv) z :=
      (Complex.equivRealProdCLM.contDiff.contDiffAt.comp z (hslit hz)).contMDiffAt
    have hvz : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) ∞ v (Complex.equivRealProdCLM (stripInv z)) :=
      hv.contMDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds (hstrip hz))
    exact ((hvz.comp z hg).congr_of_eventuallyEq
      (eventually_of_mem (Metric.isOpen_ball.mem_nhds hz) hloc)).contMDiffWithinAt
  · have hev : diskExtension u =ᶠ[𝓝 z] f ∘ stripInv :=
      eventually_of_mem (Metric.isOpen_ball.mem_nhds hz) hloc
    have hn := mem_ball_zero_iff.1 hz
    set w := stripInv z with hw
    have hp := hstrip hz
    have hvd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) v (Complex.equivRealProdCLM w) :=
      (hv.contMDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds hp)).mdifferentiableAt (by simp)
    have hed : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × ℝ) Complex.equivRealProdCLM w :=
      Complex.equivRealProdCLM.differentiableAt.mdifferentiableAt
    have hd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) f w := hvd.comp w hed
    have hfd : ∀ a : ℂ, mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) f w a =
        mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) v (Complex.equivRealProdCLM w)
          (Complex.equivRealProdCLM a) := by
      intro a
      rw [hf, mfderiv_comp w hvd hed, mfderiv_eq_fderiv, ContinuousLinearEquiv.fderiv]
      rfl
    have hs : stripCoordinate z = w.re := (HeegaardFloer.re_stripInv z).symm
    have hsI : w.re ∈ Icc (0 : ℝ) 1 :=
      ⟨(HeegaardFloer.re_stripInv_pos hn).le, (HeegaardFloer.re_stripInv_lt_one hn).le⟩
    have hI : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) f w Complex.I =
        J w.re (f w) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) f w (1 : ℂ)) := by
      have h := heq _ hp
      have e1 : (Complex.equivRealProdCLM w).1 = w.re := by simp
      rw [e1] at h
      have h10 : Complex.equivRealProdCLM (1 : ℂ) = ((1 : ℝ), (0 : ℝ)) := by simp
      have h01 : Complex.equivRealProdCLM Complex.I = ((0 : ℝ), (1 : ℝ)) := by simp
      rw [hfd, hfd, h10, h01]
      exact eq_apply_of_add_apply_eq_zero (J w.re _) (hJ _ hsI _) h
    have key := HeegaardFloer.mfderiv_comp_I_eq (f := f) (g := stripInv) (w := z)
      (hJ _ hsI _) hd ((HeegaardFloer.differentiableOn_stripInv.differentiableAt
        (Metric.isOpen_ball.mem_nhds hz)).hasDerivAt) hI
    rw [hev.mfderiv_eq, hev.eq_of_nhds, hs]
    exact key

/-- The strip form of a holomorphic Whitney disc that is smooth up to the boundary is a strip
solution. -/
theorem isStripSolution_stripForm
    (hJ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ (x : X) (a : TangentSpace 𝓘(ℝ, E) x), J s x (J s x a) = -a)
    {T₀ T₁ : Set X} {x y : X} {u : C(Metric.closedBall (0 : ℂ) 1, X)}
    (hW : IsWhitneyDisk T₁ T₀ x y u) (hhol : IsHolomorphicDisk 𝓘(ℝ, E) J u)
    (hsm : IsSmoothUpToBoundary 𝓘(ℝ, E) u) :
    IsStripSolution T₀ T₁ (fun z => J z.1) univ (stripForm u) := by
  refine ⟨isOpen_univ, ?_, fun p hp => ?_, fun t _ => StripDisc.stripForm_mem_of_zero hW t,
    fun t _ => StripDisc.stripForm_mem_of_one hW t⟩
  · rw [univ_inter, show stripForm u = diskExtension u ∘ stripMap ∘ Complex.equivRealProdCLM.symm
      from funext (StripDisc.stripForm_eq u)]
    have hre : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
        (Complex.equivRealProdCLM.symm p).re ∈ Icc (0 : ℝ) 1 := fun p hp => by
      rw [StripDisc.re_equivRealProdCLM_symm]; exact hp.1
    refine hsm.comp (fun p hp => ?_) fun p hp => ?_
    · refine (ContDiffAt.contDiffWithinAt ?_).contMDiffWithinAt
      exact (StripDisc.contDiffAt_stripMap (HeegaardFloer.exp_pi_I_mul_add_I_ne_zero
        (hre p hp).1 (hre p hp).2)).comp p Complex.equivRealProdCLM.symm.contDiff.contDiffAt
    · refine ⟨StripDisc.stripMap_mem_closedBall (hre p hp), ?_⟩
      simp only [Function.comp_apply, mem_insert_iff, mem_singleton_iff, not_or]
      let q : ℝ × I := ((Complex.equivRealProdCLM.symm p).im, ⟨_, hre p hp⟩)
      have hq : stripMap (Complex.equivRealProdCLM.symm p) = StripPath.stripPoint q := by
        rw [StripPath.coe_stripPoint]
        exact congrArg stripMap (Complex.ext (StripPath.re_stripPair q).symm
          (StripPath.im_stripPair q).symm)
      rw [hq]
      exact ⟨fun h => StripPath.stripPoint_ne_topPoint q (Subtype.ext h),
        fun h => StripPath.stripPoint_ne_bottomPoint q (Subtype.ext h)⟩
  · have hp1 : p.1 ∈ Ioo (0 : ℝ) 1 := hp.2.1
    set w : ℂ := Complex.equivRealProdCLM.symm p with hw
    have hre : w.re = p.1 := StripDisc.re_equivRealProdCLM_symm p
    have hwI : w.re ∈ Ioo (0 : ℝ) 1 := hre.symm ▸ hp1
    have hE := HeegaardFloer.exp_pi_I_mul_add_I_ne_zero hwI.1.le hwI.2.le
    have hz := StripDisc.stripMap_mem_ball hwI
    have hd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (diskExtension u) (stripMap w) :=
      (hhol.1.contMDiffAt (Metric.isOpen_ball.mem_nhds hz)).mdifferentiableAt (by simp)
    have heq := hhol.2 _ hz
    rw [StripDisc.stripCoordinate_stripMap hwI, hre] at heq
    set g : ℂ → X := diskExtension u ∘ stripMap with hg
    have hgd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) g w := hd.comp w
      ((StripDisc.contDiffAt_stripMap (n := 1) hE).differentiableAt one_ne_zero).mdifferentiableAt
    have hL := HeegaardFloer.mfderiv_comp_I_eq (hJ p.1 (Ioo_subset_Icc_self hp1) _) hd
      (HeegaardFloer.hasDerivAt_stripMap hE) heq
    have hed : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) Complex.equivRealProdCLM.symm p :=
      Complex.equivRealProdCLM.symm.differentiableAt.mdifferentiableAt
    have hfd : ∀ a : ℝ × ℝ, mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) (stripForm u) p a =
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) g w (Complex.equivRealProdCLM.symm a) := by
      intro a
      rw [show stripForm u = g ∘ Complex.equivRealProdCLM.symm from
        funext (StripDisc.stripForm_eq u), mfderiv_comp p hgd hed, mfderiv_eq_fderiv,
        ContinuousLinearEquiv.fderiv]
      rfl
    rw [hfd, hfd, StripDisc.stripForm_eq u p, ← hw]
    have h10 : Complex.equivRealProdCLM.symm ((1 : ℝ), (0 : ℝ)) = (1 : ℂ) := by
      simp [Complex.equivRealProdCLM_symm_apply]
    have h01 : Complex.equivRealProdCLM.symm ((0 : ℝ), (1 : ℝ)) = Complex.I := by
      simp [Complex.equivRealProdCLM_symm_apply]
    rw [h10, h01, hL]
    have hJ2 := hJ p.1 (Ioo_subset_Icc_self hp1) (g w) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) g w (1 : ℂ))
    exact (congrArg₂ (fun a b : E => a + b) rfl hJ2).trans (add_neg_cancel _)

end Holomorphic

/-- Discs converge uniformly exactly when their strip forms converge uniformly on the strip,
measured through an embedding of the target. -/
theorem tendsto_iff_forall_dist_stripForm {X W : Type*} [TopologicalSpace X] [MetricSpace W]
    {e : X → W} (he : Topology.IsInducing e) {ι : Type*} {l : Filter ι}
    {u : ι → C(Metric.closedBall (0 : ℂ) 1, X)} {v : C(Metric.closedBall (0 : ℂ) 1, X)} :
    Tendsto u l (𝓝 v) ↔ ∀ ε > 0, ∀ᶠ i in l, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ univ,
      dist (e (stripForm (u i) z)) (e (stripForm v z)) < ε := by
  let g : C(X, W) := ⟨e, he.continuous⟩
  rw [(ContinuousMap.isInducing_postcomp g he).tendsto_nhds_iff,
    StripPath.tendsto_iff_tendstoUniformly_stripArc, Metric.tendstoUniformly_iff]
  have hval : ∀ (w : C(Metric.closedBall (0 : ℂ) 1, X)) (t : ℝ) (s : I),
      stripArc (g.comp w) t s = e (stripForm w ((s : ℝ), t)) := fun w t s =>
    congrArg e (StripPath.stripArc_eq_stripForm w t s)
  constructor
  · intro h ε hε
    filter_upwards [h ε hε] with i hi z hz
    have h1 : dist (stripArc (g.comp v) z.2 ⟨z.1, hz.1⟩)
        (stripArc (g.comp (u i)) z.2 ⟨z.1, hz.1⟩) < ε :=
      (ContinuousMap.dist_apply_le_dist _).trans_lt (hi z.2)
    rw [hval, hval, dist_comm] at h1
    exact h1
  · intro h ε hε
    filter_upwards [h (ε / 2) (half_pos hε)] with i hi t
    refine lt_of_le_of_lt ((ContinuousMap.dist_le (half_pos hε).le).2 fun s => ?_)
      (half_lt_self hε)
    simp only [Function.comp_apply]
    rw [hval, hval, dist_comm]
    exact (hi _ ⟨s.2, mem_univ _⟩).le

end FloerAnalysis
