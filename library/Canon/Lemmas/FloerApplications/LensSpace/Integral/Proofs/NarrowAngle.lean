/-
Lemmas only: the angle of the exterior of a tube with tunnels in a page.
-/
import Canon.Lemmas.FloerApplications.LensSpace.Integral.Proofs.PageSweep
import Canon.Lemmas.Knot.GreatCircleFix
import Canon.Lemmas.Knot.TubeFamily
import Canon.Lemmas.FloerAnalysis.SURG.UpperComplement

/-!
# The angle of a tube with tunnels in a page

Let tunnels be swept by strips of the page of angle `π` of a tube.  The disc coordinate is turned
half round: the new tube has the same solid torus, orientation and framing, and the opposite of
the angle of the pages reads its boundary torus and is the arc tangent of the first coordinate in
the tunnels, so nowhere `-1` there.  Some meridian band
and the parallel of a quarter turn miss the closed feet.

## Main results

* `FarFloer.LensSpace.closedTube_scale_neg_one`, `preservesOrientation_scale_neg_one`,
  `isZeroFramed_scale_neg_one`: the turned tube.
* `FarFloer.LensSpace.IsPageTunnels.exists_angle`: the angle.
* `FarFloer.LensSpace.IsPageTunnels.exists_offset`: the band and the parallel off the feet.
-/

open scoped Manifold ContDiff Real
open Set Function FloerAnalysis.Surgery

noncomputable section

namespace FarFloer.LensSpace

section HalfTurn

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Knot.Link (𝓡 3) M n} (T : Knot.Tube L)

/-- The tube turned half round is the old one at the opposite disc coordinate. -/
theorem scale_neg_one_apply (i : Fin n) (t : ℝ) (w : ℂ) :
    T.scale (-1) (neg_ne_zero.2 one_ne_zero) i (t, w) = T i (t, -w) := by
  simp [Knot.Tube.scale_apply]

/-- The tube turned half round has the same solid tori. -/
theorem closedTube_scale_neg_one :
    (T.scale (-1) (neg_ne_zero.2 one_ne_zero)).closedTube = T.closedTube := by
  ext x
  simp only [Knot.Tube.closedTube, mem_iUnion, mem_image, mem_prod, mem_univ, true_and,
    mem_closedBall_zero_iff, Prod.exists]
  constructor
  · rintro ⟨i, t, w, hw, rfl⟩
    exact ⟨i, t, -w, by rwa [norm_neg], (scale_neg_one_apply T i t w).symm⟩
  · rintro ⟨i, t, w, hw, rfl⟩
    exact ⟨i, t, -w, by rwa [norm_neg], by rw [scale_neg_one_apply, neg_neg]⟩

/-- Turning the discs half round keeps the orientation of a tube. -/
theorem preservesOrientation_scale_neg_one [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} (hT : T.PreservesOrientation o) :
    (T.scale (-1) (neg_ne_zero.2 one_ne_zero)).PreservesOrientation o := by
  refine (Knot.Tube.preservesOrientation_iff_forall_exists _ o).2 fun i => ⟨0, ?_⟩
  set A : (ℝ × ℂ) →L[ℝ] ℝ × ℂ :=
    (ContinuousLinearMap.id ℝ ℝ).prodMap ((-1 : ℝ) • ContinuousLinearMap.id ℝ ℂ)
  have hfun : (fun p : ℝ × ℂ => (p.1, ((-1 : ℝ) : ℂ) * p.2)) = A := by
    funext p
    exact Prod.ext rfl Complex.real_smul.symm
  have hd : HasFDerivAt (fun p : ℝ × ℂ => (p.1, ((-1 : ℝ) : ℂ) * p.2)) A 0 :=
    hfun ▸ A.hasFDerivAt
  refine Manifold.Orientation.PreservesAt.comp (g := T i)
    (f := fun p : ℝ × ℂ => (p.1, ((-1 : ℝ) : ℂ) * p.2)) (hT i _) ?_
    ((T.contMDiff_self i).mdifferentiableAt (by simp)) hd.differentiableAt.mdifferentiableAt
  refine Manifold.Orientation.preservesAt_ofModel_of_det_pos _ ?_
  rw [hd.fderiv]
  change 0 < LinearMap.det
    ((LinearMap.id : ℝ →ₗ[ℝ] ℝ).prodMap ((-1 : ℝ) • (LinearMap.id : ℂ →ₗ[ℝ] ℂ)))
  rw [LinearMap.det_prodMap, LinearMap.det_id, one_mul, LinearMap.det_smul, LinearMap.det_id,
    mul_one, Complex.finrank_real_complex]
  norm_num

/-- Turning the discs half round keeps a zero framing. -/
theorem isZeroFramed_scale_neg_one (hT : T.IsZeroFramed) :
    (T.scale (-1) (neg_ne_zero.2 one_ne_zero)).IsZeroFramed := by
  refine fun i => ?_
  have hΓ : Knot.IsCoreFamily fun (u : ℝ) (p : ℝ × ℂ) => (p.1,
      (p.2.re : ℂ) * (Circle.exp (π * u) : ℂ) +
        (p.2.im : ℂ) * (Complex.I * (Circle.exp (π * u) : ℂ))) := by
    refine Knot.isCoreFamily_of_frame (a := fun u _ => (Circle.exp (π * u) : ℂ))
      (b := fun u _ => Complex.I * (Circle.exp (π * u) : ℂ)) ?_ ?_ (fun _ _ => rfl)
      (fun _ _ => rfl) fun u _ => ?_
    · simp only [Circle.coe_exp]
      exact Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp
        (contDiff_const.mul contDiff_fst)).mul contDiff_const)
    · simp only [Circle.coe_exp]
      exact contDiff_const.mul (Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp
        (contDiff_const.mul contDiff_fst)).mul contDiff_const))
    · rw [mul_left_comm, ← Complex.normSq_eq_conj_mul_self, Circle.normSq_coe]
      simp
  obtain ⟨F, hF, hFt⟩ := T.exists_isSmoothFamily_of_isCoreFamily i hΓ (c := fun t => (t, 1))
    (contDiff_id.prodMk contDiff_const) 0 (D := T.parallel i)
    (fun t => by simp [Knot.Tube.parallel])
  refine (T.parallelHomology_eq_one_iff_of_isSmoothFamily
    (T.scale (-1) (neg_ne_zero.2 one_ne_zero)) i F hF (fun u t => ?_) (fun t => ?_)
    fun t => ?_).1 (hT i)
  · rw [hFt]
    exact T.apply_isCoreFamily_notMem_range i hΓ u (p := (t, 1)) one_ne_zero
  · simp [hFt]
  · simp [hFt, scale_neg_one_apply, Circle.coe_exp, Complex.exp_pi_mul_I]

end HalfTurn

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {K : Knot.Link (𝓡 3) M 1} {d : ℕ} {T : Knot.Tube K} {θ : M → ℂ} {H : ℝ → M ≃ₜ M}
  {G : Fin d → ℝ × ℝ → M}

namespace IsPageTunnels

variable (h : IsPageTunnels θ H T G)
include h

omit [T2Space M] in
/-- **The angle**: on the complement it is the opposite of the angle of the pages, it reads the
boundary torus of the turned tube, and in the tunnels it is the arc tangent of the first
coordinate. -/
theorem exists_angle (hθ : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ) ∞ θ (⋃ j, range (K j))ᶜ) :
    ∃ A : M → Circle, (∀ x ∉ ⋃ j, range (K j), (A x : ℂ) = -θ x) ∧
      ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ) ∞ (fun x => (A x : ℂ)) (⋃ j, range (K j))ᶜ ∧
      ContinuousOn A (⋃ j, range (K j))ᶜ ∧
      (∀ a s : ℝ, A (T.scale (-1) (neg_ne_zero.2 one_ne_zero) 0 (a, (Circle.exp s : ℂ))) =
        Circle.exp s) ∧
      ∀ i v, A (pageTunnel H G i v) = Circle.exp (Real.arctan (v 0)) := by
  set A : M → Circle := fun x => Circle.exp (Complex.arg (-θ x)) with hA
  have hcoe : ∀ x ∉ ⋃ j, range (K j), (A x : ℂ) = -θ x := fun x hx => by
    have h1 : ‖-θ x‖ = 1 := by rw [norm_neg, h.norm_eq_one x hx]
    rw [hA, Circle.coe_exp]
    simpa [h1] using Complex.norm_mul_exp_arg_mul_I (-θ x)
  have hsm : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ) ∞ (fun x => (A x : ℂ)) (⋃ j, range (K j))ᶜ :=
    hθ.neg.congr hcoe
  refine ⟨A, hcoe, hsm, Topology.IsInducing.subtypeVal.continuousOn_iff.2 hsm.continuousOn,
    fun a s => ?_, fun i v => ?_⟩
  · rw [scale_neg_one_apply]
    refine Subtype.ext ((hcoe _ ?_).trans ?_)
    · rw [mem_iUnion]
      rintro ⟨j, hj⟩
      exact T.apply_notMem_range 0 a (neg_ne_zero.2 (Circle.coe_ne_zero _))
        (Subsingleton.elim j 0 ▸ hj)
    · rw [h.angle_tube _ _ (neg_ne_zero.2 (Circle.coe_ne_zero _))]
      simp
  · have hg := h.mem_page i (v 1, v 2)
    have hout : pageTunnel H G i v ∉ ⋃ j, range (K j) := fun hm => by
      have e := h.isPageTurn.2.2.1 (-Real.arctan (v 0)) _ hm
      rw [pageTunnel, h.turn_neg] at e
      exact hg.2 (e ▸ hm)
    refine Subtype.ext ((hcoe _ hout).trans ?_)
    rw [pageTunnel, h.angle_turn hg.1 hg.2, neg_neg]

omit [T2Space M] in
/-- A point of the closed feet at some angle lies over a point of the page that is in them. -/
theorem strip_of_mem_feet {a : ℝ} {w : ℂ} (hw : ‖w‖ = 1)
    (hm : T 0 (a, w) ∈ ⋃ i, pageTunnel H G i '' closedFeet) :
    ∃ i : Fin d, ∃ p : ℝ × ℝ, |p.2| = 1 ∧ |p.1| ≤ 1 ∧ G i p = T 0 (a, -1) ∧ 0 < -w.re := by
  obtain ⟨i, v, ⟨hz, hr⟩, he⟩ := mem_iUnion.1 hm
  set u := Real.arctan (v 0)
  have hg := h.mem_page i (v 1, v 2)
  have hG : G i (v 1, v 2) = T 0 (a, (Circle.exp (-u) : ℂ) * w) := by
    rw [← h.turn_tube _ _ _ hw.le, ← he, pageTunnel, h.turn_neg]
  have hne : (Circle.exp (-u) : ℂ) * w ≠ 0 :=
    mul_ne_zero (Circle.coe_ne_zero _) (by intro e; simp [e] at hw)
  have hang := hg.1
  rw [hG, h.angle_tube _ _ hne, norm_mul, Circle.norm_coe, hw, one_mul, Complex.ofReal_one,
    div_one] at hang
  refine ⟨i, (v 1, v 2), hz, abs_le_one_iff_mul_self_le_one.2 (by nlinarith [sq_nonneg (v 0)]),
    by rw [hG, hang], ?_⟩
  have e : w = -(Circle.exp u : ℂ) := by
    have e2 : (Circle.exp u : ℂ) * ((Circle.exp (-u) : ℂ) * w) = w := by
      rw [← mul_assoc, ← Circle.coe_mul, ← Circle.exp_add, add_neg_cancel, Circle.exp_zero,
        Circle.coe_one, one_mul]
    rw [← e2, hang, mul_neg_one]
  rw [e, Complex.neg_re, neg_neg, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
  exact Real.cos_arctan_pos _

/-- **The band and the parallel off the feet** of the turned tube. -/
theorem exists_offset : ∃ a₀ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
    (∀ a s : ℝ, |a - a₀| ≤ 2 * δ →
      T.scale (-1) (neg_ne_zero.2 one_ne_zero) 0 (a, (Circle.exp s : ℂ)) ∉
        ⋃ i, pageTunnel H G i '' closedFeet) ∧
    ∀ a : ℝ, T.scale (-1) (neg_ne_zero.2 one_ne_zero) 0 (a, (Circle.exp (π / 2) : ℂ)) ∉
      ⋃ i, pageTunnel H G i '' closedFeet := by
  set S : Fin d × Bool → Set M := fun k =>
    G k.1 '' (Icc (-1) 1 ×ˢ {if k.2 then (1 : ℝ) else -1}) with hS
  have hGc : ∀ i, Continuous (G i) := fun i => by
    rw [show G i = fun p => pageTunnel H G i (WithLp.toLp 2 ![0, p.1, p.2]) from
      funext fun p => (h.pageTunnel_flat i p).symm]
    refine (isOpenEmbedding_chart h.isTunnelCharts i).continuous.comp
      ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => ?_))
    fin_cases j <;> simp <;> fun_prop
  set c : ℝ → M := fun a => T 0 (a, -1)
  have hc : Continuous c := (T.continuous 0).comp (by fun_prop)
  set C : Fin d × Bool → Set ℝ := fun k => c ⁻¹' S k
  have hC : ∀ k, IsClosed (C k) := fun k =>
    (((isCompact_Icc.prod isCompact_singleton).image (hGc k.1)).isClosed).preimage hc
  -- an end of every strip is on the rim
  have hne : ∀ k, (C k).Nonempty := fun k => by
    set b : ℝ := if k.2 then 1 else -1 with hb
    have hb1 : |b| = 1 := by
      rw [hb]
      split_ifs <;> simp
    have hmem := (h.mem_rim_iff ((h.strip_mem_cutPage_iff k.1 (0, b)).1.2 hb1.le)).1
      ((h.strip_mem_cutPage_iff k.1 (0, b)).2.2 hb1.ge)
    obtain ⟨⟨a, w⟩, ⟨-, rfl : w = -1⟩, e⟩ := hmem
    exact ⟨a, ⟨(0, b), ⟨by norm_num, rfl⟩, e.symm⟩⟩
  have hdis : Pairwise (Disjoint on C) := fun k k' hk => by
    refine Disjoint.preimage c (disjoint_left.2 ?_)
    rintro x ⟨p, ⟨-, hp : p.2 = _⟩, rfl⟩ ⟨p', ⟨-, hp' : p'.2 = _⟩, he⟩
    obtain ⟨e, rfl⟩ := h.strip_eq_strip he
    refine hk (Prod.ext e.symm ?_)
    rw [hp] at hp'
    revert hp'
    cases k.2 <;> cases k'.2 <;> norm_num
  -- they do not cover the rim
  obtain ⟨a₀, ha₀⟩ : ∃ a₀, ∀ k, a₀ ∉ C k := by
    by_contra hall
    push Not at hall
    obtain ⟨k₀, -⟩ := hall 0
    have hcl : IsClopen (C k₀) := by
      refine ⟨hC k₀, isClosed_compl_iff.1 ?_⟩
      rw [show (C k₀)ᶜ = ⋃ k : {k // k ≠ k₀}, C k from ?_]
      · exact isClosed_iUnion_of_finite fun k => hC k
      · ext a
        simp only [mem_compl_iff, mem_iUnion, Subtype.exists, exists_prop]
        refine ⟨fun ha => ?_, fun ⟨k, hk, ha⟩ ha' => disjoint_left.1 (hdis hk) ha ha'⟩
        obtain ⟨k, hk⟩ := hall a
        exact ⟨k, fun e => ha (e ▸ hk), hk⟩
    have huniv : C k₀ = univ := hcl.eq_univ (hne k₀)
    obtain ⟨a, ha⟩ := hne (k₀.1, !k₀.2)
    exact disjoint_left.1 (hdis (i := (k₀.1, !k₀.2)) (j := k₀)
      fun e => by simpa using congrArg Prod.snd e) ha (huniv ▸ mem_univ a)
  -- nor near it
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1
    (isClosed_iUnion_of_finite hC).isOpen_compl a₀ (by simpa [mem_iUnion] using ha₀)
  refine ⟨a₀, min (ε / 4) 1, lt_min (by linarith) one_pos, min_le_right _ _,
    fun a s ha hm => ?_, fun a hm => ?_⟩
  · rw [scale_neg_one_apply] at hm
    obtain ⟨i, p, hp, hy, hG, -⟩ := h.strip_of_mem_feet (by rw [norm_neg, Circle.norm_coe]) hm
    refine hball (a := a) (Metric.mem_ball.2 ?_) (mem_iUnion.2 ?_)
    · rw [Real.dist_eq]
      linarith [min_le_left (ε / 4) 1]
    · rcases (abs_eq (zero_le_one' ℝ)).1 hp with e | e
      · exact ⟨(i, true), p, ⟨abs_le.1 hy, by simp [e]⟩, hG⟩
      · exact ⟨(i, false), p, ⟨abs_le.1 hy, by simp [e]⟩, hG⟩
  · rw [scale_neg_one_apply] at hm
    obtain ⟨-, -, -, -, -, hre⟩ := h.strip_of_mem_feet (by rw [norm_neg, Circle.norm_coe]) hm
    rw [Complex.neg_re, neg_neg, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
      Real.cos_pi_div_two] at hre
    exact lt_irrefl 0 hre

end IsPageTunnels

end FarFloer.LensSpace

end
