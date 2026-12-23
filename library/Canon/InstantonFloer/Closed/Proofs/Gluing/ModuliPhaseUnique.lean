/-
Near a regular point of a moduli space of index one a phase determines the point.
-/
import Canon.InstantonFloer.Closed.Proofs.Compact.CriticalClassFinite
import Canon.InstantonFloer.Closed.Proofs.Cylinder.HomotopyTermLipschitz
import Canon.InstantonFloer.Closed.Proofs.Gluing.BorderedGlue
import Canon.InstantonFloer.Closed.Proofs.Gluing.IndexOnePiece
import Canon.InstantonFloer.Closed.Proofs.Gluing.IndexTwoTest
import Canon.InstantonFloer.Closed.Proofs.Gluing.IndexZeroIsolation
import Canon.InstantonFloer.Closed.Proofs.Gluing.ModuliNear
import Canon.InstantonFloer.Closed.Proofs.Gluing.ReadingForm
import Canon.InstantonFloer.Closed.Proofs.Gluing.SegmentUnique
import Canon.InstantonFloer.Closed.Proofs.Gluing.WindowTestPath
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.BorderedLine

/-!
# A phase near a point of a moduli space of index one

Along a regular solution of index one some bump times the gradient of a perturbation, moved to the
moving frame, is a smooth test path orthogonal to the orbits which does not annihilate the line
of kernel.  So the adjoint equation is solvable up to it, two solutions near the first with the
same start and the same pairing with it are equal, and the pairing is a continuous function on the
moduli space which is injective near the point.  A curve through the point thus fills a
neighbourhood of it.

## Main results

* `FarTopology.InstantonClosed.exists_norm_movingHessian_homotopy_sub_le`: the linearised field is
  Lipschitz in the connection.
* `FarTopology.InstantonClosed.exists_testPath_moving`: the test path.
* `FarTopology.InstantonClosed.exists_phase_injOn`: the phase.
* `FarTopology.InstantonClosed.image_Ioo_mem_nhds_moduliSpace`: curves fill neighbourhoods.
-/

open Set Module MeasureTheory Filter Topology UniformSpace InstantonFloer.Closed
open scoped Manifold ContDiff Quaternion RealInnerProductSpace BoundedContinuousFunction Matrix

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

open Cylinder

/-- A continuous function that is injective near a point makes each curve through the point fill
a neighbourhood of it. -/
theorem image_Ioo_mem_nhds_of_injOn {X : Type*} [TopologicalSpace X] {Φ : X → ℝ} {G : ℝ → X}
    {U : Set X} {ε : ℝ} (hΦ : Continuous Φ) (hU : U ∈ 𝓝 (G 0)) (hi : InjOn Φ U)
    (hc : ContinuousOn G (Icc (-1) 1)) (hG : InjOn G (Icc (-1) 1)) (hε : 0 < ε) :
    G '' Ioo (-ε) ε ∈ 𝓝 (G 0) := by
  have h0 : Icc (-1 : ℝ) 1 ∈ 𝓝 (0 : ℝ) := Icc_mem_nhds (by norm_num) one_pos
  obtain ⟨η, hη, hb⟩ := Metric.eventually_nhds_iff.1
    ((eventually_mem_set.2 h0).and ((hc.continuousAt h0).eventually hU))
  set r := min (η / 2) ε
  have hr : 0 < r := lt_min (half_pos hη) hε
  have hin : ∀ s ∈ Icc (-r) r, s ∈ Icc (-1 : ℝ) 1 ∧ G s ∈ U := fun s hs => hb (by
    rw [Real.dist_eq, sub_zero]
    exact lt_of_le_of_lt ((abs_le.2 hs).trans (min_le_left _ _)) (half_lt_self hη))
  have hgc : ContinuousOn (fun s => Φ (G s)) (Icc (-r) r) :=
    hΦ.comp_continuousOn (hc.mono fun s hs => (hin s hs).1)
  have hgi : InjOn (fun s => Φ (G s)) (Icc (-r) r) := fun s hs t ht h =>
    hG (hin s hs).1 (hin t ht).1 (hi (hin s hs).2 (hin t ht).2 h)
  have h0r : (0 : ℝ) ∈ Icc (-r) r := ⟨by linarith, hr.le⟩
  have hl : -r ∈ Icc (-r) r := left_mem_Icc.2 (by linarith)
  have hr' : r ∈ Icc (-r) r := right_mem_Icc.2 (by linarith)
  have himg : (fun s => Φ (G s)) '' Ioo (-r) r ∈ 𝓝 (Φ (G 0)) := by
    rcases hgc.strictMonoOn_of_injOn_Icc' (by linarith) hgi with hm | hm
    · exact mem_of_superset (Ioo_mem_nhds (hm hl h0r (by linarith)) (hm h0r hr' hr))
        (intermediate_value_Ioo (by linarith) hgc)
    · exact mem_of_superset (Ioo_mem_nhds (hm h0r hr' hr) (hm hl h0r (by linarith)))
        (intermediate_value_Ioo' (by linarith) hgc)
  refine mem_of_superset (inter_mem hU (hΦ.continuousAt.preimage_mem_nhds himg)) ?_
  rintro y ⟨hyU, s, hs, hsy⟩
  exact ⟨s, ⟨by linarith [hs.1, min_le_right (η / 2) ε],
    by linarith [hs.2, min_le_right (η / 2) ε]⟩,
    hi (hin s (Ioo_subset_Icc_self hs)).2 hyU hsy⟩

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}
  {P : PerturbationFamily e} {π : P.Element} {P' : PerturbationFamily e'} {π' : P'.Element}
  {H : Homotopy P π P' π'}

/-- **The linearised field of interpolating data is Lipschitz in the connection**, uniformly in
time, in square mean. -/
theorem exists_norm_movingHessian_homotopy_sub_le {K₂ : ℝ}
    (hD : IsSliceData e H.frame H.baseGradient K₂) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ t {A A' : Form M} (hA : IsConnection A) (hA' : IsConnection A') (ρ : ℝ), 0 < ρ →
      (∀ a x, ‖A' a x - A a x‖ ≤ ρ) → ∀ u : formFields e,
        ‖movingHessian hD.smooth hD.slope t hA' u - movingHessian hD.smooth hD.slope t hA u‖ ≤
          K * ρ * ‖u‖ := by
  obtain ⟨C, hC, hterm⟩ := Cylinder.exists_norm_homotopyTerm_sub_le H
  obtain ⟨Cr, hCr1, hCr⟩ := exists_rootWeight_bound H
  have hCr0 : 0 ≤ Cr := zero_le_one.trans hCr1
  refine ⟨Cr * C * Cr, by positivity, fun t A A' hA hA' ρ hρ hd u => ?_⟩
  set f := H.frame t
  set v : PairFields e := scaleFields e (rootWeight H t) u.1
  set w : PairFields f := (frameFields e f).symm v
  have hr : ∀ x, rootDensity e f x ≠ 0 := fun x => (rootDensity_pos e f x).ne'
  have hvw : v = frameFields e f w := ((frameFields e f).apply_symm_apply v).symm
  have hw : toPair w = toPair u.1 := by
    rw [toPair_frameFields_symm, toPair_scaleFields]
    refine Prod.ext (funext fun x => ?_) (funext fun a => funext fun x => ?_) <;>
      simp [rootWeight, f, smul_smul, inv_mul_cancel₀ (hr x)]
  have hop : ∀ {C : Form M} (hC : IsConnection C),
      (toPair (movingHessian hD.smooth hD.slope t hC u : PairFields e)).2 =
        (H.operatorAt t C (toPair u.1)).2 := fun hC => by
    simp only [movingHessian, LinearMap.comp_apply, Submodule.subtype_apply, toPair_formProj,
      toPair_liftPairMap]
    rfl
  set D := homotopyTerm H t hA v - homotopyTerm H t hA' v with hDdef
  have heq : movingHessian hD.smooth hD.slope t hA' u - movingHessian hD.smooth hD.slope t hA u =
      scaleForms e (invRootWeight H t) (formProj D) := by
    refine formFields_ext (funext fun a => funext fun x => ?_)
    rw [coe_scaleForms, toPair_scaleFields, toPair_formProj, Submodule.coe_sub, map_sub,
      Prod.snd_sub, hop hA', hop hA]
    have hD' : D = (frameHessian e f v - homotopyTerm H t hA' v) -
        (frameHessian e f v - homotopyTerm H t hA v) := by
      rw [hDdef]
      abel
    rw [hD', map_sub, hvw, toPair_frameHessian_sub_homotopyTerm,
      toPair_frameHessian_sub_homotopyTerm, hw]
    simp [invRootWeight, f, smul_sub, smul_smul, inv_mul_cancel₀ (hr x)]
  rw [heq]
  refine (norm_scaleFields_le _ hCr0 (fun x => (hCr t x).2) _).trans ?_
  refine (mul_le_mul_of_nonneg_left ((norm_formProj_le _).trans ?_) hCr0).trans_eq
    (show Cr * (C * ρ * (Cr * ‖u‖)) = Cr * C * Cr * ρ * ‖u‖ by ring)
  rw [hDdef, ← norm_neg, neg_sub]
  exact (hterm t hA hA' ρ hρ hd v).trans (mul_le_mul_of_nonneg_left
    (norm_scaleFields_le _ hCr0 (fun x => (hCr t x).1) u.1) (by positivity))

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
/-- A field of matrices against forms is its transpose against them. -/
theorem sum_inner_matForm_transpose (T : M → Matrix (Fin 3) (Fin 3) ℝ) (v g : Form M) (x : M) :
    ∑ a, ⟪v a x, matForm (fun y => (T y).transpose) g a x⟫ =
      ∑ a, ⟪matForm T v a x, g a x⟫ := by
  simp only [matForm, Matrix.transpose_apply, inner_sum, sum_inner, real_inner_smul_left,
    real_inner_smul_right]
  rw [Finset.sum_comm]

variable [ConnectedSpace M] {α β : Form M} {A : ℝ → Form M}

/-- **The test path.**  Along a solution from an irreducible connection a bump times a gradient
moved to the moving frame is a bounded smooth path, orthogonal to the orbits, which does not
annihilate a section of the kernel other than zero. -/
theorem exists_testPath_moving (hflow : H.IsFlowLine α β A) (hα : IsConnection α)
    (hβ : IsConnection β) (hirr : IsIrreducible e α) {k : PairPath M} (hk : k ∈ sections e)
    (hk0 : H.linearizedOperator A k = 0) (hne : k ≠ 0) :
    ∃ (ρ : ℝ → ℝ) (R : ℝ) (G : ℝ → Form M), ContDiff ℝ ∞ ρ ∧ 0 ≤ R ∧
      (∀ t, R < |t| → ρ t = 0) ∧ IsSmoothPath G ∧ (∀ t, IsConnection (G t)) ∧
      (∀ t, ρ t ≠ 0 → ∀ ψ : M → ℍ[ℝ], ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ψ → (∀ x, (ψ x).re = 0) →
        l2Inner e (covDeriv (H.frame t) (A t) ψ) (G t) = 0) ∧
      ∫ t, ρ t * l2Inner e (k t).2 (G t) ≠ 0 := by
  classical
  obtain ⟨Q⟩ := InstantonFloer.Closed.nonempty_perturbationSpace (e := e)
  obtain ⟨t₀, b, hb, horth, hpos⟩ := exists_readingForm hflow hα hβ hirr hk hk0 hne
  have hT := contMDiff_transition_path_inv (e := e) (F := H.frame) H.smooth_frame
  set Ae : ℝ → Form M := fun t => matForm ((H.frame t).transition e) (A t)
  have hAe : ∀ t, IsConnection (Ae t) := fun t => isConnection_matForm (H.frame t) e (hflow.1 t)
  have hAes : IsSmoothPath Ae := isSmoothPath_matForm hT hflow.2.1
  have hkc : ∀ t, IsConnection (k t).2 := fun t a =>
    ⟨contMDiff_slice (F := fun s x => (k s).2 a x) (hk.2.1 a) t, fun x => (hk.2.2.1 t x).2 a⟩
  -- a gradient which does not annihilate the vector at the time
  obtain ⟨i, hi⟩ : ∃ i, l2Inner e (Q.grad i (Ae t₀))
      (matForm ((H.frame t₀).transition e) (k t₀).2) ≠ 0 := by
    by_contra! hall
    obtain ⟨ξ, hξ, -, hcov⟩ := exists_covDeriv_eq_of_orthogonal_gradients e Q (hAe t₀)
      ((isIrreducible_matForm_iff (H.frame t₀) (A t₀)).2
        (isIrreducible_solution_of_start H hflow hα hβ hirr t₀))
      (isConnection_matForm (H.frame t₀) e (hkc t₀)) hall
    have h : covDeriv (H.frame t₀) (A t₀) ξ = (k t₀).2 := by
      have h' := congrArg (matForm (e.transition (H.frame t₀))) hcov
      rwa [← covDeriv_matForm, matForm_transition_symm, matForm_transition_symm] at h'
    exact hpos.ne' (h ▸ horth ξ hξ)
  set q : Q.toPerturbationFamily.Element := ⟨Pi.single i 1,
    summable_of_ne_finset_zero (s := {i}) fun j hj => by
      simp [Pi.single_eq_of_ne (Finset.notMem_singleton.1 hj)]⟩
  have hq : ∀ B, Q.gradient q B = Q.grad i B := fun B => funext fun a => funext fun x => by
    show ∑' j, (Pi.single i 1 : ℕ → ℝ) j • Q.grad j B a x = _
    rw [tsum_eq_single i fun j hj => by simp [Pi.single_eq_of_ne hj]]
    simp
  -- the gradient along the path cut off far out
  let σ : ContDiffBump t₀ := ⟨2, 3, two_pos, by norm_num⟩
  let η : ContDiffBump t₀ := ⟨1, 2, one_pos, one_lt_two⟩
  set R := |t₀| + 3
  have hfar : ∀ t, R < |t| → 3 ≤ dist t t₀ := fun t ht => by
    rw [Real.dist_eq]
    linarith [abs_sub_abs_le_abs_sub t t₀]
  set A' : ℝ → Form M := fun t => σ t • Ae t
  have hA' : ∀ t, IsConnection (A' t) := fun t => (hAe t).smul _
  have hp : IsBddPairPath e fun t => ((0 : M → ℍ[ℝ]), A' t - 0) := by
    convert isBddPairPath_cutOff_smul e σ.contDiff (R := R)
      (fun t ht => σ.zero_of_le_dist (hfar t ht)) hAes
      (fun t _ a x => ((hAe t) a).2 x) using 1
    funext t
    simp [A']
  have hgs : IsSmoothPath fun t => Q.gradient q (A' t) := fun a => by
    have h := (isBddPairPath_toPair isConnection_trivial
      (isBddFieldPath_gradient Q.toPerturbationFamily isConnection_trivial hA' hp q).1).smooth_snd a
    simpa only [toPair_formField] using h
  set G : ℝ → Form M := fun t =>
    matForm (fun x => ((H.frame t).transition e x).transpose) (Q.gradient q (A' t))
  have hGs : IsSmoothPath G := isSmoothPath_matForm (fun a b => hT b a) hgs
  have hGc : ∀ t, IsConnection (G t) := fun t => fun a =>
    ⟨contMDiff_slice (F := fun s x => G s a x) (hGs a) t, fun x => by
      simp [G, matForm, Fin.sum_univ_three,
        fun j => (Q.isConnection_gradient q (hA' t) j).2 x]⟩
  have hpair : ∀ (t : ℝ) (v : Form M), l2Inner e v (G t) =
      l2Inner e (matForm ((H.frame t).transition e) v) (Q.gradient q (A' t)) := fun t v =>
    integral_congr_ae (ae_of_all _ fun x => sum_inner_matForm_transpose _ v _ x)
  have hσ1 : ∀ t, η t ≠ 0 → σ t = 1 := fun t ht => σ.one_of_mem_closedBall
    (Metric.mem_closedBall.2 (le_of_not_gt fun h => ht (η.zero_of_le_dist h.le)))
  have hne₀ : η t₀ * l2Inner e (k t₀).2 (G t₀) ≠ 0 := by
    rw [η.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one), one_mul, hpair]
    simp only [A', σ.one_of_mem_closedBall (Metric.mem_closedBall_self two_pos.le), one_smul, hq]
    rwa [l2Inner_comm]
  obtain ⟨ρ, _, _, hρ, -, -, hint⟩ := exists_bump_integral_ne_zero
    (F := fun t => η t * l2Inner e (k t).2 (G t))
    (η.continuous.mul (continuous_l2Inner_family (fun a => (hk.2.1 a).continuous)
      fun a => (hGs a).continuous)) hne₀
  refine ⟨fun t => ρ t * η t, R, G, hρ.mul η.contDiff, by positivity,
    fun t ht => mul_eq_zero_of_right _ (η.zero_of_le_dist (le_trans (by norm_num) (hfar t ht))),
    hGs, hGc, fun t ht ψ hψ hre => ?_, by simpa only [mul_assoc] using hint⟩
  rw [hpair, ← covDeriv_matForm]
  simp only [A', hσ1 t (right_ne_zero_of_mul ht), one_smul]
  rw [l2Inner_comm]
  have hψ₀ : IsSmoothPair (ψ, (0 : Form M)) :=
    ⟨hψ, hre, fun _ => ⟨contMDiff_const, fun _ => rfl⟩⟩
  set p : functionFields e :=
    ⟨ofPair e (ψ, 0) hψ₀, mem_functionFields.2 (by rw [toPair_ofPair])⟩
  have horb := inner_gradientFieldForm_gaugeEnd (Q := Q.toPerturbationFamily) q (hAe t) p
  rw [Submodule.coe_inner, inner_eq_l2Inner_of_fst_eq_zero (mem_formFields.1
    (gradientFieldForm Q.toPerturbationFamily q (hAe t)).2), toPair_gaugeEnd] at horb
  simpa [gradientFieldForm, p, Ae, toPair_ofPair] using horb

variable {d : OrientationData P π} {d' : OrientationData P' π'}
  {a : IrreducibleCriticalClass P π} {c : IrreducibleCriticalClass P' π'}

omit [T2Space M] [ConnectedSpace M] in
/-- A phase with a test path of compact support is continuous on paths of coefficients. -/
theorem continuous_phase {ρ : ℝ → ℝ} (hρ : Continuous ρ) {R : ℝ}
    (hρs : ∀ s, R < |s| → ρ s = 0) {G : ℝ → Form M} (hG : IsSmoothPath G) :
    Continuous fun F : C(ℝ × M, Fin 3 → ℍ[ℝ]) => neckPhase e ρ 1 (fun _ => G) 0 F := by
  -- only the time origin matters
  rw [show (fun F : C(ℝ × M, Fin 3 → ℍ[ℝ]) => neckPhase e ρ 1 (fun _ => G) 0 F) =
      neckPhase e ρ 1 (fun T t => G (t - T)) 0 from funext fun F => by simp [neckPhase]]
  have hV : ∀ (T : ℝ) i, Continuous fun p : ℝ × M => G (p.1 - T) i p.2 := fun T i =>
    (hG i).continuous.comp ((continuous_fst.sub continuous_const).prodMk continuous_snd)
  choose S hS using fun i => ((isCompact_Icc (a := -R) (b := R)).prod
    (isCompact_univ (X := M))).exists_bound_of_continuousOn (hG i).continuous.continuousOn
  obtain ⟨L, hL, hb⟩ := exists_abs_neckPhase_le (f := e) (κ := (1 : ℝ))
    (V := fun T t => G (t - T)) hρ hρs
    (K := ∑ i, |S i|) (fun T s hs i x => by
      rw [one_mul]
      refine le_trans ?_ ((le_abs_self _).trans (Finset.single_le_sum (f := fun i => |S i|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ i)))
      simpa using hS i (s, x) ⟨abs_le.1 hs, trivial⟩)
    (Finset.sum_nonneg fun i _ => abs_nonneg _)
  refine continuous_iff_continuousAt.2 fun F => Metric.tendsto_nhds.2 fun ε hε => ?_
  filter_upwards [tendsto_pathSpace_iff.1 (tendsto_id (x := 𝓝 F)) R (ε / (L + 1))
    (by positivity)] with F' hF'
  rw [Real.dist_eq, ← neckPhase_sub hρ hρs hV]
  refine lt_of_le_of_lt (hb 0 _ (ε / (L + 1)) (by positivity) fun s hs x => ?_) ?_
  · simpa using hF' s (abs_le.1 hs) x
  · rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith

/-- **The adjoint solutions with a test path** that does not annihilate the line of kernel. -/
theorem exists_hasTestAdjoint_indexOne {K₂ : ℝ} (hD : IsSliceData e H.frame H.baseGradient K₂)
    (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M) (hπ : IsAdmissible P π)
    (hπ' : IsAdmissible P' π') (hreg : H.IsRegular) (hα : α ∈ criticalSet P π ∧ IsIrreducible e α)
    (hβ : β ∈ criticalSet P' π' ∧ IsIrreducible e' β) (hone : IsIndexOneSolution H α β A) :
    ∃ (ρ : ℝ → ℝ) (R : ℝ) (G : ℝ → Form M) (h : ℝ → formFields e) (C : ℝ),
      ContDiff ℝ ∞ ρ ∧ (∀ t, R < |t| → ρ t = 0) ∧ IsSmoothPath G ∧
      Continuous h ∧ (∀ t, R < |t| → h t = 0) ∧
      (∀ t, (toPair (h t : PairFields e)).2 = ρ t • G t) ∧
      (∀ t ψ, ⟪h t, frameGauge (H.frame t) (hone.1.1 t) ψ⟫ = 0) ∧
      0 ≤ C ∧ HasTestAdjoint hD hone.1.1 h C := by
  have := finite_irreducibleCriticalClass_of_isGeneric P π hπ.2
  have := finite_irreducibleCriticalClass_of_isGeneric P' π' hπ'.2
  obtain ⟨δ, hδ⟩ := exists_isShift P π fun A hA _ => hπ.2.1 A hA
  obtain ⟨δ', hδ'⟩ := exists_isShift P' π' fun A hA _ => hπ'.2.1 A hA
  have hflow := hone.1
  obtain ⟨B₀, k₀, u, hB₀, htop, hline, hus, hu0, hker, hk₀w, hk₀ne, hk₀⟩ :=
    exists_indexOneOrderZero H hM hα hβ hδ hδ' hreg hflow hone
  obtain ⟨ρ, R, G, hρ, hR, hρs, hGs, hGc, horth, hint⟩ := exists_testPath_moving hflow hα.1.1
    hβ.1.1 hα.2 hus hker fun h => hu0 (Subtype.ext h)
  have hb : IsBddPairPath e fun t => ρ t • ((0 : M → ℍ[ℝ]), G t) :=
    isBddPairPath_cutOff_smul e hρ hρs hGs fun t _ i x => ((hGc t) i).2 x
  set h : ℝ → formFields e := fun t => formProj (hb.fieldPath t)
  have hcoe : ∀ t, (h t : PairFields e) = hb.fieldPath t := fun t => toPair_injective (by
    rw [toPair_formProj, hb.toPair_fieldPath]
    simp)
  have hh2 : ∀ t, (toPair (h t : PairFields e)).2 = ρ t • G t := fun t => by
    rw [hcoe, hb.toPair_fieldPath]
    rfl
  have hhs : ∀ t, R < |t| → h t = 0 := fun t ht => formFields_ext (by
    rw [hh2, hρs t ht, zero_smul]
    simp)
  have hhc : Continuous h := continuous_iff_continuousAt.2 fun t =>
    (hasDerivAt_formProj_fieldPath hb t).continuousAt
  have hhb : IsBddFieldPath (trivialScale e) fun t => (h t : PairFields e) :=
    (congrArg (IsBddFieldPath (trivialScale e)) (funext hcoe)).mpr
      (hb.isBddFieldPath_fieldPath isConnection_trivial)
  have horth' : ∀ t ψ, ⟪h t, frameGauge (H.frame t) (hflow.1 t) ψ⟫ = 0 := fun t ψ => by
    rw [Submodule.coe_inner, inner_eq_l2Inner_of_fst_eq_zero (mem_formFields.1 (h t).2), hh2,
      toPair_frameGauge]
    by_cases ht : ρ t = 0
    · simp [l2Inner, ht]
    · rw [show l2Inner e (ρ t • G t) (covDeriv (H.frame t) (A t) (toPair ψ.1).1) =
        ρ t * l2Inner e (G t) (covDeriv (H.frame t) (A t) (toPair ψ.1).1) by
          simp [l2Inner, real_inner_smul_left, ← Finset.mul_sum, integral_const_mul],
        l2Inner_comm, horth t ht _ (isSmoothPair_toPair ψ.1).1 (isSmoothPair_toPair ψ.1).2.1,
        mul_zero]
  -- the border
  set w : ℝ → Completion (PairFields e) := fun t =>
    ((scaleFields e (invRootWeight H t) (h t : PairFields e) : PairFields e) :
      Completion (PairFields e))
  have hwc : Continuous w := by
    simpa only [SpectralFlow.SolvableOperator.embed_zero] using
      ((isBddFieldPath_invRootWeight H hhb) 0 0).continuous
  let χ : ContDiffBump (0 : ℝ) := ⟨R + 1, R + 2, by linarith, by linarith⟩
  have hχs : ∀ s, R + 2 < |s| → χ s = 0 := fun s hs => χ.zero_of_le_dist (by simpa using hs.le)
  obtain ⟨q, hq, -⟩ := exists_windowPairing χ.continuous hχs hwc
  have hq' : ∀ v, q v = ∫ t, ⟪w t, v t⟫ := fun v => by
    rw [hq]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    show χ t * ⟪v t, w t⟫ = ⟪w t, v t⟫
    rcases le_or_gt |t| R with ht | ht
    · rw [χ.one_of_mem_closedBall (by simp [χ]; linarith), one_mul, real_inner_comm]
    · simp [w, hhs t ht, Completion.coe_zero]
  have hqk : q k₀ ≠ 0 := by
    rw [hq']
    convert hint using 1
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    show ⟪w t, k₀ t⟫ = _
    rw [hk₀, Completion.inner_coe, inner_scaleFields,
      show scaleFields e (invRootWeight H t) (movingField H u t) =
          ofPair e ((u : PairPath M) t) (isSmoothPair_slice u.2 t) from toPair_injective (by
        rw [movingField, toPair_scaleFields, toPair_frameFields, toPair_ofPair,
          toPair_smoothField]
        refine Prod.ext (funext fun x => ?_) (funext fun i => funext fun x => ?_) <;>
          simp [invRootWeight, smul_smul,
            inv_mul_cancel₀ (rootDensity_pos e (H.frame t) x).ne']),
      inner_eq_l2Inner_of_fst_eq_zero (mem_formFields.1 (h t).2), hh2, toPair_ofPair,
      l2Inner_comm]
    simp [l2Inner, real_inner_smul_right, ← Finset.mul_sum, integral_const_mul]
  obtain ⟨T, hT⟩ := exists_borderedInverse_of_line
    (fun φ => by simpa [movingOrderHessian_zero] using
      continuous_movingOrderHessian e H.frame H.smooth_frame 0 φ)
    (fun g => (mem_pathRightHandSides.1 (htop ▸ Submodule.mem_top : g ∈ pathRightHandSides
      toCompletion (Cylinder.movingHessian e H.frame) B₀)))
    hk₀w (fun v hv => by
      obtain ⟨r, hr⟩ := (finrank_eq_one_iff_of_nonzero'
        (⟨k₀, hk₀w⟩ : pathSolutions toCompletion (Cylinder.movingHessian e H.frame) B₀)
        fun h => hk₀ne (congrArg Subtype.val h)).1 hline ⟨v, hv⟩
      exact ⟨r, (congrArg Subtype.val hr).symm⟩) q hqk
  have hN : ∀ S, 0 ≤ S → ∫ t in -S..S, ‖h t‖ ≤ ∫ t, ‖h t‖ := fun S hS => by
    rw [intervalIntegral.integral_of_le (by linarith)]
    exact setIntegral_le_integral (hhc.norm.integrable_of_hasCompactSupport
      (HasCompactSupport.intro (isCompact_Icc (a := -R) (b := R)) fun t ht => by
        rw [hhs t (lt_of_not_ge fun h => ht (abs_le.1 h)), norm_zero]))
      (ae_of_all _ fun t => norm_nonneg _)
  obtain ⟨C, hC, hadj⟩ := exists_adjointPairs_of_bordered H hD hM (norm_nonneg T)
    (N := ∫ t, ‖h t‖) (integral_nonneg fun t => norm_nonneg _)
  refine ⟨ρ, R, G, h, C, hρ, hρs, hGs, hhc, hhs, hh2, horth', hC,
    hadj hflow hα.1.1 hβ.1.1
      (injective_hessianEnd_of_isNondegenerate hα.1.1 hα.2 (hπ.2.1 _ hα.1))
      (injective_hessianEnd_of_isNondegenerate hβ.1.1 hβ.2
        (hπ'.2.1 _ hβ.1))
      hB₀.apply_coe q (fun g v hv => ?_) (fun g y => ⟨T (g, y), (hT (g, y) _).2 rfl⟩)
      h hhb (R + 1) (fun t ht => hhs t (by linarith)) hN fun k _ hk1 => ?_⟩
  · conv_lhs => rw [(hT (g, q v) v).1 ⟨hv, rfl⟩]
    refine (T.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    exact norm_prod_le_iff.2 ⟨le_add_of_nonneg_right (abs_nonneg _),
      (Real.norm_eq_abs _).le.trans (le_add_of_nonneg_left (norm_nonneg _))⟩
  · rw [← hq', hk1, sub_self, abs_zero]
    norm_num

variable (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M) (hπ : IsAdmissible P π)
  (hπ' : IsAdmissible P' π') (hreg : H.IsRegular) {f f' : Form M → ℝ}
  (hindex : ∀ g ∈ gaugeGroup M, ∀ w,
    H.IsFlowLine (d.rep a) (gaugeTransform e' g (d'.rep c)) w →
      IsIndexOneSolution H (d.rep a) (gaugeTransform e' g (d'.rep c)) w →
        f (d.rep a) - f' (d'.rep c) + 8 * (perturbedChernSimons P π (d.rep a) -
          perturbedChernSimons P' π' (gaugeTransform e' g (d'.rep c))) = 1)
  (hdec : ∀ A : ℕ → ℝ → Form M, (∀ n, ∃ g ∈ gaugeGroup M,
    IsIndexOneSolution H (d.rep a) (gaugeTransform e' g (d'.rep c)) (A n)) →
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ δ > 0, ∃ C : ℕ → List (Fin 3) → ℝ,
      (∀ n j w t i x, ‖e.iteratedDeriv w (formVelocity^[j + 1] (A (φ n)) t i) x‖ ≤
        C j w * Real.exp (-δ * |t|)) ∨
      ∃ S : ℕ → ℝ, (∀ n, 0 ≤ S n) ∧ Tendsto S atTop atTop ∧
        ((∀ n j w t i x, ‖e.iteratedDeriv w (formVelocity^[j + 1] (A (φ n)) t i) x‖ ≤
          C j w * (Real.exp (-δ * |t + S n|) + Real.exp (-δ * |t|))) ∨
        ∀ n j w t i x, ‖e.iteratedDeriv w (formVelocity^[j + 1] (A (φ n)) t i) x‖ ≤
          C j w * (Real.exp (-δ * |t|) + Real.exp (-δ * |t - S n|))))

include hM hπ hπ' hreg hindex hdec

/-- **A phase is injective near each point** of a moduli space of index one of regular data. -/
theorem exists_phase_injOn (x : moduliSpace H d d' a c) :
    ∃ Φ : moduliSpace H d d' a c → ℝ, Continuous Φ ∧ ∃ U ∈ 𝓝 x, InjOn Φ U := by
  obtain ⟨B, g₀, hg₀, hone, hxB⟩ := x.2
  have ha := rep_mem_criticalSet d a
  have hc₀ := gaugeTransform_mem_criticalSet P' π' hg₀ (rep_mem_criticalSet d' c)
  have hci := isIrreducible_gaugeTransform (isIrreducible_rep d' c) hg₀
  obtain ⟨K₂, hK₂, hD⟩ := exists_isSliceData_homotopy (H := H)
  obtain ⟨a₀, C₀, ha₀, hC₀, hw⟩ := exists_density_homotopy_mem_Icc H hD
  obtain ⟨K₄, hK₄, hlip⟩ := exists_norm_movingHessian_homotopy_sub_le hD
  obtain ⟨κ, hκ, hκd⟩ :=
    exists_mul_norm_le_frameGauge_solution hone.1 ha.1 hc₀.1 (isIrreducible_rep d a) hci
  obtain ⟨ρ, R, G, h, C, hρ, hρs, hGs, hhc, hhs, hh2, horth, hC, hadj⟩ :=
    exists_hasTestAdjoint_indexOne hD hM hπ hπ' hreg ⟨ha, isIrreducible_rep d a⟩ ⟨hc₀, hci⟩ hone
  obtain ⟨K, hK⟩ := exists_rate_near_moduliSpace hdec x
  obtain ⟨r₁, hr₁, huniq⟩ := exists_radius_eq_of_readings (e := e) (K := K + (K + K)) (K₁ := K₂)
    (K₃ := 0) (c₀ := 0) hK₂ le_rfl hK₄ ha₀ hκ hC le_rfl hC₀
  refine ⟨fun y => neckPhase e ρ 1 (fun _ => G) 0 y.1,
    (continuous_phase hρ.continuous hρs hGs).comp continuous_subtype_val, _,
    hK.and (eventually_norm_sub_le_moduliSpace hdec hindex x hr₁), ?_⟩
  obtain ⟨νx, nx, hνx, hνx0, hnx, hnxK, hVx, hmx⟩ := hK.self_of_nhds
  rintro y₁ ⟨⟨ν₁, n₁, hν₁, hν₁0, hn₁, hn₁K, -, hm₁⟩, hy₁⟩ y₂
    ⟨⟨ν₂, n₂, hν₂, hν₂0, hn₂, hn₂K, -, hm₂⟩, hy₂⟩ hΦ
  obtain ⟨B₁, g₁, -, hB₁, hyB₁⟩ := y₁.2
  obtain ⟨B₂, g₂, -, hB₂, hyB₂⟩ := y₂.2
  have hp : ∀ {F : C(ℝ × M, Fin 3 → ℍ[ℝ])} {Z : ℝ → Form M},
      (∀ t z i, F (t, z) i = Z t i z) → ∀ t, pathForm F t = Z t :=
    fun hF t => funext fun i => funext fun z => hF t z i
  simp only [hp hxB] at hmx
  simp only [hp hyB₁] at hm₁
  simp only [hp hyB₂] at hm₂
  have hsup : ∀ t i z, ‖B₁ t i z - B t i z‖ ≤ r₁ ∧ ‖B₂ t i z - B t i z‖ ≤ r₁ := fun t i z =>
    ⟨hyB₁ t z i ▸ hxB t z i ▸ hy₁ t z i, hyB₂ t z i ▸ hxB t z i ▸ hy₂ t z i⟩
  have hS₁ := (isPathSolution_homotopy H _ _ _).2 hB₁.1
  have hS₂ := (isPathSolution_homotopy H _ _ _).2 hB₂.1
  set b : ℝ → formFields e := fun t => diffField e (hS₁.1 t) (hS₂.1 t)
  -- equal phases
  have hphase : ∀ S, R < S → ∫ t in -S..S, ⟪b t, h t⟫ = 0 := fun S hS => by
    have hsupp : ∀ t, t ∉ Icc (-S) S → ⟪b t, h t⟫ = 0 := fun t ht => by
      rw [hhs t (hS.trans (lt_of_not_ge fun h => ht (abs_le.1 h))), inner_zero_right]
    rcases le_or_gt (-S) S with hle | hlt
    swap
    · simp [show ∀ t, ⟪b t, h t⟫ = 0 from fun t => by
        rw [hhs t (hS.trans (lt_of_lt_of_le (by linarith) (abs_nonneg t))), inner_zero_right]]
    rw [← integral_eq_intervalIntegral_of_forall hle hsupp]
    have hV : ∀ (_ : ℝ) i, Continuous fun p : ℝ × M => G p.1 i p.2 :=
      fun _ i => (hGs i).continuous
    have h0 : neckPhase e ρ 1 (fun _ => G) 0 (y₂.1 - y₁.1) = 0 := by
      rw [neckPhase_sub hρ.continuous hρs hV, sub_eq_zero]
      exact hΦ.symm
    rw [neckPhase, mul_eq_zero] at h0
    refine Eq.trans (integral_congr_ae (ae_of_all _ fun t => ?_)) (h0.resolve_left (by norm_num))
    show ⟪b t, h t⟫ = _
    rw [Submodule.coe_inner, inner_eq_l2Inner_of_fst_eq_zero (mem_formFields.1 (b t).2),
      toPair_diffField, hh2, mul_zero, zero_add]
    simp [l2Inner, real_inner_smul_right, ← Finset.mul_sum, integral_const_mul, pathForm, hyB₁,
      hyB₂]
  have hzero : IsBddPairPath e (0 : PairPath M) := by
    convert isBddPairPath_cutOff_smul e (φ := fun _ => 0) contDiff_const (R := R)
      (fun _ _ => rfl) hGs (fun t h => absurd rfl h) using 1
    funext t
    simp
  have hz : ∀ t, hzero.fieldPath t = 0 := fun t => toPair_injective (by
    rw [hzero.toPair_fieldPath, map_zero]
    rfl)
  have hz' : ∀ t, hzero.timeDeriv.fieldPath t = 0 := fun t => toPair_injective (by
    rw [hzero.timeDeriv.toPair_fieldPath, map_zero]
    simp [timeDeriv]
    exact ⟨rfl, rfl⟩)
  -- a second reading of the parameter alone, with vanishing difference of the parameters
  obtain ⟨-, hB21⟩ := huniq hD hD hD (lo := 0) (hi := 1) zero_le_one
    (fun t ht => frameVelocity_eq_zero_of_notMem H ht) hw
    ((isPathSolution_homotopy H _ _ _).2 hone.1) hS₁ hS₂ hκd
    ![h, fun _ => 0] ![0, 1] (Fin.forall_fin_two.2 ⟨hhc, continuous_const⟩)
    (Fin.forall_fin_two.2 ⟨horth, fun t ψ => by simp⟩) (fun _ => 0) continuous_const
    (fun _ _ => rfl) (fun σ u l r hlr hσ hσs => by
      obtain ⟨p, hp, m, h0, h0', hrow, hrow', hint⟩ := hadj σ u l r hlr hσ hσs
      exact ⟨p, hp, ![m, 0], h0, h0', hrow, fun t z => by simpa [Fin.sum_univ_two] using hrow' t z,
        by simp [Fin.sum_univ_two], hint⟩)
    ⟨0, hzero, ![0, -1], by simp [hz], by simp [hz'],
      fun t ψ => by simp [hz, hz'], fun t z => by simp [hz, hz', Fin.sum_univ_two],
      by simp [hz, Fin.sum_univ_two], fun S _ => by simp [hz]⟩
    (fun t => νx t + (ν₁ t + ν₂ t)) (fun t => nx t + (n₁ t + n₂ t)) (hνx.add (hν₁.add hν₂))
    (fun t => add_nonneg (hνx0 t) (add_nonneg (hν₁0 t) (hν₂0 t)))
    (fun t => (hnx t).add ((hn₁ t).add (hn₂ t)))
    (fun t => ⟨add_nonneg (hnxK t).1 (add_nonneg (hn₁K t).1 (hn₂K t).1),
      add_le_add (hnxK t).2 (add_le_add (hn₁K t).2 (hn₂K t).2)⟩)
    (fun t z i j => (hVx t z i j).trans (le_add_of_nonneg_right
      (add_nonneg (hν₁0 t) (hν₂0 t))))
    (fun t i z => (hmx t i z).trans (le_add_of_nonneg_right
      (add_nonneg (hν₁0 t) (hν₂0 t))))
    (fun t i z => ⟨(hm₁ t i z).trans (by linarith [hνx0 t, hν₂0 t]),
      (hm₂ t i z).trans (by linarith [hνx0 t, hν₁0 t])⟩)
    (r := r₁) (s := 0) hr₁ le_rfl hsup (fun t => by simp)
    (fun t => hlip t (hone.1.1 t) (hS₁.1 t) r₁ hr₁ (fun i z => (hsup t i z).1) (b t))
    (Fin.forall_fin_two.2 ⟨by
      filter_upwards [eventually_gt_atTop R] with S hS
      simpa using hphase S hS, .of_forall fun S => by simp⟩)
  refine Subtype.ext (ContinuousMap.ext fun p => funext fun i => ?_)
  obtain ⟨t, z⟩ := p
  rw [hyB₁, hyB₂, hB21]

/-- **Curves fill neighbourhoods** in a moduli space of index one of regular data. -/
theorem image_Ioo_mem_nhds_moduliSpace {G : ℝ → moduliSpace H d d' a c}
    (hc : ContinuousOn G (Icc (-1) 1)) (hi : InjOn G (Icc (-1) 1)) {x : moduliSpace H d d' a c}
    (h0 : G 0 = x) {ε : ℝ} (hε : 0 < ε) : G '' Ioo (-ε) ε ∈ 𝓝 x := by
  subst h0
  obtain ⟨Φ, hΦ, U, hU, hUi⟩ := exists_phase_injOn hM hπ hπ' hreg hindex hdec (G 0)
  exact image_Ioo_mem_nhds_of_injOn hΦ hU hUi hc hi hε

end FarTopology.InstantonClosed

end
