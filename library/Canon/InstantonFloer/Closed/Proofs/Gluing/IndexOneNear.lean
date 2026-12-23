/-
Paths near a regular solution of index one keep its line of kernel and its sign.
-/
import Canon.InstantonFloer.Closed.Proofs.Cylinder.HomotopyTermLipschitz
import Canon.InstantonFloer.Closed.Proofs.Gluing.IndexOnePair
import Canon.InstantonFloer.Closed.Proofs.Gluing.IndexOnePiece
import Canon.InstantonFloer.Closed.Proofs.Gluing.ModuliEndSign
import Canon.InstantonFloer.Closed.Proofs.Gluing.MovingSwitchTheory
import Canon.InstantonFloer.Closed.Proofs.Gluing.NearFraming
import Canon.InstantonFloer.Closed.Proofs.Gluing.PlaneTransfer
import Canon.InstantonFloer.Closed.Proofs.Gluing.SolutionSigns
import Canon.InstantonFloer.Closed.Proofs.Gluing.BorderedPathKernel
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.BorderedLine
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.SolutionCurve

/-!
# Paths near a regular solution of index one

Along a regular solution of index one the linearised equation in square mean, bordered by the
product with its kernel vector, is uniquely solvable, and the term beside the moving Hessian is
Lipschitz in the supremum of the path.  So along all paths uniformly near the solution the
operator is onto on the sections of the orientations and has one line of kernel, spanned by a
section near the kernel vector in square mean at every time.  Evaluations at the points of an open
set are positive on such sections outside a small set of points, so frequently many of them share a
positive evaluation.  Hence their signs are one along segments, and also when the late end moves.

## Main results

* `FarTopology.InstantonClosed.exists_mem_frequently_mem`: points in frequently many large sets.
* `FarTopology.InstantonClosed.exists_evalSet`: evaluations positive off a small set.
* `FarTopology.InstantonClosed.isPathFraming_of_kernelLine`: framings by one evaluation.
* `FarTopology.InstantonClosed.exists_radius_kernel_near`: the line of kernel nearby.
* `FarTopology.InstantonClosed.isPathSign_iff_isIndexOneSign_of_kernelLine`: the sign of a line.
* `FarTopology.InstantonClosed.isIndexOneSign_of_near_segment`: one sign along segments.
* `FarTopology.InstantonClosed.exists_radius_isIndexOneSign_near`: the sign nearby.
-/

open Set Filter Topology MeasureTheory Module UniformSpace InstantonFloer.Closed
open FarTopology.InstantonClosed.Cylinder
open SingularInstanton (Border)
open scoped Manifold ContDiff Quaternion RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

/-- In a set of finite measure a set and frequently many sets of a sequence, all of nearly full
measure, have a common point. -/
theorem exists_mem_frequently_mem {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {U G₀ : Set Ω} {G : ℕ → Set Ω} (hU : 0 < μ.real U)
    (h₀ : μ.real (U \ G₀) ≤ μ.real U / 4) (hG : ∀ n, μ.real (U \ G n) ≤ μ.real U / 4) :
    ∃ x ∈ U, x ∈ G₀ ∧ ∃ᶠ n in atTop, x ∈ G n := by
  by_contra hne
  push Not at hne
  set S : ℕ → Set Ω := fun N => {x | x ∈ U ∧ ∀ n, N ≤ n → x ∉ G n}
  have hS : Monotone S := fun a b hab x hx => ⟨hx.1, fun n hn => hx.2 n (hab.trans hn)⟩
  have hsub : U ⊆ (U \ G₀) ∪ ⋃ N, S N := fun x hx => by
    by_cases h : x ∈ G₀
    · obtain ⟨N, hN⟩ := eventually_atTop.1 (hne x hx h)
      exact Or.inr (mem_iUnion.2 ⟨N, hx, hN⟩)
    · exact Or.inl ⟨hx, h⟩
  have hle : μ (⋃ N, S N) ≤ ENNReal.ofReal (μ.real U / 4) := by
    rw [hS.measure_iUnion]
    refine iSup_le fun N => ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by positivity)
      |>.2 ?_
    exact (measureReal_mono (s₂ := U \ G N) fun x hx => ⟨hx.1, hx.2 N le_rfl⟩).trans (hG N)
  have h1 : μ.real (⋃ N, S N) ≤ μ.real U / 4 := ENNReal.toReal_le_of_le_ofReal (by positivity) hle
  have h2 := (measureReal_mono (μ := μ) hsub).trans (measureReal_union_le _ _)
  linarith

/-- **The bordered inverse of an equation onto with one line of solutions**, by a functional which
does not vanish on a solution. -/
theorem exists_borderedInverse_of_finrank_eq_one {S X : Type*} [AddCommGroup S] [Module ℝ S]
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X] {i : S →ₗ[ℝ] X}
    {A : ℝ → S →ₗ[ℝ] X} (hA : ∀ φ, Continuous fun t => A t φ) {B : ℝ →ᵇ (X →L[ℝ] X)}
    (htop : pathRightHandSides i A B = ⊤) (hfin : finrank ℝ (pathSolutions i A B) = 1)
    {k : ℝ →ᵇ X} (hk : IsWeakPath i A B 0 k) (hne : k ≠ 0) (Q : (ℝ →ᵇ X) →L[ℝ] ℝ)
    (hQ : Q k ≠ 0) :
    ∃ R : (ℝ →ᵇ X) × ℝ →L[ℝ] (ℝ →ᵇ X),
      ∀ w (v : ℝ →ᵇ X), (IsWeakPath i A B w.1 v ∧ Q v = w.2) ↔ v = R w := by
  refine exists_borderedInverse_of_line hA (fun g => ?_) hk (fun v hv => ?_) Q hQ
  · obtain ⟨z, hz, hzg⟩ : g ∈ pathRightHandSides i A B := htop ▸ Submodule.mem_top
    have hzw := mem_weakGraph.1 hz
    rw [show z.1 = g from hzg] at hzw
    exact ⟨z.2, hzw⟩
  · obtain ⟨r, hr⟩ := (finrank_eq_one_iff_of_nonzero' (⟨k, hk⟩ : pathSolutions i A B)
      fun h => hne (congrArg Subtype.val h)).1 hfin ⟨v, hv⟩
    exact ⟨r, (congrArg Subtype.val hr).symm⟩

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}

omit [T2Space M] in
/-- **Evaluations positive on the paths near one in square mean**: at one time and in one
direction, at the points of an open set outside a set of measure controlled by the square of the
distance. -/
theorem exists_evalSet {k : PairPath M} (hk : k ∈ sections e) (hne : k ≠ 0) :
    ∃ (t : ℝ) (U : Set M) (q : M → PairPath M → ℝ) (W : ℝ),
      0 < (Manifold.frameVolume e.toFun).real U ∧ (∀ x, q x ∈ evalForms M) ∧
      ∀ u ∈ sections e, (Manifold.frameVolume e.toFun).real (U \ {x | 0 < q x u}) ≤
        W * ∫ x, pairInner (u t - k t) (u t - k t) x ∂Manifold.frameVolume e.toFun := by
  obtain ⟨q₀, ⟨p, w, rfl⟩, hpos⟩ := exists_evalForms_pos hne
  set q : M → PairPath M → ℝ := fun x u =>
    ⟪(u p.1).1 x, w.1⟫ + ∑ a, ⟪(u p.1).2 a x, w.2 a⟫ with hq
  set c := q p.2 k / 2
  have hc : 0 < c := half_pos hpos
  have hqc : ∀ {u : PairPath M}, u ∈ sections e → Continuous fun x => q x u := fun {u} hu =>
    ((contMDiff_slice (F := fun t => (u t).1) hu.1 p.1).continuous.inner continuous_const).add
      (continuous_finsetSum _ fun a _ =>
        (contMDiff_slice (F := fun t => (u t).2 a) (hu.2.1 a) p.1).continuous.inner
          continuous_const)
  set U := {x | c < q x k}
  have hUo : IsOpen U := isOpen_lt continuous_const (hqc hk)
  set L := ‖w.1‖ + ∑ a, ‖w.2 a‖
  have hfin := SeibergWitten.isFiniteMeasure_frameVolume (e := e.toFun) e.isFrame
  have := Manifold.isOpenPosMeasure_frameVolume e.isFrame
  refine ⟨p.1, U, q, L ^ 2 / c ^ 2, ENNReal.toReal_pos
    (hUo.measure_pos _ ⟨p.2, half_lt_self hpos⟩).ne' (measure_ne_top _ _),
    fun x => ⟨(p.1, x), w, rfl⟩, fun u hu => ?_⟩
  set g : M → ℝ := pairInner (u p.1 - k p.1) (u p.1 - k p.1)
  have hg0 : ∀ x, 0 ≤ g x := fun x => (sq_nonneg _).trans (norm_sq_le_pairInner_self _ x).1
  have hslice : ∀ {v : PairPath M}, v ∈ sections e → ∀ a, Continuous fun x => (v p.1).2 a x :=
    fun {v} hv a => (contMDiff_slice (F := fun t => (v t).2 a) (hv.2.1 a) p.1).continuous
  have hfst := (contMDiff_slice (F := fun t => (u t).1) hu.1 p.1).continuous
  have hfst' := (contMDiff_slice (F := fun t => (k t).1) hk.1 p.1).continuous
  have hgc : Continuous g :=
    ((hfst.sub hfst').inner (hfst.sub hfst')).add
      (continuous_finsetSum _ fun a _ =>
        ((hslice hu a).sub (hslice hk a)).inner ((hslice hu a).sub (hslice hk a)))
  have hbd : ∀ x, |q x u - q x k| ≤ L * Real.sqrt (g x) := fun x => by
    obtain ⟨h1, h2⟩ := norm_sq_le_pairInner_self (u p.1 - k p.1) x
    rw [show q x u - q x k = ⟪(u p.1).1 x - (k p.1).1 x, w.1⟫ +
        ∑ a, ⟪(u p.1).2 a x - (k p.1).2 a x, w.2 a⟫ by
      simp only [hq, inner_sub_left, Finset.sum_sub_distrib]; ring, add_mul, Finset.sum_mul]
    refine (abs_add_le _ _).trans (add_le_add ?_ ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun a _ => ?_))) <;> rw [mul_comm]
    · exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
        (Real.le_sqrt_of_sq_le h1) (norm_nonneg _))
    · exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
        (Real.le_sqrt_of_sq_le (h2 a)) (norm_nonneg _))
  have hsub : U \ {x | 0 < q x u} ⊆ {x | c ^ 2 ≤ L ^ 2 * g x} := fun x hx => by
    have h1 : c ≤ L * Real.sqrt (g x) :=
      le_trans (by have := hx.1; have := not_lt.1 (show ¬0 < q x u from hx.2)
                   simp only [U, mem_ofPred_eq] at *; linarith [le_abs_self (q x k - q x u)])
        ((abs_sub_comm _ _).trans_le (hbd x))
    exact (pow_le_pow_left₀ hc.le h1 2).trans_eq (by rw [mul_pow, Real.sq_sqrt (hg0 x)])
  have hmk := mul_meas_ge_le_integral_of_nonneg
    (μ := Manifold.frameVolume e.toFun) (f := fun x => L ^ 2 * g x)
    (ae_of_all _ fun x => mul_nonneg (sq_nonneg _) (hg0 x))
    ((continuous_const.mul hgc).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) (c ^ 2)
  rw [integral_const_mul] at hmk
  refine (measureReal_mono hsub).trans ?_
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_comm]
  exact hmk

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
/-- **A framing by one evaluation**, where the operator is onto and the evaluation does not vanish
on its one line of kernel. -/
theorem isPathFraming_of_kernelLine {L : ℝ → Pair M → Pair M}
    (hlin : IsLinearMap ℝ fun u : orientationSubmodule e => pathOperator L (fun _ => 0) u)
    (honto : ∀ f ∈ orientationSubmodule e, ∃ u ∈ orientationSubmodule e,
      pathOperator L (fun _ => 0) u = f) {w : PairPath M} (hw : w ∈ orientationSubmodule e)
    (hDw : pathOperator L (fun _ => 0) w = 0)
    (hspan : ∀ u ∈ orientationSubmodule e, pathOperator L (fun _ => 0) u = 0 →
      ∃ r : ℝ, u = r • w) {q : PairPath M → ℝ} (hq : q ∈ evalForms M) (hne : q w ≠ 0) :
    IsPathFraming e L ⟨0, 1, Fin.elim0, fun u _ => q u, 0⟩ := by
  have hQl := isLinearMap_evalForms (orientationSubmodule e) hq
  have hadd : ∀ u ∈ orientationSubmodule e, ∀ v ∈ orientationSubmodule e,
      q (u + v) = q u + q v := fun u hu v hv => hQl.map_add ⟨u, hu⟩ ⟨v, hv⟩
  have hsmul : ∀ (r : ℝ), ∀ u ∈ orientationSubmodule e, q (r • u) = r * q u :=
    fun r u hu => hQl.map_smul r ⟨u, hu⟩
  refine ⟨Even.zero, fun j => j.elim0, fun i => hq, fun u hu v hv => funext fun i => hadd u hu v hv,
    fun r u hu => funext fun i => hsmul r u hu, fun g hg y => ?_⟩
  obtain ⟨u₀, hu₀, hDu₀⟩ := honto g hg
  set l := (y 0 - q u₀) / q w
  have hD : ∀ r : ℝ, pathOperator L (fun _ => 0) (u₀ + r • w) = g := fun r => by
    have h1 := hlin.map_add ⟨u₀, hu₀⟩ (r • ⟨w, hw⟩)
    rw [hlin.map_smul] at h1
    simpa [hDu₀, hDw] using h1
  refine ⟨(u₀ + l • w, Fin.elim0),
    ⟨Submodule.add_mem _ hu₀ (Submodule.smul_mem _ l hw),
      Prod.ext (by simp [Border.extend, hD]) ?_⟩,
    ?_⟩
  · funext i
    rw [Subsingleton.elim i 0]
    show q (u₀ + l • w) + (0 : Matrix (Fin 1) (Fin 0) ℝ).mulVec Fin.elim0 0 = y 0
    rw [Matrix.zero_mulVec, Pi.zero_apply, add_zero,
      hadd u₀ hu₀ _ (Submodule.smul_mem _ l hw), hsmul l w hw]
    simp [l, hne]
  · rintro ⟨v, z⟩ ⟨hv, hve⟩
    have hDv : pathOperator L (fun _ => 0) v = g := by
      simpa [Border.extend] using congrArg Prod.fst hve
    have hQv : q v = y 0 := by
      have h : q v + (0 : Matrix (Fin 1) (Fin 0) ℝ).mulVec z 0 = y 0 :=
        congrFun (congrArg Prod.snd hve) 0
      simpa [Matrix.mulVec, dotProduct] using h
    obtain ⟨r, hr⟩ := hspan (v - u₀) (Submodule.sub_mem _ hv hu₀) (by
      have h1 := hlin.map_sub ⟨v, hv⟩ ⟨u₀, hu₀⟩
      simpa [hDv, hDu₀] using h1)
    obtain rfl : v = u₀ + r • w := by rw [← hr]; abel
    rw [hadd u₀ hu₀ _ (Submodule.smul_mem _ r hw), hsmul r w hw] at hQv
    have hrl : r = l := by rw [eq_div_iff hne]; linarith
    rw [hrl, Subsingleton.elim z Fin.elim0]

variable {P : PerturbationFamily e} {π : P.Element} {P' : PerturbationFamily e'}
  {π' : P'.Element} (H : Homotopy P π P' π')

omit [T2Space M] in
/-- The square of a slice read in the first frame is bounded by that of the moving field. -/
theorem exists_integral_pairInner_le_movingField : ∃ c : ℝ, 0 ≤ c ∧
    ∀ (u : smoothPaths M) t, ∫ x, pairInner ((u : PairPath M) t) ((u : PairPath M) t) x
      ∂Manifold.frameVolume e.toFun ≤ c * ‖movingField H u t‖ ^ 2 := by
  have hρ := (isSmoothFamily_rootDensity (e := e) H.frame H.smooth_frame).continuous
  obtain ⟨K, hK⟩ := ((isCompact_Icc (a := (-1 : ℝ)) (b := 1)).prod
    (isCompact_univ (X := M))).exists_bound_of_continuousOn
    (hρ.inv₀ fun p => (rootDensity_pos e (H.frame p.1) p.2).ne').continuousOn
  refine ⟨K ^ 2, sq_nonneg _, fun u t => ?_⟩
  have hb : ∀ x, |(rootDensity e (H.frame t) x)⁻¹| ≤ |K| := fun x => by
    rw [frame_eq_clamp H t]
    exact (hK (max (-1) (min 1 t), x)
      ⟨⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩, mem_univ x⟩).trans (le_abs_self K)
  have hpt : ∀ x, smoothField e u t x =
      (rootDensity e (H.frame t) x)⁻¹ • movingField H u t x := fun x => by
    rw [movingField, frameFields_apply, inv_smul_smul₀ (rootDensity_pos _ _ _).ne']
    refine Subtype.ext ?_
    rw [← pairVec_toPair, ← pairVec_toPair, toPair_smoothField, toPair_smoothField]
  rw [← toPair_smoothField (e := e) u t, ← inner_eq_integral_pairInner,
    real_inner_self_eq_norm_sq, ← sq_abs K, ← mul_pow]
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  exact norm_le_mul_of_pointwise (abs_nonneg K) fun x => by
    rw [hpt, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hb x) (norm_nonneg _)

variable [ConnectedSpace M]

omit [ConnectedSpace M] in
/-- The moving Hessian of each field is continuous in time. -/
theorem continuous_movingHessian_apply (φ : PairFields e) :
    Continuous fun t => Cylinder.movingHessian e H.frame t φ := by
  simpa only [movingOrderHessian_zero] using
    continuous_movingOrderHessian e H.frame H.smooth_frame 0 φ

omit [T2Space M] [ConnectedSpace M] in
/-- The fields of a path which is not zero have a functional positive on them. -/
theorem exists_functional_pos_of_fields {u : smoothPaths M} (hu : (u : PairPath M) ≠ 0)
    {k₀ : ℝ →ᵇ Completion (PairFields e)}
    (hk₀ : ∀ t, k₀ t = (movingField H u t : Completion (PairFields e))) :
    ∃ Q : (ℝ →ᵇ Completion (PairFields e)) →L[ℝ] ℝ, 0 < Q k₀ := by
  obtain ⟨t, ht⟩ : ∃ t, k₀ t ≠ 0 := by
    by_contra hall
    push Not at hall
    refine hu (funext fun t => ?_)
    have h0 : movingField H u t = 0 := Completion.coe_injective _
      ((hk₀ t).symm.trans ((hall t).trans Completion.coe_zero.symm))
    rw [← toPair_smoothField (e := H.frame t) u t,
      (frameFields e (H.frame t)).injective (h0.trans (map_zero _).symm), map_zero]
    rfl
  exact ⟨(innerSL ℝ (k₀ t)).comp (BoundedContinuousFunction.evalCLM ℝ t),
    real_inner_self_pos.2 ht⟩

section Near

variable {H} (hπ : IsAdmissible P π) (hπ' : IsAdmissible P' π') {α β : Form M} {A : ℝ → Form M}
  (hα : α ∈ criticalSet P π ∧ IsIrreducible e α) {k : PairPath M} (hks : k ∈ sections e)

include hπ hπ' hα hks in
/-- **The equation bordered by a kernel vector** along a regular solution of index one. -/
theorem exists_kernelBorder (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M)
    (hreg : H.IsRegular) (hβ : β ∈ criticalSet P' π' ∧ IsIrreducible e' β)
    (hone : IsIndexOneSolution H α β A) (hk : k ≠ 0) (hkk : H.linearizedOperator A k = 0)
    (kp : smoothPaths M) (hkp : (kp : PairPath M) = k) :
    ∃ (B₀ : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e)))
      (k₀ : ℝ →ᵇ Completion (PairFields e)) (Q : (ℝ →ᵇ Completion (PairFields e)) →L[ℝ] ℝ)
      (R : (ℝ →ᵇ Completion (PairFields e)) × ℝ →L[ℝ] (ℝ →ᵇ Completion (PairFields e))),
      IsZeroOrderPath isConnection_trivial (fun t => homotopyTerm H t (hone.1.1 t)) B₀ ∧
      (∀ t, k₀ t = (movingField H kp t : Completion (PairFields e))) ∧
      IsWeakPath toCompletion (Cylinder.movingHessian e H.frame) B₀ 0 k₀ ∧ 0 < Q k₀ ∧
      ∀ w (v : ℝ →ᵇ Completion (PairFields e)),
        (IsWeakPath toCompletion (Cylinder.movingHessian e H.frame) B₀ w.1 v ∧ Q v = w.2) ↔
          v = R w := by
  have := finite_irreducibleCriticalClass_of_isGeneric P π hπ.2
  have := finite_irreducibleCriticalClass_of_isGeneric P' π' hπ'.2
  obtain ⟨δ, hδ⟩ := exists_isShift P π fun A hA _ => hπ.2.1 A hA
  obtain ⟨δ', hδ'⟩ := exists_isShift P' π' fun A hA _ => hπ'.2.1 A hA
  have hflow := hone.1
  obtain ⟨B₀, -, -, hB₀, htop, hfin, -⟩ :=
    exists_indexOneOrderZero H hM hα hβ hδ hδ' hreg hflow hone
  obtain ⟨k₀, hk₀, hk₀w, -⟩ := exists_isStrongPath_movingField H hflow.1 hB₀.apply_coe (u := kp)
    (by rwa [hkp]) (by rw [hkp]; exact congrFun hkk)
  obtain ⟨Q, hQ0⟩ := exists_functional_pos_of_fields H (fun h => hk (hkp ▸ h)) hk₀
  obtain ⟨R, hR⟩ := exists_borderedInverse_of_finrank_eq_one
    (i := toCompletion (S := PairFields e)) (A := Cylinder.movingHessian e H.frame) (B := B₀)
    (continuous_movingHessian_apply H) htop hfin (k := k₀) hk₀w
    (fun h => hQ0.ne' (by rw [h, map_zero])) Q hQ0.ne'
  exact ⟨B₀, k₀, Q, R, hB₀, hk₀, hk₀w, hQ0, hR⟩

include hπ hπ' hα in
/-- **The line of kernel where the term is near**: if a bordered equation is uniquely solvable
along one path, the paths with terms near it are onto, with the bordered solution as kernel
line. -/
theorem exists_kernelLine_of_bordered_near {C : ℝ → Form M} {γ : Form M}
    (hγ : γ ∈ criticalSet P' π' ∧ IsIrreducible e' γ) (hC : IsEndPath e α γ C)
    {B₀ B : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
    (hB : IsZeroOrderPath isConnection_trivial (fun t => homotopyTerm H t (hC.1 t)) B)
    {Q : (ℝ →ᵇ Completion (PairFields e)) →L[ℝ] ℝ}
    {R : (ℝ →ᵇ Completion (PairFields e)) × ℝ →L[ℝ] (ℝ →ᵇ Completion (PairFields e))}
    (hR : ∀ w (v : ℝ →ᵇ Completion (PairFields e)),
      (IsWeakPath toCompletion (Cylinder.movingHessian e H.frame) B₀ w.1 v ∧ Q v = w.2) ↔
        v = R w)
    (hsmall : ‖B - B₀‖ * ‖R‖ ≤ 1 / 2) {r₀ : ℝ} (hr₀ : r₀ ≠ 0) :
    (∀ f ∈ orientationSubmodule e, ∃ u ∈ orientationSubmodule e,
      H.linearizedOperator C u = f) ∧
    ∃ (w : smoothPaths M) (x : ℝ →ᵇ Completion (PairFields e)),
      (w : PairPath M) ∈ sections e ∧ (w : PairPath M) ≠ 0 ∧
      H.linearizedOperator C (w : PairPath M) = 0 ∧
      (∀ u ∈ orientationSubmodule e, H.linearizedOperator C u = 0 →
        ∃ r : ℝ, u = r • (w : PairPath M)) ∧
      (∀ t, (movingField H w t : Completion (PairFields e)) = x t) ∧
      IsWeakPath toCompletion (Cylinder.movingHessian e H.frame) B 0 x ∧ Q x = r₀ := by
  obtain ⟨B', Cr, κ, hκ, hB', hKm, hKp, -, -⟩ :=
    exists_homotopyPath_of_ends H α γ hC.1 hC.2.1 hC.2.2.1 hC.2.2.2 hα.1.1 hγ.1.1
  obtain rfl : B' = B := BoundedContinuousFunction.ext fun t =>
    ContinuousLinearMap.coeFn_injective (eq_of_forall_coe (B' t).continuous (B t).continuous
      fun u => by rw [hB'.apply_coe, hB.apply_coe])
  obtain ⟨R', hR'⟩ := exists_borderedInverse_near hR hsmall
  obtain ⟨hxw, hxQ⟩ := (hR' (0, r₀) (R' (0, r₀))).2 rfl
  replace hxQ : Q (R' (0, r₀)) = r₀ := hxQ
  obtain ⟨μp, -, hgp⟩ := exists_isEndGap_hessian isConnection_trivial hγ.1.1
    (injective_hessianEnd_of_isNondegenerate hγ.1.1 hγ.2 (hπ'.2.1 _ hγ.1))
    (endTerm_coe hγ.1.1)
  obtain ⟨μm, -, hgm⟩ := exists_isEndGap_hessian isConnection_trivial hα.1.1
    (injective_hessianEnd_of_isNondegenerate hα.1.1 hα.2 (hπ.2.1 _ hα.1))
    (endTerm_coe hα.1.1)
  have hgm' := isEndGap_movingHessian e e isConnection_trivial
    (H.frame_left (-1) (by norm_num)) hgm
  rw [movedTerm_self (endTerm_coe hα.1.1)] at hgm'
  have hgp' := isEndGap_movingHessian e e' isConnection_trivial (H.frame_right 1 le_rfl) hgp
  obtain ⟨w, hw, hDw, hwx⟩ :=
    exists_sections_eq_homotopy H hC.1 hB hκ hKp hKm hgp' hgm' (x := R' (0, r₀)) hxw
  have hl : ∀ t, t ≤ -(1 : ℝ) → H.frame t = H.frame (-1) := fun t ht => by
    rw [H.frame_left t (by linarith), H.frame_left (-1) (by norm_num)]
  have hr : ∀ t, (1 : ℝ) ≤ t → H.frame t = H.frame 1 := fun t ht => by
    rw [H.frame_right t ht, H.frame_right 1 le_rfl]
  have hD := isMovingOperator_linearizedOperator H hC.1
  have htop' : pathRightHandSides toCompletion (Cylinder.movingHessian e H.frame) B' = ⊤ :=
    eq_top_iff.2 fun f _ => ⟨(f, R' (f, 0)), mem_weakGraph.2 ((hR' (f, 0) _).2 rfl).1, rfl⟩
  refine ⟨fun f hf => hD.exists_eq_orientation H.smooth_frame hl hr hB hκ hKp hKm hgp' hgm'
    htop' hf, w, _, hw, fun hw0 => hr₀ ?_, funext hDw, fun u hu hDu => ?_, hwx, hxw, hxQ⟩
  · rw [← hxQ, show R' (0, r₀) = 0 from BoundedContinuousFunction.ext fun t => by
      rw [← hwx t, show w = 0 from Subtype.ext hw0]; simp [movingField], map_zero]
  · have hus := hD.mem_sections_of_eq_zero H.smooth_frame hl hr hB hκ hKm hgm' hu hDu
    obtain ⟨up, hup⟩ : ∃ up : smoothPaths M, (up : PairPath M) = u :=
      ⟨⟨u, ⟨hus.1, hus.2.1⟩, hus.2.2.1⟩, rfl⟩
    obtain ⟨y, hy, hyw, -⟩ := exists_isStrongPath_movingField H hC.1 hB.apply_coe (u := up)
      (by rwa [hup]) (by rw [hup]; exact congrFun hDu)
    refine ⟨Q y / r₀, hup ▸ funext fun t => ?_⟩
    have hyx : y = (Q y / r₀) • R' (0, r₀) :=
      ((hR' (0, Q y) y).1 ⟨hyw, rfl⟩).trans ((hR' (0, Q y) _).1
        ⟨by simpa [Pi.smul_def] using hxw.smul (Q y / r₀),
          by rw [map_smul, hxQ, smul_eq_mul, div_mul_cancel₀ _ hr₀]⟩).symm
    have h := (hy t).symm.trans (congrFun (congrArg DFunLike.coe hyx) t)
    simp only [BoundedContinuousFunction.coe_smul] at h
    rw [← hwx t, ← Completion.coe_smul] at h
    have h' : movingField H up t = movingField H ((Q y / r₀) • w) t := by
      rw [Completion.coe_injective _ h]
      simp [movingField, map_smul]
    have h'' := congrArg toPair ((frameFields e (H.frame t)).injective h')
    rwa [toPair_smoothField, toPair_smoothField] at h''

variable (hβ : β ∈ criticalSet P' π' ∧ IsIrreducible e' β)
  (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M) (hreg : H.IsRegular)
  (hone : IsIndexOneSolution H α β A) (hk : k ≠ 0) (hkk : H.linearizedOperator A k = 0)

include hπ hπ' hα hks hβ hM hreg hone hk hkk

/-- **The line of kernel nearby**: along every path uniformly near the solution the operator is
onto and its kernel is the line of a section near the kernel vector in square mean at all times. -/
theorem exists_radius_kernel_near {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ > 0, ∀ (γ : Form M), γ ∈ criticalSet P' π' ∧ IsIrreducible e' γ → ∀ C : ℝ → Form M,
      IsEndPath e α γ C → (∀ t i x, ‖C t i x - A t i x‖ ≤ ρ) →
      (∀ f ∈ orientationSubmodule e, ∃ u ∈ orientationSubmodule e,
        H.linearizedOperator C u = f) ∧
      ∃ w ∈ sections e, w ≠ 0 ∧ H.linearizedOperator C w = 0 ∧
        (∀ u ∈ orientationSubmodule e, H.linearizedOperator C u = 0 → ∃ r : ℝ, u = r • w) ∧
        ∀ t, ∫ x, pairInner (w t - k t) (w t - k t) x ∂Manifold.frameVolume e.toFun ≤ ε := by
  obtain ⟨kp, hkp⟩ : ∃ kp : smoothPaths M, (kp : PairPath M) = k :=
    ⟨⟨k, ⟨hks.1, hks.2.1⟩, hks.2.2.1⟩, rfl⟩
  obtain ⟨B₀, k₀, Q, R, hB₀, hk₀, hk₀w, hQ0, hR⟩ :=
    exists_kernelBorder hπ hπ' hα hks hM hreg hβ hone hk hkk kp hkp
  obtain ⟨L, hL, hLip⟩ := exists_norm_homotopyTerm_sub_le H
  obtain ⟨c, hc, hcb⟩ := exists_integral_pairInner_le_movingField H
  obtain ⟨η, hη, hηR, hηε⟩ :
      ∃ η > 0, η * ‖R‖ ≤ 1 / 2 ∧ c * (2 * ‖R‖ * ‖k₀‖ * η) ^ 2 ≤ ε := by
    have h1 : Tendsto (fun η : ℝ => η * ‖R‖) (𝓝[>] 0) (𝓝 0) :=
      ((continuous_id.mul continuous_const).tendsto' 0 _ (zero_mul _)).mono_left
        nhdsWithin_le_nhds
    have h2 : Tendsto (fun η : ℝ => c * (2 * ‖R‖ * ‖k₀‖ * η) ^ 2) (𝓝[>] 0) (𝓝 0) :=
      ((continuous_const.mul ((continuous_const.mul continuous_id).pow 2)).tendsto' 0 _
        (by simp)).mono_left nhdsWithin_le_nhds
    exact (((h1.eventually (eventually_le_nhds (by norm_num))).and
      (h2.eventually (eventually_le_nhds hε))).and self_mem_nhdsWithin).exists.imp
        fun η h => ⟨h.2, h.1⟩
  refine ⟨η / (L + 1), by positivity, fun γ hγ C hC hd => ?_⟩
  obtain ⟨B, Cr, κ, -, hB, -⟩ :=
    exists_homotopyPath_of_ends H α γ hC.1 hC.2.1 hC.2.2.1 hC.2.2.2 hα.1.1 hγ.1.1
  have hBd : ‖B - B₀‖ ≤ η := (BoundedContinuousFunction.norm_le hη.le).2 fun t =>
    norm_le_of_forall_coe hη.le fun u => by
      rw [BoundedContinuousFunction.coe_sub, Pi.sub_apply, sub_apply, hB.apply_coe, hB₀.apply_coe,
        ← Completion.coe_sub, Completion.norm_coe]
      refine (hLip t (hone.1.1 t) (hC.1 t) _ (by positivity) (hd t) u).trans
        (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith
  have hsmall : ‖B - B₀‖ * ‖R‖ ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_right hBd (norm_nonneg _)).trans hηR
  obtain ⟨honto, w, x, hw, hw0, hDw, hline, hwx, hxw, hxQ⟩ :=
    exists_kernelLine_of_bordered_near hπ hπ' hα hγ hC hB hR hsmall hQ0.ne'
  refine ⟨honto, w, hw, hw0, hDw, hline, fun t => ?_⟩
  have hz : IsWeakPath toCompletion (Cylinder.movingHessian e H.frame) B
      ⇑(mulOp (B₀ - B) k₀) ⇑(x - k₀) := by
    convert hxw.sub (hk₀w.change ⇑B) using 1
    · funext s
      simp
    · funext s
      simp
  have hnorm : ‖x - k₀‖ ≤ 2 * ‖R‖ * ‖k₀‖ * η := by
    refine (norm_le_of_bordered_near hR hsmall hz).trans ?_
    rw [map_sub, hxQ, sub_self, norm_zero, max_eq_left (norm_nonneg _)]
    refine (mul_le_mul_of_nonneg_left ((ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right ((norm_mulOp_le _).trans
        ((norm_sub_rev _ _).trans_le hBd)) (norm_nonneg _))) (by positivity)).trans_eq ?_
    ring
  have hmf : ‖movingField H (w - kp) t‖ ≤ 2 * ‖R‖ * ‖k₀‖ * η := by
    rw [← Completion.norm_coe]
    refine le_trans (le_of_eq (congrArg norm ?_)) (((x - k₀).norm_coe_le_norm t).trans hnorm)
    rw [BoundedContinuousFunction.coe_sub, Pi.sub_apply, ← hwx t, hk₀, ← Completion.coe_sub]
    simp [movingField, map_sub]
  have h := ((hcb (w - kp) t).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) hmf 2) hc)).trans hηε
  rw [← hkp]
  exact h

end Near

variable {H}

omit [T2Space M] [ConnectedSpace M] in
/-- **The sign of a path with one line of kernel** along a vector on which an evaluation is
positive is the sign of that evaluation. -/
theorem isPathSign_iff_isIndexOneSign_of_kernelLine {α γ : Form M}
    {fα fγ : Border (PairPath M) (PairPath M)} {C : ℝ → Form M} (hC : IsEndPath e α γ C)
    (hsw : IsSwitchable e (fun t => H.operatorAt t (C t)) fα fγ) {w : PairPath M}
    (hw : w ∈ orientationSubmodule e) (hDw : H.linearizedOperator C w = 0)
    (honto : ∀ f ∈ orientationSubmodule e, ∃ u ∈ orientationSubmodule e,
      H.linearizedOperator C u = f)
    (hline : ∀ u ∈ orientationSubmodule e, H.linearizedOperator C u = 0 → ∃ r : ℝ, u = r • w)
    {q : PairPath M → ℝ} (hq : q ∈ evalForms M) (hqw : 0 < q w) :
    IsPathFraming e (fun t => H.operatorAt t (C t)) ⟨0, 1, Fin.elim0, fun u _ => q u, 0⟩ ∧
      ∀ σ, IsUnit σ → (IsPathSign e (fun t => H.operatorAt t (C t))
          ⟨0, 1, Fin.elim0, fun u _ => q u, 0⟩ fα fγ σ ↔ IsIndexOneSign H fα fγ C w σ) := by
  have hfr : IsPathFraming e (fun t => H.operatorAt t (C t))
      ⟨0, 1, Fin.elim0, fun u _ => q u, 0⟩ :=
    isPathFraming_of_kernelLine
      (by simpa only [pathOperator_operatorAt_zero] using
        isLinearMap_homotopyOperator H hC.1 orientationSubmodule_le_smoothPaths)
      (by simpa only [pathOperator_operatorAt_zero] using honto) hw
      (by rwa [pathOperator_operatorAt_zero])
      (by simpa only [pathOperator_operatorAt_zero] using hline) hq hqw.ne'
  have hone : ∀ {σ : ℤ}, IsPathSign e (fun t => H.operatorAt t (C t))
      ⟨0, 1, Fin.elim0, fun u _ => q u, 0⟩ fα fγ σ → IsIndexOneSign H fα fγ C w σ :=
    fun ⟨c, hc, R, hR⟩ => by
      have hp : IsPositiveOn
          (⟨0, 1, Fin.elim0, fun u _ => q u, 0⟩ : Border (PairPath M) (PairPath M)) w :=
        fun _ => hqw
      refine isIndexOneSign_of_segments ⟨rfl, rfl, ?_, hp, ?_⟩ hR
      · rw [← pathOperator_operatorAt_zero, ← coe_orientationSubmodule]
        exact hfr.2
      · rw [← coe_orientationSubmodule]
        exact hc
  refine ⟨hfr, fun σ hσu => ⟨hone, fun hσ => ?_⟩⟩
  obtain ⟨σ', hσ'u, hσ'⟩ := hsw.exists_isPathSign hfr
  obtain ⟨bA, c, hp, -⟩ := id hσ
  obtain rfl := (hsw.existsUnique_isIndexOneSign hw hDw ⟨bA, c, hp⟩).unique
    ⟨hσ, hσu⟩ ⟨hone hσ', hσ'u⟩
  exact hσ'

variable (hH : HasMovingSwitchTheory P π P' π' fun _ : Unit => H.operatorAt)
  {α β : Form M} {fα fβ : Border (PairPath M) (PairPath M)} {A : ℝ → Form M} {k : PairPath M}
  {U : Set M} {q : M → PairPath M → ℝ} {N : PairPath M → Prop} {ρ : ℝ}
  (hfα : IsEndFraming P π α fα)
  (hU : 0 < (Manifold.frameVolume e.toFun).real U) (hq : ∀ x, q x ∈ evalForms M)
  (hbad : ∀ w ∈ sections e, N w →
    (Manifold.frameVolume e.toFun).real (U \ {x | 0 < q x w}) ≤
      (Manifold.frameVolume e.toFun).real U / 4)
  (hA : IsEndPath e α β A) (hfβ : IsEndFraming P' π' β fβ)
  (hker : ∀ C : ℝ → Form M, IsEndPath e α β C → (∀ t i x, ‖C t i x - A t i x‖ ≤ ρ) →
    (∀ f ∈ orientationSubmodule e, ∃ u ∈ orientationSubmodule e,
      H.linearizedOperator C u = f) ∧
    ∃ w ∈ sections e, H.linearizedOperator C w = 0 ∧ N w ∧
      ∀ u ∈ orientationSubmodule e, H.linearizedOperator C u = 0 → ∃ r : ℝ, u = r • w)
  (hks : k ∈ sections e) (hkk : H.linearizedOperator A k = 0) (hNk : N k) {s : ℤ}
  (hsu : IsUnit s) (hs : IsIndexOneSign H fα fβ A k s)

include hH hfα hU hq hbad hA hfβ hker hks hkk hNk hsu hs in
omit [T2Space M] [ConnectedSpace M] in
/-- **One sign along a segment**: along paths near the solution with its ends the sections which
span the kernels and share evaluations with the kernel vector have its sign. -/
theorem isIndexOneSign_of_near_segment {W' : ℝ → Form M} (hW' : IsEndPath e α β W')
    (hWn : ∀ t i x, ‖W' t i x - A t i x‖ ≤ ρ) {w : PairPath M} (hw : w ∈ sections e)
    (hDw : H.linearizedOperator W' w = 0) (hwn : N w) :
    IsIndexOneSign H fα fβ W' w s := by
  have := SeibergWitten.isFiniteMeasure_frameVolume (e := e.toFun) e.isFrame
  have hsec : ∀ {u : PairPath M}, u ∈ sections e → u ∈ orientationSubmodule e := fun hu =>
    sectionsSubmodule_le_orientationSubmodule (by
      rw [← SetLike.mem_coe, coe_sectionsSubmodule]; exact hu)
  have hsec' : ∀ {u : PairPath M}, u ∈ sections e → u ∈ orientationSections e := fun hu => by
    rw [← coe_orientationSubmodule]; exact hsec hu
  let Cσ : Icc (0 : ℝ) 1 → ℝ → Form M := fun σ t => (1 - (σ : ℝ)) • A t + (σ : ℝ) • W' t
  have hCe : ∀ σ, IsEndPath e α β (Cσ σ) := fun σ => hA.segment hW' hfα.1.1 hfβ.1.1 _
  have hCn : ∀ σ t i x, ‖Cσ σ t i x - A t i x‖ ≤ ρ := fun σ t i x => by
    have heq : Cσ σ t i x - A t i x = (σ : ℝ) • (W' t i x - A t i x) := by
      simp only [Cσ, Pi.add_apply, Pi.smul_apply]
      module
    rw [heq, norm_smul, Real.norm_of_nonneg σ.2.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) σ.2.2).trans (hWn t i x)
  choose hont wσ hwσ hDσ hwnσ hlσ using fun σ => hker _ (hCe σ) (hCn σ)
  have hpair := fun σ x hx => isPathSign_iff_isIndexOneSign_of_kernelLine (hCe σ)
    (hH.switchable () _ _ _ _ _ hfα hfβ (hCe σ)) (hsec (hwσ σ)) (hDσ σ) (hont σ) (hlσ σ)
    (hq x) hx
  have hfam := hH.family (fun _ => ()) α β _ _ _ continuousOn_const hfα hfβ
    (isEndCurve_segment hA hW' hfα.1.1 hfβ.1.1)
  have huniq : ∀ σ τ τ', IsUnit τ ∧ IsIndexOneSign H fα fβ (Cσ σ) (wσ σ) τ →
      IsUnit τ' ∧ IsIndexOneSign H fα fβ (Cσ σ) (wσ σ) τ' → τ = τ' := fun σ τ τ' hτ hτ' => by
    obtain ⟨bA, cc, hp, -⟩ := id hτ.2
    exact ((hH.switchable () _ _ _ _ _ hfα hfβ (hCe σ)).existsUnique_isIndexOneSign
      (hsec (hwσ σ)) (hDσ σ) ⟨bA, cc, hp⟩).unique ⟨hτ.2, hτ.1⟩ ⟨hτ'.2, hτ'.1⟩
  have hex : ∀ σ, ∃ τ, IsUnit τ ∧ IsIndexOneSign H fα fβ (Cσ σ) (wσ σ) τ := fun σ => by
    obtain ⟨x, -, hx, -⟩ := exists_mem_frequently_mem hU (hbad _ (hwσ σ) (hwnσ σ))
      fun _ => hbad _ (hwσ σ) (hwnσ σ)
    obtain ⟨hfr, hiff⟩ := hpair σ x hx
    obtain ⟨τ, hτu, hτ⟩ := (hH.switchable () _ _ _ _ _ hfα hfβ (hCe σ)).exists_isPathSign hfr
    exact ⟨τ, hτu, (hiff τ hτu).1 hτ⟩
  choose τf hτf using hex
  have hloc : IsLocallyConstant τf := (IsLocallyConstant.iff_eventually_eq _).2 fun σ₀ => by
    by_contra hne
    obtain ⟨σn, hσn, hbadn⟩ := exists_seq_forall_of_frequently (not_eventually.1 hne)
    obtain ⟨x, -, hx₀, hxf⟩ := exists_mem_frequently_mem hU (hbad _ (hwσ σ₀) (hwnσ σ₀))
      fun n => hbad _ (hwσ (σn n)) (hwnσ (σn n))
    obtain ⟨hfr, hiff⟩ := hpair σ₀ x hx₀
    have hev : ∀ᶠ n in atTop, _ :=
      (tendsto_nhdsWithin_iff.2 ⟨(continuous_subtype_val.tendsto σ₀).comp hσn,
        Eventually.of_forall fun n => (σn n).2⟩).eventually
        (hfam.eventually_isPathSign σ₀.2 hfr ((hiff _ (hτf σ₀).1).2 (hτf σ₀).2))
    obtain ⟨n, hxn, hn⟩ := (hxf.and_eventually hev).exists
    exact hbadn n (huniq _ _ _ (hτf (σn n))
      ⟨(hτf σ₀).1, ((hpair (σn n) x hxn).2 _ (hτf σ₀).1).1 hn.2⟩)
  have : PreconnectedSpace (Icc (0 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Icc
  set zero : Icc (0 : ℝ) 1 := ⟨0, le_rfl, zero_le_one⟩
  set one : Icc (0 : ℝ) 1 := ⟨1, zero_le_one, le_rfl⟩
  have hC0 : Cσ zero = A := funext fun t => by simp [Cσ, zero]
  have hC1 : Cσ one = W' := funext fun t => by simp [Cσ, one]
  -- a section near the kernel vector spans the kernel with a positive factor
  have hsmul : ∀ σ (u : PairPath M), u ∈ sections e → H.linearizedOperator (Cσ σ) u = 0 → N u →
      ∃ r : ℝ, 0 < r ∧ u = r • wσ σ := fun σ u hu hDu hun => by
    obtain ⟨r, rfl⟩ := hlσ σ u (hsec hu) hDu
    obtain ⟨x, -, hx, hxf⟩ := exists_mem_frequently_mem hU (hbad _ hu hun)
      fun _ => hbad _ (hwσ σ) (hwnσ σ)
    obtain ⟨-, hx'⟩ := hxf.exists
    have hx2 : 0 < q x (r • wσ σ) := hx
    have hsm : q x (r • wσ σ) = r * q x (wσ σ) :=
      (isLinearMap_evalForms (orientationSubmodule e) (hq x)).map_smul r ⟨wσ σ, hsec (hwσ σ)⟩
    rw [hsm] at hx2
    exact ⟨r, pos_of_mul_pos_left hx2 (le_of_lt hx'), rfl⟩
  have hzero : τf zero = s := by
    obtain ⟨r, hr, hkr⟩ := hsmul zero k hks (by rw [hC0]; exact hkk) hNk
    refine huniq zero _ _ (hτf zero) ⟨hsu, ?_⟩
    have h := hs.smul (hsec' hks) (inv_ne_zero hr.ne')
    rwa [sign_pos (inv_pos.2 hr), SignType.coe_one, one_mul, hkr, smul_smul,
      inv_mul_cancel₀ hr.ne', one_smul, ← hC0] at h
  obtain ⟨r, hr, rfl⟩ := hsmul one w hw (by rw [hC1]; exact hDw) hwn
  have h := (hτf one).2
  rw [hloc.apply_eq_of_preconnectedSpace one zero, hzero, hC1] at h
  have h' := h.smul (hsec' (hwσ one)) hr.ne'
  rwa [sign_pos hr, SignType.coe_one, one_mul] at h'

include hH hA in
/-- **The sign nearby**: along every path uniformly near the solution, whose late end may be moved
by a gauge transformation, some section which spans the kernel and is near the kernel vector in
square mean has the sign of that vector. -/
theorem exists_radius_isIndexOneSign_near (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M)
    (hπ : IsAdmissible P π) (hπ' : IsAdmissible P' π') (hreg : H.IsRegular)
    (hT' : HasSwitchTheory P' π')
    (hspl' : HasSplicedSwitchTheory P π P' π' P' π' H.operatorAt (fun _ => hessian P' π')
      (fun _ => H.operatorAt) (-1))
    {D : OrientationData P π} {D' : OrientationData P' π'} {a : IrreducibleCriticalClass P π}
    {c : IrreducibleCriticalClass P' π'} (hαa : α = D.rep a) {g₀ : M → ℍ[ℝ]}
    (hg₀ : g₀ ∈ gaugeGroup M) (hβc : β = gaugeTransform e' g₀ (D'.rep c))
    (hone : IsIndexOneSolution H α β A) (hks : k ∈ sections e) (hk : k ≠ 0)
    (hkk : H.linearizedOperator A k = 0) {s : ℤ} (hsu : IsUnit s)
    (hs : IsIndexOneSign H (D.framing a) (pointFraming D' β) A k s) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ > 0, ∀ (h : M → ℍ[ℝ]), h ∈ gaugeGroup M → ∀ C : ℝ → Form M,
      IsEndPath e α (gaugeTransform e' h β) C → (∀ t i x, ‖C t i x - A t i x‖ ≤ ρ) →
      ∃ w ∈ sections e, w ≠ 0 ∧ H.linearizedOperator C w = 0 ∧
        (∀ u ∈ orientationSubmodule e, H.linearizedOperator C u = 0 → ∃ r : ℝ, u = r • w) ∧
        (∀ t, ∫ x, pairInner (w t - k t) (w t - k t) x ∂Manifold.frameVolume e.toFun ≤ ε) ∧
        IsIndexOneSign H (D.framing a) (pointFraming D' (gaugeTransform e' h β)) C w s := by
  have := SeibergWitten.isFiniteMeasure_frameVolume (e := e.toFun) e.isFrame
  have hsec : ∀ {u : PairPath M}, u ∈ sections e → u ∈ orientationSubmodule e := fun hu =>
    sectionsSubmodule_le_orientationSubmodule (by
      rw [← SetLike.mem_coe, coe_sectionsSubmodule]; exact hu)
  have hα : α ∈ criticalSet P π ∧ IsIrreducible e α :=
    hαa ▸ ⟨rep_mem_criticalSet D a, isIrreducible_rep D a⟩
  have hβ : β ∈ criticalSet P' π' ∧ IsIrreducible e' β :=
    hβc ▸ ⟨gaugeTransform_mem_criticalSet P' π' hg₀ (rep_mem_criticalSet D' c),
      isIrreducible_gaugeTransform (isIrreducible_rep D' c) hg₀⟩
  have hfα : IsEndFraming P π α (D.framing a) := by
    rw [hαa, ← pointFraming_rep D a]
    exact isEndFraming_pointFraming D (rep_mem_criticalSet D a) (isIrreducible_rep D a)
  have hfβ := isEndFraming_pointFraming D' hβ.1 hβ.2
  obtain ⟨t₁, U, q, W, hU, hqe, hgood⟩ := exists_evalSet hks hk
  set μU := (Manifold.frameVolume e.toFun).real U
  set ε₁ := min ε (μU / 4 / (|W| + 1))
  have hε₁ : 0 < ε₁ := lt_min hε (by positivity)
  let N : PairPath M → Prop := fun w =>
    ∀ t, ∫ x, pairInner (w t - k t) (w t - k t) x ∂Manifold.frameVolume e.toFun ≤ ε₁
  have hbad : ∀ w ∈ sections e, N w →
      (Manifold.frameVolume e.toFun).real (U \ {x | 0 < q x w}) ≤ μU / 4 := fun w hw hwn => by
    refine ((hgood w hw).trans (mul_le_mul_of_nonneg_right (le_abs_self W)
      (integral_nonneg fun x => (sq_nonneg _).trans
        (norm_sq_le_pairInner_self _ x).1))).trans ?_
    refine (mul_le_mul_of_nonneg_left ((hwn t₁).trans (min_le_right _ _)) (abs_nonneg W)).trans ?_
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith [abs_nonneg W]
  obtain ⟨ρ₁, hρ₁, hker⟩ := exists_radius_kernel_near hπ hπ' hα hks hβ
    hM hreg hone hk hkk hε₁
  obtain ⟨ε₀, hε₀, hzero⟩ := exists_radius_isPathFraming_rep D'
    (fun p hp _ => hπ'.2.1 p hp) c hg₀
  obtain ⟨δ, hδ, hcont⟩ := exists_continued_end_homotopy hH hT' hspl' D' hfα hβ.1 hβ.2 hε₀
    fun p hp p' hp' E hE hn => hzero p hp p' hp' E hE (by rwa [← hβc])
  refine ⟨min (ρ₁ / 2) (δ / 2), by positivity, fun h hh C hC hd => ?_⟩
  set γ := gaugeTransform e' h β
  have hγ : γ ∈ criticalSet P' π' ∧ IsIrreducible e' γ :=
    ⟨gaugeTransform_mem_criticalSet P' π' hh hβ.1, isIrreducible_gaugeTransform hβ.2 hh⟩
  have hd₁ : ∀ t i x, ‖C t i x - A t i x‖ ≤ ρ₁ / 2 := fun t i x =>
    (hd t i x).trans (min_le_left _ _)
  obtain ⟨honto, w, hw, hw0, hDw, hline, hwn⟩ :=
    hker γ hγ C hC fun t i x => (hd₁ t i x).trans (by linarith)
  refine ⟨w, hw, hw0, hDw, hline, fun t => (hwn t).trans (min_le_left _ _), ?_⟩
  have hend : ∀ i x, ‖γ i x - β i x‖ ≤ min (ρ₁ / 2) (δ / 2) := fun i x =>
    le_of_tendsto' (((tendsto_of_isExpSmall (Ici_mem_atTop 0) tendsto_abs_atTop_atTop hC.2.2.2
      i x).sub (tendsto_of_isExpSmall (Ici_mem_atTop 0) tendsto_abs_atTop_atTop hA.2.2.2
      i x)).norm) fun t => hd t i x
  have hδn : ∀ i x, ‖γ i x - β i x‖ ≤ δ := fun i x =>
    (hend i x).trans ((min_le_right _ _).trans (by linarith))
  -- continued by the short path back to the end of the solution
  set c₁ : ℝ → Form M := fun r => preglue β (fun _ => γ) (fun _ => β) 0 r with hc₁
  have hWn : ∀ᶠ S : ℝ in atTop, ∀ t i x,
      ‖preglue γ C c₁ S (t - S) i x - A t i x‖ ≤ ρ₁ := by
    obtain ⟨T, hT⟩ := eventually_atTop.1 (eventually_norm_sub_le_of_isExpSmall
      (Ici_mem_atTop 0) tendsto_abs_atTop_atTop hA.2.2.2 (half_pos hρ₁))
    filter_upwards [eventually_ge_atTop (T + 1)] with S hS t i x
    rw [preglue_eq_mix, sub_add_cancel]
    refine norm_mix_sub_le (spliceCutOff_mem _) (fun _ => (hd₁ t i x).trans (by linarith))
      fun hne => ?_
    have htS : T ≤ t := by
      by_contra hlt
      exact hne (spliceCutOff_of_le (by linarith [not_le.1 hlt]))
    have hcn : ‖c₁ (t - S - S) i x - β i x‖ ≤ ρ₁ / 2 := by
      simp only [hc₁]
      rw [preglue_eq_mix]
      exact norm_mix_sub_le (spliceCutOff_mem _)
        (fun _ => (hend i x).trans (min_le_left _ _)) fun _ => by
          simpa using (half_pos hρ₁).le
    have hAn := hT t htS i x
    calc ‖c₁ (t - S - S) i x - A t i x‖
        ≤ ‖c₁ (t - S - S) i x - β i x‖ + ‖A t i x - β i x‖ :=
          (norm_sub_le_norm_sub_add_norm_sub _ (β i x) _).trans_eq (by rw [norm_sub_rev (β i x)])
      _ ≤ ρ₁ := by linarith
  have hWe : ∀ S : ℝ, IsEndPath e α β fun t => preglue γ C c₁ S (t - S) := fun S => by
    have hc := isEndPath_splice_const (e := e) hγ.1.1 hβ.1.1
    simpa [hc₁, sub_eq_add_neg] using (isEndPath_preglue hα.1.1 hβ.1.1 hγ.1.1 hC.1 hC.2.1 hc.1
      hc.2.1 hC.2.2.1 hc.2.2.2 S).comp_add_time hα.1.1 hβ.1.1 (-S)
  obtain ⟨S₀, hS₀⟩ := eventually_atTop.1 hWn
  have hS : ∀ n : ℕ, S₀ ≤ S₀ + n := fun n => le_add_of_nonneg_right n.cast_nonneg
  choose hontoW wW hwW hwW0 hDW hlW hWwn using fun n : ℕ =>
    hker β hβ _ (hWe (S₀ + n)) (hS₀ (S₀ + n) (hS n))
  obtain ⟨x, -, hx, hxf⟩ := exists_mem_frequently_mem hU (hbad _ hw hwn)
    fun n => hbad _ (hwW n) (hWwn n)
  have hsw := hH.switchable () _ _ _ _ _ hfα (isEndFraming_pointFraming D' hγ.1 hγ.2) hC
  obtain ⟨hfr, hiff⟩ := isPathSign_iff_isIndexOneSign_of_kernelLine hC hsw (hsec hw) hDw honto
    hline (hqe x) hx
  obtain ⟨σ, hσu, hσ⟩ := hsw.exists_isPathSign hfr
  have hlim : Tendsto (fun n : ℕ => S₀ + (n : ℝ)) atTop atTop :=
    tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
  obtain ⟨n, hxn, hn⟩ :=
    (hxf.and_eventually (hlim.eventually (hcont h C _ hh hδn hC hfr))).exists
  have hswW := hH.switchable () _ _ _ _ _ hfα hfβ (hWe (S₀ + n))
  have hσW := ((isPathSign_iff_isIndexOneSign_of_kernelLine (hWe (S₀ + n)) hswW (hsec (hwW n))
    (hDW n) (hontoW n) (hlW n) (hqe x) hxn).2 σ hσu).1 (hn σ hσ)
  have hsW := isIndexOneSign_of_near_segment (N := N) hH hfα hU hqe hbad hA hfβ
    (fun C' hC' hd' => by
      obtain ⟨h1, u, h2, -, h3, h4, h5⟩ := hker β hβ C' hC' hd'
      exact ⟨h1, u, h2, h3, h5, h4⟩)
    hks hkk (fun t => by simp [pairInner, hε₁.le]) hsu hs (hWe (S₀ + n)) (hS₀ _ (hS n)) (hwW n)
    (hDW n) (hWwn n)
  obtain ⟨bA, cc, hp, -⟩ := id hσW
  obtain rfl := (hswW.existsUnique_isIndexOneSign (hsec (hwW n)) (hDW n) ⟨bA, cc, hp⟩).unique
    ⟨hσW, hσu⟩ ⟨hsW, hsu⟩
  exact (hiff σ hσu).1 hσ

end FarTopology.InstantonClosed

end
