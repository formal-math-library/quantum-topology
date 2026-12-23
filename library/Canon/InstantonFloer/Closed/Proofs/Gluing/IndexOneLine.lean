/-
Paths near a solution of index one have one line of kernel near its own.
-/
import Canon.InstantonFloer.Closed.Proofs.Cylinder.HomotopyTermLipschitz
import Canon.InstantonFloer.Closed.Proofs.Gluing.GluedPointFraming
import Canon.InstantonFloer.Closed.Proofs.Gluing.NearGluedAdjoint
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.BorderedLine

/-!
# One line of kernel near a solution of index one

A uniquely solvable bordered equation stays so under small changes of its term.  So paths with
ends which are uniformly near a solution of index one of regular data have one line of kernel,
are framed by every evaluation which does not vanish on it, and their normalised kernel vectors
depend Lipschitz in square mean on the path.  Where fields converge in square mean, at some point
their products with the limit are often positive.

## Main results

* `FarTopology.InstantonClosed.exists_borderedInverse_of_near`: the stability.
* `FarTopology.InstantonClosed.exists_kernelLine_near`: the kernel vectors.
* `FarTopology.InstantonClosed.exists_frequently_inner_pos`: a point of positive products.
-/

open Set Module MeasureTheory Filter Topology UniformSpace InstantonFloer.Closed
open FarTopology.InstantonClosed.Cylinder
open SingularInstanton (Border)
open scoped Manifold ContDiff Quaternion RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

section Abstract

variable {S X : Type*} [AddCommGroup S] [Module ℝ S] [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [CompleteSpace X] {i : S →ₗ[ℝ] X} {A : ℝ → S →ₗ[ℝ] X}

/-- **A bordered inverse persists** under changes of the term that are small against it. -/
theorem exists_borderedInverse_of_near {B₀ B : ℝ →ᵇ (X →L[ℝ] X)} {Q : (ℝ →ᵇ X) →L[ℝ] ℝ}
    {T : (ℝ →ᵇ X) × ℝ →L[ℝ] (ℝ →ᵇ X)}
    (hT : ∀ w (v : ℝ →ᵇ X), (IsWeakPath i A B₀ w.1 v ∧ Q v = w.2) ↔ v = T w)
    (h : ‖T‖ * ‖B - B₀‖ ≤ 1 / 2) :
    ∃ T' : (ℝ →ᵇ X) × ℝ →L[ℝ] (ℝ →ᵇ X),
      (∀ w (v : ℝ →ᵇ X), (IsWeakPath i A B w.1 v ∧ Q v = w.2) ↔ v = T' w) ∧ ‖T'‖ ≤ 2 * ‖T‖ := by
  set D := mulOp (B₀ - B)
  set K := T ∘L ContinuousLinearMap.inl ℝ (ℝ →ᵇ X) ℝ ∘L D
  have hD : ‖D‖ ≤ ‖B - B₀‖ := (norm_mulOp_le _).trans_eq (norm_sub_rev _ _)
  have hK : ∀ v, ‖K v‖ ≤ 1 / 2 * ‖v‖ := fun v => by
    refine (T.le_opNorm _).trans ((mul_le_mul_of_nonneg_left ?_ (norm_nonneg T)).trans
      ((mul_assoc _ _ _).symm.le.trans (mul_le_mul_of_nonneg_right h (norm_nonneg v))))
    refine (norm_prod_le_iff.2 ⟨le_rfl, ?_⟩).trans
      ((D.le_opNorm v).trans (mul_le_mul_of_nonneg_right hD (norm_nonneg v)))
    simp
  have hK1 : ‖K‖ < 1 := (K.opNorm_le_bound (by norm_num) hK).trans_lt (by norm_num)
  set U := Units.oneSub K hK1
  have hU : ∀ v, (U : (ℝ →ᵇ X) →L[ℝ] (ℝ →ᵇ X)) v = v - K v := fun v => by simp [U]
  have hinv : ∀ v, (U : (ℝ →ᵇ X) →L[ℝ] (ℝ →ᵇ X))
      ((↑U⁻¹ : (ℝ →ᵇ X) →L[ℝ] (ℝ →ᵇ X)) v) = v := fun v => by
    rw [← mul_apply_eq_comp, U.mul_inv, one_apply_eq_self]
  refine ⟨(↑U⁻¹ : (ℝ →ᵇ X) →L[ℝ] (ℝ →ᵇ X)) ∘L T, fun w v => ?_,
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_⟩
  · have hsplit : T (w.1 + D v, w.2) = T w + K v := by
      rw [show (w.1 + D v, w.2) = w + (D v, 0) from Prod.ext rfl (add_zero _).symm, map_add]
      rfl
    have heq : (IsWeakPath i A B w.1 v ∧ Q v = w.2) ↔ v = T w + K v := by
      rw [← hsplit, ← hT]
      refine and_congr_left' ⟨fun hv => ?_, fun hv => ?_⟩
      · convert hv.change ⇑B₀ using 1
        funext t
        simp [D, mulOp_apply]
      · convert hv.change ⇑B using 1
        funext t
        simp [D, mulOp_apply]
        abel
    rw [heq]
    refine ⟨fun hv => ?_, fun hv => ?_⟩
    · rw [ContinuousLinearMap.comp_apply, show T w = v - K v from eq_sub_of_add_eq hv.symm, ← hU,
        ← mul_apply_eq_comp, U.inv_mul, one_apply_eq_self]
    · have := hU v
      rw [hv, ContinuousLinearMap.comp_apply, hinv] at this
      rw [hv, ContinuousLinearMap.comp_apply]
      exact eq_add_of_sub_eq this.symm
  · set x := (↑U⁻¹ : (ℝ →ᵇ X) →L[ℝ] (ℝ →ᵇ X)) (T w)
    have h1 : T w = x - K x := by rw [← hU, hinv]
    show ‖x‖ ≤ _
    have h2 := norm_le_norm_add_norm_sub' x (T w)
    have h3 : ‖x - T w‖ = ‖K x‖ := by rw [h1, sub_sub_cancel]
    linarith [T.le_opNorm w, hK x]

omit [CompleteSpace X] in
/-- The solutions without right hand side of a bordered inverse are the multiples of the one
which is one on the functional. -/
theorem eq_smul_of_borderedInverse {B : ℝ →ᵇ (X →L[ℝ] X)} {Q : (ℝ →ᵇ X) →L[ℝ] ℝ}
    {T : (ℝ →ᵇ X) × ℝ →L[ℝ] (ℝ →ᵇ X)}
    (hT : ∀ w (v : ℝ →ᵇ X), (IsWeakPath i A B w.1 v ∧ Q v = w.2) ↔ v = T w) {x y : ℝ →ᵇ X}
    (hx : IsWeakPath i A B 0 x) (hQx : Q x = 1) (hy : IsWeakPath i A B 0 y) : y = Q y • x := by
  rw [(hT (0, 1) x).1 ⟨by simpa using hx, hQx⟩, ← map_smul, Prod.smul_mk, smul_zero, smul_eq_mul,
    mul_one]
  exact (hT (0, Q y) y).1 ⟨by simpa using hy, rfl⟩

omit [CompleteSpace X] in
/-- Normalised solutions of near equations with bordered inverses are near. -/
theorem norm_sub_le_of_borderedInverse {B B' : ℝ →ᵇ (X →L[ℝ] X)} {Q : (ℝ →ᵇ X) →L[ℝ] ℝ}
    {T T' : (ℝ →ᵇ X) × ℝ →L[ℝ] (ℝ →ᵇ X)} {c : ℝ}
    (hT : ∀ w (v : ℝ →ᵇ X), (IsWeakPath i A B w.1 v ∧ Q v = w.2) ↔ v = T w)
    (hT' : ∀ w (v : ℝ →ᵇ X), (IsWeakPath i A B' w.1 v ∧ Q v = w.2) ↔ v = T' w)
    (hc : ‖T‖ ≤ c) (hc' : ‖T'‖ ≤ c) {x x' : ℝ →ᵇ X} (hx : IsWeakPath i A B 0 x) (hQx : Q x = 1)
    (hx' : IsWeakPath i A B' 0 x') (hQx' : Q x' = 1) : ‖x' - x‖ ≤ c * (‖B' - B‖ * c) := by
  set D := mulOp (B - B')
  have h1 : x' = T (D x', 1) := (hT (D x', 1) x').1 ⟨by
    convert hx'.change ⇑B using 1
    funext s
    simp [D, mulOp_apply], hQx'⟩
  have h0 : x = T (0, 1) := (hT (0, 1) x).1 ⟨by simpa using hx, hQx⟩
  have hn : ‖x'‖ ≤ c := by
    rw [(hT' (0, 1) x').1 ⟨by simpa using hx', hQx'⟩]
    refine (T'.le_opNorm _).trans ((mul_le_of_le_one_right (norm_nonneg _) ?_).trans hc')
    simp
  have h2 : x' - x = T (D x', 0) := by
    conv_lhs => rw [h1, h0, ← map_sub, Prod.mk_sub_mk, sub_zero, sub_self]
  rw [h2]
  refine (T.le_opNorm _).trans (mul_le_mul hc ?_ (norm_nonneg _) ((norm_nonneg T).trans hc))
  rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)]
  exact (D.le_opNorm x').trans (mul_le_mul ((norm_mulOp_le _).trans_eq (norm_sub_rev _ _)) hn
    (norm_nonneg _) (norm_nonneg _))

end Abstract

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o} {P : PerturbationFamily e}
  {π : P.Element} {P' : PerturbationFamily e'} {π' : P'.Element} {H : Homotopy P π P' π'}

/-- The pair of the moving field is the section times the root of the density. -/
theorem toPair_movingField (u : smoothPaths M) (t : ℝ) :
    toPair (movingField H u t) = (fun x => rootDensity e (H.frame t) x • ((u : PairPath M) t).1 x,
      fun a x => rootDensity e (H.frame t) x • ((u : PairPath M) t).2 a x) := by
  rw [movingField, toPair_frameFields, toPair_smoothField]

/-- The moving field of a multiple. -/
theorem movingField_smul (r : ℝ) (u : smoothPaths M) (t : ℝ) :
    movingField H (r • u) t = r • movingField H u t := by
  refine toPair_injective ?_
  rw [map_smul, toPair_movingField, toPair_movingField]
  refine Prod.ext (funext fun y => ?_) (funext fun i => funext fun y => ?_) <;>
    simp only [SetLike.val_smul, Pi.smul_apply, Prod.smul_fst, Prod.smul_snd] <;>
    exact smul_comm _ _ _

/-- The moving field of the zero section vanishes. -/
theorem movingField_eq_zero {u : smoothPaths M} (h : (u : PairPath M) = 0) (t : ℝ) :
    movingField H u t = 0 := by
  rw [show u = (0 : ℝ) • u from Subtype.ext (by simp [h]), movingField_smul, zero_smul]

/-- The pointwise products of moving fields have the sign of those of the sections. -/
theorem inner_movingField_apply (u v : smoothPaths M) (t : ℝ) (x : M) :
    ⟪movingField H u t x, movingField H v t x⟫ = rootDensity e (H.frame t) x ^ 2 *
      pairInner ((u : PairPath M) t) ((v : PairPath M) t) x := by
  have h : ⟪movingField H u t x, movingField H v t x⟫ =
      pairInner (toPair (movingField H u t)) (toPair (movingField H v t)) x := by
    rw [pairInner, ← inner_pairVec, pairVec_toPair, pairVec_toPair]
    rfl
  rw [h, toPair_movingField, toPair_movingField]
  simp only [pairInner, real_inner_smul_left, real_inner_smul_right, mul_add, Finset.mul_sum]
  refine congrArg₂ (· + ·) (by ring) (Finset.sum_congr rfl fun a _ => by ring)

/-- Two fields with positive product have positive product at some point. -/
theorem exists_inner_pos_of_inner_pos {u v : PairFields e} (h : 0 < ⟪u, v⟫) :
    ∃ x, 0 < ⟪u x, v x⟫ := by
  by_contra! hle
  rw [FrameFields.inner_def] at h
  exact h.not_ge (integral_nonpos fun x => hle x)

/-- **A point of positive products.**  Where fields converge in square mean to one which is not
zero, at some point their products with it are frequently positive. -/
theorem exists_frequently_inner_pos {u : PairFields e} (hu : u ≠ 0) {v : ℕ → PairFields e}
    (hv : Tendsto (fun n => ‖v n - u‖) atTop (𝓝 0)) :
    ∃ x, ∃ᶠ n in atTop, 0 < ⟪u x, v n x⟫ := by
  have := Manifold.isLocallyFiniteMeasure_frameVolume e.isFrame
  by_contra! hne
  have hc : ∀ w : PairFields e, Continuous fun x => ⟪w x, w x⟫ := fun w =>
    w.contMDiff.continuous.inner w.contMDiff.continuous
  set m : ℕ → M → ℝ := fun n x => min ⟪u x, u x⟫ ⟪(v n - u) x, (v n - u) x⟫
  have hlim : ∀ x, Tendsto (fun n => m n x) atTop (𝓝 ⟪u x, u x⟫) := fun x =>
    tendsto_const_nhds.congr' (by
      filter_upwards [hne x] with n hn
      refine (min_eq_left ?_).symm
      rw [FrameFields.coe_sub, Pi.sub_apply, inner_sub_left, inner_sub_right, inner_sub_right,
        real_inner_comm (v n x) (u x)]
      have h0 : 0 ≤ ⟪v n x, v n x⟫ := real_inner_self_nonneg
      rw [real_inner_comm] at hn
      linarith)
  have hint := tendsto_integral_of_dominated_convergence (μ := Manifold.frameVolume e.toFun)
    (fun x => ⟪u x, u x⟫) (fun n => ((hc u).min (hc (v n - u))).aestronglyMeasurable)
    ((hc u).integrable_of_hasCompactSupport (.of_compactSpace _))
    (fun n => ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min real_inner_self_nonneg real_inner_self_nonneg)]
      exact min_le_left _ _)
    (ae_of_all _ hlim)
  rw [← FrameFields.inner_def] at hint
  refine hu (inner_self_eq_zero.1 (tendsto_nhds_unique hint (squeeze_zero
    (fun n => integral_nonneg fun x => le_min real_inner_self_nonneg real_inner_self_nonneg)
    (fun n => ?_) (by simpa using hv.pow 2))))
  rw [← real_inner_self_eq_norm_sq, FrameFields.inner_def]
  exact integral_mono (((hc u).min (hc _)).integrable_of_hasCompactSupport (.of_compactSpace _))
    ((hc _).integrable_of_hasCompactSupport (.of_compactSpace _)) fun x => min_le_right _ _

variable [T2Space M] [ConnectedSpace M] (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M)
  (hπ : IsAdmissible P π) (hπ' : IsAdmissible P' π') (hreg : H.IsRegular)

include hM hπ hπ' hreg

omit hM hπ hπ' hreg in
omit [T2Space M] [ConnectedSpace M] in
/-- A section is determined by its moving fields. -/
theorem eq_of_movingField_eq (u v : smoothPaths M)
    (h : ∀ t, movingField H u t = movingField H v t) : u = v :=
  Subtype.ext (funext fun t => by
    have h' := congrArg toPair (h t)
    rw [toPair_movingField, toPair_movingField] at h'
    refine Prod.ext (funext fun y => ?_) (funext fun i => funext fun y => ?_)
    · exact smul_right_injective _ (rootDensity_pos e (H.frame t) y).ne'
        (congrFun (congrArg Prod.fst h') y)
    · exact smul_right_injective _ (rootDensity_pos e (H.frame t) y).ne'
        (congrFun (congrFun (congrArg Prod.snd h') i) y))

/-- **A functional normalised on a kernel vector** of a solution of index one, with its bordered
inverse. -/
theorem exists_normalisedInverse {α β : Form M} {A₀ : ℝ → Form M}
    (hα : α ∈ criticalSet P π ∧ IsIrreducible e α)
    (hβ : β ∈ criticalSet P' π' ∧ IsIrreducible e' β) (hone : IsIndexOneSolution H α β A₀)
    {k : smoothPaths M} (hk : (k : PairPath M) ∈ sections e) (hk0 : k ≠ 0)
    (hker : H.linearizedOperator A₀ (k : PairPath M) = 0) :
    ∃ (B₀ : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e)))
      (x₀ : ℝ →ᵇ Completion (PairFields e))
      (Q : (ℝ →ᵇ Completion (PairFields e)) →L[ℝ] ℝ)
      (T : (ℝ →ᵇ Completion (PairFields e)) × ℝ →L[ℝ] (ℝ →ᵇ Completion (PairFields e))),
      IsZeroOrderPath isConnection_trivial (fun t => homotopyTerm H t (hone.1.1 t)) B₀ ∧
      (∀ t, x₀ t = (movingField H k t : Completion (PairFields e))) ∧
      IsWeakPath toCompletion (Cylinder.movingHessian e H.frame) B₀ 0 x₀ ∧ Q x₀ = 1 ∧
      ∀ w (v : ℝ →ᵇ Completion (PairFields e)),
        (IsWeakPath toCompletion (Cylinder.movingHessian e H.frame) B₀ w.1 v ∧ Q v = w.2) ↔
          v = T w := by
  have := finite_irreducibleCriticalClass_of_isGeneric P π hπ.2
  have := finite_irreducibleCriticalClass_of_isGeneric P' π' hπ'.2
  obtain ⟨δ, hδ⟩ := exists_isShift P π fun A hA _ => hπ.2.1 A hA
  obtain ⟨δ', hδ'⟩ := exists_isShift P' π' fun A hA _ => hπ'.2.1 A hA
  obtain ⟨B₀, -, -, hB₀, htop, hline₀, -⟩ :=
    exists_indexOneOrderZero H hM hα hβ hδ hδ' hreg hone.1 hone
  obtain ⟨x₀, hx₀, hx₀w, -⟩ :=
    exists_isStrongPath_movingField H hone.1.1 hB₀.apply_coe hk (congrFun hker)
  have hx0 : x₀ ≠ 0 := fun h => hk0 (eq_of_movingField_eq (H := H) k 0 fun t => by
    rw [movingField_eq_zero (u := 0) rfl]
    exact Completion.coe_injective _ (by rw [← hx₀ t, h]; simp [Completion.coe_zero]))
  obtain ⟨Q, hQk⟩ := SeparatingDual.exists_eq_one (R := ℝ) hx0
  obtain ⟨T, hT⟩ := exists_borderedInverse_of_line
    (fun φ => by simpa [movingOrderHessian_zero] using
      continuous_movingOrderHessian e H.frame H.smooth_frame 0 φ)
    (fun g => mem_pathRightHandSides.1 (htop ▸ Submodule.mem_top : g ∈ pathRightHandSides
      toCompletion (Cylinder.movingHessian e H.frame) B₀))
    hx₀w (fun v hv => by
      obtain ⟨r, hr⟩ := (finrank_eq_one_iff_of_nonzero'
        (⟨x₀, hx₀w⟩ : pathSolutions toCompletion (Cylinder.movingHessian e H.frame) B₀)
        fun h => hx0 (congrArg Subtype.val h)).1 hline₀ ⟨v, hv⟩
      exact ⟨r, (congrArg Subtype.val hr).symm⟩) Q (by rw [hQk]; exact one_ne_zero)
  exact ⟨B₀, x₀, Q, T, hB₀, hx₀, hx₀w, hQk, hT⟩

omit hM hreg in
/-- **The equation along a path near one whose bordered equation is uniquely solvable** has a
bordered inverse, and its solutions are fields of kernel sections. -/
theorem exists_nearInverse {α β' : Form M} {A : ℝ → Form M}
    (hα : α ∈ criticalSet P π ∧ IsIrreducible e α) (hβ' : β' ∈ criticalSet P' π')
    (hβi : IsIrreducible e' β') (hA : IsEndPath e α β' A)
    {B₀ : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
    {Q : (ℝ →ᵇ Completion (PairFields e)) →L[ℝ] ℝ}
    {T : (ℝ →ᵇ Completion (PairFields e)) × ℝ →L[ℝ] (ℝ →ᵇ Completion (PairFields e))}
    (hT : ∀ w (v : ℝ →ᵇ Completion (PairFields e)),
      (IsWeakPath toCompletion (Cylinder.movingHessian e H.frame) B₀ w.1 v ∧ Q v = w.2) ↔ v = T w)
    (hd : ∀ B, IsZeroOrderPath isConnection_trivial (fun t => homotopyTerm H t (hA.1 t)) B →
      ‖T‖ * ‖B - B₀‖ ≤ 1 / 2) :
    ∃ B, IsZeroOrderPath isConnection_trivial (fun t => homotopyTerm H t (hA.1 t)) B ∧
      (∃ T' : (ℝ →ᵇ Completion (PairFields e)) × ℝ →L[ℝ] (ℝ →ᵇ Completion (PairFields e)),
        (∀ w (v : ℝ →ᵇ Completion (PairFields e)),
          (IsWeakPath toCompletion (Cylinder.movingHessian e H.frame) B w.1 v ∧ Q v = w.2) ↔
            v = T' w) ∧ ‖T'‖ ≤ 2 * ‖T‖) ∧
      ∀ x : ℝ →ᵇ Completion (PairFields e),
        IsWeakPath toCompletion (Cylinder.movingHessian e H.frame) B 0 x →
          ∃ u : smoothPaths M, (u : PairPath M) ∈ sections e ∧
            (∀ t, H.linearizedOperator A (u : PairPath M) t = 0) ∧
              ∀ t, (movingField H u t : Completion (PairFields e)) = x t := by
  obtain ⟨B, Cr, κ, hκ, hB, hKm, hKp, -, -⟩ :=
    exists_homotopyPath_of_ends H α β' hA.1 hA.2.1 hA.2.2.1 hA.2.2.2 hα.1.1 hβ'.1
  obtain ⟨μp, -, hgp⟩ := exists_isEndGap_hessian isConnection_trivial hβ'.1
    (injective_hessianEnd_of_isNondegenerate hβ'.1 hβi (hπ'.2.1 _ hβ'))
    (endTerm_coe hβ'.1)
  obtain ⟨μm, -, hgm⟩ := exists_isEndGap_hessian isConnection_trivial hα.1.1
    (injective_hessianEnd_of_isNondegenerate hα.1.1 hα.2 (hπ.2.1 _ hα.1))
    (endTerm_coe hα.1.1)
  have hgm' := isEndGap_movingHessian e e isConnection_trivial
    (H.frame_left (-1) (by norm_num)) hgm
  rw [movedTerm_self (endTerm_coe hα.1.1)] at hgm'
  have hgp' := isEndGap_movingHessian e e' isConnection_trivial (H.frame_right 1 le_rfl) hgp
  exact ⟨B, hB, exists_borderedInverse_of_near hT (hd B hB), fun x hx =>
    exists_sections_eq_homotopy H hA.1 hB hκ hKp hKm hgp' hgm' hx⟩

omit hM hπ hπ' hreg in
omit [ConnectedSpace M] in
/-- Where the equation has a bordered inverse the kernel is the line of the normalised vector. -/
theorem exists_smul_of_borderedInverse {A : ℝ → Form M} (hA : ∀ t, IsConnection (A t))
    {B : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
    (hB : IsZeroOrderPath isConnection_trivial (fun t => homotopyTerm H t (hA t)) B)
    {Q : (ℝ →ᵇ Completion (PairFields e)) →L[ℝ] ℝ}
    {T : (ℝ →ᵇ Completion (PairFields e)) × ℝ →L[ℝ] (ℝ →ᵇ Completion (PairFields e))}
    (hT : ∀ w (y : ℝ →ᵇ Completion (PairFields e)),
      (IsWeakPath toCompletion (Cylinder.movingHessian e H.frame) B w.1 y ∧ Q y = w.2) ↔ y = T w)
    {v : smoothPaths M} {x : ℝ →ᵇ Completion (PairFields e)}
    (hvx : ∀ t, x t = (movingField H v t : Completion (PairFields e)))
    (hx : IsWeakPath toCompletion (Cylinder.movingHessian e H.frame) B 0 x) (hQx : Q x = 1)
    (w : PairPath M) (hws : w ∈ sections e) (hw0 : H.linearizedOperator A w = 0) :
    ∃ r : ℝ, w = r • (v : PairPath M) := by
  set u : smoothPaths M := ⟨w, ⟨⟨hws.1, hws.2.1⟩, hws.2.2.1⟩⟩
  obtain ⟨y, hy, hyw, -⟩ :=
    exists_isStrongPath_movingField H hA hB.apply_coe (u := u) hws (congrFun hw0)
  refine ⟨Q y, congrArg Subtype.val (eq_of_movingField_eq (H := H) u (Q y • v) fun t => ?_)⟩
  rw [movingField_smul]
  refine Completion.coe_injective _ ?_
  rw [Completion.coe_smul, ← hy t, ← hvx t]
  exact congrArg (fun z : ℝ →ᵇ Completion (PairFields e) => z t)
    (eq_smul_of_borderedInverse hT hx hQx hyw)

omit hM hreg in
/-- **The normalised kernel vector of one path** near one whose bordered equation is uniquely
solvable: it spans the kernel, and what does not vanish on it frames. -/
theorem exists_kernelVector {α β' : Form M} {A : ℝ → Form M}
    (hα : α ∈ criticalSet P π ∧ IsIrreducible e α) (hβ' : β' ∈ criticalSet P' π')
    (hβi : IsIrreducible e' β') (hA : IsEndPath e α β' A)
    {B₀ : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
    {Q : (ℝ →ᵇ Completion (PairFields e)) →L[ℝ] ℝ}
    {T : (ℝ →ᵇ Completion (PairFields e)) × ℝ →L[ℝ] (ℝ →ᵇ Completion (PairFields e))}
    (hT : ∀ w (v : ℝ →ᵇ Completion (PairFields e)),
      (IsWeakPath toCompletion (Cylinder.movingHessian e H.frame) B₀ w.1 v ∧ Q v = w.2) ↔ v = T w)
    (hd : ∀ B, IsZeroOrderPath isConnection_trivial (fun t => homotopyTerm H t (hA.1 t)) B →
      ‖T‖ * ‖B - B₀‖ ≤ 1 / 2) :
    ∃ (v : smoothPaths M) (x : ℝ →ᵇ Completion (PairFields e))
      (B : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e)))
      (T' : (ℝ →ᵇ Completion (PairFields e)) × ℝ →L[ℝ] (ℝ →ᵇ Completion (PairFields e))),
      (v : PairPath M) ∈ sections e ∧ (v : PairPath M) ≠ 0 ∧
      H.linearizedOperator A (v : PairPath M) = 0 ∧
      (∀ w ∈ sections e, H.linearizedOperator A w = 0 → ∃ r : ℝ, w = r • (v : PairPath M)) ∧
      (∀ b : Border (PairPath M) (PairPath M), b.m = 0 → b.n = 1 →
        (∀ i, (fun u => b.Q u i) ∈ evalForms M) → (∀ i, b.Q (v : PairPath M) i ≠ 0) →
        IsPathFraming e (fun t => H.operatorAt t (A t)) b) ∧
      IsZeroOrderPath isConnection_trivial (fun t => homotopyTerm H t (hA.1 t)) B ∧
      (∀ t, x t = (movingField H v t : Completion (PairFields e))) ∧ Q x = 1 ∧
      IsWeakPath toCompletion (Cylinder.movingHessian e H.frame) B 0 x ∧ ‖T'‖ ≤ 2 * ‖T‖ ∧
      ∀ w (y : ℝ →ᵇ Completion (PairFields e)),
        (IsWeakPath toCompletion (Cylinder.movingHessian e H.frame) B w.1 y ∧ Q y = w.2) ↔
          y = T' w := by
  obtain ⟨B, hB, ⟨T', hT', hn⟩, hsec⟩ := exists_nearInverse hπ hπ' hα hβ' hβi hA hT hd
  obtain ⟨h₁, h₂⟩ := (hT' (0, 1) (T' (0, 1))).2 rfl
  obtain ⟨v, hv, hDv, hvx⟩ := hsec _ (by simpa using h₁)
  have hD : H.linearizedOperator A (v : PairPath M) = 0 := funext hDv
  have hlin := exists_smul_of_borderedInverse hA.1 hB hT' (x := T' (0, 1))
    (fun t => (hvx t).symm) (by simpa using h₁) h₂
  refine ⟨v, T' (0, 1), B, T', hv, fun h => ?_, hD, hlin, fun b hm hn hbQ hb =>
    isPathFraming_of_kernel_line hA hα.1.1 hβ'.1
      (injective_hessianEnd_of_isNondegenerate hα.1.1 hα.2 (hπ.2.1 _ hα.1))
      (injective_hessianEnd_of_isNondegenerate hβ'.1 hβi (hπ'.2.1 _ hβ'))
      hB (eq_top_iff.2 fun g _ => mem_pathRightHandSides.2
        ⟨T' (g, 0), ((hT' (g, 0) _).2 rfl).1⟩) hv hD hlin hm hn hbQ hb,
    hB, fun t => (hvx t).symm, h₂, by simpa using h₁, hn, hT'⟩
  have h0 : T' (0, 1) = 0 := BoundedContinuousFunction.ext fun t => by
    rw [← hvx t, movingField_eq_zero h t]
    simp [Completion.coe_zero]
  simp [h0] at h₂

omit hM hπ hπ' hreg in
omit [ConnectedSpace M] in
/-- The terms along paths near each other are near in the operators of square mean. -/
theorem exists_norm_homotopyPath_sub_le : ∃ L, 0 ≤ L ∧
    ∀ {A A' : ℝ → Form M} (hA : ∀ t, IsConnection (A t)) (hA' : ∀ t, IsConnection (A' t))
      {B B' : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))},
      IsZeroOrderPath isConnection_trivial (fun t => homotopyTerm H t (hA t)) B →
      IsZeroOrderPath isConnection_trivial (fun t => homotopyTerm H t (hA' t)) B' →
      ∀ ρ > 0, (∀ t i x, ‖A' t i x - A t i x‖ ≤ ρ) → ‖B' - B‖ ≤ L * ρ := by
  obtain ⟨L, hL, hterm⟩ := exists_norm_homotopyTerm_sub_le H
  refine ⟨L, hL, ?_⟩
  intro A A' hA hA' B B' hB hB' ρ hρ hd
  refine (BoundedContinuousFunction.norm_le (mul_nonneg hL hρ.le)).2 fun t =>
    norm_le_of_forall_coe (mul_nonneg hL hρ.le) fun u => ?_
  rw [BoundedContinuousFunction.coe_sub, Pi.sub_apply, sub_apply, hB.apply_coe, hB'.apply_coe,
    ← Completion.coe_sub, Completion.norm_coe]
  exact hterm t (hA t) (hA' t) ρ hρ (hd t) u

/-- **One line of kernel near a solution of index one.**  The paths with ends uniformly near the
solution have kernel vectors which are normalised by one functional, span the kernel and depend
Lipschitz in square mean on the path. -/
theorem exists_kernelLine_near {α β : Form M} {A₀ : ℝ → Form M}
    (hα : α ∈ criticalSet P π ∧ IsIrreducible e α)
    (hβ : β ∈ criticalSet P' π' ∧ IsIrreducible e' β) (hone : IsIndexOneSolution H α β A₀)
    {k : smoothPaths M} (hk : (k : PairPath M) ∈ sections e) (hk0 : k ≠ 0)
    (hker : H.linearizedOperator A₀ (k : PairPath M) = 0) :
    ∃ ρ₀ > 0, ∃ C, 0 ≤ C ∧ ∃ V : (ℝ → Form M) → smoothPaths M,
      (∀ t, movingField H (V A₀) t = movingField H k t) ∧
      (∀ β' ∈ criticalSet P' π', IsIrreducible e' β' → ∀ A, IsEndPath e α β' A →
        (∀ t i x, ‖A t i x - A₀ t i x‖ ≤ ρ₀) →
          (V A : PairPath M) ∈ sections e ∧ (V A : PairPath M) ≠ 0 ∧
            H.linearizedOperator A (V A : PairPath M) = 0 ∧
            (∀ w ∈ sections e, H.linearizedOperator A w = 0 →
              ∃ r : ℝ, w = r • (V A : PairPath M)) ∧
            ∀ b : Border (PairPath M) (PairPath M), b.m = 0 → b.n = 1 →
              (∀ i, (fun u => b.Q u i) ∈ evalForms M) →
              (∀ i, b.Q (V A : PairPath M) i ≠ 0) →
              IsPathFraming e (fun t => H.operatorAt t (A t)) b) ∧
      ∀ β₁ ∈ criticalSet P' π', IsIrreducible e' β₁ → ∀ A, IsEndPath e α β₁ A →
        (∀ t i x, ‖A t i x - A₀ t i x‖ ≤ ρ₀) →
        ∀ β₂ ∈ criticalSet P' π', IsIrreducible e' β₂ → ∀ A', IsEndPath e α β₂ A' →
        (∀ t i x, ‖A' t i x - A₀ t i x‖ ≤ ρ₀) →
        ∀ ρ > 0, (∀ t i x, ‖A' t i x - A t i x‖ ≤ ρ) →
          ∀ t, ‖movingField H (V A') t - movingField H (V A) t‖ ≤ C * ρ := by
  classical
  obtain ⟨B₀, x₀, Q, T, hB₀, hx₀, hx₀w, hQk, hT⟩ :=
    exists_normalisedInverse hM hπ hπ' hreg hα hβ hone hk hk0 hker
  obtain ⟨L, hL, hsub⟩ := exists_norm_homotopyPath_sub_le (H := H)
  have hρ₀ : 0 < 1 / (2 * (‖T‖ * L + 1)) := by positivity
  set ρ₀ := 1 / (2 * (‖T‖ * L + 1))
  -- the normalised kernel vectors
  choose V hV using fun A => show ∃ v : smoothPaths M, ∀ β' (hβ' : β' ∈ criticalSet P' π'),
      IsIrreducible e' β' → ∀ hA : IsEndPath e α β' A, (∀ t i x, ‖A t i x - A₀ t i x‖ ≤ ρ₀) →
      ∃ (x : ℝ →ᵇ Completion (PairFields e))
        (B : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e)))
        (T' : (ℝ →ᵇ Completion (PairFields e)) × ℝ →L[ℝ] (ℝ →ᵇ Completion (PairFields e))),
        (v : PairPath M) ∈ sections e ∧ (v : PairPath M) ≠ 0 ∧
        H.linearizedOperator A (v : PairPath M) = 0 ∧
        (∀ w ∈ sections e, H.linearizedOperator A w = 0 → ∃ r : ℝ, w = r • (v : PairPath M)) ∧
        (∀ b : Border (PairPath M) (PairPath M), b.m = 0 → b.n = 1 →
          (∀ i, (fun u => b.Q u i) ∈ evalForms M) → (∀ i, b.Q (v : PairPath M) i ≠ 0) →
          IsPathFraming e (fun t => H.operatorAt t (A t)) b) ∧
        IsZeroOrderPath isConnection_trivial (fun t => homotopyTerm H t (hA.1 t)) B ∧
        (∀ t, x t = (movingField H v t : Completion (PairFields e))) ∧ Q x = 1 ∧
        IsWeakPath toCompletion (Cylinder.movingHessian e H.frame) B 0 x ∧ ‖T'‖ ≤ 2 * ‖T‖ ∧
        ∀ w (y : ℝ →ᵇ Completion (PairFields e)),
          (IsWeakPath toCompletion (Cylinder.movingHessian e H.frame) B w.1 y ∧ Q y = w.2) ↔
            y = T' w from by
    by_cases hA : ∃ β' ∈ criticalSet P' π', IsIrreducible e' β' ∧ IsEndPath e α β' A ∧
        ∀ t i x, ‖A t i x - A₀ t i x‖ ≤ ρ₀
    · obtain ⟨β', hβ', hβi, hAe, hd⟩ := hA
      obtain ⟨v, h⟩ := exists_kernelVector hπ hπ' hα hβ' hβi hAe hT fun B hB => by
        refine (mul_le_mul_of_nonneg_left (hsub hone.1.1 hAe.1 hB₀ hB ρ₀ hρ₀ hd)
          (norm_nonneg T)).trans ?_
        rw [← mul_assoc, mul_one_div, div_le_iff₀ (by positivity)]
        linarith [mul_nonneg (norm_nonneg T) hL]
      exact ⟨v, fun _ _ _ _ _ => h⟩
    · exact ⟨0, fun β' h₁ h₂ h₃ h₄ => absurd ⟨β', h₁, h₂, h₃, h₄⟩ hA⟩
  refine ⟨ρ₀, hρ₀, 2 * ‖T‖ * L * (2 * ‖T‖), by positivity, V, fun t => ?_,
    fun β' hβ' hβi A hA hd => ?_,
    fun β₁ hβ₁ hβ₁i A hA hd β₂ hβ₂ hβ₂i A' hA' hd' ρ hρ hdd t => ?_⟩
  · have hA₀ : IsEndPath e α β A₀ := ⟨hone.1.1, hone.1.2.1, hone.1.2.2.2⟩
    obtain ⟨x, B, T', -, -, -, -, -, hB, hx, hQx, hw, -, hT'⟩ :=
      hV A₀ β hβ.1 hβ.2 hA₀ fun t i x => by simpa using hρ₀.le
    have hBB : B₀ = B := BoundedContinuousFunction.ext fun t =>
      ContinuousLinearMap.coeFn_injective (eq_of_forall_coe (B₀ t).continuous (B t).continuous
        fun u => by rw [hB₀.apply_coe, hB.apply_coe])
    subst hBB
    refine Completion.coe_injective _ ((hx t).symm.trans ((?_ : x t = x₀ t).trans (hx₀ t)))
    rw [eq_smul_of_borderedInverse hT' hx₀w hQk hw, hQx, one_smul]
  · obtain ⟨x, B, T', h₁, h₂, h₃, h₄, h₅, -⟩ := hV A β' hβ' hβi hA hd
    exact ⟨h₁, h₂, h₃, h₄, h₅⟩
  · obtain ⟨x, B, T₁, -, -, -, -, -, hB, hx, hQx, hw, hn, hT₁⟩ := hV A β₁ hβ₁ hβ₁i hA hd
    obtain ⟨x', B', T₂, -, -, -, -, -, hB', hx', hQx', hw', hn', hT₂⟩ :=
      hV A' β₂ hβ₂ hβ₂i hA' hd'
    calc ‖movingField H (V A') t - movingField H (V A) t‖ = ‖x' t - x t‖ := by
          rw [hx t, hx' t, ← Completion.coe_sub, Completion.norm_coe]
      _ ≤ ‖x' - x‖ := by simpa using (x' - x).norm_coe_le_norm t
      _ ≤ 2 * ‖T‖ * (‖B' - B‖ * (2 * ‖T‖)) :=
          norm_sub_le_of_borderedInverse hT₁ hT₂ hn hn' hw hQx hw' hQx'
      _ ≤ 2 * ‖T‖ * (L * ρ * (2 * ‖T‖)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hsub hA.1 hA'.1 hB hB' ρ hρ hdd)
            (by positivity)) (by positivity)
      _ = 2 * ‖T‖ * L * (2 * ‖T‖) * ρ := by ring

end FarTopology.InstantonClosed

end
