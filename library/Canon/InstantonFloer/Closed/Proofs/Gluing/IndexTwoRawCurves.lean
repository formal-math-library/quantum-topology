/-
Curves of trajectories along the kernel of a trajectory of index two.
-/
import Canon.InstantonFloer.Closed.Proofs.Compact.CriticalClassFinite
import Canon.InstantonFloer.Closed.Proofs.Gluing.AdmissibleSwitchTheory
import Canon.InstantonFloer.Closed.Proofs.Gluing.IndexOneCurve
import Canon.InstantonFloer.Closed.Proofs.Gluing.IndexTwoCurves
import Canon.InstantonFloer.Closed.Proofs.Gluing.IndexTwoPointMap
import Canon.InstantonFloer.Closed.Proofs.Gluing.PlaneBordered
import Canon.InstantonFloer.Closed.Proofs.Gluing.PositiveTangentExists
import Canon.InstantonFloer.Closed.Proofs.Grading.DifferentialSquareAdmissible
import Canon.InstantonFloer.Closed.Proofs.Grading.TrajectoryValue
import Canon.InstantonFloer.Closed.Proofs.Spectral.Shift
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.TrajectoryLevel

/-!
# Curves of trajectories of index two

At a trajectory of index two of admissible data the linearised equation of the constant data is
onto with a plane of solutions, so in a flat weight it is uniquely solvable on the paths on which
one functional vanishes, with the given value of a second one.  The small corrections there form a
curve with any vector of the kernel which is no multiple of the velocity as tangent, and their
transforms to the temporal gauge are trajectories of index two near the given one.

## Main results

* `FarTopology.InstantonClosed.exists_weightedPlaneBordered`: the bordered equation in a weight.
* `FarTopology.InstantonClosed.exists_correctionSliceCurve`: the curve of corrections.
* `FarTopology.InstantonClosed.exists_trajectoryCurve`,
  `FarTopology.InstantonClosed.exists_rawCurve`: the curve of trajectories.
* `FarTopology.InstantonClosed.differential_comp_differential_of_admissibleData`: the differential
  squares to zero.
-/

open Set Filter Topology UniformSpace InstantonFloer.Closed
open SpectralFlow (SolvableOperator)
open FarTopology.InstantonClosed.Cylinder
open scoped Manifold ContDiff Quaternion RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

/-- Two independent vectors have functionals dual to them. -/
theorem exists_dual_pair {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {u v : E}
    (hli : LinearIndependent ℝ ![u, v]) :
    ∃ f g : E →L[ℝ] ℝ, f u = 1 ∧ f v = 0 ∧ g u = 0 ∧ g v = 1 := by
  have key : ∀ {u v : E}, LinearIndependent ℝ ![u, v] → ∃ f : E →L[ℝ] ℝ, f u = 1 ∧ f v = 0 :=
    fun {u v} hli => by
    have hv : v ≠ 0 := by simpa using hli.ne_zero 1
    obtain ⟨φ, hφ⟩ := SeparatingDual.exists_eq_one (R := ℝ) hv
    have hu' : u - φ u • v ≠ 0 := fun h => one_ne_zero (LinearIndependent.pair_iff.1 hli 1 (-φ u)
      (by rw [one_smul, neg_smul, ← sub_eq_add_neg, h])).1
    obtain ⟨ψ, hψ⟩ := SeparatingDual.exists_eq_one (R := ℝ) hu'
    refine ⟨ψ - ψ v • φ, ?_, by simp [hφ]⟩
    simpa [mul_comm] using hψ
  obtain ⟨f, hfu, hfv⟩ := key hli
  obtain ⟨g, hgv, hgu⟩ := key (LinearIndependent.pair_symm_iff.1 hli)
  exact ⟨f, g, hfu, hfv, hgu, hgv⟩

/-- **The bordered equation in a flat weight of a plane of solutions**: where an equation is onto
with a plane of solutions, its weighted equation is, for weights flat enough, uniquely solvable
among the paths on which one functional vanishes with each value of another, and the solution
with value one is, without the weight, a given vector of the plane. -/
theorem exists_weightedPlaneBordered {S X : Type*} [AddCommGroup S] [Module ℝ S]
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X] {i : S →ₗ[ℝ] X}
    {A : ℝ → S →ₗ[ℝ] X} (hA : ∀ φ, Continuous fun t => A t φ) {B : ℝ →ᵇ (X →L[ℝ] X)}
    (honto : ∀ f : ℝ →ᵇ X, ∃ v : ℝ →ᵇ X, IsWeakPath i A B f v) {j k : ℝ →ᵇ X}
    (hj : IsWeakPath i A B 0 j) (hk : IsWeakPath i A B 0 k)
    (hker : ∀ v : ℝ →ᵇ X, IsWeakPath i A B 0 v → ∃ a b : ℝ, v = a • j + b • k)
    (hli : LinearIndependent ℝ ![j, k]) :
    ∃ ε > 0, ∀ φ d : ℝ → ℝ, (∀ t, HasDerivAt φ (d t) t) → Continuous d → (∀ t, |d t| ≤ ε) →
      (∀ t, 0 ≤ φ t) →
      ∃ (Bw : ℝ →ᵇ (X →L[ℝ] X)) (Q₀ Q : (ℝ →ᵇ X) →L[ℝ] ℝ)
        (R : (ℝ →ᵇ X) × ℝ →L[ℝ] (ℝ →ᵇ X)),
        (∀ t, Bw t = B t - d t • ContinuousLinearMap.id ℝ X) ∧
        (∀ w (v : ℝ →ᵇ X),
          (IsWeakPath i A Bw w.1 v ∧ v ∈ LinearMap.ker Q₀.toLinearMap ∧ Q v = w.2) ↔ v = R w) ∧
        ∀ t, Real.exp (-φ t) • R (0, 1) t = k t := by
  obtain ⟨f, g, hfj, hfk, hgj, hgk⟩ := exists_dual_pair hli
  obtain ⟨R₀, hR₀⟩ := exists_borderedInverse_of_solutions hA honto (f.prod g) fun y => by
    refine ⟨y.1 • j + y.2 • k, ⟨by simpa [Pi.smul_def] using (hj.smul y.1).add (hk.smul y.2),
      by simp [hfj, hfk, hgj, hgk]⟩, fun u ⟨hu, huy⟩ => ?_⟩
    obtain ⟨a, b, rfl⟩ := hker u hu
    subst huy
    simp [hfj, hfk, hgj, hgk]
  refine ⟨1 / (2 * (‖R₀‖ + 1)), by positivity, fun φ d hφ hd hdε hφ0 => ?_⟩
  have hφc : Continuous φ := continuous_iff_continuousAt.2 fun t => (hφ t).continuousAt
  set ε := 1 / (2 * (‖R₀‖ + 1))
  have hεd : ∀ t, ‖d t • ContinuousLinearMap.id ℝ X‖ ≤ ε := fun t => by
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul (hdε t) ContinuousLinearMap.norm_id_le (norm_nonneg _)
      ((abs_nonneg _).trans (hdε t))).trans_eq (mul_one ε)
  set D : ℝ →ᵇ (X →L[ℝ] X) := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun t => d t • ContinuousLinearMap.id ℝ X) (hd.smul continuous_const) ε hεd
  have hDε : ‖D‖ ≤ ε :=
    BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ (by positivity) hεd
  obtain ⟨R₁, hR₁⟩ := exists_borderedInverse_near (B' := B - D) hR₀ (by
    rw [sub_sub_cancel_left, norm_neg]
    refine (mul_le_mul hDε (le_add_of_nonneg_right zero_le_one : ‖R₀‖ ≤ ‖R₀‖ + 1) (norm_nonneg _)
      (by positivity)).trans_eq ?_
    simp only [ε]
    field_simp)
  -- without the weight the solutions are those of the plane
  have hdown : ∀ y : ℝ × ℝ, ∃ q : ℝ →ᵇ X,
      (∀ t, q t = Real.exp (-φ t) • R₁ (0, y) t) ∧ IsWeakPath i A B 0 q := fun y => by
    obtain ⟨hz, -⟩ := (hR₁ (0, y) _).2 rfl
    refine ⟨BoundedContinuousFunction.ofNormedAddCommGroup
      (fun t => Real.exp (-φ t) • R₁ (0, y) t) (hφc.neg.rexp.smul (R₁ (0, y)).continuous)
      ‖R₁ (0, y)‖ fun t => by
        rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
        exact (mul_le_of_le_one_left (norm_nonneg _)
          (Real.exp_le_one_iff.2 (neg_nonpos.2 (hφ0 t)))).trans
            ((R₁ (0, y)).norm_coe_le_norm t), fun t => rfl, ?_⟩
    convert (hz.change (⇑B)).timeSmul (χ := fun t => Real.exp (-φ t))
      (d := fun t => Real.exp (-φ t) * -d t) (fun t => (hφ t).neg.exp) using 1
    · funext t
      simp [D, smul_smul, mul_comm]
    · rfl
  choose q hq hqw using hdown
  have hzero : ∀ y, R₁ (0, y) = 0 → y = 0 := fun y hy => by
    have h := ((hR₁ (0, y) _).2 rfl).2
    rw [hy, map_zero] at h
    exact h.symm
  have hsmul : ∀ t, Real.exp (-φ t) ≠ 0 := fun t => (Real.exp_pos _).ne'
  let L : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ :=
    { toFun := fun y => (f.prod g) (q y)
      map_add' := fun y y' => by
        rw [← map_add]
        refine congrArg _ (BoundedContinuousFunction.ext fun t => ?_)
        rw [BoundedContinuousFunction.add_apply, hq, hq, hq,
          show ((0 : ℝ →ᵇ X), y + y') = (0, y) + (0, y') by simp, map_add,
          BoundedContinuousFunction.add_apply, smul_add]
      map_smul' := fun c y => by
        rw [RingHom.id_apply, ← map_smul]
        refine congrArg _ (BoundedContinuousFunction.ext fun t => ?_)
        rw [BoundedContinuousFunction.smul_apply, hq, hq,
          show ((0 : ℝ →ᵇ X), c • y) = c • (0, y) by simp, map_smul,
          BoundedContinuousFunction.smul_apply, smul_comm] }
  have hLinj : Function.Injective L := by
    refine (injective_iff_map_eq_zero L).2 fun y hy => hzero y ?_
    obtain ⟨a, b, hab⟩ := hker _ (hqw y)
    have h : (f.prod g) (q y) = 0 := hy
    simp [hab, hfj, hfk, hgj, hgk] at h
    refine BoundedContinuousFunction.ext fun t => (smul_eq_zero.1 ?_).resolve_left (hsmul t)
    rw [← hq, hab, h.1, h.2, zero_smul, zero_smul, zero_add]
    rfl
  obtain ⟨yj, hyj⟩ := LinearMap.injective_iff_surjective.1 hLinj ((1 : ℝ), 0)
  obtain ⟨yk, hyk⟩ := LinearMap.injective_iff_surjective.1 hLinj ((0 : ℝ), 1)
  have hval : ∀ {y : ℝ × ℝ} {a b : ℝ}, L y = (a, b) → q y = a • j + b • k := fun {y a b} hy => by
    obtain ⟨a', b', hab⟩ := hker _ (hqw y)
    have h : (f.prod g) (q y) = (a, b) := hy
    simp [hab, hfj, hfk, hgj, hgk] at h
    rw [hab, h.1, h.2]
  have hqj : ∀ t, Real.exp (-φ t) • R₁ (0, yj) t = j t := fun t => by
    rw [← hq, hval hyj]; simp
  have hqk : ∀ t, Real.exp (-φ t) • R₁ (0, yk) t = k t := fun t => by
    rw [← hq, hval hyk]; simp
  -- the functionals dual to the weighted plane
  set zj := R₁ (0, yj)
  set zk := R₁ (0, yk)
  have hlz : LinearIndependent ℝ ![zj, zk] := LinearIndependent.pair_iff.2 fun a b hab => by
    refine LinearIndependent.pair_iff.1 hli a b (BoundedContinuousFunction.ext fun t => ?_)
    have h := congrArg (fun w : ℝ →ᵇ X => Real.exp (-φ t) • w t) hab
    simpa [smul_add, smul_comm (Real.exp (-φ t)), hqj, hqk] using h
  have hspan : ∀ v : ℝ →ᵇ X, IsWeakPath i A (B - D : ℝ →ᵇ (X →L[ℝ] X)) 0 v →
      ∃ a b : ℝ, v = a • zj + b • zk := fun v hv => by
    obtain ⟨y, hy⟩ : ∃ y : ℝ × ℝ, v = R₁ (0, y) := ⟨_, (hR₁ (0, (f.prod g) v) v).1 ⟨hv, rfl⟩⟩
    refine ⟨(L y).1, (L y).2, BoundedContinuousFunction.ext fun t =>
      smul_right_injective X (hsmul t) ?_⟩
    simp only [BoundedContinuousFunction.coe_add, Pi.add_apply,
      BoundedContinuousFunction.coe_smul, smul_add, smul_comm (Real.exp (-φ t)), hqj, hqk]
    rw [hy, ← hq, hval (a := (L y).1) (b := (L y).2) rfl]
    rfl
  obtain ⟨F, G, hFj, hFk, hGj, hGk⟩ := exists_dual_pair hlz
  obtain ⟨R, hR⟩ := exists_borderedInverse_of_plane hA
    (fun f => ⟨R₁ (f, 0), ((hR₁ (f, 0) _).2 rfl).1⟩) ((hR₁ (0, yj) _).2 rfl).1
    ((hR₁ (0, yk) _).2 rfl).1 hspan F G (by rw [hFj, hGk, hFk, hGj]; norm_num)
  refine ⟨B - D, F, G, R, fun t => rfl, hR, fun t => ?_⟩
  rw [← (hR (0, 1) zk).1 ⟨((hR₁ (0, yk) _).2 rfl).1, hFk, hGk⟩, hqk]

/-- **The curve of weighted corrections on a slice** with each small value of the second functional,
moving at most linearly and with the solution with value one as tangent at the piece. -/
theorem exists_correctionSliceCurve {S X : Type*} [AddCommGroup S] [Module ℝ S]
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X] {i : S →ₗ[ℝ] X}
    {A : ℝ → S →ₗ[ℝ] X} {Φ : ℝ × X → X} (hΦc : Continuous Φ)
    (hΦd : ∀ t, Differentiable ℝ fun y => Φ (t, y))
    (hfc : Continuous (Function.uncurry fun t => fderiv ℝ fun y => Φ (t, y))) {E : ℝ → X →L[ℝ] X}
    (hE : Continuous E) {φ d : ℝ → ℝ} (hφ : ∀ t, HasDerivAt φ (d t) t) (hφ0 : ∀ t, 0 ≤ φ t)
    (hd : Continuous d) {g : ℝ → X} {p : ℝ →ᵇ X}
    (hwp : IsWeakPath i A 0 (fun t => g t - -Φ (t, p t)) p) {K : ℝ} (hK : 0 ≤ K)
    (hlip : ∀ t x y, ‖x‖ ≤ ‖p‖ + 1 → ‖y‖ ≤ ‖p‖ + 1 →
      ‖fderiv ℝ (fun z => Φ (t, z)) x - fderiv ℝ (fun z => Φ (t, z)) y‖ ≤ K * ‖x - y‖)
    {B Bw : ℝ →ᵇ (X →L[ℝ] X)}
    (hB : ∀ t, B t = -(fderiv ℝ (fun y => Φ (t, y)) (p t) + E t))
    (hBw : ∀ t, Bw t = B t - d t • ContinuousLinearMap.id ℝ X)
    (Q₀ Q : (ℝ →ᵇ X) →L[ℝ] ℝ) {R : (ℝ →ᵇ X) × ℝ →L[ℝ] (ℝ →ᵇ X)}
    (hR : ∀ w (v : ℝ →ᵇ X),
      (IsWeakPath i A Bw w.1 v ∧ v ∈ LinearMap.ker Q₀.toLinearMap ∧ Q v = w.2) ↔ v = R w)
    {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) :
    ∃ (w : ℝ → ℝ →ᵇ X) (σ C : ℝ), 0 < σ ∧ 0 ≤ C ∧ w 0 = 0 ∧
      (∀ r ∈ Icc (-σ) σ,
        IsWeightedCorrection i A (fun t x => -Φ (t, x)) (fun t => -E t) g p φ (w r) ∧
        ‖w r‖ ≤ ρ₀ ∧ ‖w r‖ ≤ C * |r|) ∧
      ContinuousOn w (Icc (-σ) σ) ∧ HasDerivAt w (R (0, 1)) 0 := by
  have hneg : ∀ t x, fderiv ℝ (fun y => -Φ (t, y)) x = -fderiv ℝ (fun y => Φ (t, y)) x :=
    fun t x => fderiv_fun_neg
  obtain ⟨w, σ, C, hσ, hC, -, -, hw0, -, hw⟩ := exists_weightedCurve_slice (X := ℝ) p
    (G := fun t x => -Φ (t, x)) (E := fun t => -E t) (g := g) (ρ₀ := ρ₀) hE.neg hφ hφ0 hd hwp hK
    hρ₀ (fun t => (hΦd t).neg) hΦc.neg (hfc.neg.congr fun z => (hneg z.1 z.2).symm)
    (fun t x y hx hy => by
      rw [hneg, hneg, neg_sub_neg, norm_sub_rev]
      exact hlip t x y hx hy)
    le_rfl Bw (fun t => by rw [hBw, hB, hneg, neg_add]) Q (LinearMap.ker Q₀.toLinearMap) hR
    (Sol := fun w => IsWeightedCorrection i A (fun t x => -Φ (t, x)) (fun t => -E t) g p φ w)
    (fun w => Iff.rfl) (fun w => Q w) Q.continuous.continuousOn id continuous_id.continuousAt
    (fun η hη => ⟨1, one_pos, fun w w' _ _ _ _ _ _ => by
      simp only [id, map_sub, sub_self, abs_zero]
      positivity⟩)
    (Eventually.of_forall fun _ _ _ _ _ h => h)
  have hlin := fun r (hr : r ∈ Icc (-σ) σ) =>
    (hw 0 (by simpa using hσ.le)).2.2.2.2.2 r (abs_le.2 hr)
  refine ⟨w, σ, C, hσ, hC, hw0, fun r hr => ⟨(hw r (abs_le.2 hr)).2.2.1, (hw r (abs_le.2 hr)).1,
    by simpa [hw0] using (hlin r hr).1⟩, ?_, ?_⟩
  · refine (LipschitzOnWith.of_dist_le_mul (K := C.toNNReal) fun r' hr' r hr => ?_).continuousOn
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hC, Real.norm_eq_abs]
    exact ((hw r (abs_le.2 hr)).2.2.2.2.2 r' (abs_le.2 hr')).1
  · rw [hasDerivAt_iff_isLittleO_nhds_zero]
    refine Asymptotics.isLittleO_iff.2 fun ε hε => ?_
    filter_upwards [Icc_mem_nhds (neg_lt_zero.2 hσ) hσ,
      Metric.ball_mem_nhds (0 : ℝ) (show 0 < ε / (C + 1) by positivity)] with r hr hrε
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, lt_div_iff₀ (by positivity)] at hrε
    have h := (hlin r hr).2
    simp only [sub_zero, abs_zero, zero_add] at h ⊢
    rw [Real.norm_eq_abs]
    nlinarith [abs_nonneg r]

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]
  [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  {P : PerturbationFamily e} {π : P.Element}

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M] in
/-- Two vectors that span a positive plane are no multiples of one another. -/
theorem IsPositivePlane.ne_smul {L : ℝ → Pair M → Pair M}
    {fα fβ : SingularInstanton.Border (PairPath M) (PairPath M)} {v k : PairPath M}
    (hv : v ∈ sections e) (h : IsPositivePlane e L fα fβ v k) (r : ℝ) : k ≠ r • v := by
  obtain ⟨b, hn, -, hb, -, hdet⟩ := h
  rintro rfl
  have hv' : v ∈ orientationSubmodule e := sectionsSubmodule_le_orientationSubmodule
    ((Set.ext_iff.1 coe_sectionsSubmodule v).2 hv)
  have hsm := congrFun (hb.2.2.2.2.1 r v hv')
  simp only [hsm, Pi.smul_apply, smul_eq_mul] at hdet
  linarith

omit [ConnectedSpace M] in
/-- The fields of two sections of which neither is a multiple of the other are independent. -/
theorem linearIndependent_fields {H : Homotopy P π P π} {n : ℕ} {uv uk : smoothPaths M}
    {j k : ℝ →ᵇ Completion (PairFields e)}
    (hj : ∀ t, j t = (solvableOperator_extendedHessianEnd isConnection_trivial).embed n
      (movingField H uv t))
    (hk : ∀ t, k t = (solvableOperator_extendedHessianEnd isConnection_trivial).embed n
      (movingField H uk t))
    (hli : LinearIndependent ℝ ![(uv : PairPath M), (uk : PairPath M)]) :
    LinearIndependent ℝ ![j, k] := by
  refine LinearIndependent.pair_iff.2 fun a b hab => LinearIndependent.pair_iff.1 hli a b ?_
  funext t
  have h : movingField H (a • uv + b • uk) t = 0 := by
    refine (solvableOperator_extendedHessianEnd (e := e) isConnection_trivial).embed_injective n ?_
    have h := congrArg (fun w : ℝ →ᵇ Completion (PairFields e) => w t) hab
    simpa [movingField, map_add, map_smul, hj, hk] using h
  have h0 : smoothField (H.frame t) (a • uv + b • uk) t = 0 :=
    (frameFields e (H.frame t)).injective (h.trans (map_zero _).symm)
  have h1 := congrArg toPair h0
  rw [toPair_smoothField, map_zero] at h1
  simpa using h1

omit [T2Space M] [CompactSpace M] [ConnectedSpace M] in
/-- The kernel vector of a positive tangent is a section and no multiple of the velocity. -/
theorem IsPositiveTangent.exists_kernel {d : OrientationData P π}
    {a c : IrreducibleCriticalClass P π} {F : C(ℝ × M, Fin 3 → ℍ[ℝ])} {k : PairPath M}
    {A : ℝ → Form M} (hFA : ∀ t x i, F (t, x) i = A t i x) (h : IsPositiveTangent d a c F k) :
    k ∈ sections e ∧ linearizedOperator P π A k = 0 ∧ ∀ r : ℝ, k ≠ r • velocity A := by
  obtain ⟨B, g, -, hB, hFB, hk, hk0, hplane⟩ := h
  obtain rfl : A = B := funext fun t => funext fun i => funext fun x =>
    (hFA t x i).symm.trans (hFB t x i)
  exact ⟨hk, hk0, hplane.ne_smul (velocity_mem_sections hB)⟩

omit [ConnectedSpace M] in
/-- A trajectory of the moduli space loses more than the level. -/
theorem lt_drop_of_isFlowLine {d : OrientationData P π} {a c : IrreducibleCriticalClass P π}
    {η : ℝ} (hη : 0 < η)
    (hquantum : ∀ p ∈ criticalSet P π, ∀ q ∈ criticalSet P π, ∀ k : ℤ,
      0 < perturbedChernSimons P π p - perturbedChernSimons P π q + k →
        2 * η ≤ perturbedChernSimons P π p - perturbedChernSimons P π q + k)
    {g : M → ℍ[ℝ]} (hg : g ∈ gaugeGroup M) {A : ℝ → Form M}
    (hA : InstantonFloer.Closed.IsFlowLine P π (d.rep a) (gaugeTransform e g (d.rep c)) A)
    (hne : d.rep a ≠ gaugeTransform e g (d.rep c)) :
    η < perturbedChernSimons P π (d.rep a) -
      perturbedChernSimons P π (gaugeTransform e g (d.rep c)) := by
  have hlt := perturbedChernSimons_lt_of_isFlowLine hA (isConnection_rep d a)
    (isConnection_gaugeTransform e hg (isConnection_rep d c)) hne
  obtain ⟨n, hn⟩ := exists_int_perturbedChernSimons_gaugeTransform P π (isConnection_rep d c) hg
  have h := hquantum _ (rep_mem_criticalSet d a) _ (rep_mem_criticalSet d c) (-n)
    (by push_cast; linarith)
  push_cast at h
  linarith

/-- **The vector fields of trajectories of index two move with the trajectories**, where these
move uniformly. -/
theorem eventually_norm_vectorField_sub_le_of_uniform (hπ : IsAdmissible P π) {f : Form M → ℝ}
    (hinv : ∀ g ∈ gaugeGroup M, ∀ X, IsConnection X → f (gaugeTransform e g X) = f X)
    (hone : ∀ p ∈ criticalSet P π, ∀ q ∈ criticalSet P π, ∀ w,
      InstantonFloer.Closed.IsFlowLine P π p q w →
        perturbedChernSimons P π q < perturbedChernSimons P π p →
          1 ≤ f p - f q + 8 * (perturbedChernSimons P π p - perturbedChernSimons P π q))
    (hindexTwo : ∀ p ∈ criticalSet P π, IsIrreducible e p → ∀ q ∈ criticalSet P π,
      IsIrreducible e q → ∀ w, InstantonFloer.Closed.IsFlowLine P π p q w →
        (IsIndexTwoTrajectory P π p q w ↔
          f p - f q + 8 * (perturbedChernSimons P π p - perturbedChernSimons P π q) = 2))
    {η : ℝ} (hη : 0 < η)
    (hquantum : ∀ p ∈ criticalSet P π, ∀ q ∈ criticalSet P π, ∀ k : ℤ,
      0 < perturbedChernSimons P π p - perturbedChernSimons P π q + k →
        2 * η ≤ perturbedChernSimons P π p - perturbedChernSimons P π q + k)
    (d : OrientationData P π) {a c : IrreducibleCriticalClass P π}
    {Z : ℝ → C(ℝ × M, Fin 3 → ℍ[ℝ])} {F : C(ℝ × M, Fin 3 → ℍ[ℝ])}
    (hF : F ∈ trajectoryModuli d η a c)
    (hZ : ∀ᶠ r in 𝓝 (0 : ℝ), ∃ g ∈ gaugeGroup M,
      IsIndexTwoTrajectory P π (d.rep a) (gaugeTransform e g (d.rep c)) (pathForm (Z r)) ∧
        η < perturbedChernSimons P π (d.rep a) -
          perturbedChernSimons P π (gaugeTransform e g (d.rep c)))
    (hnear : ∀ ε > 0, ∀ᶠ r in 𝓝 (0 : ℝ), ∀ t i z,
      ‖pathForm (Z r) t i z - pathForm F t i z‖ ≤ ε)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ t i z,
      ‖vectorField P π (pathForm (Z r) t) i z - vectorField P π (pathForm F t) i z‖ ≤ ε := by
  obtain ⟨K, hK0, hK⟩ :=
    exists_bound_formVelocity_two_trajectoryModuli d hπ hinv hone hindexTwo hη hquantum (a := a)
      (c := c)
  obtain ⟨B₀, g₀, -, hB₀, -, hFB₀⟩ := id hF
  have e₀ : pathForm F = B₀ := funext fun t => funext fun i => funext fun x => hFB₀ t x i
  have hs₀ := isSmoothPath_of_isFlowLine hB₀.1
  set h := ε / (2 * (2 * K + 1)) with hhdef
  have hh : 0 < h := by positivity
  filter_upwards [hZ, hnear _ (show 0 < ε * h / 4 by positivity)] with r hr hd t i z
  obtain ⟨g, hg, hB, hdrop⟩ := hr
  have hcβ := isConnection_gaugeTransform e hg (isConnection_rep d c)
  obtain ⟨τ, hτ, -⟩ := existsUnique_time_lostDrop hB.1 (isConnection_rep d a) hcβ hη hdrop
  obtain ⟨y, hy, hyB⟩ := exists_mem_trajectoryModuli d (η := η) hg
    (isIndexTwoTrajectory_translate hB (isConnection_rep d a) hcβ τ) (by simpa using hτ)
  have e₁ : pathForm y = fun s => pathForm (Z r) (s + τ) :=
    funext fun s => funext fun j => funext fun x => hyB s x j
  have hshift : ∀ (B : ℝ → Form M) s,
      formVelocity (fun u => B (u + τ)) s = formVelocity B (s + τ) := fun B s =>
    funext fun j => funext fun x => deriv_comp_add_const (f := fun u => B u j x) τ s
  have hs := isSmoothPath_of_isFlowLine hB.1
  rw [e₀, ← formVelocity_of_isFlowLine hB.1, ← formVelocity_of_isFlowLine hB₀.1]
  rw [e₀] at hd
  refine (norm_deriv_sub_le_of_bound (u := fun s => pathForm (Z r) s i z - B₀ s i z)
    (fun s => (hasDerivAt_formVelocity hs s i z).sub (hasDerivAt_formVelocity hs₀ s i z))
    (fun s => (hasDerivAt_formVelocity (isSmoothPath_formVelocity hs) s i z).sub
      (hasDerivAt_formVelocity (isSmoothPath_formVelocity hs₀) s i z)) (K := 2 * K) hh
    (fun s => hd s i z) fun s => ?_).trans ?_
  · have h1 := hK ⟨y, hy⟩ (s - τ) i z
    have h2 := hK ⟨F, hF⟩ s i z
    simp only [e₁, funext (hshift _), hshift, sub_add_cancel] at h1
    rw [e₀] at h2
    linarith [norm_sub_le (formVelocity (formVelocity (pathForm (Z r))) s i z)
      (formVelocity (formVelocity B₀) s i z)]
  · have h1 : (2 * K) * h ≤ ε / 2 := by
      rw [hhdef, mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]
      nlinarith
    have h2 : 2 * (ε * h / 4) / h = ε / 2 := by field_simp; ring
    linarith

omit [T2Space M] [ConnectedSpace M] in
/-- **The derivative of a reading** from its agreement to second order with the products of forms
that are differentiable in the supremum. -/
theorem hasDerivAt_reading {N : ℝ → ℝ} {b : ℝ → ℝ × M →ᵇ (Fin 3 → ℍ[ℝ])}
    {L : ℝ × M →ᵇ (Fin 3 → ℍ[ℝ])} {C : ℝ} (hb : HasDerivAt b L 0) (hb0 : b 0 = 0) (t : ℝ)
    {h : Form M} (hh : ∀ i, Continuous (h i))
    (hN : ∀ᶠ r in 𝓝 (0 : ℝ),
      |N r - N 0 - l2Inner e (fun i x => b r (t, x) i) h| ≤ C * |r| * |r|) :
    HasDerivAt N (l2Inner e (fun i x => L (t, x) i) h) 0 := by
  have := Manifold.isLocallyFiniteMeasure_frameVolume e.isFrame
  have : MeasureTheory.IsFiniteMeasure (Manifold.frameVolume e.toFun) :=
    ⟨(isCompact_univ (X := M)).measure_lt_top⟩
  choose S hS using fun i => isCompact_univ.exists_bound_of_continuousOn (hh i).continuousOn
  set R := ∑ i, |S i|
  have hR : ∀ i x, ‖h i x‖ ≤ R := fun i x => ((hS i x (mem_univ x)).trans (le_abs_self _)).trans
    (Finset.single_le_sum (f := fun i => |S i|) (fun j _ => abs_nonneg _) (Finset.mem_univ i))
  set V := (Manifold.frameVolume e.toFun).real univ
  have hR0 : 0 ≤ R := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hV0 : 0 ≤ V := MeasureTheory.measureReal_nonneg
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  refine Asymptotics.isLittleO_iff.2 fun ε hε => ?_
  set δ := ε / (2 * (3 * R * V + 1))
  have hδ : 0 < δ := by positivity
  filter_upwards [hN, (hasDerivAt_iff_isLittleO_nhds_zero.1 hb).def hδ,
    Metric.ball_mem_nhds (0 : ℝ) (show 0 < ε / (2 * (|C| + 1)) by positivity)] with r h1 h2 h3
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at h3
  simp only [zero_add, hb0, sub_zero, Real.norm_eq_abs, smul_eq_mul] at h2 ⊢
  have hc : ∀ (w : ℝ × M →ᵇ (Fin 3 → ℍ[ℝ])) i, Continuous fun x => w (t, x) i := fun w i =>
    (continuous_apply i).comp (w.continuous.comp (Continuous.prodMk_right t))
  have hl := l2Inner_add_smul_left e (hc (b r)) (hc L) hh 1 (-r)
  have hle := abs_l2Inner_le (e := e) (g := h)
    (f := (1 : ℝ) • (fun i x => b r (t, x) i) + (-r) • fun i x => L (t, x) i)
    (C := δ * |r|) (by positivity) (fun i x => le_trans ?_
      ((norm_le_pi_norm ((b r - r • L) (t, x)) i).trans
        (((b r - r • L).norm_coe_le_norm (t, x)).trans h2))) hR
  swap
  · exact le_of_eq (congrArg norm (by simp; abel))
  rw [hl, one_mul, neg_mul, ← sub_eq_add_neg] at hle
  have h4 : 3 * (δ * |r|) * R * V ≤ ε / 2 * |r| := by
    have : δ * (2 * (3 * R * V + 1)) = ε := div_mul_cancel₀ _ (by positivity)
    nlinarith [abs_nonneg r, mul_nonneg hδ.le (abs_nonneg r)]
  have h5 : C * |r| * |r| ≤ ε / 2 * |r| := by
    refine mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right (le_abs_self C)
      (abs_nonneg r)).trans ?_) (abs_nonneg r)
    rw [lt_div_iff₀ (by positivity)] at h3
    nlinarith [abs_nonneg r, abs_nonneg C]
  rw [abs_le] at h1 hle ⊢
  constructor <;> nlinarith

/-- **The curve of trajectories along a vector of the kernel**: through a trajectory of index two
between non-degenerate irreducible points of admissible data, with trajectories to gauge images of
its late end with the same value, moving at most linearly and with the vector as tangent in the
products with the forms orthogonal to the orbit. -/
theorem exists_trajectoryCurve (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M)
    (hπ : IsAdmissible P π) {α γ : Form M} (hα : α ∈ criticalSet P π ∧ IsIrreducible e α)
    (hγ : γ ∈ criticalSet P π ∧ IsIrreducible e γ) (hne : α ≠ γ) {δ : ℝ} (hδ : IsShift P π δ)
    {A : ℝ → Form M} (htwo : IsIndexTwoTrajectory P π α γ A) {F₀ : C(ℝ × M, Fin 3 → ℍ[ℝ])}
    (hFA : ∀ t x i, F₀ (t, x) i = A t i x) {k : PairPath M} (hks : k ∈ sections e)
    (hk0 : linearizedOperator P π A k = 0) (hkv : ∀ r : ℝ, k ≠ r • velocity A) :
    ∃ (Z : ℝ → C(ℝ × M, Fin 3 → ℍ[ℝ])) (σ L : ℝ), 0 < σ ∧ 0 ≤ L ∧ Z 0 = F₀ ∧
      ContinuousOn Z (Icc (-σ) σ) ∧
      (∀ r ∈ Icc (-σ) σ, ∃ g ∈ gaugeGroup M,
        InstantonFloer.Closed.IsFlowLine P π α (gaugeTransform e g γ) (pathForm (Z r)) ∧
          perturbedChernSimons P π (gaugeTransform e g γ) = perturbedChernSimons P π γ) ∧
      (∀ r ∈ Icc (-σ) σ, ∀ t i z, ‖pathForm (Z r) t i z - A t i z‖ ≤ L * |r|) ∧
      ∀ t h, IsConnection h →
        (∀ ψ : M → ℍ[ℝ], ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ψ →
          l2Inner e (covDeriv e (A t) ψ) h = 0) →
        HasDerivAt (fun r => l2Inner e (pathForm (Z r) t) h) (l2Inner e (k t).2 h) 0 := by
  -- the piece of constant data
  obtain ⟨H, hf, hc⟩ := exists_constantData P π
  have hflow : H.IsFlowLine α γ A := (isFlowLine_constantData_iff hf hc _ _ A).2 htwo.1
  obtain ⟨Φ, Λ, hdata⟩ := exists_homotopyFieldData H
  obtain ⟨hΦ3, -, -, hΛ3, -, -, -, hΦd, hfc, hlip, -, -, hlin, -⟩ := hdata 3 (by norm_num)
  obtain ⟨p, hp⟩ := exists_pieceFields H hflow hα.1.1 hγ.1.1 3
  obtain ⟨B, hB⟩ := exists_homotopyPieceTerm H hflow hα.1.1 hγ.1.1 (by norm_num) hlin hp
  obtain ⟨honto, j₁, k₁, uv, uk, huv, huk, hj₁, hk₁, hj₁w, hk₁w, hker⟩ :=
    exists_indexTwoPiece hf hc hM hπ hα hγ hne hδ htwo hks hk0 hkv hlin hp hB
  have hv0 : velocity A ≠ 0 := fun h => formVelocity_ne_zero_of_isFlowLine htwo.1 hne 0
    (show (velocity A 0).2 = 0 by rw [h]; rfl)
  have hli : LinearIndependent ℝ ![j₁, k₁] := linearIndependent_fields hj₁ hk₁
    (by rw [huv, huk]; exact (LinearIndependent.pair_iff' hv0).2 fun r hr => hkv r hr.symm)
  -- the weight and the bordered equation
  obtain ⟨ε, hε, hweight⟩ := exists_weightedPlaneBordered
    (continuous_movingOrderHessian e H.frame H.smooth_frame 3) honto hj₁w hk₁w hker hli
  obtain ⟨φ, dφ, δ₁, hδ₁, hφ, hd, hdε, hφ0, hφδ⟩ := exists_endWeight hε
  obtain ⟨Bw, Q₀, Q, R, hBw, hR, hR01⟩ := hweight φ dφ hφ (hd 0).continuous hdε hφ0
  -- the corrections
  obtain ⟨g, hg⟩ : ∃ g : ℝ → Completion (PairFields e), ∀ t,
      g t = (solvableOperator_extendedHessianEnd isConnection_trivial).embed 3
        (formPart (frameHessian e (H.frame t)
            (frameFields e (H.frame t) (formField (H.frame t) (A t) (hflow.1 t)))) -
          frameHessian e (H.frame t)
            (frameFields e (H.frame t) (formField (H.frame t) (A t) (hflow.1 t)))) :=
    ⟨_, fun t => rfl⟩
  obtain ⟨hwp, hSol0⟩ := isWeightedCorrection_zero H (φ := φ) (Λ := Λ)
    (fun k hk => (hdata k hk).2.2.1) le_rfl hflow.1 hg hp hflow
  obtain ⟨v, hv⟩ := exists_weightedSections H
    (fun k hk => (hdata k hk).1) (fun k hk => (hdata k hk).2.1) (fun k hk => (hdata k hk).2.2.1)
    (fun k hk => (hdata k hk).2.2.2.2.2.1) (fun k hk => (hdata k hk).2.2.2.1)
    (fun k hk => (hdata k hk).2.2.2.2.1) (fun k hk => (hdata k hk).2.2.2.2.2.2.1) le_rfl hφ hd hδ₁
    hφδ hflow.1 hg hp hflow hα.1.1 hγ.1.1
  obtain ⟨Cv, hCv, hvb⟩ := exists_norm_le_weighted_movingField H (n := 3) le_rfl hδ₁.le hφδ
  let Sol : (ℝ →ᵇ Completion (PairFields e)) → Prop := fun w =>
    IsWeightedCorrection toCompletion (movingOrderHessian e H.frame 3) (fun t x => -Φ 3 (t, x))
      (fun t => -Λ 3 t (p t)) g p φ w
  obtain ⟨Ha, -, hHa⟩ := exists_bound_isEndPath (isEndPath_of_isFlowLine htwo.1) hα.1.1 hγ.1.1
  have hsize : ∀ w, Sol w → ∀ t x, ‖((v w : PairPath M) t).1 x‖ ≤
      Cv * ‖w‖ * Real.exp (-δ₁ * |t|) ∧
      ∀ i, ‖e.deriv i ((v w : PairPath M) t).1 x‖ ≤ Cv * ‖w‖ * Real.exp (-δ₁ * |t|) ∧
        ‖((v w : PairPath M) t).2 i x‖ ≤ Cv * ‖w‖ := fun w hw t x =>
    have h := (hvb (v w) (v w) w w (hv w hw).2.1 (hv w hw).2.1 t x).1
    ⟨h.1, fun i => ⟨(h.2 i).1, (h.2 i).2.1⟩⟩
  obtain ⟨Θ, rθ, hrθ, hΘflow, hΘlip, hΘc, hΘread⟩ :=
    exists_trajectoryPointMap hf hc hα.1.1 hγ.1 (isEndPath_of_isFlowLine htwo.1)
      (fun t i x => (hHa t i x).1) (W := {w | Sol w}) (fun w => (v w : PairPath M)) hδ₁ hCv
      (fun w hw => (hv w hw).1) (fun w hw => (hv w hw).2.2) hsize
      fun w hw w' hw' t x =>
        have h := (hvb (v w) (v w') w w' (hv w hw).2.1 (hv w' hw').2.1 t x).2
        ⟨h.1, fun i => ⟨(h.2 i).1, (h.2 i).2.1⟩⟩
  -- the curve of corrections
  obtain ⟨K, hK, hKlip⟩ := hlip (‖p‖ + 1)
  obtain ⟨w, σ, C, hσ, hC, hw0, hmem, hwc, hwd⟩ := exists_correctionSliceCurve (Φ := Φ 3)
    (E := fun t => Λ 3 t (p t)) hΦ3.continuous hΦd hfc
    ((hΛ3 0).continuous.clm_apply p.continuous) hφ hφ0 (hd 0).continuous hwp hK
    (fun t x y hx hy => (hKlip t x y hx hy).2.1) hB hBw Q₀ Q hR hrθ
  have hI : Icc (-σ) σ ∈ 𝓝 (0 : ℝ) := Icc_mem_nhds (neg_lt_zero.2 hσ) hσ
  have hZc : ContinuousOn (fun r => Θ (w r)) (Icc (-σ) σ) :=
    hΘc.comp hwc fun r hr => (hmem r hr).1
  have h00 : (0 : ℝ) ∈ Icc (-σ) σ := ⟨neg_nonpos.2 hσ.le, hσ.le⟩
  have hZ0 : Θ (w 0) = F₀ := by
    obtain ⟨B', -, u, -, -, -, hΘB, hB', -, -, hud, hlim⟩ := hΘflow _ (hmem 0 h00).1
    refine ContinuousMap.ext fun ⟨t, x⟩ => funext fun i => ?_
    have hzero : ∀ s z, ((v (w 0) : PairPath M) s).1 z = 0 ∧
        ∀ j, ((v (w 0) : PairPath M) s).2 j z = 0 := fun s z =>
      ⟨norm_le_zero_iff.1 (by simpa [hw0] using (hsize _ (hmem 0 h00).1 s z).1),
        fun j => norm_le_zero_iff.1 (by
          simpa [hw0] using ((hsize _ (hmem 0 h00).1 s z).2 j).2)⟩
    rw [hΘB, hB', gaugeTransform_of_zero_section (F := fun _ => e) hzero hud hlim, hFA]
  obtain ⟨Lθ, hLθ⟩ := hΘlip rθ
  refine ⟨fun r => Θ (w r), σ, |Lθ| * C, hσ, by positivity, hZ0, hZc, fun r hr => ?_,
    fun r hr t i z => ?_, fun t h hh horth => ?_⟩
  · obtain ⟨B', g', u, hg', hflow', hval, hΘB, -⟩ := hΘflow _ (hmem r hr).1
    refine ⟨g', hg', ?_, hval (hmem r hr).2.1⟩
    rwa [show pathForm (Θ (w r)) = B' from
      funext fun t => funext fun i => funext fun z => hΘB t z i]
  · rw [← hFA, ← hZ0]
    refine ((hLθ _ (hmem r hr).1 _ (hmem 0 h00).1 (hmem r hr).2.1 (hmem 0 h00).2.1 (t, z) i).trans
      (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _))).trans ?_
    rw [hw0, sub_zero, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hmem r hr).2.2 (abs_nonneg _)
  -- the derivative of the forms of the corrections
  obtain ⟨W, CW, -, hW, hWb⟩ := exists_formGraph H (n := 3) le_rfl hδ₁.le hφδ
  choose b hb using fun r : ℝ => show ∃ b : ℝ × M →ᵇ (Fin 3 → ℍ[ℝ]), r ∈ Icc (-σ) σ →
      (w r, b) ∈ W ∧ ∀ t z i, b (t, z) i = ((v (w r) : PairPath M) t).2 i z from by
    by_cases hr : r ∈ Icc (-σ) σ
    · obtain ⟨b, hb⟩ := hWb _ _ (hv _ (hmem r hr).1).2.1
      exact ⟨b, fun _ => hb⟩
    · exact ⟨0, fun h => absurd h hr⟩
  obtain ⟨bk, hbk, hbkv⟩ := hWb uk (R (0, 1)) fun s => by rw [hR01, hk₁]
  obtain ⟨L', hL', hL'k⟩ := exists_hasDerivAt_of_bounded_graph hW (b := b) (w := w)
    (eventually_of_mem hI fun r hr => (hb r hr).1) hwd
  have hL'eq : L' = bk := by
    refine sub_eq_zero.1 (norm_le_zero_iff.1 ?_)
    simpa using hL'k _ hbk
  subst hL'eq
  have hb0 : b 0 = 0 := BoundedContinuousFunction.ext fun ⟨s, z⟩ => funext fun i => by
    rw [(hb 0 h00).2]
    exact norm_le_zero_iff.1 (by simpa [hw0] using ((hsize _ (hmem 0 h00).1 s z).2 i).2)
  have hk2 : (k t).2 = fun i x => L' (t, x) i := by
    funext i x
    rw [hbkv, huk]
  rw [hk2]
  obtain ⟨C', ρ₀, hρ₀, hread⟩ := hΘread t h hh horth
  refine hasDerivAt_reading (C := |C'| * C * C) hL' hb0 t (fun i => (hh i).1.continuous) ?_
  filter_upwards [hI, Metric.ball_mem_nhds (0 : ℝ) (show 0 < ρ₀ / (C + 1) by positivity)]
    with r hr hrρ
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, lt_div_iff₀ (by positivity)] at hrρ
  have hwr := (hmem r hr).2.2
  have h1 := hread _ (hmem r hr).1 _ (hmem 0 h00).1 (by nlinarith [abs_nonneg r])
    (by simpa [hw0] using hρ₀.le)
  have h2 : ((v (w r) : PairPath M) t).2 - ((v (w 0) : PairPath M) t).2 =
      fun i x => b r (t, x) i := by
    funext i x
    rw [Pi.sub_apply, Pi.sub_apply, (hb r hr).2, ← (hb 0 h00).2, hb0]
    simp
  rw [h2, hw0, norm_zero, sub_zero, max_eq_left (norm_nonneg _)] at h1
  refine (le_of_eq_of_le (by rw [hw0]) h1).trans ?_
  calc C' * ‖w r‖ * ‖w r‖ ≤ |C'| * (C * |r|) * (C * |r|) := by
        gcongr
        exact le_abs_self C'
    _ = |C'| * C * C * |r| * |r| := by ring


/-- **Curves of trajectories of index two**: through a normalised trajectory of index two of
admissible data, with a positive tangent as tangent in the products with the forms orthogonal to
the orbit. -/
theorem exists_rawCurve (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M)
    (hπ : IsAdmissible P π) (d : OrientationData P π) {η : ℝ} (hη : 0 < η)
    (hquantum : ∀ p ∈ criticalSet P π, ∀ q ∈ criticalSet P π, ∀ k : ℤ,
      0 < perturbedChernSimons P π p - perturbedChernSimons P π q + k →
        2 * η ≤ perturbedChernSimons P π p - perturbedChernSimons P π q + k)
    (a c : IrreducibleCriticalClass P π) (y : trajectoryModuli d η a c) (k : PairPath M)
    (hk : IsPositiveTangent d a c y.1 k) :
    ∃ (Z : ℝ → C(ℝ × M, Fin 3 → ℍ[ℝ])) (s : ℝ), 0 < s ∧ Z 0 = y.1 ∧
      ContinuousOn Z (Icc (-s) s) ∧
      (∀ r ∈ Icc (-s) s, ∃ g ∈ gaugeGroup M,
        IsIndexTwoTrajectory P π (d.rep a) (gaugeTransform e g (d.rep c)) (pathForm (Z r)) ∧
          η < perturbedChernSimons P π (d.rep a) -
            perturbedChernSimons P π (gaugeTransform e g (d.rep c))) ∧
      (∀ ε > 0, ∀ᶠ r in 𝓝 (0 : ℝ), ∀ t i z,
        ‖vectorField P π (pathForm (Z r) t) i z - vectorField P π (pathForm y.1 t) i z‖ ≤ ε) ∧
      (∀ K, ∃ L : ℝ, ∀ᶠ r in 𝓝 (0 : ℝ), ∀ t ∈ Icc (-K) K, ∀ i z,
        ‖pathForm (Z r) t i z - pathForm y.1 t i z‖ ≤ L * |r|) ∧
      ∀ t h, IsConnection h →
        (∀ ψ : M → ℍ[ℝ], ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ψ →
          l2Inner e (covDeriv e (pathForm y.1 t) ψ) h = 0) →
        HasDerivAt (fun r => l2Inner e (pathForm (Z r) t) h) (l2Inner e (k t).2 h) 0 := by
  obtain ⟨A, g₀, hg₀, htwo, hlost, hFA⟩ := id y.2
  have hyA : pathForm y.1 = A := funext fun t => funext fun i => funext fun z => hFA t z i
  obtain ⟨hks, hk0, hkv⟩ := hk.exists_kernel hFA
  set γ := gaugeTransform e g₀ (d.rep c) with hγdef
  have hγcrit : γ ∈ criticalSet P π :=
    gaugeTransform_mem_criticalSet P π hg₀ (rep_mem_criticalSet d c)
  have hγirr : IsIrreducible e γ := isIrreducible_gaugeTransform (isIrreducible_rep d c) hg₀
  have hne : d.rep a ≠ γ := rep_ne_gaugeTransform_of_lost hη hg₀ htwo.1 hlost
  obtain ⟨f, hinv, hone, -, -, hindexTwo⟩ := exists_trajectoryPotential hM hπ
  have := finite_irreducibleCriticalClass_of_isGeneric P π hπ.2
  obtain ⟨δ, hδ⟩ := exists_isShift (P := P) (π := π) fun A hA _ =>
    hπ.2.1 _ hA
  obtain ⟨Z, σ, L, hσ, hL, hZ0, hZc, hflow, hnear, hread⟩ := exists_trajectoryCurve hM hπ
    ⟨rep_mem_criticalSet d a, isIrreducible_rep d a⟩ ⟨hγcrit, hγirr⟩ hne hδ htwo hFA hks hk0 hkv
  have hI : Icc (-σ) σ ∈ 𝓝 (0 : ℝ) := Icc_mem_nhds (neg_lt_zero.2 hσ) hσ
  have hindex : ∀ r ∈ Icc (-σ) σ, ∃ g ∈ gaugeGroup M,
      IsIndexTwoTrajectory P π (d.rep a) (gaugeTransform e g (d.rep c)) (pathForm (Z r)) ∧
        η < perturbedChernSimons P π (d.rep a) -
          perturbedChernSimons P π (gaugeTransform e g (d.rep c)) := fun r hr => by
    obtain ⟨g', hg', hflow', hcs⟩ := hflow r hr
    obtain ⟨G, hG, hGeq⟩ : ∃ G ∈ gaugeGroup M,
        gaugeTransform e g' γ = gaugeTransform e G (d.rep c) :=
      ⟨_, mul_mem_gaugeGroup hg₀ hg', by rw [hγdef, gaugeTransform_mul e hg₀ hg']⟩
    have hdrop := lt_drop_of_isFlowLine hη hquantum hg₀ htwo.1 hne
    rw [hGeq] at hcs hflow'
    refine ⟨G, hG, (hindexTwo _ (rep_mem_criticalSet d a) (isIrreducible_rep d a) _
      (gaugeTransform_mem_criticalSet P π hG (rep_mem_criticalSet d c))
      (isIrreducible_gaugeTransform (isIrreducible_rep d c) hG) _ hflow').2 ?_,
      by rw [hcs]; exact hdrop⟩
    rw [hcs, hinv _ hG _ (isConnection_rep d c),
      ← hinv _ hg₀ _ (isConnection_rep d c)]
    exact (hindexTwo _ (rep_mem_criticalSet d a) (isIrreducible_rep d a) _ hγcrit hγirr _
      htwo.1).1 htwo
  rw [hyA]
  refine ⟨Z, σ, hσ, hZ0, hZc, hindex, fun ε hε => ?_,
    fun K => ⟨L, eventually_of_mem hI fun r hr t _ => hnear r hr t⟩, hread⟩
  rw [← hyA]
  refine eventually_norm_vectorField_sub_le_of_uniform hπ hinv hone hindexTwo hη hquantum d
    y.2 (eventually_of_mem hI hindex) (fun ε hε => ?_) hε
  filter_upwards [hI, Metric.ball_mem_nhds (0 : ℝ) (show 0 < ε / (L + 1) by positivity)]
    with r hr hrε t i z
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, lt_div_iff₀ (by positivity)] at hrε
  rw [hyA]
  exact (hnear r hr t i z).trans (by nlinarith [abs_nonneg r])

/-- **The differential of admissible data squares to zero** on an integral homology sphere. -/
theorem differential_comp_differential_of_admissibleData
    (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M) (hπ : IsAdmissible P π)
    (d : OrientationData P π) : differential d ∘ₗ differential d = 0 :=
  differential_comp_differential_of_rawCurves hM hπ (hasSwitchTheory_of_isAdmissible hπ) d
    fun _ hη hquantum a c => exists_rawCurve hM hπ d hη hquantum a c

end FarTopology.InstantonClosed

end
