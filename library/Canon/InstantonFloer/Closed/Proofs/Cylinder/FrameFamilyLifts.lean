/-
The readings of sections along a family of paths of frames.
-/
import Canon.InstantonFloer.Closed.Proofs.Cylinder.FamilyLifts
import Canon.InstantonFloer.Closed.Proofs.Cylinder.MovingFramed
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.ParameterFamily

/-!
# Readings along a family of paths of frames

For paths of frames smooth in a parameter, the time and the point that rest at two fixed frames
outside one interval, the readings of a section in an order differ by multiplications continuous
in the parameter, and the evaluations are functionals of them continuous in the parameter.

## Main definitions

* `FarTopology.InstantonClosed.Cylinder.familyReading`: the reading along a member.

## Main results

* `FarTopology.InstantonClosed.Cylinder.exists_continuous_mulLifts`: the lifts of multiplications.
* `FarTopology.InstantonClosed.Cylinder.exists_readingChange`: the change of the parameter.
* `FarTopology.InstantonClosed.Cylinder.exists_evalForm_familyReading`: the evaluations.
* `FarTopology.InstantonClosed.Cylinder.exists_borderReading_family`: borders.
-/

open Set Module Filter Topology UniformSpace InstantonFloer.Closed
open SpectralFlow (SolvableOperator)
open scoped Manifold ContDiff RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed.Cylinder

/-- The pointwise action depends continuously on the path of operators. -/
theorem continuous_mulOp {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] :
    Continuous fun m : ℝ →ᵇ (E →L[ℝ] F) => mulOp m :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun m m' => by
    rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul,
      show mulOp m - mulOp m' = mulOp (m - m') from
        ContinuousLinearMap.ext fun f => BoundedContinuousFunction.ext fun t => by simp]
    exact norm_mulOp_le _).continuous

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

variable [FiniteDimensional ℝ P] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}

/-- **Lifts of multiplications**, continuous in the parameter uniformly in the time. -/
theorem exists_continuous_mulLifts {Z : P → ℝ → M → imaginaryValues →L[ℝ] imaginaryValues}
    (hZ : ContMDiff (𝓘(ℝ, P × ℝ).prod (𝓡 3)) 𝓘(ℝ, imaginaryValues →L[ℝ] imaginaryValues) ∞
      fun p : (P × ℝ) × M => Z p.1.1 p.1.2 p.2) {R : ℝ}
    (hl : ∀ q t, t ≤ -R → Z q t = Z q (-R)) (hr : ∀ q t, R ≤ t → Z q t = Z q R) {n : ℕ}
    (hn : 2 ≤ n) :
    ∃ L : P → ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e)), Continuous L ∧
      ∀ q t u, L q t ((solvableOperator_extendedHessianEnd (e := e)
          isConnection_trivial).embed n u) =
        (solvableOperator_extendedHessianEnd (e := e) isConnection_trivial).embed n
          (mulField (Z q t) (contMDiff_slice (isSmoothFamily_member hZ q) t) u) := by
  have hs := isSmoothFamily_member hZ
  have hA := isConnection_trivial (M := M)
  have hb := fun q => isBddSmooth_zero_mulLift (e := e) (hA := hA) (hs q) (hl q) (hr q) hn
  refine ⟨fun q => BoundedContinuousFunction.ofNormedAddCommGroup (mulLift hA (hs q) n hn)
    (hb q).continuous (hb q).exists_bound.choose (hb q).exists_bound.choose_spec,
    continuous_iff_continuousAt.2 fun q₀ => Metric.tendsto_nhds.2 fun ε hε => ?_,
    fun q t u => mulLift_embed _ (hs q) hn t u⟩
  filter_upwards [eventually_norm_mulLift_sub_le (e := e) (hA := hA) hs hZ hl hr hn q₀
    (half_pos hε)] with q hq
  refine lt_of_le_of_lt ((BoundedContinuousFunction.dist_le (half_pos hε).le).2 fun t => ?_)
    (half_lt_self hε)
  rw [dist_eq_norm]
  exact hq t

variable (F : P → ℝ → OrientedFrame o)
  (hF : ∀ i j, ContMDiff (𝓘(ℝ, P × ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞
    fun q : (P × ℝ) × M => e.transition (F q.1.1 q.1.2) q.2 i j)
  {ep em : OrientedFrame o} {a : ℝ} (hFp : ∀ q t, a ≤ t → F q t = ep)
  (hFm : ∀ q t, t ≤ -a → F q t = em) {γ : ℝ} (hγ : 0 < γ)

/-- **The reading along a member** of the family. -/
def familyReading (q : P) (n : ℕ) :
    orientationSubmodule e →ₗ[ℝ] ℝ →ᵇ Completion (PairFields e) :=
  movingReading (F := F q)
    (fun i j => isSmoothFamily_member (F := fun q t x => e.transition (F q t) x i j) (hF i j) q)
    (fun t ht => (hFm q t ht).trans (hFm q (-a) le_rfl).symm)
    (fun t ht => (hFp q t ht).trans (hFp q a le_rfl).symm) hγ n

omit [FiniteDimensional ℝ P] in
/-- The reading along a member is injective. -/
theorem injective_familyReading (q : P) (n : ℕ) :
    Function.Injective (familyReading F hF hFp hFm hγ q n) :=
  injective_movingReading _ _ _ hγ n

omit [FiniteDimensional ℝ P] in
/-- The inclusion carries the reading of the next order to the reading. -/
theorem mulOp_inclusion_familyReading (q : P) (n : ℕ) (u : orientationSubmodule e) :
    mulOp (BoundedContinuousFunction.const ℝ (solvableOperator_extendedHessianEnd (e := e)
      isConnection_trivial).inclusion) (familyReading F hF hFp hFm hγ q (n + 1) u) =
      familyReading F hF hFp hFm hγ q n u :=
  BoundedContinuousFunction.ext fun t => by
    simp only [mulOp_apply, BoundedContinuousFunction.const_apply, familyReading,
      movingReading_apply, map_smul]
    rw [← (solvableOperator_extendedHessianEnd (e := e)
      isConnection_trivial).inclusion_pow_embed n 1, pow_one]

include hF hFp hFm in
/-- The roots of the densities and their inverses have lifts continuous in the parameter. -/
theorem exists_rootLifts {n : ℕ} (hn : 2 ≤ n) :
    ∃ L L' : P → ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e)),
      Continuous L ∧ Continuous L' ∧ ∀ q t (u : smoothPaths M),
        L q t ((solvableOperator_extendedHessianEnd (e := e) isConnection_trivial).embed n
          (smoothField e u t)) =
          (solvableOperator_extendedHessianEnd (e := e) isConnection_trivial).embed n
            (pathPairFields e (F q) u t) ∧
        L' q t ((solvableOperator_extendedHessianEnd (e := e) isConnection_trivial).embed n
          (pathPairFields e (F q) u t)) =
          (solvableOperator_extendedHessianEnd (e := e) isConnection_trivial).embed n
            (smoothField e u t) := by
  have h := contMDiff_rootDensity_family (e := e) (fun z : P × ℝ => F z.1 z.2) hF
  obtain ⟨L, hL, hLe⟩ := exists_continuous_mulLifts (e := e)
    (Z := fun q t x => rootDensity e (F q t) x • ContinuousLinearMap.id ℝ imaginaryValues)
    (h.smul contMDiff_const) (R := a)
    (fun q t ht => by rw [hFm q t ht, hFm q _ le_rfl])
    (fun q t ht => by rw [hFp q t ht, hFp q _ le_rfl]) hn
  obtain ⟨L', hL', hLe'⟩ := exists_continuous_mulLifts (e := e)
    (Z := fun q t x => (rootDensity e (F q t) x)⁻¹ • ContinuousLinearMap.id ℝ imaginaryValues)
    ((h.inv₀ fun p => (rootDensity_pos e (F p.1.1 p.1.2) p.2).ne').smul contMDiff_const) (R := a)
    (fun q t ht => by rw [hFm q t ht, hFm q _ le_rfl])
    (fun q t ht => by rw [hFp q t ht, hFp q _ le_rfl]) hn
  refine ⟨L, L', hL, hL', fun q t u => ?_⟩
  constructor
  · rw [hLe]
    exact congrArg _ (FrameFields.ext' (funext fun x => by simp [pathPairFields_apply]))
  · rw [hLe']
    exact congrArg _ (FrameFields.ext' (funext fun x => by
      simp [pathPairFields_apply, smul_smul, mul_inv_cancel₀ (rootDensity_pos e (F q t) x).ne']))

/-- **The change of the parameter** of a reading is a multiplication continuous in it. -/
theorem exists_readingChange {n : ℕ} (hn : 2 ≤ n) (q₀ : P) :
    ∃ T : P → (ℝ →ᵇ Completion (PairFields e)) →L[ℝ] (ℝ →ᵇ Completion (PairFields e)),
      Continuous T ∧ ∀ q u, familyReading F hF hFp hFm hγ q n u =
        T q (familyReading F hF hFp hFm hγ q₀ n u) := by
  obtain ⟨L, L', hL, -, h⟩ := exists_rootLifts F hF hFp hFm hn
  refine ⟨fun q => mulOp (L q) ∘L mulOp (L' q₀),
    (continuous_mulOp.comp hL).clm_comp continuous_const,
    fun q u => BoundedContinuousFunction.ext fun t => ?_⟩
  simp only [ContinuousLinearMap.comp_apply, mulOp_apply, familyReading, movingReading_apply,
    map_smul, (h q₀ t _).2, (h q t _).1]

/-- **Evaluations** are functionals of the readings continuous in the parameter. -/
theorem exists_evalForm_familyReading {n : ℕ} (hn : 2 ≤ n) {f : PairPath M → ℝ} {t₀ : ℝ}
    {ℓ : Completion (PairFields e) →L[ℝ] ℝ}
    (hf : ∀ u : smoothPaths M, f u = ℓ ((solvableOperator_extendedHessianEnd (e := e)
      isConnection_trivial).embed n (smoothField e u t₀))) :
    ∃ Λ : P → (ℝ →ᵇ Completion (PairFields e)) →L[ℝ] ℝ, Continuous Λ ∧
      ∀ q (u : orientationSubmodule e), f u = Λ q (familyReading F hF hFp hFm hγ q n u) := by
  obtain ⟨L, L', -, hL', h⟩ := exists_rootLifts F hF hFp hFm hn
  refine ⟨fun q => Real.exp (-weightExponent γ 0 t₀) •
    (ℓ ∘L L' q t₀ ∘L BoundedContinuousFunction.evalCLM ℝ t₀), ?_, fun q u => ?_⟩
  · have h₁ : Continuous fun q => L' q t₀ := (continuous_eval_const t₀).comp hL'
    have h₂ : Continuous fun q => L' q t₀ ∘L BoundedContinuousFunction.evalCLM ℝ t₀ :=
      h₁.clm_comp continuous_const
    exact ((continuous_const (y := ℓ)).clm_comp h₂).const_smul
      (Real.exp (-weightExponent γ 0 t₀))
  · rw [_root_.smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
    show f u = Real.exp (-weightExponent γ 0 t₀) •
      ℓ (L' q t₀ (familyReading F hF hFp hFm hγ q n u t₀))
    simp only [familyReading, movingReading_apply, map_smul, (h q t₀ _).2, smul_smul,
      ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul]
    exact hf ⟨u, orientationSubmodule_le_smoothPaths u.2⟩

/-- **Borders** are read by vectors in two orders and functions continuous in the parameter. -/
theorem exists_borderReading_family {n : ℕ} (hn : 2 ≤ n)
    (heval : ∀ f ∈ evalForms M, ∃ (t : ℝ) (ℓ : Completion (PairFields e) →L[ℝ] ℝ),
      ∀ u : smoothPaths M, f u = ℓ ((solvableOperator_extendedHessianEnd (e := e)
        isConnection_trivial).embed n (smoothField e u t)))
    {g : SingularInstanton.Border (PairPath M) (PairPath M)}
    (hψ : ∀ j, g.ψ j ∈ orientationSubmodule e) (hQ : ∀ i, (fun u => g.Q u i) ∈ evalForms M) :
    ∃ (Ψ Ψ' : P → (Fin g.m → ℝ) →L[ℝ] ℝ →ᵇ Completion (PairFields e))
      (Q : P → (ℝ →ᵇ Completion (PairFields e)) →L[ℝ] (Fin g.n → ℝ)),
      Continuous Ψ ∧ Continuous Ψ' ∧ Continuous Q ∧
      (∀ q p, Ψ q p = familyReading F hF hFp hFm hγ q n
        (∑ j, p j • (⟨g.ψ j, hψ j⟩ : orientationSubmodule e))) ∧
      (∀ q p, Ψ' q p = familyReading F hF hFp hFm hγ q (n + 1)
        (∑ j, p j • (⟨g.ψ j, hψ j⟩ : orientationSubmodule e))) ∧
      ∀ q (u : orientationSubmodule e), g.Q u = Q q (familyReading F hF hFp hFm hγ q n u) := by
  choose ev ℓ hev using fun f : evalForms M => heval f.1 f.2
  choose Λ hΛc hΛ using fun f : evalForms M =>
    exists_evalForm_familyReading F hF hFp hFm hγ hn (hev f)
  obtain ⟨T, hT, hTe⟩ := exists_readingChange F hF hFp hFm hγ hn 0
  obtain ⟨T', hT', hTe'⟩ := exists_readingChange F hF hFp hFm hγ (n := n + 1) (by omega) 0
  let ψ : (Fin g.m → ℝ) →ₗ[ℝ] orientationSubmodule e :=
    Fintype.linearCombination ℝ fun j => ⟨g.ψ j, hψ j⟩
  have hψ' : ∀ p, ψ p = ∑ j, p j • (⟨g.ψ j, hψ j⟩ : orientationSubmodule e) :=
    fun p => Fintype.linearCombination_apply _ _ _
  refine ⟨fun q => T q ∘L
      LinearMap.toContinuousLinearMap (familyReading F hF hFp hFm hγ 0 n ∘ₗ ψ),
    fun q => T' q ∘L
      LinearMap.toContinuousLinearMap (familyReading F hF hFp hFm hγ 0 (n + 1) ∘ₗ ψ),
    fun q => ContinuousLinearMap.pi fun i => Λ ⟨_, hQ i⟩ q,
    hT.clm_comp continuous_const, hT'.clm_comp continuous_const, ?_,
    fun q p => ((hTe q (ψ p)).symm.trans (congrArg _ (hψ' p)) :),
    fun q p => ((hTe' q (ψ p)).symm.trans (congrArg _ (hψ' p)) :),
    fun q u => funext fun i => hΛ ⟨_, hQ i⟩ q u⟩
  exact (ContinuousLinearMap.piEquivL ℝ (ℝ →ᵇ Completion (PairFields e))
    fun _ : Fin g.n => ℝ).continuous.comp
    (continuous_pi fun i => hΛc ⟨_, hQ i⟩)

end FarTopology.InstantonClosed.Cylinder

end
