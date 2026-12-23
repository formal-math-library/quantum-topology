/-
Kernel vectors along glued pairs of trajectories concentrate on the two velocities.
-/
import Canon.InstantonFloer.Closed.Proofs.Cylinder.FrameContinuity
import Canon.InstantonFloer.Closed.Proofs.Gluing.KernelConcentration
import Canon.InstantonFloer.Closed.Proofs.Gluing.RegularAdjoint
import Canon.InstantonFloer.Closed.Proofs.Gluing.SectionPoint
import Canon.InstantonFloer.Closed.Proofs.Gluing.SplicedNear
import Canon.InstantonFloer.Closed.Proofs.Gluing.TrajectoryPieceInverse
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.FlowLinePaths
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.BorderedConcentration
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.TrajectoryLevel

/-!
# Kernel vectors along glued pairs

Paths which come near two regular trajectories of index one in every order, each about its centre,
have in an order of the scale terms near those of the two trajectories on their sides.  So, as the
centres move apart, every vector in the kernel along them is near a combination of the two moved
velocities, and on windows about each centre near a multiple of the velocity there.

* `FarTopology.InstantonClosed.isWeak_embed_kernel`: a vector in the kernel in an order.
* `FarTopology.InstantonClosed.exists_velocityPiece`: the piece of one trajectory.
* `FarTopology.InstantonClosed.exists_termPaths`: the terms along paths near two pieces.
* `FarTopology.InstantonClosed.eventually_kernel_near_velocities`: the concentration.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace BoundedContinuousFunction Topology
open Set Filter UniformSpace InstantonFloer.Closed FarTopology.InstantonClosed.Cylinder
open SpectralFlow (SolvableOperator)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

/-- The linear term of a map with bounded derivatives is uniformly continuous on balls. -/
theorem exists_radius_linearTerm_near {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {Φ : X → X} (hΦ : ContDiff ℝ ∞ Φ)
    (hΦb : ∀ (k : ℕ) (R : ℝ), ∃ C, ∀ x, ‖x‖ ≤ R → ‖iteratedFDeriv ℝ k Φ x‖ ≤ C)
    (Λ : X →L[ℝ] X →L[ℝ] X) (R : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x y : X, ‖y‖ ≤ R → ‖x - y‖ ≤ δ →
      ‖-(fderiv ℝ Φ x + Λ x) - -(fderiv ℝ Φ y + Λ y)‖ ≤ ε := by
  obtain ⟨K, -, hK⟩ := exists_lipschitzOnWith_of_bound hΦ hΦb (R + 1)
  set δ := min 1 (ε / (K + ‖Λ‖ + 1))
  have hδ : 0 < δ := lt_min one_pos (by positivity)
  have hδK : (K + ‖Λ‖ + 1) * δ ≤ ε := (le_div_iff₀' (by positivity)).1 (min_le_right _ _)
  refine ⟨δ, hδ, fun x y hy hxy => ?_⟩
  have hx : ‖x‖ ≤ R + 1 := (norm_le_norm_add_norm_sub' x y).trans
    (add_le_add hy (hxy.trans (min_le_left _ _)))
  rw [neg_sub_neg, norm_sub_rev, add_sub_add_comm, ← map_sub]
  refine ((norm_add_le _ _).trans (add_le_add (hK.norm_sub_le (mem_closedBall_zero_iff.2 hx)
    (mem_closedBall_zero_iff.2 (hy.trans (by linarith)))) (Λ.le_opNorm _))).trans ?_
  rw [← add_mul]
  exact (mul_le_mul (le_add_of_nonneg_right zero_le_one) hxy (norm_nonneg _)
    (by positivity)).trans hδK

/-- A vector near a combination whose second vector is small is near the first. -/
theorem norm_sub_le_of_near_add {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    {z u k : X} {c l ε : ℝ} (h : ‖z - (u + c • k)‖ ≤ ε * l) (hc : |c| ≤ l) (hk : ‖k‖ ≤ ε) :
    ‖z - u‖ ≤ 2 * ε * l := by
  refine (norm_le_insert' _ (c • k)).trans ?_
  rw [sub_sub, norm_smul, Real.norm_eq_abs]
  refine (add_le_add (mul_le_mul hc hk (norm_nonneg _) ((abs_nonneg c).trans hc)) h).trans
    (le_of_eq ?_)
  ring

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  {P : PerturbationFamily e} {π : P.Element}

omit [ConnectedSpace M] in
/-- **A bounded vector in the kernel in an order**: where the linearised term extends the Hessian
its fields solve weakly the equation with that term. -/
theorem isWeak_embed_kernel {n : ℕ}
    {Φ : Completion (PairFields e) → Completion (PairFields e)}
    {Λ : Completion (PairFields e) →L[ℝ]
      Completion (PairFields e) →L[ℝ] Completion (PairFields e)}
    (hd : ∀ (b : Form M) (hb : IsConnection b) (v : PairFields e),
      fderiv ℝ Φ ((trivialScale e).embed n (formField e b hb)) ((trivialScale e).embed n v) +
        Λ ((trivialScale e).embed n (formField e b hb)) ((trivialScale e).embed n v) =
      (trivialScale e).embed n (hessianEnd P π ((isConnection_trivial (M := M)).add hb) v -
        extendedHessianEnd isConnection_trivial v))
    {B : ℝ → Form M} (hB : ∀ t, IsConnection (B t)) {w : PairPath M} (hw : IsBddPairPath e w)
    (h : linearizedOperator P π B w = 0) :
    IsWeak toCompletion
      (-(toCompletion (S := PairFields e) ∘ₗ extendedHessianEnd isConnection_trivial))
      (fun t => -(fderiv ℝ Φ ((trivialScale e).embed n (formField e (B t) (hB t))) +
        Λ ((trivialScale e).embed n (formField e (B t) (hB t)))))
      0 fun t => (trivialScale e).embed n (hw.fieldPath t) := fun φ t => by
  set hT := trivialScale e
  refine (hw.hasDerivAt_inner_embed isConnection_trivial n φ t).congr_deriv ?_
  have hsum : hw.timeDeriv.fieldPath t =
      hessianEnd P π ((isConnection_trivial (M := M)).add (hB t)) (hw.fieldPath t) := by
    refine toPair_injective ?_
    rw [IsBddPairPath.toPair_fieldPath, toPair_hessianEnd, IsBddPairPath.toPair_fieldPath,
      zero_add, ← sub_eq_zero]
    exact congrFun h t
  have hhess : ⟪hT.embed n (hw.fieldPath t),
      (-(toCompletion (S := PairFields e) ∘ₗ extendedHessianEnd isConnection_trivial)) φ⟫ =
      -⟪hT.embed n (extendedHessianEnd isConnection_trivial (hw.fieldPath t)),
        (φ : Completion (PairFields e))⟫ := by
    simp only [LinearMap.neg_apply, LinearMap.comp_apply, toCompletion_apply, inner_neg_right,
      SolvableOperator.embed_apply, Completion.inner_coe]
    rw [← hT.isSymmetric, hT.apply_shiftEquiv_pow]
  simp only [toCompletion_apply, neg_apply, add_apply, hd, hsum, hhess, Pi.zero_apply,
    inner_zero_left]
  rw [map_sub, inner_neg_left, inner_sub_left]
  ring

variable {α η γ : Form M} {L L' : ℝ → Form M}

/-- From the second order the distance to a multiple of a form bounds that of the components. -/
theorem exists_norm_components_le : ∃ S, 0 ≤ S ∧
    ∀ (q : PairFields e) (V : Form M) (hV : IsConnection V) (m : ℝ) (x : M),
      ‖(toPair q).1 x‖ ≤ S * ‖(trivialScale e).embed 2 q -
        m • (trivialScale e).embed 2 (formField e V hV)‖ ∧
      ∀ i, ‖(toPair q).2 i x - m • V i x‖ ≤ S * ‖(trivialScale e).embed 2 q -
        m • (trivialScale e).embed 2 (formField e V hV)‖ := by
  obtain ⟨S, hS0, hS⟩ := exists_norm_apply_le_embed_frameFields (e := e) (n := 2) le_rfl e
  refine ⟨S, hS0, fun q V hV m x => ?_⟩
  have hq := hS (q - m • formField e V hV) x
  obtain ⟨g₁, g₂⟩ := norm_toPair_le (q - m • formField e V hV) x
  rw [frameFields_self, map_sub, map_smul] at hq
  simp only [toPair_formField, map_sub, map_smul, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst,
    Prod.smul_snd, Pi.sub_apply, Pi.smul_apply, smul_zero] at g₁ g₂
  exact ⟨by simpa using g₁.trans hq, fun i => (g₂ i).trans hq⟩

omit [ConnectedSpace M] in
/-- The term along a path between two connections, moved in time, is a bounded path. -/
theorem exists_termPath {Φ : Completion (PairFields e) → Completion (PairFields e)}
    {Λ : Completion (PairFields e) →L[ℝ]
      Completion (PairFields e) →L[ℝ] Completion (PairFields e)}
    (hΦ : ContDiff ℝ ∞ Φ)
    (hΦb : ∀ (k : ℕ) (R : ℝ), ∃ C, ∀ x, ‖x‖ ≤ R → ‖iteratedFDeriv ℝ k Φ x‖ ≤ C)
    (hα : IsConnection α) {A : ℝ → Form M} {β : Form M} (hβ : IsConnection β)
    (hA : IsEndPath e α β A) (a : ℝ) :
    ∃ B : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e)), ∀ s h,
      B s = -(fderiv ℝ Φ ((trivialScale e).embed 2 (formField e (A (s + a)) h)) +
        Λ ((trivialScale e).embed 2 (formField e (A (s + a)) h))) := by
  have hp := isBddPairPath_sub_of_ends hA.1 hA.2.1 hA.2.2.1 hA.2.2.2 hα hβ
    (isConnection_trivial (M := M))
  obtain ⟨C, hC⟩ := hp.exists_norm_embed_le isConnection_trivial 2
  obtain ⟨B, hB⟩ := exists_pieceTerm hΦ hΦb Λ
    (p := fun s => (trivialScale e).embed 2 (hp.fieldPath (s + a)))
    ⟨(hp.continuous_embed_fieldPath isConnection_trivial 2).comp (continuous_add_const _), C,
      fun s => hC _⟩
  exact ⟨B, fun s hc => (hB s).trans (congrArg (fun q => -(fderiv ℝ Φ
    ((trivialScale e).embed 2 q) + Λ ((trivialScale e).embed 2 q)))
    (show hp.fieldPath (s + a) = _ from toPair_injective (by
      rw [IsBddPairPath.toPair_fieldPath, toPair_formField, sub_zero])))⟩

/-- **The piece of a trajectory of index one** in an order: its term, onto with the velocity as
line of solutions, which tends to zero towards both ends, and a bound of the trajectory. -/
theorem exists_velocityPiece (hL : IsFlowLine P π α η L) (hα : IsConnection α)
    (hη : IsConnection η) (hreg : IsRegular P π L) (hidx : HasIndexOne P π L)
    (hinjα : Function.Injective (hessianEnd P π hα))
    (hinjη : Function.Injective (hessianEnd P π hη)) {n : ℕ}
    {Φ : Completion (PairFields e) → Completion (PairFields e)}
    {Λ : Completion (PairFields e) →L[ℝ]
      Completion (PairFields e) →L[ℝ] Completion (PairFields e)}
    (hΦ : ContDiff ℝ ∞ Φ)
    (hΦb : ∀ (k : ℕ) (R : ℝ), ∃ C, ∀ x, ‖x‖ ≤ R → ‖iteratedFDeriv ℝ k Φ x‖ ≤ C)
    (hd : ∀ (b : Form M) (hb : IsConnection b) (v : PairFields e),
      fderiv ℝ Φ ((trivialScale e).embed n (formField e b hb)) ((trivialScale e).embed n v) +
        Λ ((trivialScale e).embed n (formField e b hb)) ((trivialScale e).embed n v) =
      (trivialScale e).embed n (hessianEnd P π ((isConnection_trivial (M := M)).add hb) v -
        extendedHessianEnd isConnection_trivial v)) :
    ∃ (B : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e)))
      (k : ℝ →ᵇ Completion (PairFields e)) (R : ℝ),
      (∀ s h, ‖(trivialScale e).embed n (formField e (L s) h)‖ ≤ R ∧
        B s = -(fderiv ℝ Φ ((trivialScale e).embed n (formField e (L s) h)) +
          Λ ((trivialScale e).embed n (formField e (L s) h)))) ∧
      (∀ f : ℝ →ᵇ Completion (PairFields e), ∃ v : ℝ →ᵇ Completion (PairFields e),
        IsWeak toCompletion
          (-(toCompletion (S := PairFields e) ∘ₗ extendedHessianEnd isConnection_trivial)) B f v) ∧
      k ≠ 0 ∧
      IsWeak toCompletion
        (-(toCompletion (S := PairFields e) ∘ₗ extendedHessianEnd isConnection_trivial)) B 0 k ∧
      (∀ v : ℝ →ᵇ Completion (PairFields e), IsWeak toCompletion
          (-(toCompletion (S := PairFields e) ∘ₗ extendedHessianEnd isConnection_trivial)) B 0 v →
        ∃ c : ℝ, v = c • k) ∧
      (∀ s, k s = (trivialScale e).embed n
        (formField e (vectorField P π (L s)) (isConnection_vectorField P π (hL.1 s)))) ∧
      Tendsto k atTop (𝓝 0) ∧ Tendsto k atBot (𝓝 0) := by
  have h0c : ∀ {b : Form M}, IsConnection b → IsConnection (b - 0) := fun hb => by rwa [sub_zero]
  obtain ⟨B, hB, honto, k, hne, hkv, hkw, hker⟩ := exists_trajectoryPieceInverse hL hα hη
    isConnection_trivial hreg hidx hinjα hinjη hΦ hΦb hd
  obtain ⟨μ, hμ, hdec⟩ := exists_isDecayingPiece_flowLine hL hα hη isConnection_trivial (h0c hα)
    (h0c hη)
  obtain ⟨C, hp, hp'⟩ := hdec n
  have hexp : Tendsto (fun s => C * Real.exp (-μ * s)) atTop (𝓝 0) := by
    simpa using ((Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (Tendsto.const_mul_atTop hμ tendsto_id))).const_mul C
  have hlim : Tendsto k atTop (𝓝 0) :=
    squeeze_zero_norm' ((eventually_ge_atTop 0).mono fun s hs =>
      (congrArg norm (hkv s)).trans_le (hp.norm_velocity_le_exp s hs)) hexp
  have hlim' : Tendsto k atBot (𝓝 0) := tendsto_comp_neg_atTop_iff.1 <|
    squeeze_zero_norm' ((eventually_ge_atTop 0).mono fun s hs =>
      ((congrArg norm (hkv (-s))).trans (norm_neg _).symm).trans_le
        (hp'.norm_velocity_le_exp s hs)) hexp
  refine ⟨B, k, C, fun s h => ?_, honto, hne, hkw, hker, hkv, hlim, hlim'⟩
  simpa only [sub_zero] using And.intro (hp.norm_le s) (hB s)

omit [ConnectedSpace M] in
/-- **The terms along paths near two pieces**, moved to the first centre, are bounded paths and
near the terms of the pieces on their sides. -/
theorem exists_termPaths {Φ : Completion (PairFields e) → Completion (PairFields e)}
    {Λ : Completion (PairFields e) →L[ℝ]
      Completion (PairFields e) →L[ℝ] Completion (PairFields e)}
    (hΦ : ContDiff ℝ ∞ Φ)
    (hΦb : ∀ (k : ℕ) (R : ℝ), ∃ C, ∀ x, ‖x‖ ≤ R → ‖iteratedFDeriv ℝ k Φ x‖ ≤ C)
    (hα : IsConnection α) {R : ℝ}
    {B₀ B₁ : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
    (hB₀ : ∀ s h, ‖(trivialScale e).embed 2 (formField e (L s) h)‖ ≤ R ∧
      B₀ s = -(fderiv ℝ Φ ((trivialScale e).embed 2 (formField e (L s) h)) +
        Λ ((trivialScale e).embed 2 (formField e (L s) h))))
    (hB₁ : ∀ s h, ‖(trivialScale e).embed 2 (formField e (L' s) h)‖ ≤ R ∧
      B₁ s = -(fderiv ℝ Φ ((trivialScale e).embed 2 (formField e (L' s) h)) +
        Λ ((trivialScale e).embed 2 (formField e (L' s) h))))
    {E : ℝ → ℝ → Form M} {a b : ℝ → ℝ}
    (hE : ∀ᶠ T in atTop, ∃ β, IsConnection β ∧ IsEndPath e α β (E T))
    (hnear : IsNearPieces e atTop a b L L' E) (hLc : ∀ s, IsConnection (L s))
    (hLc' : ∀ s, IsConnection (L' s)) :
    ∃ B : ℝ → ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e)),
      (∀ᶠ T in atTop, ∀ s h,
        B T s = -(fderiv ℝ Φ ((trivialScale e).embed 2 (formField e (E T (s + a T)) h)) +
          Λ ((trivialScale e).embed 2 (formField e (E T (s + a T)) h)))) ∧
      ∀ L₀, ∀ ε > 0, ∀ᶠ T in atTop,
        (∀ s, s ≤ (b T - a T) / 2 + L₀ → ‖B T s - B₀ s‖ ≤ ε) ∧
          ∀ s, (b T - a T) / 2 - L₀ ≤ s → ‖B T s - B₁ (s - 2 * ((b T - a T) / 2))‖ ≤ ε := by
  classical
  have hterm : ∀ T, ∃ B : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e)),
      (∃ β, IsConnection β ∧ IsEndPath e α β (E T)) → ∀ s h,
        B s = -(fderiv ℝ Φ ((trivialScale e).embed 2 (formField e (E T (s + a T)) h)) +
          Λ ((trivialScale e).embed 2 (formField e (E T (s + a T)) h))) := fun T => by
    by_cases h : ∃ β, IsConnection β ∧ IsEndPath e α β (E T)
    · obtain ⟨β, hβ, hA⟩ := h
      exact (exists_termPath hΦ hΦb hα hβ hA (a T)).imp fun B hB _ => hB
    · exact ⟨0, fun h' => absurd h' h⟩
  choose B hB using hterm
  refine ⟨B, hE.mono fun T hT => hB T hT, fun L₀ δ hδ => ?_⟩
  obtain ⟨δ₁, hδ₁, key⟩ := exists_radius_linearTerm_near hΦ hΦb Λ R hδ
  filter_upwards [hE, hnear 2 L₀ δ₁ hδ₁] with T hT ⟨h₀, h₁⟩
  obtain ⟨β, hβ, hEc, -⟩ := id hT
  refine ⟨fun s hs => ?_, fun s hs => ?_⟩
  · have hc : IsConnection (L (s + a T - a T)) := hLc _
    exact le_of_eq_of_le (congrArg norm (congrArg₂ HSub.hSub (hB T hT s (hEc _))
      ((congrArg B₀ (add_sub_cancel_right s (a T)).symm).trans (hB₀ _ hc).2)))
      (key _ _ (hB₀ _ hc).1 (h₀ _ (by linarith) (hEc _) hc))
  · have hc : IsConnection (L' (s + a T - b T)) := hLc' _
    exact le_of_eq_of_le (congrArg norm (congrArg₂ HSub.hSub (hB T hT s (hEc _))
      ((congrArg B₁ (show s - 2 * ((b T - a T) / 2) = s + a T - b T by ring)).trans
        (hB₁ _ hc).2))) (key _ _ (hB₁ _ hc).1 (h₁ _ (by linarith) (hEc _) hc))

/-- **Kernel vectors along glued pairs concentrate on the velocities.**  Two regular trajectories
of index one meet at `η`, and the paths `E T` come near them in every order about centres `a T`
and `b T` which move apart.  For long lengths every vector in the kernel along `E T` is on windows
about `a T` near a multiple of the velocity of `L` and on those about `b T` near one of that of
`L'`, not both zero. -/
theorem eventually_kernel_near_velocities (hL : IsFlowLine P π α η L)
    (hL' : IsFlowLine P π η γ L') (hα : IsConnection α) (hη : IsConnection η)
    (hγ : IsConnection γ) (hreg : IsRegular P π L) (hidx : HasIndexOne P π L)
    (hreg' : IsRegular P π L') (hidx' : HasIndexOne P π L')
    (hinjα : Function.Injective (hessianEnd P π hα))
    (hinjη : Function.Injective (hessianEnd P π hη))
    (hinjγ : Function.Injective (hessianEnd P π hγ)) {E : ℝ → ℝ → Form M} {a b : ℝ → ℝ}
    (hab : Tendsto (fun T => b T - a T) atTop atTop)
    (hE : ∀ᶠ T in atTop, ∃ β, IsConnection β ∧ IsEndPath e α β (E T))
    (hnear : IsNearPieces e atTop a b L L' E) (r : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T in atTop, ∀ k ∈ sections e, k ≠ 0 → linearizedOperator P π (E T) k = 0 →
      ∃ l₁ l₂ : ℝ, 0 < |l₁| + |l₂| ∧ ∀ s ∈ Icc (-r) r, ∀ x,
        (‖(k (a T + s)).1 x‖ ≤ ε * (|l₁| + |l₂|) ∧
          ∀ i, ‖(k (a T + s)).2 i x - l₁ • (velocity L s).2 i x‖ ≤ ε * (|l₁| + |l₂|)) ∧
        (‖(k (b T + s)).1 x‖ ≤ ε * (|l₁| + |l₂|) ∧
          ∀ i, ‖(k (b T + s)).2 i x - l₂ • (velocity L' s).2 i x‖ ≤ ε * (|l₁| + |l₂|)) := by
  obtain ⟨Φ, Λ, hΦ, hΦb, -, -, hd⟩ :=
    exists_fieldMap P π (isConnection_trivial (M := M)) (n := 2) le_rfl
  obtain ⟨B₀, k₀, R₀, hB₀, honto₀, hne₀, hkw₀, hker₀, hkv₀, hlim₀, -⟩ :=
    exists_velocityPiece hL hα hη hreg hidx hinjα hinjη hΦ hΦb hd
  obtain ⟨B₁, k₁, R₁, hB₁, honto₁, hne₁, hkw₁, hker₁, hkv₁, -, hlim₁⟩ :=
    exists_velocityPiece hL' hη hγ hreg' hidx' hinjη hinjγ hΦ hΦb hd
  obtain ⟨B, hB, hnearB⟩ := exists_termPaths hΦ hΦb hα (R := max R₀ R₁)
    (fun s h => (hB₀ s h).imp_left (le_trans · (le_max_left _ _)))
    (fun s h => (hB₁ s h).imp_left (le_trans · (le_max_right _ _))) hE hnear hL.1 hL'.1
  have hhalf : Tendsto (fun T => (b T - a T) / 2) atTop atTop := hab.atTop_div_const two_pos
  obtain ⟨S, hS0, hS⟩ := exists_norm_components_le (e := e)
  obtain ⟨ε₁, hε₁, hεS⟩ : ∃ ε₁ > 0, S * (2 * ε₁) ≤ ε :=
    ⟨ε / (2 * (S + 1)), by positivity, le_of_eq_of_le
      (show S * (2 * (ε / (2 * (S + 1)))) = ε * (S / (S + 1)) by field_simp)
      (mul_le_of_le_one_right hε.le ((div_le_one (by linarith)).2 (by linarith)))⟩
  have hwin : ∀ᶠ T in atTop, ∀ s ∈ Icc (-r) r,
      ‖k₁ (s - 2 * ((b T - a T) / 2))‖ ≤ ε₁ ∧ ‖k₀ (2 * ((b T - a T) / 2) + s)‖ ≤ ε₁ := by
    obtain ⟨s₁, hs₁⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 hlim₀ ε₁ hε₁)
    obtain ⟨s₂, hs₂⟩ := eventually_atBot.1 (Metric.tendsto_nhds.1 hlim₁ ε₁ hε₁)
    filter_upwards [hab.eventually (eventually_ge_atTop (|s₁| + |s₂| + |r|))] with T hT s hs
    have g₁ := le_abs_self r
    have g₂ : s - 2 * ((b T - a T) / 2) ≤ s₂ := by
      linarith [hs.2, neg_abs_le s₂, abs_nonneg s₁]
    have g₃ : s₁ ≤ 2 * ((b T - a T) / 2) + s := by
      linarith [hs.1, le_abs_self s₁, abs_nonneg s₂]
    exact ⟨by simpa using (hs₂ _ g₂).le, by simpa using (hs₁ _ g₃).le⟩
  obtain ⟨ζ, hζ, hconc⟩ := exists_radius_near_pairKernel honto₀ hkw₀ hne₀ hker₀ honto₁ hkw₁ hne₁
    hker₁ hlim₀ hlim₁ hhalf hnearB hε₁
  filter_upwards [hE, hB, hconc, hwin] with T hT hBT hT₁ hwinT k hk hk0 hDk
  obtain ⟨β, hβ, hEc, -⟩ := id hT
  have hw := shift_mem_sections (-a T) hk
  have hwb := isBddPairPath_of_mem_sections hw
  obtain ⟨C, hC⟩ := hwb.exists_norm_embed_le isConnection_trivial 2
  have hDw : linearizedOperator P π (fun t => E T (t + a T)) (shift (-a T) k) = 0 := by
    funext t
    have h := congrFun hDk (t + a T)
    simp only [linearizedOperator] at h
    simp only [linearizedOperator, timeDeriv_shift, shift, sub_neg_eq_add]
    exact h
  obtain ⟨l₁, l₂, hsup, hpos⟩ := hT₁ 0 (BoundedContinuousFunction.ofNormedAddCommGroup _
      (hwb.continuous_embed_fieldPath isConnection_trivial 2) C hC)
    ((funext fun t => hBT t (hEc _)) ▸ isWeak_embed_kernel hd (fun t => hEc _) hwb hDw)
    (norm_zero.trans_le (mul_nonneg hζ.le (norm_nonneg _)))
  have hcomb : ∀ t, ‖(trivialScale e).embed 2 (hwb.fieldPath t) -
      (l₁ • k₀ t + l₂ • k₁ (t - 2 * ((b T - a T) / 2)))‖ ≤ ε₁ * (|l₁| + |l₂|) := fun t => by
    refine le_trans (le_of_eq ?_) ((BoundedContinuousFunction.norm_coe_le_norm _ t).trans hsup)
    simp [← sub_eq_add_neg]
  refine ⟨l₁, l₂, hpos fun h => hk0 (funext fun t => ?_), ?_⟩
  · have h2 : shift (-a T) k (t - a T) = 0 := (hwb.toPair_fieldPath (t - a T)).symm.trans
      ((congrArg _ ((trivialScale e).embed_injective 2 ((DFunLike.congr_fun h (t - a T)).trans
        (map_zero _).symm))).trans (map_zero _))
    simpa [shift] using h2
  have hl : 0 ≤ |l₁| + |l₂| := by positivity
  -- at one time
  have key : ∀ t τ (m : ℝ) (V : Form M) (hV : IsConnection V), τ = a T + t →
      ‖(trivialScale e).embed 2 (hwb.fieldPath t) -
        m • (trivialScale e).embed 2 (formField e V hV)‖ ≤ 2 * ε₁ * (|l₁| + |l₂|) → ∀ x,
      ‖(k τ).1 x‖ ≤ ε * (|l₁| + |l₂|) ∧
        ∀ i, ‖(k τ).2 i x - m • V i x‖ ≤ ε * (|l₁| + |l₂|) :=
    fun t τ m V hV hτ hm x => by
    subst hτ
    obtain ⟨g₁, g₂⟩ := hS (hwb.fieldPath t) V hV m x
    have hb := (mul_le_mul_of_nonneg_left hm hS0).trans
      ((mul_assoc S (2 * ε₁) _).symm.trans_le (mul_le_mul_of_nonneg_right hεS hl))
    simp only [IsBddPairPath.toPair_fieldPath, shift, sub_neg_eq_add, add_comm t (a T)] at g₁ g₂
    exact ⟨g₁.trans hb, fun i => (g₂ i).trans hb⟩
  intro s hs x
  obtain ⟨hs₁, hs₀⟩ := hwinT s hs
  constructor
  · simp only [show ∀ i, (velocity L s).2 i x = vectorField P π (L s) i x from
      fun i => hL.2.2.1 s i x]
    refine key s _ l₁ _ (isConnection_vectorField P π (hL.1 s)) rfl ?_ x
    exact (congrArg (fun y => ‖_ - l₁ • y‖) (hkv₀ s)).symm.trans_le
      (norm_sub_le_of_near_add (hcomb s) (le_add_of_nonneg_left (abs_nonneg l₁)) hs₁)
  · simp only [show ∀ i, (velocity L' s).2 i x = vectorField P π (L' s) i x from
      fun i => hL'.2.2.1 s i x]
    refine key (2 * ((b T - a T) / 2) + s) _ l₂ _ (isConnection_vectorField P π (hL'.1 s))
      (by ring) ?_ x
    refine (congrArg (fun y => ‖_ - l₂ • y‖) (hkv₁ s)).symm.trans_le
      (norm_sub_le_of_near_add ?_ (le_add_of_nonneg_right (abs_nonneg l₂)) hs₀)
    exact le_of_eq_of_le (congrArg (fun w => ‖_ - w‖) ((add_comm _ _).trans (congrArg
      (fun t => l₁ • k₀ (2 * ((b T - a T) / 2) + s) + l₂ • k₁ t) (add_sub_cancel_left _ s).symm)))
      (hcomb (2 * ((b T - a T) / 2) + s))

end FarTopology.InstantonClosed

end
