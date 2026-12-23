/-
The kernel with the parameter along glued points of a segment concentrates on the velocity.
-/
import Canon.InstantonFloer.Closed.Proofs.Gluing.GluedEndKernels
import Canon.InstantonFloer.Closed.Proofs.Gluing.SegmentColumnBound
import Canon.InstantonFloer.Closed.Proofs.Gluing.SegmentKernelFields

/-!
# Kernel pairs near a trajectory and an exceptional solution

Along fixed frames let two gradients move with a parameter inside an interval of times.  Near a
trajectory of index one and a solution without kernel with the parameter, put far apart, the
linearised equation with the column is bounded below by one function at the trajectory.  So along
solutions near the two pieces, at parameters tending to that of the solution, the forms of the
kernel pairs are on every window about the trajectory near nonzero multiples of its velocity.

## Main results

* `FarTopology.InstantonClosed.eventually_parameterKernel_near_velocity`: from one bound.
* `FarTopology.InstantonClosed.eventually_parameterKernel_near_velocity_before`,
  `FarTopology.InstantonClosed.eventually_parameterKernel_near_velocity_after`: near two pieces.
-/

open Set Filter Topology UniformSpace InstantonFloer.Closed
open SpectralFlow (SolvableOperator)
open FarTopology.InstantonClosed.Cylinder
open scoped Manifold ContDiff Quaternion RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}
  {P : PerturbationFamily e} {π : P.Element} {P' : PerturbationFamily e'}
  {F : ℝ → OrientedFrame o}
  (hF : ∀ i j, IsSmoothFamily fun t x => e.transition (F t) x i j) {a : ℝ} (ha : 0 ≤ a)
  (hFe : ∀ t, a ≤ |t| → F t = e)
  {σ : ℝ × ℝ → P.Element} (hσ : ContDiff ℝ ∞ σ) (hσa : ∀ r t, a ≤ |t| → σ (r, t) = π)
  {σ' : ℝ × ℝ → P'.Element} (hσ' : ContDiff ℝ ∞ σ') (hσ'a : ∀ r t, a ≤ |t| → σ' (r, t) = 0)
  {G : ℝ → ℝ → Form M → Form M}
  (hG : ∀ r t X, IsConnection X → G r t X = P.gradient (σ (r, t)) X +
    matForm (cofactorField e' e) (P'.gradient (σ' (r, t)) (matForm (e.transition e') X)))

omit [ConnectedSpace M] in
/-- In the first frame the fields of a form are its fields. -/
theorem embed_frameFields_of_eq {f : OrientedFrame o} (hf : f = e) {n : ℕ} (b : Form M)
    (hb : IsConnection b) :
    (trivialScale e).embed n (frameFields e f (formField f b hb)) =
      (trivialScale e).embed n (formField e b hb) := by
  subst hf
  rw [frameFields_self]

include hF ha hFe

omit ha [ConnectedSpace M] in
/-- The fields of a path with ends in the frames of the times are a bounded path. -/
theorem exists_endPathFields {α β : Form M} (hα : IsConnection α) (hβ : IsConnection β)
    {A : ℝ → Form M} (hA : IsEndPath e α β A) (n : ℕ) :
    ∃ p : ℝ →ᵇ Completion (PairFields e), ∀ t h, p t = (trivialScale e).embed n
      (frameFields e (F t) (formField (F t) (A t) h)) := by
  obtain ⟨δ, -, hp⟩ := exists_isDecayingPiece_rests hF (e₀ := e) (e₁ := e) (r₀ := -a) (r₁ := a)
    (fun t ht => hFe t ((le_neg.2 ht).trans (neg_le_abs t)))
    (fun t ht => hFe t (ht.trans (le_abs_self t))) hA hα hβ
  obtain ⟨C, _, hd, -⟩ := hp n
  exact ⟨.ofNormedAddCommGroup _ hd.continuous C hd.norm_le, fun t h => rfl⟩

/-- **Paths near two pieces have fields near theirs**, in the frames of the times. -/
theorem eventually_norm_frameFields_sub_le {S : ℝ → ℝ → Form M} (hS : ∀ T t, IsConnection (S T t))
    {Z Z' : ℝ → Form M} (hZ : ∀ s, IsConnection (Z s)) (hZ' : ∀ s, IsConnection (Z' s))
    {cl cr : ℝ → ℝ} (hnear : IsNearPieces e atTop cl cr Z Z' S) {n : ℕ} (hn : 2 ≤ n) (ρ : ℝ)
    {ξ : ℝ} (hξ : 0 < ξ) :
    ∀ᶠ T in atTop, (∀ t, t ≤ (cl T + cr T) / 2 + ρ →
      ‖(trivialScale e).embed n (frameFields e (F t) (formField (F t) (S T t) (hS T t))) -
        (trivialScale e).embed n (frameFields e (F t) (formField (F t) (Z (t - cl T)) (hZ _)))‖ ≤
          ξ) ∧
    ∀ t, (cl T + cr T) / 2 - ρ ≤ t →
      ‖(trivialScale e).embed n (frameFields e (F t) (formField (F t) (S T t) (hS T t))) -
        (trivialScale e).embed n (frameFields e (F t) (formField (F t) (Z' (t - cr T)) (hZ' _)))‖ ≤
          ξ := by
  obtain ⟨U, C, hC, hUn, hU⟩ := exists_frameFormLifts hF ha hFe hn
  have hle : ∀ t (x y : Completion (PairFields e)), ‖x - y‖ ≤ ξ / (C + 1) → ‖U t x - U t y‖ ≤ ξ :=
    fun t x y h => by
    rw [← map_sub]
    refine ((U t).le_opNorm _).trans ((mul_le_mul (hUn t) h (norm_nonneg _) hC).trans ?_)
    rw [mul_div_assoc', div_le_iff₀ (by linarith)]
    linarith
  filter_upwards [hnear n ρ (ξ / (C + 1)) (by positivity)] with T hT
  refine ⟨fun t ht => ?_, fun t ht => ?_⟩
  · rw [← hU t _ (hS T t), ← hU t _ (hZ _)]
    exact hle t _ _ (hT.1 t ht _ _)
  · rw [← hU t _ (hS T t), ← hU t _ (hZ' _)]
    exact hle t _ _ (hT.2 t ht _ _)

include hσ hσa hσ' hσ'a hG

variable {Φ : ℝ × (ℝ × Completion (PairFields e)) → Completion (PairFields e)} (hΦ : IsTimeMap Φ)
  {Λ : ℝ → Completion (PairFields e) →L[ℝ]
    Completion (PairFields e) →L[ℝ] Completion (PairFields e)}
  (hΛ : ∀ j, IsBddSmooth j Λ)
  (hdΦ : ∀ t r {A : Form M} (hA : IsConnection A) (v : PairFields e),
    fderiv ℝ (fun x => Φ (t, (r, x)))
        ((trivialScale e).embed 3 (frameFields e (F t) (formField (F t) A hA)))
        ((trivialScale e).embed 3 v) +
      Λ t ((trivialScale e).embed 3 (frameFields e (F t) (formField (F t) A hA)))
        ((trivialScale e).embed 3 v) =
    (trivialScale e).embed 3
      (-movingPathTerm P P' F hF (fun s => σ (r, s)) (fun s => σ' (r, s)) t hA v))
  (hcolΦ : ∀ t r {A : Form M} (hA : IsConnection A), ∃ hY : IsConnection fun i x =>
      deriv (fun q => pathField e F (G q) t A i x) r,
    fderiv ℝ Φ (t, (r, (trivialScale e).embed 3 (frameFields e (F t) (formField (F t) A hA))))
        (0, (1, 0)) =
      (trivialScale e).embed 3 (frameFields e (F t) (formField (F t) _ hY)))

include hdΦ

-- the fields on the completions unfold slowly
set_option maxHeartbeats 800000 in
omit ha hσ hσ' hG in
/-- **The trajectory as a bordered piece** of the maps of the segment at a time of rest. -/
theorem exists_segmentTrajectoryPiece {c : ℝ} (hc : a < |c|) (r₀ : ℝ)
    {α η : Form M} (hα : IsConnection α) (hη : IsConnection η) {A : ℝ → Form M}
    (hA : IsFlowLine P π α η A) (hreg : IsRegular P π A) (hidx : HasIndexOne P π A)
    (hinjα : Function.Injective (hessianEnd P π hα))
    (hinjη : Function.Injective (hessianEnd P π hη)) :
    ∃ (B₁ : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e)))
      (p₁ k : ℝ →ᵇ Completion (PairFields e)) (Q : (ℝ →ᵇ Completion (PairFields e)) →L[ℝ] ℝ)
      (b : ℝ) (R₁ : (ℝ →ᵇ Completion (PairFields e)) × ℝ →L[ℝ]
        (ℝ →ᵇ Completion (PairFields e)) × (Fin 0 → ℝ)),
      (∀ s h, p₁ s = (trivialScale e).embed 3 (formField e (A s) h)) ∧
      (∀ s, B₁ s = -(fderiv ℝ (fun y => Φ (c, (r₀, y))) (p₁ s) + Λ c (p₁ s))) ∧
      k ≠ 0 ∧ (∀ s, k s = (trivialScale e).embed 3
        (formField e (vectorField P π (A s)) (isConnection_vectorField P π (hA.1 s)))) ∧
      IsWeakPath toCompletion (fun _ => movingOrderHessian e F 3 c) B₁ 0 k ∧
      IsSolutionOperator toCompletion (fun _ => movingOrderHessian e F 3 c) B₁ 0 Q 0 R₁ ∧
      ∀ u w : ℝ →ᵇ Completion (PairFields e), (∀ s, |s| ≤ b → u s = w s) → Q u = Q w := by
  have hFc : F c = e := hFe c hc.le
  obtain ⟨B₁, hB₁, honto, k, hk0, hk, hkw, hker⟩ := exists_frameTrajectoryPiece (e := e) hA hα hη
    hreg hidx hinjα hinjη (n := 3) (by norm_num) (Φ := fun y => Φ (c, (r₀, y))) (Λ := Λ c)
    fun b hb u => by
      have h := hdΦ c r₀ hb u
      rw [movingPathTerm_eq_of_rest (hFt := (continuous_abs.continuousAt.eventually
        (lt_mem_nhds hc)).mono fun s hs => hFe s hs.le) (hη' := hσ'a r₀ c hc.le), hσa r₀ c hc.le,
        LinearMap.sub_apply, neg_sub] at h
      rw [hFc] at h
      simpa only [frameFields_self] using h
  obtain ⟨μ, -, hdec⟩ := exists_isDecayingPiece_frameTrajectory (e := e) hA hα hη
  obtain ⟨C, hdec, -⟩ := hdec 3
  have hA₁ : orderOperator (trivialScale e) 3 (-frameHessian e e) = movingOrderHessian e F 3 c := by
    rw [movingOrderHessian, hFc]
  simp only [frameFields_self, hA₁] at hB₁ honto hk hkw hker hdec
  obtain ⟨Q, b, -, -, -, hQk, hQb, -, -⟩ := exists_borderedPiece honto hkw hk0 hker
  obtain ⟨R₁, hR₁⟩ := exists_borderedOperator (A := fun _ => movingOrderHessian e F 3 c)
    (fun φ => continuous_const) honto hkw hker Q (by rw [hQk]; norm_num)
  exact ⟨B₁, .ofNormedAddCommGroup _ hdec.continuous C hdec.norm_le, k, Q, b, R₁,
    fun s h => rfl, hB₁, hk0, hk, hkw, hR₁, hQb⟩

include hΦ hΛ hcolΦ

-- the term on the completions unfolds slowly
set_option maxHeartbeats 800000 in
/-- **The solution as a piece with the column** of the maps of the segment. -/
theorem exists_segmentColumnPiece {δ : ℝ} (hδ : IsShift P π δ)
    (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M) {η γ : Form M}
    (hη : η ∈ criticalSet P π ∧ IsIrreducible e η) (hγ : γ ∈ criticalSet P π ∧ IsIrreducible e γ)
    {r₀ : ℝ} {L : ℝ → Form M} (hL : IsPathSolution e F (G r₀) η γ L)
    (hreg : ∀ w ∈ sections e, ∃ τ : ℝ, ∃ u ∈ sections e, ∀ t,
      (parametrisedLinearization e (fun _ => F) G r₀ L τ u t).2 = (w t).2)
    (hker : ∀ τ, ∀ u ∈ sections e,
      parametrisedLinearization e (fun _ => F) G r₀ L τ u = 0 → τ = 0 ∧ u = 0)
    {p : ℝ →ᵇ Completion (PairFields e)}
    (hp : ∀ t, p t = (trivialScale e).embed 3
      (frameFields e (F t) (formField (F t) (L t) (hL.1 t)))) :
    ∃ (B' : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e)))
      (col : ℝ →ᵇ Completion (PairFields e))
      (R : (ℝ →ᵇ Completion (PairFields e)) × (Fin 0 → ℝ) →L[ℝ]
        (ℝ →ᵇ Completion (PairFields e)) × ℝ),
      (∀ t, B' t = -(fderiv ℝ (fun y => Φ (t, (r₀, y))) (p t) + Λ t (p t))) ∧
      (∀ t, col t = -fderiv ℝ Φ (t, (r₀, p t)) (0, (1, 0))) ∧
      IsSolutionOperator toCompletion (movingOrderHessian e F 3) B'
        ((ContinuousLinearMap.id ℝ ℝ).smulRight col) 0 0 R := by
  obtain ⟨B', col, -, -, hBv, hcv⟩ := exists_timeMap_border hΦ hΛ r₀ p
  obtain ⟨cc, hcc, -, hcs⟩ :=
    exists_segmentColumn hF ha hFe hσ hσa hσ' hσ'a hG hcolΦ hη.1.1 hγ.1.1 hL hp
  obtain ⟨S, hS⟩ := exists_twoSegmentExceptionalPiece hF hσ hσa hσ' hσ'a hG ha hFe hδ hη hγ hM hL
    hreg hker hcc (n := 3) (B' := B') (fun t v => by rw [hBv, hp, hdΦ, map_neg, neg_neg])
    (col := col) fun t => by rw [hcv, hcs]
  refine ⟨B', col, ((ContinuousLinearMap.snd ℝ ℝ _).prod (ContinuousLinearMap.fst ℝ ℝ _)).comp
    (S.comp (ContinuousLinearMap.fst ℝ _ _)), fun t => ContinuousLinearMap.ext fun v => by
      simpa using hBv t v, hcv, ?_⟩
  rintro ⟨f, y⟩ ⟨v, τ⟩
  have h := hS f (τ, v)
  simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_id', id_eq,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_snd', Prod.ext_iff,
    eq_iff_true_of_subsingleton, and_true] at h ⊢
  rw [h, and_comm]

/-- **Kernel pairs concentrate on the velocity.**  Let the fields of solutions, at parameters
tending to `r₀`, come near those of a trajectory about a moving time of rest and let the equation
with the column along them be bounded below by one function.  Then the forms of the kernel pairs
are on each window about that time near nonzero multiples of its velocity, in both slots. -/
theorem eventually_parameterKernel_near_velocity {c r₀ : ℝ}
    (hflat : ∀ t, a < |t| → (∀ r y, Φ (t, (r, y)) = Φ (c, (r₀, y))) ∧ Λ t = Λ c)
    (hc : a < |c|) {r : ℝ → ℝ} {α : Form M} (hα : IsConnection α) {S : ℝ → ℝ → Form M}
    (hS : ∀ T, ∃ γ, IsConnection γ ∧ IsPathSolution e F (G (r T)) α γ (S T))
    {P₀ : ℝ → ℝ →ᵇ Completion (PairFields e)}
    (hP₀ : ∀ T t h, P₀ T t = (trivialScale e).embed 3
      (frameFields e (F t) (formField (F t) (S T t) h)))
    {B₁ : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
    {k p₁ : ℝ →ᵇ Completion (PairFields e)} {V : ℝ → Form M} (hV : ∀ s, IsConnection (V s))
    (hk0 : k ≠ 0)
    (hk : IsWeakPath toCompletion (fun _ => movingOrderHessian e F 3 c) B₁ 0 k)
    (hkV : ∀ s, k s = (trivialScale e).embed 3 (formField e (V s) (hV s)))
    (hB₁ : ∀ s, B₁ s = -(fderiv ℝ (fun y => Φ (c, (r₀, y))) (p₁ s) + Λ c (p₁ s)))
    {z : ℝ → ℝ} (hwin : ∀ L, ∀ᶠ T in atTop, ∀ s, |s - z T| ≤ L → a < |s|)
    (hPp : ∀ L, ∀ η > 0, ∀ᶠ T in atTop, ∀ s, |s - z T| ≤ L → ‖P₀ T s - p₁ (s - z T)‖ ≤ η)
    {C : ℝ} {Q : ℝ → (ℝ →ᵇ Completion (PairFields e)) →L[ℝ] ℝ}
    (hest : ∀ᶠ T in atTop,
      ∀ (B : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e)))
        (col : ℝ →ᵇ Completion (PairFields e)),
      (∀ t, B t = -(fderiv ℝ (fun y => Φ (t, (r T, y))) (P₀ T t) + Λ t (P₀ T t))) →
      (∀ t, col t = -fderiv ℝ Φ (t, (r T, P₀ T t)) (0, (1, 0))) →
      ∀ (g : ℝ →ᵇ Completion (PairFields e)) (μ : ℝ) (v : ℝ →ᵇ Completion (PairFields e)),
        IsWeakPath toCompletion (movingOrderHessian e F 3) B ⇑(g - μ • col) v →
        |μ| + ‖v‖ ≤ C * (‖g‖ + |Q T v|))
    (R : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T in atTop, ∀ (μ : ℝ), ∀ w ∈ sections e, (μ ≠ 0 ∨ w ≠ 0) →
      parametrisedLinearization e (fun _ => F) G (r T) (S T) μ w = 0 → ∃ l : ℝ, l ≠ 0 ∧
        ∀ s ∈ Icc (-R) R, ∀ y, ‖(w (z T + s)).1 y‖ ≤ ε * |l| ∧
          ∀ i, ‖(w (z T + s)).2 i y - l • V s i y‖ ≤ ε * |l| := by
  obtain ⟨Cf, hCf, hread⟩ := exists_norm_pairFields_le (e := e) (F := F) (n := 3) (by norm_num)
  obtain ⟨η, hη, L, hprop⟩ := exists_proportional_window_parameter (U := ℝ) (c := C) (r := R) hk0
    hk (ε := ε / (Cf + 1)) (by positivity)
  obtain ⟨η₁, hη₁, hborder⟩ :=
    exists_radius_segmentBorder hΦ hΛ (max |r₀| ‖p₁‖) (ξ := η) hη
  filter_upwards [hwin L, hwin |R|, hPp L η₁ hη₁, hest] with T hwinT hwinR hPT hestT μ w hw hne
    hker
  obtain ⟨γ, hγ, hST⟩ := hS T
  obtain ⟨B, col, -, -, hBv, hcv⟩ := exists_timeMap_border hΦ hΛ (r T) (P₀ T)
  obtain ⟨u, v, rfl, hv, hvw⟩ := exists_fields_of_parameterKernel hF ha hFe hσ hσa hσ' hσ'a hG hdΦ
    hcolΦ hα hγ hST (fun t => hP₀ T t (hST.1 t)) hBv hcv hw hker
  have hB : ∀ t, B t = -(fderiv ℝ (fun y => Φ (t, (r T, y))) (P₀ T t) + Λ t (P₀ T t)) := fun t =>
    ContinuousLinearMap.ext fun x => by simpa using hBv t x
  have hslice : ∀ s, a < |s| →
      fderiv ℝ (fun y => Φ (s, (r T, y))) = fderiv ℝ fun y => Φ (c, (r₀, y)) := fun s hs =>
    congrArg _ (funext ((hflat s hs).1 (r T)))
  have hnear : ∀ s, |s - z T| ≤ L →
      movingOrderHessian e F 3 s = movingOrderHessian e F 3 c ∧ ‖B s - B₁ (s - z T)‖ ≤ η :=
    fun s hs => by
    have hs' := hwinT s hs
    refine ⟨by simp only [movingOrderHessian, hFe s hs'.le, hFe c hc.le], ?_⟩
    rw [hB, hB₁, hslice s hs', (hflat s hs').2]
    exact (hborder c r₀ r₀ _ _ (le_max_left _ _)
      ((p₁.norm_coe_le_norm _).trans (le_max_right _ _)) (by simpa using hη₁.le) (hPT s hs)).1
  have hv0 : ((μ, v) : ℝ × (ℝ →ᵇ Completion (PairFields e))) ≠ 0 := fun h0 => by
    obtain ⟨h1, h2⟩ := Prod.mk_eq_zero.1 h0
    refine hne.elim (fun h => h h1) fun h => h (funext fun t => ?_)
    have hz : pathPairFields e F u t = 0 := SolvableOperator.embed_injective _ 3
      ((hv t).symm.trans ((DFunLike.congr_fun h2 t).trans (map_zero _).symm))
    rw [← toPair_smoothField (e := F t) u t, (frameFields e (F t)).map_eq_zero_iff.1 hz, map_zero]
    rfl
  obtain ⟨l, hl0, -, hwl⟩ := hprop (z T) _ B (-(ContinuousLinearMap.id ℝ ℝ).smulRight col) (Q T) 0
    (μ, v) hnear (fun g x hx => by
      refine le_trans ?_ (hestT B col hB hcv g x.1 x.2
        (by simpa [sub_eq_add_neg] using hx))
      exact max_le ((Real.norm_eq_abs _).trans_le (le_add_of_nonneg_right (norm_nonneg _)))
        (le_add_of_nonneg_left (abs_nonneg _)))
    (by simpa using hvw) hv0 (by rw [norm_zero]; positivity)
  refine ⟨l, hl0, fun s hs y => ?_⟩
  have hfr : F (z T + s) = e := hFe _ (hwinR (z T + s) (by
    rw [add_sub_cancel_left]
    exact (abs_le.2 ⟨hs.1, hs.2⟩).trans (le_abs_self R))).le
  obtain ⟨h1, h2⟩ := hread u (V s) (hV s) (z T + s) l hfr y
  rw [← hv, ← hkV] at h1 h2
  have hle : Cf * ‖v (z T + s) - l • k s‖ ≤ ε * |l| := by
    refine (mul_le_mul (le_add_of_nonneg_right zero_le_one) (hwl s hs) (norm_nonneg _)
      (by positivity)).trans_eq ?_
    field_simp
  exact ⟨h1.trans hle, fun i => (h2 i).trans hle⟩

-- the fields on the completions unfold slowly
set_option maxHeartbeats 800000 in
/-- **Kernel pairs along solutions near a trajectory followed by a solution** are near multiples
of the velocity of the trajectory on every window about it. -/
theorem eventually_parameterKernel_near_velocity_before {δ : ℝ} (hδ : IsShift P π δ)
    (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M) {α η γ : Form M} {A L : ℝ → Form M}
    {r₀ : ℝ} (hfar : ∀ t y, a < |t| → fderiv ℝ Φ (t, y) (0, (1, 0)) = 0)
    (hflat : ∀ s t, a < |s| → a < |t| → (∀ r r' y, Φ (s, (r, y)) = Φ (t, (r', y))) ∧ Λ s = Λ t)
    (hα : IsConnection α) (hη : η ∈ criticalSet P π ∧ IsIrreducible e η)
    (hγ : γ ∈ criticalSet P π ∧ IsIrreducible e γ)
    (hA : IsFlowLine P π α η A) (hregA : IsRegular P π A) (hidx : HasIndexOne P π A)
    (hinjα : Function.Injective (hessianEnd P π hα))
    (hinjη : Function.Injective (hessianEnd P π hη.1.1))
    (hL : IsPathSolution e F (G r₀) η γ L)
    (hregL : ∀ w ∈ sections e, ∃ τ : ℝ, ∃ u ∈ sections e, ∀ t,
      (parametrisedLinearization e (fun _ => F) G r₀ L τ u t).2 = (w t).2)
    (hkerL : ∀ τ, ∀ u ∈ sections e,
      parametrisedLinearization e (fun _ => F) G r₀ L τ u = 0 → τ = 0 ∧ u = 0)
    {r : ℝ → ℝ} (hr : Tendsto r atTop (𝓝 r₀)) {S : ℝ → ℝ → Form M}
    (hS : ∀ T, ∃ γ', IsConnection γ' ∧ IsPathSolution e F (G (r T)) α γ' (S T))
    (hnear : IsNearPieces e atTop (fun T => -T - 1 * T) (fun T => T - 1 * T) A L S)
    (R : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T in atTop, ∀ (μ : ℝ), ∀ w ∈ sections e, (μ ≠ 0 ∨ w ≠ 0) →
      parametrisedLinearization e (fun _ => F) G (r T) (S T) μ w = 0 → ∃ l : ℝ, l ≠ 0 ∧
        ∀ s ∈ Icc (-R) R, ∀ y, ‖(w (-2 * T + s)).1 y‖ ≤ ε * |l| ∧
          ∀ i, ‖(w (-2 * T + s)).2 i y - l • vectorField P π (A s) i y‖ ≤ ε * |l| := by
  rw [show (fun T : ℝ => -T - 1 * T) = fun T => -2 * T from funext fun T => by ring,
    show (fun T : ℝ => T - 1 * T) = fun _ => 0 from funext fun T => by ring] at hnear
  set c : ℝ := -(a + 1)
  have hc : a < |c| := by rw [abs_neg, abs_of_nonneg (by linarith)]; linarith
  obtain ⟨B₁, p₁, k, Q, b, R₁, hp₁, hB₁, hk0, hkV, hk, hR₁, hQb⟩ :=
    exists_segmentTrajectoryPiece hF hFe hσa hσ'a hdΦ hc r₀ hα hη.1.1 hA hregA hidx hinjα hinjη
  obtain ⟨p, hp⟩ := exists_endPathFields hF hFe hη.1.1 hγ.1.1
    ⟨hL.1, hL.2.1, hL.2.2.2.1, hL.2.2.2.2⟩ 3
  obtain ⟨B', col₀, R₀, hB', hcol₀, hR₀⟩ := exists_segmentColumnPiece hF ha hFe hσ hσa hσ' hσ'a hG
    hΦ hΛ hdΦ hcolΦ hδ hM hη hγ hL hregL hkerL (fun t => hp t (hL.1 t))
  obtain ⟨C, L₀, ξ, -, hL₀, hξ, hbound⟩ := exists_bound_gluedColumn_before hR₁ hR₀
  choose γ' hγ' hST using hS
  choose P₀ hP₀ using fun T => exists_endPathFields hF hFe hα (hγ' T)
    ⟨(hST T).1, (hST T).2.1, (hST T).2.2.2.1, (hST T).2.2.2.2⟩ 3
  have hside := eventually_norm_frameFields_sub_le hF ha hFe (fun T => (hST T).1) hA.1 hL.1 hnear
    (n := 3) (by norm_num)
  have hleft : ∀ ρ, ∀ η₁ > 0, ∀ᶠ T in atTop, ∀ t ≤ -T + ρ,
      ‖P₀ T t - p₁ (t - -2 * T)‖ ≤ η₁ := fun ρ η₁ hη₁ => by
    filter_upwards [hside ρ hη₁, eventually_ge_atTop (ρ + a)] with T hT hTρ t ht
    have h := hT.1 t (by linarith)
    have ht' : F t = e := hFe t (by rw [abs_of_nonpos (by linarith)]; linarith)
    rw [hP₀ T t ((hST T).1 t), embed_frameFields_of_eq ht' _ ((hST T).1 t), hp₁ _ (hA.1 _)]
    rwa [embed_frameFields_of_eq ht' _ ((hST T).1 t), embed_frameFields_of_eq ht' _ (hA.1 _)] at h
  have hright : ∀ ρ, ∀ η₁ > 0, ∀ᶠ T in atTop, ∀ t, -T - ρ ≤ t → ‖P₀ T t - p t‖ ≤ η₁ :=
    fun ρ η₁ hη₁ => by
    filter_upwards [hside ρ hη₁] with T hT t ht
    have h := hT.2 t (by linarith)
    simp only [sub_zero] at h
    rwa [hP₀ T t ((hST T).1 t), hp t (hL.1 t)]
  obtain ⟨η₁, hη₁, hborder⟩ :=
    exists_radius_segmentBorder hΦ hΛ (max |r₀| (max ‖p‖ ‖p₁‖)) hξ
  refine eventually_parameterKernel_near_velocity hF ha hFe hσ hσa hσ' hσ'a hG hΦ hΛ hdΦ hcolΦ
    (c := c) (r₀ := r₀) (fun t ht => ⟨fun q y => (hflat t c ht hc).1 q r₀ y, (hflat t c ht hc).2⟩)
    hc hα (fun T => ⟨γ' T, hγ' T, hST T⟩) hP₀ (fun s => isConnection_vectorField P π (hA.1 s))
    hk0 hk hkV hB₁ (z := fun T => -2 * T) (fun ρ => ?_) (fun ρ η₂ hη₂ => ?_) (C := C)
    (Q := fun T => Q.comp (shiftPath (-2 * T))) ?_ R hε
  · refine (eventually_gt_atTop ((|ρ| + a) / 2)).mono fun T hT s hs => ?_
    linarith [neg_le_abs s, (abs_le.1 hs).2, le_abs_self ρ]
  · filter_upwards [hleft 0 η₂ hη₂, eventually_ge_atTop |ρ|] with T hT hTρ s hs
    exact hT s (by linarith [(abs_le.1 hs).2, le_abs_self ρ])
  · filter_upwards [hleft L₀ η₁ hη₁, hright L₀ η₁ hη₁,
      eventually_ge_atTop (L₀ + |b| + a + 1), hr.eventually (Metric.closedBall_mem_nhds r₀ hη₁)]
      with T hl hr' hT hrT B col hB hcol g μ v hv
    rw [Real.dist_eq] at hrT
    have hb0 := abs_nonneg b
    have hout : ∀ t, t < -a → a < |t| := fun t ht => by linarith [neg_le_abs t]
    have hR : |r₀| ≤ max |r₀| (max ‖p‖ ‖p₁‖) := le_max_left _ _
    obtain ⟨hlow, -⟩ := hbound (movingOrderHessian e F 3) B col (Q.comp (shiftPath (-2 * T)))
      (-2 * T) 0 (continuous_movingOrderHessian e F hF 3)
      (fun t ht => by
        simp only [movingOrderHessian, hFe t (hout t (by linarith)).le, hFe c hc.le])
      (fun t _ => by rw [sub_zero])
      (fun t ht => by
        have ht' := hout t (by linarith)
        rw [hB, hB₁, show (fun y => Φ (t, (r T, y))) = fun y => Φ (c, (r₀, y)) from
          funext fun y => (hflat t c ht' hc).1 (r T) r₀ y, (hflat t c ht' hc).2]
        exact (hborder c r₀ r₀ _ _ hR ((p₁.norm_coe_le_norm _).trans
          ((le_max_right _ _).trans (le_max_right _ _))) (by simpa using hη₁.le)
          (hl t (by linarith))).1)
      (fun t ht => by
        rw [sub_zero, hB, hB']
        exact (hborder t (r T) r₀ _ _ hR ((p.norm_coe_le_norm _).trans
          ((le_max_left _ _).trans (le_max_right _ _))) hrT (hr' t (by linarith))).1)
      ((BoundedContinuousFunction.norm_le hξ.le).2 fun t => by
        rw [BoundedContinuousFunction.coe_sub, Pi.sub_apply, hcol, hcol₀]
        rcases lt_or_ge a |t| with ht | ht
        · rw [hfar t _ ht, hfar t _ ht, sub_self, norm_zero]
          exact hξ.le
        · exact (hborder t (r T) r₀ _ _ hR ((p.norm_coe_le_norm _).trans
            ((le_max_left _ _).trans (le_max_right _ _))) hrT
            (hr' t (by linarith [neg_le_abs t]))).2)
      (fun t ht => by rw [hcol, hfar t _ (hout t (by linarith)), neg_zero])
      (fun u w h => hQb u w fun s hs => h s (by linarith [le_abs_self s, le_abs_self b]))
      fun u => by simp; positivity
    have hshift : shiftPath (-0) col = col := BoundedContinuousFunction.ext fun t => by simp
    rw [hshift] at hlow
    exact hlow g μ v hv

-- the fields on the completions unfold slowly
set_option maxHeartbeats 800000 in
/-- **Kernel pairs along solutions near a solution followed by a trajectory** are near multiples
of the velocity of the trajectory on every window about it. -/
theorem eventually_parameterKernel_near_velocity_after {δ : ℝ} (hδ : IsShift P π δ)
    (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M) {α η β : Form M} {A L : ℝ → Form M}
    {r₀ : ℝ} (hfar : ∀ t y, a < |t| → fderiv ℝ Φ (t, y) (0, (1, 0)) = 0)
    (hflat : ∀ s t, a < |s| → a < |t| → (∀ r r' y, Φ (s, (r, y)) = Φ (t, (r', y))) ∧ Λ s = Λ t)
    (hα : α ∈ criticalSet P π ∧ IsIrreducible e α) (hη : η ∈ criticalSet P π ∧ IsIrreducible e η)
    (hβ : IsConnection β)
    (hA : IsFlowLine P π η β A) (hregA : IsRegular P π A) (hidx : HasIndexOne P π A)
    (hinjη : Function.Injective (hessianEnd P π hη.1.1))
    (hinjβ : Function.Injective (hessianEnd P π hβ))
    (hL : IsPathSolution e F (G r₀) α η L)
    (hregL : ∀ w ∈ sections e, ∃ τ : ℝ, ∃ u ∈ sections e, ∀ t,
      (parametrisedLinearization e (fun _ => F) G r₀ L τ u t).2 = (w t).2)
    (hkerL : ∀ τ, ∀ u ∈ sections e,
      parametrisedLinearization e (fun _ => F) G r₀ L τ u = 0 → τ = 0 ∧ u = 0)
    {r : ℝ → ℝ} (hr : Tendsto r atTop (𝓝 r₀)) {S : ℝ → ℝ → Form M}
    (hS : ∀ T, ∃ γ', IsConnection γ' ∧ IsPathSolution e F (G (r T)) α γ' (S T))
    (hnear : IsNearPieces e atTop (fun T => -T - -1 * T) (fun T => T - -1 * T) L A S)
    (R : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T in atTop, ∀ (μ : ℝ), ∀ w ∈ sections e, (μ ≠ 0 ∨ w ≠ 0) →
      parametrisedLinearization e (fun _ => F) G (r T) (S T) μ w = 0 → ∃ l : ℝ, l ≠ 0 ∧
        ∀ s ∈ Icc (-R) R, ∀ y, ‖(w (2 * T + s)).1 y‖ ≤ ε * |l| ∧
          ∀ i, ‖(w (2 * T + s)).2 i y - l • vectorField P π (A s) i y‖ ≤ ε * |l| := by
  rw [show (fun T : ℝ => -T - -1 * T) = fun _ => 0 from funext fun T => by ring,
    show (fun T : ℝ => T - -1 * T) = fun T => 2 * T from funext fun T => by ring] at hnear
  set c : ℝ := a + 1
  have hc : a < |c| := by rw [abs_of_nonneg (by linarith)]; linarith
  obtain ⟨B₁, p₁, k, Q, b, R₁, hp₁, hB₁, hk0, hkV, hk, hR₁, hQb⟩ :=
    exists_segmentTrajectoryPiece hF hFe hσa hσ'a hdΦ hc r₀ hη.1.1 hβ hA hregA hidx hinjη hinjβ
  obtain ⟨p, hp⟩ := exists_endPathFields hF hFe hα.1.1 hη.1.1
    ⟨hL.1, hL.2.1, hL.2.2.2.1, hL.2.2.2.2⟩ 3
  obtain ⟨B', col₀, R₀, hB', hcol₀, hR₀⟩ := exists_segmentColumnPiece hF ha hFe hσ hσa hσ' hσ'a hG
    hΦ hΛ hdΦ hcolΦ hδ hM hα hη hL hregL hkerL (fun t => hp t (hL.1 t))
  obtain ⟨C, L₀, ξ, -, hL₀, hξ, hbound⟩ := exists_bound_gluedColumn_after hR₁ hR₀
  choose γ' hγ' hST using hS
  choose P₀ hP₀ using fun T => exists_endPathFields hF hFe hα.1.1 (hγ' T)
    ⟨(hST T).1, (hST T).2.1, (hST T).2.2.2.1, (hST T).2.2.2.2⟩ 3
  have hside := eventually_norm_frameFields_sub_le hF ha hFe (fun T => (hST T).1) hL.1 hA.1 hnear
    (n := 3) (by norm_num)
  have hright : ∀ ρ, ∀ η₁ > 0, ∀ᶠ T in atTop, ∀ t, T - ρ ≤ t →
      ‖P₀ T t - p₁ (t - 2 * T)‖ ≤ η₁ := fun ρ η₁ hη₁ => by
    filter_upwards [hside ρ hη₁, eventually_ge_atTop (ρ + a)] with T hT hTρ t ht
    have h := hT.2 t (by linarith)
    have ht' : F t = e := hFe t (by rw [abs_of_nonneg (by linarith)]; linarith)
    rw [hP₀ T t ((hST T).1 t), embed_frameFields_of_eq ht' _ ((hST T).1 t), hp₁ _ (hA.1 _)]
    rwa [embed_frameFields_of_eq ht' _ ((hST T).1 t), embed_frameFields_of_eq ht' _ (hA.1 _)] at h
  have hleft : ∀ ρ, ∀ η₁ > 0, ∀ᶠ T in atTop, ∀ t ≤ T + ρ, ‖P₀ T t - p t‖ ≤ η₁ :=
    fun ρ η₁ hη₁ => by
    filter_upwards [hside ρ hη₁] with T hT t ht
    have h := hT.1 t (by linarith)
    simp only [sub_zero] at h
    rwa [hP₀ T t ((hST T).1 t), hp t (hL.1 t)]
  obtain ⟨η₁, hη₁, hborder⟩ :=
    exists_radius_segmentBorder hΦ hΛ (max |r₀| (max ‖p‖ ‖p₁‖)) hξ
  refine eventually_parameterKernel_near_velocity hF ha hFe hσ hσa hσ' hσ'a hG hΦ hΛ hdΦ hcolΦ
    (c := c) (r₀ := r₀) (fun t ht => ⟨fun q y => (hflat t c ht hc).1 q r₀ y, (hflat t c ht hc).2⟩)
    hc hα.1.1 (fun T => ⟨γ' T, hγ' T, hST T⟩) hP₀ (fun s => isConnection_vectorField P π (hA.1 s))
    hk0 hk hkV hB₁ (z := fun T => 2 * T) (fun ρ => ?_) (fun ρ η₂ hη₂ => ?_) (C := C)
    (Q := fun T => Q.comp (shiftPath (2 * T))) ?_ R hε
  · refine (eventually_gt_atTop ((|ρ| + a) / 2)).mono fun T hT s hs => ?_
    linarith [le_abs_self s, (abs_le.1 hs).1, le_abs_self ρ]
  · filter_upwards [hright 0 η₂ hη₂, eventually_ge_atTop |ρ|] with T hT hTρ s hs
    exact hT s (by linarith [(abs_le.1 hs).1, le_abs_self ρ])
  · filter_upwards [hleft L₀ η₁ hη₁, hright L₀ η₁ hη₁,
      eventually_ge_atTop (L₀ + |b| + a + 1), hr.eventually (Metric.closedBall_mem_nhds r₀ hη₁)]
      with T hl hr' hT hrT B col hB hcol g μ v hv
    rw [Real.dist_eq] at hrT
    have hb0 := abs_nonneg b
    have hout : ∀ t, a < t → a < |t| := fun t ht => ht.trans_le (le_abs_self t)
    have hR : |r₀| ≤ max |r₀| (max ‖p‖ ‖p₁‖) := le_max_left _ _
    obtain ⟨hlow, -⟩ := hbound (movingOrderHessian e F 3) B col (Q.comp (shiftPath (2 * T)))
      0 (2 * T) (continuous_movingOrderHessian e F hF 3)
      (fun t _ => by rw [sub_zero])
      (fun t ht => by
        simp only [movingOrderHessian, hFe t (hout t (by linarith)).le, hFe c hc.le])
      (fun t ht => by
        rw [sub_zero, hB, hB']
        exact (hborder t (r T) r₀ _ _ hR ((p.norm_coe_le_norm _).trans
          ((le_max_left _ _).trans (le_max_right _ _))) hrT (hl t (by linarith))).1)
      (fun t ht => by
        have ht' := hout t (by linarith)
        rw [hB, hB₁, show (fun y => Φ (t, (r T, y))) = fun y => Φ (c, (r₀, y)) from
          funext fun y => (hflat t c ht' hc).1 (r T) r₀ y, (hflat t c ht' hc).2]
        exact (hborder c r₀ r₀ _ _ hR ((p₁.norm_coe_le_norm _).trans
          ((le_max_right _ _).trans (le_max_right _ _))) (by simpa using hη₁.le)
          (hr' t (by linarith))).1)
      ((BoundedContinuousFunction.norm_le hξ.le).2 fun t => by
        rw [BoundedContinuousFunction.coe_sub, Pi.sub_apply, hcol, hcol₀]
        rcases lt_or_ge a |t| with ht | ht
        · rw [hfar t _ ht, hfar t _ ht, sub_self, norm_zero]
          exact hξ.le
        · exact (hborder t (r T) r₀ _ _ hR ((p.norm_coe_le_norm _).trans
            ((le_max_left _ _).trans (le_max_right _ _))) hrT
            (hl t (by linarith [le_abs_self t]))).2)
      (fun t ht => by rw [hcol, hfar t _ (hout t (by linarith)), neg_zero])
      (fun u w h => hQb u w fun s hs => h s (by linarith [neg_le_abs s, le_abs_self b]))
      fun u => by simp; positivity
    have hshift : shiftPath (-0) col = col := BoundedContinuousFunction.ext fun t => by simp
    rw [hshift] at hlow
    exact hlow g μ v hv

end FarTopology.InstantonClosed

end
