/-
The linearised equation near spliced paths, bordered by a window pairing: one bound for long necks.
-/
import Canon.InstantonFloer.Closed.Proofs.Cylinder.FrameConjPath
import Canon.InstantonFloer.Closed.Proofs.Cylinder.HomotopyTerm
import Canon.InstantonFloer.Closed.Proofs.Cylinder.HomotopyTermLipschitz
import Canon.InstantonFloer.Closed.Proofs.Gluing.BorderedGlue
import Canon.InstantonFloer.Closed.Proofs.Gluing.FrameTrajectoryPiece
import Canon.InstantonFloer.Closed.Proofs.Gluing.NearGluedGauge
import Canon.InstantonFloer.Closed.Proofs.Gluing.TrajectoryPieceInverse

/-!
# The bordered equation near spliced paths

Let a solution of interpolating data have a uniquely solvable linearised equation and let a
regular trajectory of index one of the early or late data end or start at its end.  Along all
connections near a long spliced path the linearised equation in square mean, bordered by the
pairing with vectors near the velocity of the trajectory on a window at its time, is then bounded
below with one constant and solvable for all values.  So it is onto with one constant, and its
line of solutions is bounded by the pairing: the input of the adjoint solutions with one test path.

## Main results

* `FarTopology.InstantonClosed.exists_trajectoryWindowPiece`: the trajectory, bordered.
* `FarTopology.InstantonClosed.exists_bound_windowBorder_after`,
  `FarTopology.InstantonClosed.exists_bound_windowBorder_before`: the bound.
-/

open Set Module Filter Topology MeasureTheory UniformSpace InstantonFloer.Closed
open scoped Manifold ContDiff Quaternion RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

open Cylinder

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  {o : Manifold.Orientation (𝓡 3) M}

omit [T2Space M] in
/-- The equation of a frame in square mean through the isometry of the fields. -/
theorem isWeakPath_completionCongr (e f : OrientedFrame o)
    {B : ℝ → Completion (PairFields f) →L[ℝ] Completion (PairFields f)}
    {B' : ℝ → Completion (PairFields e) →L[ℝ] Completion (PairFields e)}
    (hB : ∀ t x, B' t (completionCongr (frameFields e f) x) =
      completionCongr (frameFields e f) (B t x)) (g v : ℝ → Completion (PairFields f)) :
    IsWeakPath toCompletion (Cylinder.movingHessian e fun _ => f) B'
        (fun t => completionCongr (frameFields e f) (g t))
        (fun t => completionCongr (frameFields e f) (v t)) ↔
      IsWeak toCompletion
        (-(toCompletion ∘ₗ extendedHessianEnd (e := f) isConnection_trivial)) B g v := by
  have hi : ∀ ψ : PairFields f, toCompletion (frameFields e f ψ) =
      completionCongr (frameFields e f) (toCompletion ψ) := fun ψ => by simp
  have hA : ∀ t (ψ : PairFields f), Cylinder.movingHessian e (fun _ => f) t (frameFields e f ψ) =
      completionCongr (frameFields e f)
        ((-(toCompletion ∘ₗ extendedHessianEnd (e := f) isConnection_trivial)) ψ) := fun t ψ => by
    simp [Cylinder.movingHessian, frameHessian_apply]
  constructor
  · intro h φ t
    have h' := h (frameFields e f φ) t
    simpa only [hi, hA, hB, LinearIsometryEquiv.inner_map_map] using h'
  · intro h φ t
    obtain ⟨ψ, rfl⟩ := (frameFields e f).surjective φ
    simpa only [hi, hA, hB, LinearIsometryEquiv.inner_map_map] using h ψ t

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [T2Space M] in
/-- The spliced path is near each piece on its side, also some way into the neck. -/
theorem exists_preglue_near_sides (η : Form M) {A A' : ℝ → Form M}
    (hA : ∀ ε > 0, ∀ᶠ t in atTop, ∀ a x, ‖A t a x - η a x‖ ≤ ε)
    (hA' : ∀ ε > 0, ∀ᶠ t in atBot, ∀ a x, ‖A' t a x - η a x‖ ≤ ε) {ε : ℝ} (hε : 0 < ε) (L : ℝ) :
    ∃ T₁, ∀ T, T₁ ≤ T → (∀ s, s ≤ L → ∀ a x, ‖preglue η A A' T s a x - A (s + T) a x‖ ≤ ε) ∧
      ∀ s, -L ≤ s → ∀ a x, ‖preglue η A A' T s a x - A' (s - T) a x‖ ≤ ε := by
  obtain ⟨R, hR⟩ := eventually_atTop.1 (hA _ (half_pos hε))
  obtain ⟨R', hR'⟩ := eventually_atBot.1 (hA' _ (half_pos hε))
  obtain ⟨T₀, hT₀⟩ := exists_norm_preglue_neck_sub_le η hA hA' (half_pos hε)
  refine ⟨max T₀ (max R (-R') + (|L| + 1)), fun T hT => ?_⟩
  have hT₀T := hT₀ T ((le_max_left _ _).trans hT)
  have hTb := (le_max_right _ _).trans hT
  have hl := le_max_left R (-R')
  have hr := le_max_right R (-R')
  have hLa := le_abs_self L
  have key : ∀ {p q : ℍ[ℝ]} (m : ℍ[ℝ]), ‖p - m‖ ≤ ε / 2 → ‖q - m‖ ≤ ε / 2 → ‖p - q‖ ≤ ε :=
    fun m h h' => (norm_sub_le_norm_sub_add_norm_sub _ m _).trans
      (by rw [norm_sub_rev m]; linarith)
  refine ⟨fun s hs a x => ?_, fun s hs a x => ?_⟩
  · rcases le_or_gt s (-1) with h | h
    · rw [preglue_of_le η A A' T h, sub_self, norm_zero]
      exact hε.le
    refine key (η a x) ?_ (hR (s + T) (by linarith [abs_nonneg L]) a x)
    rcases le_or_gt s 1 with h' | h'
    · exact hT₀T s (abs_le.2 ⟨h.le, h'⟩) a x
    · rw [preglue_of_ge η A A' T h'.le]
      exact hR' (s - T) (by linarith) a x
  · rcases le_or_gt 1 s with h | h
    · rw [preglue_of_ge η A A' T h, sub_self, norm_zero]
      exact hε.le
    refine key (η a x) ?_ (hR' (s - T) (by linarith [abs_nonneg L]) a x)
    rcases le_or_gt (-1) s with h' | h'
    · exact hT₀T s (abs_le.2 ⟨h', h.le⟩) a x
    · rw [preglue_of_le η A A' T h'.le]
      exact hR (s + T) (by linarith) a x

variable {f : OrientedFrame o} {Q : PerturbationFamily f} {θ : Q.Element} {α γ : Form M}
  {A : ℝ → Form M} [ConnectedSpace M]

/-- **The trajectory, bordered by a window pairing with its velocity**, on the fields of a frame
`e` in square mean. -/
theorem exists_trajectoryWindowPiece (e : OrientedFrame o) (h : IsFlowLine Q θ α γ A)
    (hα : IsConnection α) (hγ : IsConnection γ) (hreg : IsRegular Q θ A)
    (hidx : HasIndexOne Q θ A) (hinjα : Function.Injective (hessianEnd Q θ hα))
    (hinjγ : Function.Injective (hessianEnd Q θ hγ)) {χ : ℝ → ℝ} (hχ : Continuous χ) {R : ℝ}
    (hχs : ∀ s, R < |s| → χ s = 0)
    (hJ : ∫ s, χ s * l2Inner f (vectorField Q θ (A s)) (vectorField Q θ (A s)) ≠ 0) :
    ∃ (B₁ : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e)))
      (Q₁ : (ℝ →ᵇ Completion (PairFields e)) →L[ℝ] ℝ) (k : ℝ →ᵇ Completion (PairFields e))
      (R₁ : (ℝ →ᵇ Completion (PairFields e)) × ℝ →L[ℝ]
        (ℝ →ᵇ Completion (PairFields e)) × (Fin 0 → ℝ)),
      IsSolutionOperator toCompletion (Cylinder.movingHessian e fun _ => f) B₁ 0 Q₁ 0 R₁ ∧
      (∀ t (u : PairFields f), B₁ t (frameFields e f u : Completion (PairFields e)) =
        ((frameFields e f (extendedHessianEnd isConnection_trivial u - hessianEnd Q θ (h.1 t) u) :
          PairFields e) : Completion (PairFields e))) ∧
      (∀ s, k s = ((frameFields e f (formField f (vectorField Q θ (A s))
        (isConnection_vectorField Q θ (h.1 s))) : PairFields e) : Completion (PairFields e))) ∧
      (∀ v, Q₁ v = ∫ s, χ s * ⟪v s, k s⟫) ∧
      ∀ u v : ℝ →ᵇ Completion (PairFields e), (∀ s, |s| ≤ R → u s = v s) → Q₁ u = Q₁ v := by
  obtain ⟨B, hB, htop, k₀, hk₀, hkv, hk0, hline⟩ :=
    exists_flowLineKernel h hα hγ (isConnection_trivial (M := M)) hreg hidx hinjα hinjγ
  let B₁ := B.comp _ (completionConj e f).lipschitz
  have hB₁ : ∀ t x, B₁ t (completionCongr (frameFields e f) x) =
      completionCongr (frameFields e f) (B t x) := fun t x => by
    show completionConj e f (B t) _ = _
    simp
  obtain ⟨honto, k, hk0', hk', hkw, hker⟩ := exists_onto_kernel_congr
    (completionCongr (frameFields e f)).toContinuousLinearEquiv
    (i' := toCompletion) (A' := -(toCompletion ∘ₗ frameHessian e f)) (B' := B₁)
    (fun g v => isWeakPath_completionCongr e f hB₁ g v) (fun g => by
      obtain ⟨v, hv⟩ : g ∈ rightHandSides toCompletion
          (-(toCompletion (S := PairFields f) ∘ₗ extendedHessianEnd isConnection_trivial)) B :=
        htop ▸ Submodule.mem_top
      exact ⟨v, hv⟩) hk0 hk₀ hline
  have hkv' : ∀ s, k s = ((frameFields e f (formField f (vectorField Q θ (A s))
      (isConnection_vectorField Q θ (h.1 s))) : PairFields e) : Completion (PairFields e)) :=
    fun s => by
      rw [hk', hkv]
      exact completionCongr_coe _ _
  obtain ⟨Q₁, hQ₁, hQR⟩ := exists_windowPairing hχ hχs k.continuous
  have hQk : Q₁ k ≠ 0 := by
    rw [hQ₁]
    refine fun h0 => hJ (h0 ▸ integral_congr_ae (.of_forall fun s => ?_))
    show _ = χ s * ⟪k s, k s⟫
    rw [hkv', Completion.inner_coe, LinearIsometryEquiv.inner_map_map, inner_formField,
      toPair_formField]
  obtain ⟨R₁, hR₁⟩ := exists_borderedOperator (A := Cylinder.movingHessian e fun _ => f)
    (fun φ => continuous_const (y := Cylinder.movingHessian e (fun _ => f) 0 φ))
    honto hkw hker Q₁ hQk
  refine ⟨B₁, Q₁, k, R₁, hR₁, fun t u => ?_, hkv', hQ₁, hQR⟩
  rw [← completionCongr_coe, hB₁, hB, completionCongr_coe]

variable {e e' : OrientedFrame o} {P : PerturbationFamily e} {π : P.Element}
  {P' : PerturbationFamily e'} {π' : P'.Element} (H : Homotopy P π P' π')

omit [ConnectedSpace M] in
omit [T2Space M] in
/-- Where the data rest in the frame of a perturbation, their term at a connection is near the
term of that perturbation at a near one. -/
theorem norm_sub_pieceTerm_le {Q : PerturbationFamily f} {θ : Q.Element} {t C ρ : ℝ}
    (hf : H.frame t = f) (hV : H.frameVelocity t = fun _ => 0) {B B' : Form M}
    (hB : IsConnection B) (hB' : IsConnection B')
    (hop : ∀ u : PairFields f, H.operatorAt t B (toPair u) = toPair (hessianEnd Q θ hB u))
    (hC : ∀ u : PairFields f, ‖hessianEnd Q θ hB u - hessianEnd Q θ hB' u‖ ≤ C * ρ * ‖u‖)
    (hCρ : 0 ≤ C * ρ) {X X' : Completion (PairFields e) →L[ℝ] Completion (PairFields e)}
    (hX : ∀ v : PairFields e, X v = (homotopyTerm H t hB v : Completion (PairFields e)))
    (hX' : ∀ u : PairFields f, X' (frameFields e f u : Completion (PairFields e)) =
      ((frameFields e f (extendedHessianEnd isConnection_trivial u - hessianEnd Q θ hB' u) :
        PairFields e) : Completion (PairFields e))) : ‖X - X'‖ ≤ C * ρ :=
  norm_le_of_forall_coe hCρ fun v => by
    obtain ⟨u, rfl⟩ := (frameFields e f).surjective v
    rw [sub_apply, hX, hX', homotopyTerm_of_frame_eq H hf hV hB hop u, ← Completion.coe_sub,
      Completion.norm_coe, ← map_sub, LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map,
      sub_sub_sub_cancel_left, norm_sub_rev]
    exact hC u

/-- A window pairing with nearby vectors is near. -/
theorem abs_windowPairing_sub_le {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {χ : ℝ → ℝ} (hχ : Continuous χ) {R ε : ℝ} (hχs : ∀ s, R < |s| → χ s = 0) {k w : ℝ → X}
    (hk : Continuous k) (hw : Continuous w) (hwk : ∀ s, |s| ≤ R → ‖w s - k s‖ ≤ ε) (v : ℝ →ᵇ X) :
    |(∫ s, χ s * ⟪v s, w s⟫) - ∫ s, χ s * ⟪v s, k s⟫| ≤ (ε * ∫ s, |χ s|) * ‖v‖ := by
  have hc : HasCompactSupport χ := HasCompactSupport.intro (isCompact_Icc (a := -R) (b := R))
    fun s hs => hχs s (not_le.1 fun h => hs (abs_le.1 h))
  have hi : ∀ {g : ℝ → X}, Continuous g → Integrable (fun s => χ s * ⟪v s, g s⟫) volume :=
    fun hg => (hχ.mul (v.continuous.inner hg)).integrable_of_hasCompactSupport hc.mul_right
  rw [← integral_sub (hi hw) (hi hk),
    show (ε * ∫ s, |χ s|) * ‖v‖ = ∫ s, |χ s| * (ε * ‖v‖) by rw [integral_mul_const]; ring]
  refine (Real.norm_eq_abs _).symm.trans_le ?_
  refine norm_integral_le_of_norm_le
    ((hχ.integrable_of_hasCompactSupport (μ := volume) hc).abs.mul_const _)
    (.of_forall fun s => ?_)
  rw [Real.norm_eq_abs, ← mul_sub, abs_mul, ← inner_sub_right]
  rcases le_or_gt |s| R with hs | hs
  · refine mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans ?_) (abs_nonneg _)
    rw [mul_comm ε]
    exact mul_le_mul (v.norm_coe_le_norm s) (hwk s hs) (norm_nonneg _) (norm_nonneg _)
  · simp [hχs s hs]

variable {α η γ : Form M} {L A : ℝ → Form M}

/-- **The bound after.**  A solution followed by a trajectory of the late data. -/
theorem exists_bound_windowBorder_after (hL : H.IsFlowLine α η L)
    (hA : IsFlowLine P' π' η γ A) (hη : IsConnection η) (hγ : IsConnection γ)
    (hreg : IsRegular P' π' A) (hidx : HasIndexOne P' π' A)
    (hinjη : Function.Injective (hessianEnd P' π' hη))
    (hinjγ : Function.Injective (hessianEnd P' π' hγ))
    {B₀ : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
    (hB₀ : ∀ t (v : PairFields e), B₀ t (v : Completion (PairFields e)) =
      (homotopyTerm H t (hL.1 t) v : Completion (PairFields e)))
    (h0 : ∀ g : ℝ →ᵇ Completion (PairFields e), ∃! v : ℝ →ᵇ Completion (PairFields e),
      IsWeakPath toCompletion (Cylinder.movingHessian e H.frame) B₀ g v)
    {χ : ℝ → ℝ} (hχ : Continuous χ) {R : ℝ} (hχs : ∀ s, R < |s| → χ s = 0)
    (hJ : ∫ s, χ s * l2Inner e' (vectorField P' π' (A s)) (vectorField P' π' (A s)) ≠ 0) :
    ∃ c ε T₀ : ℝ, 0 ≤ c ∧ 0 < ε ∧ ∀ T, T₀ ≤ T → ∀ (B : ℝ → Form M) (hB : ∀ t, IsConnection (B t)),
      (∀ t a x, ‖B t a x - preglue η L A T (t - T) a x‖ ≤ ε) →
      ∀ (K : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))),
      (∀ t (v : PairFields e), K t (v : Completion (PairFields e)) =
        (homotopyTerm H t (hB t) v : Completion (PairFields e))) →
      ∀ w : ℝ → Completion (PairFields e), Continuous w → (∀ s, |s| ≤ R →
        ‖w s - ((frameFields e e' (formField e' (vectorField P' π' (A s))
          (isConnection_vectorField P' π' (hA.1 s))) : PairFields e) :
            Completion (PairFields e))‖ ≤ ε) →
      (∀ g v : ℝ →ᵇ Completion (PairFields e),
        IsWeakPath toCompletion (Cylinder.movingHessian e H.frame) K g v →
          ‖v‖ ≤ c * (‖g‖ + |∫ s, χ s * ⟪v (s + 2 * T), w s⟫|)) ∧
      ∀ (g : ℝ →ᵇ Completion (PairFields e)) (y : ℝ), ∃ v : ℝ →ᵇ Completion (PairFields e),
        IsWeakPath toCompletion (Cylinder.movingHessian e H.frame) K g v ∧
          ∫ s, χ s * ⟪v (s + 2 * T), w s⟫ = y := by
  obtain ⟨B₁, Q₁, k, R₁, hR₁, hB₁, hk, hQ₁, hQR⟩ :=
    exists_trajectoryWindowPiece e hA hη hγ hreg hidx hinjη hinjγ hχ hχs hJ
  have hcont : ∀ φ, Continuous fun t => Cylinder.movingHessian e H.frame t φ := fun φ => by
    simpa only [movingOrderHessian_zero] using
      continuous_movingOrderHessian e H.frame H.smooth_frame 0 φ
  obtain ⟨R₀, hR₀⟩ := exists_regularOperator hcont h0
  obtain ⟨c, L₀, ε₀, hc, hL₀, hε₀, hglue⟩ := exists_bound_gluedBorder hR₀ hR₁
  obtain ⟨C, hC, hClip⟩ := exists_norm_homotopyTerm_sub_le H
  obtain ⟨C', hC', hClip'⟩ := exists_norm_hessianEnd_sub_le P' π'
  let N := ∫ s, |χ s|
  have hN : 0 ≤ N := integral_nonneg fun s => abs_nonneg _
  let ρ := ε₀ / (C + C' + 1)
  have hρ : 0 < ρ := by positivity
  have hρC : C * ρ ≤ ε₀ ∧ C' * ρ ≤ ε₀ := by
    constructor <;>
    · rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith
  obtain ⟨T₁, hT₁⟩ := exists_preglue_near_sides η
    (fun _ hε => eventually_norm_sub_le_of_isExpSmall (Ici_mem_atTop 0) tendsto_abs_atTop_atTop
      hL.2.2.2.2 hε)
    (fun _ hε => eventually_norm_sub_le_of_isExpSmall (Iic_mem_atBot 0) tendsto_abs_atBot_atTop
      hA.2.2.2.1 hε) (half_pos hρ) L₀
  refine ⟨2 * c, min (ρ / 2) (1 / (2 * c * N + 1)), max T₁ (L₀ + |R| + 1), by positivity,
    lt_min (by positivity) (by positivity), fun T hT B hB hBP K hK w hw hwk => ?_⟩
  obtain ⟨hl, hr⟩ := hT₁ T ((le_max_left _ _).trans hT)
  have hTR : L₀ + |R| + 1 ≤ T := (le_max_right _ _).trans hT
  have hR0 := abs_nonneg R
  have hnear : ∀ {t : ℝ} {Z : Form M},
      (∀ a x, ‖preglue η L A T (t - T) a x - Z a x‖ ≤ ρ / 2) → ∀ a x, ‖B t a x - Z a x‖ ≤ ρ :=
    fun {t Z} h a x => (norm_sub_le_norm_sub_add_norm_sub _ (preglue η L A T (t - T) a x) _).trans
      (by linarith [hBP t a x, h a x, min_le_left (ρ / 2) (1 / (2 * c * N + 1))])
  obtain ⟨hlow, hex⟩ := hglue (Cylinder.movingHessian e H.frame) K 0 (2 * T) hcont
    (fun t _ => by rw [sub_zero])
    (fun t ht => by
      rw [Cylinder.movingHessian, Cylinder.movingHessian, H.frame_right t (by linarith)])
    (fun t ht => by
      rw [sub_zero]
      refine le_trans (norm_le_of_forall_coe (by positivity) fun v => ?_) hρC.1
      rw [sub_apply, hK, hB₀, ← Completion.coe_sub, Completion.norm_coe]
      refine hClip t (hL.1 t) (hB t) ρ hρ (hnear fun a x => ?_) v
      have h := hl (t - T) (by linarith) a x
      rwa [sub_add_cancel] at h)
    (fun t ht => by
      refine (norm_sub_pieceTerm_le H (H.frame_right t (by linarith))
        (frameVelocity_eq_zero_of_notMem_Ioo H fun h => by linarith [h.2]) (hB t)
        (hA.1 (t - 2 * T))
        (fun u => by rw [operatorAt_of_one_le H (by linarith), toPair_hessianEnd])
        (fun u => hClip' (hA.1 (t - 2 * T)) (hB t) ρ hρ (hnear fun a x => ?_) u)
        (by positivity) (hK t) (hB₁ (t - 2 * T))).trans hρC.2
      have h := hr (t - T) (by linarith) a x
      rwa [show t - T - T = t - 2 * T by ring] at h)
    (fun v w _ => by simp)
    (fun v w h => hQR v w fun s hs => h s (by linarith [neg_abs_le s, le_abs_self R]))
  obtain ⟨q, hq, -⟩ := exists_windowPairing hχ hχs hw
  obtain ⟨hlow', hex'⟩ := exists_solve_of_near_functional hc
    (Q := Q₁.comp (shiftPath (2 * T))) (q := q.comp (shiftPath (2 * T)))
    (δ := min (ρ / 2) (1 / (2 * c * N + 1)) * N)
    (fun g v hv => (hlow g v hv).trans_eq (by simp))
    (fun g y => (hex g 0 y).imp fun v hv => ⟨hv.1, hv.2.2⟩)
    (fun v => by
      simp only [ContinuousLinearMap.comp_apply, hq, hQ₁]
      exact (abs_windowPairing_sub_le hχ hχs k.continuous hw (fun s hs => hk s ▸ hwk s hs) _).trans
        (mul_le_mul_of_nonneg_left (norm_shiftPath_le _ _) (by positivity)))
    (by
      have h := mul_le_mul_of_nonneg_left (min_le_right (ρ / 2) (1 / (2 * c * N + 1)))
        (by positivity : 0 ≤ 2 * c * N)
      rw [mul_one_div] at h
      have h1 : 2 * c * N / (2 * c * N + 1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
      linarith)
  simp only [ContinuousLinearMap.comp_apply, hq, shiftPath_apply] at hlow' hex'
  exact ⟨hlow', hex'⟩

/-- **The bound before.**  A trajectory of the early data followed by a solution. -/
theorem exists_bound_windowBorder_before (hA : IsFlowLine P π α η A)
    (hL : H.IsFlowLine η γ L) (hα : IsConnection α) (hη : IsConnection η)
    (hreg : IsRegular P π A) (hidx : HasIndexOne P π A)
    (hinjα : Function.Injective (hessianEnd P π hα))
    (hinjη : Function.Injective (hessianEnd P π hη))
    {B₀ : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
    (hB₀ : ∀ t (v : PairFields e), B₀ t (v : Completion (PairFields e)) =
      (homotopyTerm H t (hL.1 t) v : Completion (PairFields e)))
    (h0 : ∀ g : ℝ →ᵇ Completion (PairFields e), ∃! v : ℝ →ᵇ Completion (PairFields e),
      IsWeakPath toCompletion (Cylinder.movingHessian e H.frame) B₀ g v)
    {χ : ℝ → ℝ} (hχ : Continuous χ) {R : ℝ} (hχs : ∀ s, R < |s| → χ s = 0)
    (hJ : ∫ s, χ s * l2Inner e (vectorField P π (A s)) (vectorField P π (A s)) ≠ 0) :
    ∃ c ε T₀ : ℝ, 0 ≤ c ∧ 0 < ε ∧ ∀ T, T₀ ≤ T → ∀ (B : ℝ → Form M) (hB : ∀ t, IsConnection (B t)),
      (∀ t a x, ‖B t a x - preglue η A L T (t + T) a x‖ ≤ ε) →
      ∀ (K : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))),
      (∀ t (v : PairFields e), K t (v : Completion (PairFields e)) =
        (homotopyTerm H t (hB t) v : Completion (PairFields e))) →
      ∀ w : ℝ → Completion (PairFields e), Continuous w → (∀ s, |s| ≤ R →
        ‖w s - ((formField e (vectorField P π (A s))
          (isConnection_vectorField P π (hA.1 s)) : PairFields e) :
            Completion (PairFields e))‖ ≤ ε) →
      (∀ g v : ℝ →ᵇ Completion (PairFields e),
        IsWeakPath toCompletion (Cylinder.movingHessian e H.frame) K g v →
          ‖v‖ ≤ c * (‖g‖ + |∫ s, χ s * ⟪v (s + -(2 * T)), w s⟫|)) ∧
      ∀ (g : ℝ →ᵇ Completion (PairFields e)) (y : ℝ), ∃ v : ℝ →ᵇ Completion (PairFields e),
        IsWeakPath toCompletion (Cylinder.movingHessian e H.frame) K g v ∧
          ∫ s, χ s * ⟪v (s + -(2 * T)), w s⟫ = y := by
  obtain ⟨B₁, Q₁, k, R₁, hR₁, hB₁, hk, hQ₁, hQR⟩ :=
    exists_trajectoryWindowPiece e hA hα hη hreg hidx hinjα hinjη hχ hχs hJ
  simp only [frameFields_self] at hk
  have hcont : ∀ φ, Continuous fun t => Cylinder.movingHessian e H.frame t φ := fun φ => by
    simpa only [movingOrderHessian_zero] using
      continuous_movingOrderHessian e H.frame H.smooth_frame 0 φ
  obtain ⟨R₀, hR₀⟩ := exists_regularOperator hcont h0
  obtain ⟨c, L₀, ε₀, hc, hL₀, hε₀, hglue⟩ := exists_bound_gluedBorder hR₁ hR₀
  obtain ⟨C, hC, hClip⟩ := exists_norm_homotopyTerm_sub_le H
  obtain ⟨C', hC', hClip'⟩ := exists_norm_hessianEnd_sub_le P π
  let N := ∫ s, |χ s|
  have hN : 0 ≤ N := integral_nonneg fun s => abs_nonneg _
  let ρ := ε₀ / (C + C' + 1)
  have hρ : 0 < ρ := by positivity
  have hρC : C * ρ ≤ ε₀ ∧ C' * ρ ≤ ε₀ := by
    constructor <;>
    · rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith
  obtain ⟨T₁, hT₁⟩ := exists_preglue_near_sides η
    (fun _ hε => eventually_norm_sub_le_of_isExpSmall (Ici_mem_atTop 0) tendsto_abs_atTop_atTop
      hA.2.2.2.2 hε)
    (fun _ hε => eventually_norm_sub_le_of_isExpSmall (Iic_mem_atBot 0) tendsto_abs_atBot_atTop
      hL.2.2.2.1 hε) (half_pos hρ) L₀
  refine ⟨2 * c, min (ρ / 2) (1 / (2 * c * N + 1)), max T₁ (L₀ + |R| + 1), by positivity,
    lt_min (by positivity) (by positivity), fun T hT B hB hBP K hK w hw hwk => ?_⟩
  obtain ⟨hl, hr⟩ := hT₁ T ((le_max_left _ _).trans hT)
  have hTR : L₀ + |R| + 1 ≤ T := (le_max_right _ _).trans hT
  have hR0 := abs_nonneg R
  have hnear : ∀ {t : ℝ} {Z : Form M},
      (∀ a x, ‖preglue η A L T (t + T) a x - Z a x‖ ≤ ρ / 2) → ∀ a x, ‖B t a x - Z a x‖ ≤ ρ :=
    fun {t Z} h a x => (norm_sub_le_norm_sub_add_norm_sub _ (preglue η A L T (t + T) a x) _).trans
      (by linarith [hBP t a x, h a x, min_le_left (ρ / 2) (1 / (2 * c * N + 1))])
  obtain ⟨hlow, hex⟩ := hglue (Cylinder.movingHessian e H.frame) K (-(2 * T)) 0 hcont
    (fun t ht => by
      rw [Cylinder.movingHessian, Cylinder.movingHessian, H.frame_left t (by linarith)])
    (fun t _ => by rw [sub_zero])
    (fun t ht => by
      refine (norm_sub_pieceTerm_le H (H.frame_left t (by linarith))
        (frameVelocity_eq_zero_of_notMem_Ioo H fun h => by linarith [h.1]) (hB t)
        (hA.1 (t - -(2 * T)))
        (fun u => by rw [operatorAt_of_nonpos H (by linarith), toPair_hessianEnd])
        (fun u => hClip' (hA.1 (t - -(2 * T))) (hB t) ρ hρ (hnear fun a x => ?_) u)
        (by positivity) (hK t) (hB₁ (t - -(2 * T)))).trans hρC.2
      have h := hl (t + T) (by linarith) a x
      rwa [show t + T + T = t - -(2 * T) by ring] at h)
    (fun t ht => by
      rw [sub_zero]
      refine le_trans (norm_le_of_forall_coe (by positivity) fun v => ?_) hρC.1
      rw [sub_apply, hK, hB₀, ← Completion.coe_sub, Completion.norm_coe]
      refine hClip t (hL.1 t) (hB t) ρ hρ (hnear fun a x => ?_) v
      have h := hr (t + T) (by linarith) a x
      rwa [add_sub_cancel_right] at h)
    (fun v w h => hQR v w fun s hs => h s (by linarith [le_abs_self s, le_abs_self R]))
    (fun v w _ => by simp)
  obtain ⟨q, hq, -⟩ := exists_windowPairing hχ hχs hw
  obtain ⟨hlow', hex'⟩ := exists_solve_of_near_functional hc
    (Q := Q₁.comp (shiftPath (-(2 * T)))) (q := q.comp (shiftPath (-(2 * T))))
    (δ := min (ρ / 2) (1 / (2 * c * N + 1)) * N)
    (fun g v hv => (hlow g v hv).trans_eq (by simp))
    (fun g y => (hex g y 0).imp fun v hv => ⟨hv.1, hv.2.1⟩)
    (fun v => by
      simp only [ContinuousLinearMap.comp_apply, hq, hQ₁]
      exact (abs_windowPairing_sub_le hχ hχs k.continuous hw (fun s hs => hk s ▸ hwk s hs) _).trans
        (mul_le_mul_of_nonneg_left (norm_shiftPath_le _ _) (by positivity)))
    (by
      have h := mul_le_mul_of_nonneg_left (min_le_right (ρ / 2) (1 / (2 * c * N + 1)))
        (by positivity : 0 ≤ 2 * c * N)
      rw [mul_one_div] at h
      have h1 : 2 * c * N / (2 * c * N + 1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
      linarith)
  simp only [ContinuousLinearMap.comp_apply, hq, shiftPath_apply] at hlow' hex'
  exact ⟨hlow', hex'⟩

end FarTopology.InstantonClosed

end
