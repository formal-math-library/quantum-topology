/-
The kernel at glued points of broken solutions concentrates on the velocity of the trajectory.
-/
import Canon.InstantonFloer.Closed.Proofs.Gluing.BorderedGlue
import Canon.InstantonFloer.Closed.Proofs.Gluing.GluedPointJets
import Canon.InstantonFloer.Closed.Proofs.Gluing.GluedSolutions
import Canon.InstantonFloer.Closed.Proofs.Gluing.KernelConcentration
import Canon.InstantonFloer.Closed.Proofs.Grading.FlowPotentials

/-!
# The kernel at glued ends

Near a trajectory of index one and a solution without kernel, put far apart, the linearised
equation of interpolating data is bounded below by the bordering function of the trajectory.  So
along paths near the two pieces the kernel vectors are, on every window about the trajectory,
near non-zero multiples of its velocity.  The points of the half-lines at broken solutions are
such paths.

## Main results

* `FarTopology.InstantonClosed.eventually_kernel_near_velocity_before`,
  `FarTopology.InstantonClosed.eventually_kernel_near_velocity_after`: paths near two pieces.
* `FarTopology.InstantonClosed.IsGluedHalfLine.kernel_near_velocity_before`,
  `FarTopology.InstantonClosed.IsGluedHalfLine.kernel_near_velocity_after`: the glued points.
-/

open Set Filter Topology UniformSpace InstantonFloer.Closed
open SpectralFlow (SolvableOperator)
open FarTopology.InstantonClosed.Cylinder
open scoped Manifold ContDiff Quaternion RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

section Bound

variable {S X : Type*} [AddCommGroup S] [Module ℝ S] [NormedAddCommGroup X]
  [InnerProductSpace ℝ X] {i : S →ₗ[ℝ] X} {A : ℝ → S →ₗ[ℝ] X} {A₁ : S →ₗ[ℝ] X}
  {B₁ : ℝ →ᵇ (X →L[ℝ] X)} {r : ℝ}

/-- A bordered piece put early and a solvable one bound equations near both below by the moved
function, where the operator rests early. -/
theorem exists_bound_earlyBorder [CompleteSpace X] {B' : ℝ →ᵇ (X →L[ℝ] X)}
    {Q : (ℝ →ᵇ X) →L[ℝ] ℝ} {R₁ : (ℝ →ᵇ X) × ℝ →L[ℝ] (ℝ →ᵇ X) × (Fin 0 → ℝ)}
    {R₀ : (ℝ →ᵇ X) × (Fin 0 → ℝ) →L[ℝ] (ℝ →ᵇ X) × (Fin 0 → ℝ)}
    (h₁ : IsSolutionOperator i (fun _ => A₁) B₁ 0 Q 0 R₁)
    (h₀ : IsSolutionOperator i A B' 0 (0 : (ℝ →ᵇ X) →L[ℝ] (Fin 0 → ℝ)) 0 R₀)
    (hAc : ∀ φ, Continuous fun t => A t φ) (hA : ∀ t, t ≤ 0 → A t = A₁)
    (hQr : ∀ u u' : ℝ →ᵇ X, (∀ s, |s| ≤ r → u s = u' s) → Q u = Q u') :
    ∃ c L ξ : ℝ, 0 ≤ c ∧ 0 < L ∧ 0 < ξ ∧ ∀ T, L + |r| + 2 ≤ T → ∀ B : ℝ →ᵇ (X →L[ℝ] X),
      (∀ t, t ≤ -T + (L + 1) → ‖B t - B₁ (t - -2 * T)‖ ≤ ξ) →
      (∀ t, -T - (L + 1) ≤ t → ‖B t - B' t‖ ≤ ξ) →
      ∀ f v : ℝ →ᵇ X, IsWeakPath i A B f v → ‖v‖ ≤ c * (‖f‖ + ‖Q (shiftPath (-2 * T) v)‖) := by
  obtain ⟨c, L, ξ, hc, hL, hξ, h⟩ := exists_bound_gluedBorder h₁ h₀
  refine ⟨c, L, ξ, hc, hL, hξ, fun T hT B hl hr f v hv => ?_⟩
  have hmid : (-2 * T + 0) / 2 = -T := by ring
  have hlow := (h A B (-2 * T) 0 hAc (fun t ht => hA t (by linarith [abs_nonneg r]))
    (fun t _ => by rw [sub_zero]) (fun t ht => hl t (by linarith))
    (fun t ht => by rw [sub_zero]; exact hr t (by linarith))
    (fun u w huw => hQr u w fun s hs => huw s (by linarith [(abs_le.1 hs).2, le_abs_self r]))
    fun _ _ _ => rfl).1 f v hv
  rwa [zero_apply, norm_zero, add_zero] at hlow

/-- A solvable piece and a bordered one put late bound equations near both below by the moved
function, where the operator rests late. -/
theorem exists_bound_lateBorder [CompleteSpace X] {B' : ℝ →ᵇ (X →L[ℝ] X)}
    {Q : (ℝ →ᵇ X) →L[ℝ] ℝ} {R₁ : (ℝ →ᵇ X) × ℝ →L[ℝ] (ℝ →ᵇ X) × (Fin 0 → ℝ)}
    {R₀ : (ℝ →ᵇ X) × (Fin 0 → ℝ) →L[ℝ] (ℝ →ᵇ X) × (Fin 0 → ℝ)}
    (h₀ : IsSolutionOperator i A B' 0 (0 : (ℝ →ᵇ X) →L[ℝ] (Fin 0 → ℝ)) 0 R₀)
    (h₁ : IsSolutionOperator i (fun _ => A₁) B₁ 0 Q 0 R₁)
    (hAc : ∀ φ, Continuous fun t => A t φ) (hA : ∀ t, 1 ≤ t → A t = A₁)
    (hQr : ∀ u u' : ℝ →ᵇ X, (∀ s, |s| ≤ r → u s = u' s) → Q u = Q u') :
    ∃ c L ξ : ℝ, 0 ≤ c ∧ 0 < L ∧ 0 < ξ ∧ ∀ T, L + |r| + 2 ≤ T → ∀ B : ℝ →ᵇ (X →L[ℝ] X),
      (∀ t, t ≤ T + (L + 1) → ‖B t - B' t‖ ≤ ξ) →
      (∀ t, T - (L + 1) ≤ t → ‖B t - B₁ (t - 2 * T)‖ ≤ ξ) →
      ∀ f v : ℝ →ᵇ X, IsWeakPath i A B f v → ‖v‖ ≤ c * (‖f‖ + ‖Q (shiftPath (2 * T) v)‖) := by
  obtain ⟨c, L, ξ, hc, hL, hξ, h⟩ := exists_bound_gluedBorder h₀ h₁
  refine ⟨c, L, ξ, hc, hL, hξ, fun T hT B hl hr f v hv => ?_⟩
  have hmid : (0 + 2 * T) / 2 = T := by ring
  have hlow := (h A B 0 (2 * T) hAc (fun t _ => by rw [sub_zero])
    (fun t ht => hA t (by linarith [abs_nonneg r]))
    (fun t ht => by rw [sub_zero]; exact hl t (by linarith))
    (fun t ht => hr t (by linarith)) (fun _ _ _ => rfl)
    fun u w huw => hQr u w fun s hs =>
      huw s (by linarith [(abs_le.1 hs).1, le_abs_self r])).1 f v hv
  rwa [zero_apply, norm_zero, zero_add] at hlow

end Bound

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}
  {P : PerturbationFamily e} {π : P.Element} {P' : PerturbationFamily e'} {π' : P'.Element}
  (H : Homotopy P π P' π') {α η γ β : Form M} {A L : ℝ → Form M} {E : ℝ → ℝ → Form M}

/-- **The fields of a form in the moving frame** are bounded, uniformly in time, linear images of
those in the first frame, in every order from the second. -/
theorem exists_movingFormLifts {n : ℕ} (hn : 2 ≤ n) :
    ∃ (U : ℝ → Completion (PairFields e) →L[ℝ] Completion (PairFields e)) (C : ℝ), 0 ≤ C ∧
      (∀ t, ‖U t‖ ≤ C) ∧ ∀ t (b : Form M) (hb : IsConnection b),
        U t ((trivialScale e).embed n (formField e b hb)) =
          (trivialScale e).embed n (frameFields e (H.frame t) (formField (H.frame t) b hb)) := by
  have hZ : IsSmoothFamily fun t x =>
      rootDensity e (H.frame t) x • ContinuousLinearMap.id ℝ imaginaryValues :=
    (isSmoothFamily_rootDensity (e := e) H.frame H.smooth_frame).smul contMDiff_const
  obtain ⟨U, -, hU, ⟨C, hC⟩, -, -⟩ := exists_multiplier_lifts (e := e) hn (R := 1) hZ
    (fun t ht => funext fun x => by
      rw [H.frame_left t (by linarith), H.frame_left (-1) (by norm_num)])
    fun t ht => funext fun x => by rw [H.frame_right t ht, H.frame_right 1 le_rfl]
  refine ⟨U, C, (norm_nonneg _).trans (hC 0), hC, fun t b hb => (hU t _).trans (congrArg _ ?_)⟩
  rw [frameFields_formField]
  exact FrameFields.ext' <| funext fun x => by simp [coe_formField, mulField_apply, smul_add]

/-- Where paths of forms come near moved ones in an order their fields in the moving frame do so,
and those of the moved ones are those in a frame at rest. -/
theorem eventually_norm_fields_sub_le {n : ℕ} (hn : 2 ≤ n) (hE : ∀ T t, IsConnection (E T t))
    {Z : ℝ → Form M} (hZ : ∀ s, IsConnection (Z s)) {a : ℝ → ℝ} {S : ℝ → Set ℝ}
    (hnear : ∀ ξ > 0, ∀ᶠ T in atTop, ∀ t ∈ S T, ∀ (hp : IsConnection (E T t))
      (hq : IsConnection (Z (t - a T))), ‖(trivialScale e).embed n (formField e (E T t) hp) -
        (trivialScale e).embed n (formField e (Z (t - a T)) hq)‖ ≤ ξ)
    {ξ : ℝ} (hξ : 0 < ξ) :
    ∀ᶠ T in atTop, ∀ t ∈ S T, ∀ f, H.frame t = f →
      ‖(trivialScale e).embed n (frameFields e (H.frame t)
          (formField (H.frame t) (E T t) (hE T t))) -
        (trivialScale e).embed n (frameFields e f (formField f (Z (t - a T)) (hZ _)))‖ ≤ ξ := by
  obtain ⟨U, C, hC, hUn, hU⟩ := exists_movingFormLifts H hn
  filter_upwards [hnear (ξ / (C + 1)) (by positivity)] with T hT t ht f hf
  subst hf
  rw [← hU t _ (hE T t), ← hU t _ (hZ _), ← map_sub]
  refine ((U t).le_opNorm _).trans
    ((mul_le_mul (hUn t) (hT t ht _ _) (norm_nonneg _) hC).trans ?_)
  rw [mul_div_assoc', div_le_iff₀ (by linarith)]
  linarith

omit [T2Space M] [ConnectedSpace M] in
/-- Terms at near fields are near, uniformly in time. -/
theorem eventually_norm_term_sub_le {Φ : ℝ → Completion (PairFields e) → Completion (PairFields e)}
    {Λ : ℝ → Completion (PairFields e) →L[ℝ]
      Completion (PairFields e) →L[ℝ] Completion (PairFields e)}
    (hΦl : ∀ r, ∃ k, 0 ≤ k ∧ ∀ t x y, ‖x‖ ≤ r → ‖y‖ ≤ r →
      ‖Φ t x - Φ t y‖ ≤ k * ‖x - y‖ ∧ ‖fderiv ℝ (Φ t) x - fderiv ℝ (Φ t) y‖ ≤ k * ‖x - y‖ ∧
        ‖Λ t x - Λ t y‖ ≤ k * ‖x - y‖)
    {P₀ : ℝ → ℝ → Completion (PairFields e)} {q : ℝ → ℝ → Completion (PairFields e)} {R : ℝ}
    (hq : ∀ T t, ‖q T t‖ ≤ R) {S : ℝ → Set ℝ}
    (hnear : ∀ ξ > 0, ∀ᶠ T in atTop, ∀ t ∈ S T, ‖P₀ T t - q T t‖ ≤ ξ) {ξ : ℝ} (hξ : 0 < ξ) :
    ∀ᶠ T in atTop, ∀ t ∈ S T, ‖-(fderiv ℝ (Φ t) (P₀ T t) + Λ t (P₀ T t)) -
      -(fderiv ℝ (Φ t) (q T t) + Λ t (q T t))‖ ≤ ξ := by
  obtain ⟨k, hk, hkl⟩ := hΦl (R + 1)
  filter_upwards [hnear (min 1 (ξ / (2 * k + 1))) (lt_min one_pos (by positivity))] with T hT t ht
  have h := norm_linearisedTerm_sub_le (fun x y hx hy => (hkl t x y hx hy).2)
    (x := P₀ T t - q T t) ((hq T t).trans (le_add_of_nonneg_right zero_le_one))
    ((norm_add_le _ _).trans (add_le_add (hq T t) ((hT t ht).trans (min_le_left _ _))))
  rw [add_sub_cancel (q T t) (P₀ T t)] at h
  refine h.trans ((mul_le_mul_of_nonneg_left ((hT t ht).trans (min_le_right _ _))
    (by positivity)).trans ?_)
  rw [mul_div_assoc', div_le_iff₀ (by positivity)]
  linarith

/-- The field maps in the third order, with their linearised operator and the rays of the
brackets. -/
theorem exists_orderThreeFieldMaps :
    ∃ (Φ : ℝ → Completion (PairFields e) → Completion (PairFields e))
      (Λ : ℝ → Completion (PairFields e) →L[ℝ]
        Completion (PairFields e) →L[ℝ] Completion (PairFields e)),
      Continuous (Function.uncurry fun t => fderiv ℝ (Φ t)) ∧ Continuous Λ ∧
      (∀ r, ∃ k, 0 ≤ k ∧ ∀ t x y, ‖x‖ ≤ r → ‖y‖ ≤ r →
        ‖Φ t x - Φ t y‖ ≤ k * ‖x - y‖ ∧ ‖fderiv ℝ (Φ t) x - fderiv ℝ (Φ t) y‖ ≤ k * ‖x - y‖ ∧
          ‖Λ t x - Λ t y‖ ≤ k * ‖x - y‖) ∧
      Continuous (Function.uncurry Φ) ∧
      (∀ t u, Φ t ((trivialScale e).embed 3 u) = (trivialScale e).embed 3
        (movingTerm e H.frame H.smooth_frame
          (fun s _ hb => isConnection_baseGradient H s hb) t u)) ∧
      ((∀ t, 1 ≤ t → Λ t = Λ 1) ∧ ∀ t, t ≤ 0 → Λ t = Λ 0) ∧
      ∀ t (b : Form M) (hb : IsConnection b) (v : PairFields e),
        fderiv ℝ (Φ t)
            ((trivialScale e).embed 3 (frameFields e (H.frame t) (formField (H.frame t) b hb)))
            ((trivialScale e).embed 3 v) +
          Λ t ((trivialScale e).embed 3 (frameFields e (H.frame t) (formField (H.frame t) b hb)))
            ((trivialScale e).embed 3 v) =
        -(trivialScale e).embed 3 (homotopyTerm H t hb v) := by
  obtain ⟨Φ, Λ, hF⟩ := exists_homotopyFieldData H
  obtain ⟨hΦs, -, hΦv, hΛs, hΛv, -, -, -, hΦD, hΦl, -, -, -, hdΦ⟩ := hF 3 (by norm_num)
  exact ⟨fun t x => Φ 3 (t, x), Λ 3, hΦD, (hΛs 0).continuous, hΦl,
    hΦs.continuous, hΦv,
    eq_of_bracket_values H hΛv, hdΦ⟩

/-- The fields of paths near two pieces are near those of the pieces on their sides, read in the
frame of the time. -/
theorem exists_fields_near (hα : IsConnection α)
    (hE : ∀ T, ∃ γ', IsConnection γ' ∧ H.IsFlowLine α γ' (E T)) {a b : ℝ → ℝ} {Z Z' : ℝ → Form M}
    (hZ : ∀ s, IsConnection (Z s)) (hZ' : ∀ s, IsConnection (Z' s))
    (hnear : IsNearPieces e atTop a b Z Z' E) :
    ∃ (hEc : ∀ T t, IsConnection (E T t)) (P₀ : ℝ → ℝ →ᵇ Completion (PairFields e)),
      (∀ T t, P₀ T t = (trivialScale e).embed 3
        (frameFields e (H.frame t) (formField (H.frame t) (E T t) (hEc T t)))) ∧
      ∀ ρ, ∀ ξ > 0, ∀ᶠ T in atTop,
        (∀ t, t ≤ (a T + b T) / 2 + ρ → ∀ f, H.frame t = f →
          ‖P₀ T t - (trivialScale e).embed 3
            (frameFields e f (formField f (Z (t - a T)) (hZ _)))‖ ≤ ξ) ∧
        ∀ t, (a T + b T) / 2 - ρ ≤ t → ∀ f, H.frame t = f →
          ‖P₀ T t - (trivialScale e).embed 3
            (frameFields e f (formField f (Z' (t - b T)) (hZ' _)))‖ ≤ ξ := by
  choose γ' hγ' hfl using hE
  choose P₀ hP₀ using fun T => exists_pieceFields H (hfl T) hα (hγ' T) 3
  refine ⟨fun T => (hfl T).1, P₀, hP₀, fun ρ ξ hξ => ?_⟩
  filter_upwards [eventually_norm_fields_sub_le H (n := 3) (by norm_num) (fun T => (hfl T).1) hZ
      (a := a) (S := fun T => Iic ((a T + b T) / 2 + ρ))
      (fun ζ hζ => (hnear 3 ρ ζ hζ).mono fun T hT t ht hx hy => hT.1 t ht hx hy) hξ,
    eventually_norm_fields_sub_le H (n := 3) (by norm_num) (fun T => (hfl T).1) hZ'
      (a := b) (S := fun T => Ici ((a T + b T) / 2 - ρ))
      (fun ζ hζ => (hnear 3 ρ ζ hζ).mono fun T hT t ht hx hy => hT.2 t ht hx hy) hξ] with T h h'
  exact ⟨fun t ht f hf => (congrArg (fun z => ‖z - _‖) (hP₀ T t)).trans_le (h t ht f hf),
    fun t ht f hf => (congrArg (fun z => ‖z - _‖) (hP₀ T t)).trans_le (h' t ht f hf)⟩

variable {B : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
  {Φ : ℝ → Completion (PairFields e) → Completion (PairFields e)}
  {Λ : ℝ → Completion (PairFields e) →L[ℝ]
    Completion (PairFields e) →L[ℝ] Completion (PairFields e)}
  (hΦD : Continuous (Function.uncurry fun t => fderiv ℝ (Φ t))) (hΛc : Continuous Λ)
  (hΦl : ∀ r, ∃ k, 0 ≤ k ∧ ∀ t x y, ‖x‖ ≤ r → ‖y‖ ≤ r →
    ‖Φ t x - Φ t y‖ ≤ k * ‖x - y‖ ∧ ‖fderiv ℝ (Φ t) x - fderiv ℝ (Φ t) y‖ ≤ k * ‖x - y‖ ∧
      ‖Λ t x - Λ t y‖ ≤ k * ‖x - y‖)
  (hΦr : (∀ t, 1 ≤ t → Φ t = Φ 1) ∧ ∀ t, t ≤ 0 → Φ t = Φ 0)
  (hdΦ : ∀ t (b : Form M) (hb : IsConnection b) (v : PairFields e),
    fderiv ℝ (Φ t)
        ((trivialScale e).embed 3 (frameFields e (H.frame t) (formField (H.frame t) b hb)))
        ((trivialScale e).embed 3 v) +
      Λ t ((trivialScale e).embed 3 (frameFields e (H.frame t) (formField (H.frame t) b hb)))
        ((trivialScale e).embed 3 v) =
    -(trivialScale e).embed 3 (homotopyTerm H t hb v))

omit [ConnectedSpace M] in
include hΦD hΛc hΦl hΦr hdΦ in
/-- The regular piece at a solution without kernel. -/
theorem exists_regularPiece_moving (hL : H.IsFlowLine η γ L)
    {p : ℝ →ᵇ Completion (PairFields e)}
    (hp : ∀ s, p s = (trivialScale e).embed 3
      (frameFields e (H.frame s) (formField (H.frame s) (L s) (hL.1 s))))
    (hB : ∀ t (v : PairFields e), B t (v : Completion (PairFields e)) =
      (homotopyTerm H t (hL.1 t) v : Completion (PairFields e)))
    (h0 : ∀ f : ℝ →ᵇ Completion (PairFields e), ∃! v : ℝ →ᵇ Completion (PairFields e),
      IsWeakPath toCompletion (Cylinder.movingHessian e H.frame) B f v) :
    ∃ (B' : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e)))
      (R : (ℝ →ᵇ Completion (PairFields e)) × (Fin 0 → ℝ) →L[ℝ]
        (ℝ →ᵇ Completion (PairFields e)) × (Fin 0 → ℝ)),
      (∀ s, B' s = -(fderiv ℝ (Φ s) (p s) + Λ s (p s))) ∧
      IsSolutionOperator toCompletion (movingOrderHessian e H.frame 3) B'
        (0 : (Fin 0 → ℝ) →L[ℝ] (ℝ →ᵇ Completion (PairFields e)))
        (0 : (ℝ →ᵇ Completion (PairFields e)) →L[ℝ] (Fin 0 → ℝ)) 0 R := by
  obtain ⟨B', hB'⟩ := exists_linearisedTerm hΦD hΛc hΦl hΦr p.continuous p.norm_coe_le_norm
  obtain ⟨R, hR⟩ := exists_solutionOperator_homotopy H (n := 3) (B' := B')
    (inclusion_pow_apply_of_embed (K := fun t => homotopyTerm H t (hL.1 t)) hB fun t u => by
      rw [hB', hp t, neg_apply, add_apply, hdΦ t (L t) (hL.1 t) u, neg_neg]) h0
  obtain ⟨R', hR'⟩ := exists_regularOperator
    (continuous_movingOrderHessian e H.frame H.smooth_frame 3) fun g =>
      ⟨R g, (hR g _).2 rfl, fun v hv => (hR g v).1 hv⟩
  exact ⟨B', R', hB', hR'⟩

/-- **Kernel vectors along solutions near a trajectory followed by a solution** are near multiples
of the velocity of the trajectory on every window about it. -/
theorem eventually_kernel_near_velocity_before (hA : IsFlowLine P π α η A)
    (hL : H.IsFlowLine η γ L) (hα : IsConnection α) (hη : IsConnection η) (hγ : IsConnection γ)
    (hregA : IsRegular P π A) (hidx : HasIndexOne P π A)
    (hinjα : Function.Injective (hessianEnd P π hα))
    (hinjη : Function.Injective (hessianEnd P π hη))
    (hB : ∀ t (v : PairFields e), B t (v : Completion (PairFields e)) =
      (homotopyTerm H t (hL.1 t) v : Completion (PairFields e)))
    (h0 : ∀ f : ℝ →ᵇ Completion (PairFields e), ∃! v : ℝ →ᵇ Completion (PairFields e),
      IsWeakPath toCompletion (Cylinder.movingHessian e H.frame) B f v)
    (hE : ∀ T, ∃ γ', IsConnection γ' ∧ H.IsFlowLine α γ' (E T))
    (hnear : IsNearPieces e atTop (fun T => -T - 1 * T) (fun T => T - 1 * T) A L E)
    (R : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T in atTop, ∀ k ∈ sections e, k ≠ 0 →
      H.linearizedOperator (E T) k = 0 → ∃ l : ℝ, l ≠ 0 ∧
        ∀ s ∈ Icc (-R) R, ∀ y, ‖(k (-2 * T + s)).1 y‖ ≤ ε * |l| ∧
          ∀ i, ‖(k (-2 * T + s)).2 i y - l • vectorField P π (A s) i y‖ ≤ ε * |l| := by
  rw [show (fun T : ℝ => -T - 1 * T) = fun T => -2 * T from funext fun T => by ring,
    show (fun T : ℝ => T - 1 * T) = fun _ => 0 from funext fun T => by ring] at hnear
  obtain ⟨Φ, Λ, hΦD, hΛc, hΦl, hΦc, hΦv, hΛr, hdΦ⟩ := exists_orderThreeFieldMaps H
  have hΦr := eq_of_movingTerm_values H hΦc hΦv
  obtain ⟨B₁, hB₁, honto, k, hk0, hkv, hkw, hker⟩ := exists_frameTrajectoryPiece (e := e)
    hA hα hη hregA hidx hinjα hinjη (n := 3) (by norm_num) (linearTerm_early H hdΦ)
  obtain ⟨μ, -, hdec⟩ := exists_isDecayingPiece_frameTrajectory (e := e) hA hα hη
  obtain ⟨C, hdec, -⟩ := hdec 3
  let p₁ : ℝ →ᵇ Completion (PairFields e) :=
    .ofNormedAddCommGroup _ hdec.continuous C hdec.norm_le
  obtain ⟨Q, r, -, -, -, hQk, hQr, -, -⟩ := exists_borderedPiece honto hkw hk0 hker
  obtain ⟨R₁, hR₁⟩ := exists_borderedOperator (A := fun _ => orderOperator (trivialScale e) 3
    (-frameHessian e e)) (fun φ => continuous_const) honto hkw hker Q (by rw [hQk]; norm_num)
  obtain ⟨p, hp⟩ := exists_pieceFields H hL hη hγ 3
  obtain ⟨B', R₀, hB', hR₀⟩ := exists_regularPiece_moving H hΦD hΛc hΦl hΦr hdΦ hL hp hB h0
  obtain ⟨c, L₀, ξ₀, -, hL₀, hξ₀, hbd⟩ := exists_bound_earlyBorder hR₁ hR₀
    (continuous_movingOrderHessian e H.frame H.smooth_frame 3)
    (fun t ht => by rw [movingOrderHessian, H.frame_left t ht]) hQr
  obtain ⟨hEc, P₀, hP₀, hside⟩ := exists_fields_near H hα hE hA.1 hL.1 hnear
  have hleft : ∀ ρ, ∀ ξ > 0, ∀ᶠ T in atTop, ∀ t ∈ Iic (-T + ρ),
      ‖P₀ T t - p₁ (t - -2 * T)‖ ≤ ξ := fun ρ ξ hξ => by
    filter_upwards [hside ρ ξ hξ, eventually_ge_atTop ρ] with T hT hTρ t ht
    exact hT.1 t (by linarith [mem_Iic.1 ht]) e (H.frame_left t (by linarith [mem_Iic.1 ht]))
  have hright : ∀ ρ, ∀ ξ > 0, ∀ᶠ T in atTop, ∀ t ∈ Ici (-T - ρ), ‖P₀ T t - p t‖ ≤ ξ :=
    fun ρ ξ hξ => by
    filter_upwards [hside ρ ξ hξ] with T hT t ht
    rw [hp t]
    simpa only [sub_zero] using hT.2 t (by linarith [mem_Ici.1 ht]) _ rfl
  refine eventually_kernel_near_velocity H hΦc hΦD hΛc hΦl hΦv hdΦ (by norm_num)
    (f := e) (fun s => isConnection_vectorField P π (hA.1 s)) hk0 hkw hkv (p₁ := p₁) hB₁
    (a := fun T => -2 * T) (fun ρ => ?_) hα (S := E) (P₀ := P₀)
    (.of_forall fun T => ⟨?_, fun t _ => hP₀ T t⟩) (fun ρ ξ hξ => ?_) (c := c)
    (Q := fun T => Q.comp (shiftPath (-2 * T))) ?_ R hε
  · refine (eventually_ge_atTop (|ρ| / 2)).mono fun T hT s hs => ?_
    have hs0 : s ≤ 0 := by linarith [(abs_le.1 hs).2, le_abs_self ρ]
    exact ⟨H.frame_left s hs0, by rw [movingOrderHessian, H.frame_left s hs0], hΦr.2 s hs0,
      hΛr.2 s hs0⟩
  · obtain ⟨γ', hγ', h1, h2, -, h4, h5⟩ := hE T
    exact ⟨γ', hγ', h1, h2, h4, h5⟩
  · filter_upwards [hleft 0 ξ hξ, eventually_ge_atTop |ρ|] with T hT hTρ s hs
    exact hT s (mem_Iic.2 (by linarith [(abs_le.1 hs).2, le_abs_self ρ]))
  · filter_upwards [eventually_norm_term_sub_le hΦl (q := fun T t => p₁ (t - -2 * T))
      (fun T t => p₁.norm_coe_le_norm _) (hleft (L₀ + 1)) hξ₀,
      eventually_norm_term_sub_le hΦl (q := fun _ t => p t) (fun _ t => p.norm_coe_le_norm t)
        (hright (L₀ + 1)) hξ₀, eventually_ge_atTop (L₀ + |r| + 2)] with T hl hr hT B'' hB''
    refine fun g v hv => hbd T hT B'' (fun t ht => ?_) (fun t ht => ?_) g v hv
    · have ht0 : t ≤ 0 := by linarith [abs_nonneg r]
      have h := hl t ht
      rw [hB'' t, hB₁, hΦr.2 t ht0, hΛr.2 t ht0]
      rw [hΦr.2 t ht0, hΛr.2 t ht0] at h
      exact h
    · rw [hB'' t, hB']
      exact hr t ht

/-- **Kernel vectors along solutions near a solution followed by a trajectory** are near multiples
of the velocity of the trajectory on every window about it. -/
theorem eventually_kernel_near_velocity_after (hL : H.IsFlowLine α η L)
    (hA : IsFlowLine P' π' η β A) (hα : IsConnection α) (hη : IsConnection η) (hβ : IsConnection β)
    (hregA : IsRegular P' π' A) (hidx : HasIndexOne P' π' A)
    (hinjη : Function.Injective (hessianEnd P' π' hη))
    (hinjβ : Function.Injective (hessianEnd P' π' hβ))
    (hB : ∀ t (v : PairFields e), B t (v : Completion (PairFields e)) =
      (homotopyTerm H t (hL.1 t) v : Completion (PairFields e)))
    (h0 : ∀ f : ℝ →ᵇ Completion (PairFields e), ∃! v : ℝ →ᵇ Completion (PairFields e),
      IsWeakPath toCompletion (Cylinder.movingHessian e H.frame) B f v)
    (hE : ∀ T, ∃ γ', IsConnection γ' ∧ H.IsFlowLine α γ' (E T))
    (hnear : IsNearPieces e atTop (fun T => -T - -1 * T) (fun T => T - -1 * T) L A E)
    (R : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T in atTop, ∀ k ∈ sections e, k ≠ 0 →
      H.linearizedOperator (E T) k = 0 → ∃ l : ℝ, l ≠ 0 ∧
        ∀ s ∈ Icc (-R) R, ∀ y, ‖(k (2 * T + s)).1 y‖ ≤ ε * |l| ∧
          ∀ i, ‖(k (2 * T + s)).2 i y - l • vectorField P' π' (A s) i y‖ ≤ ε * |l| := by
  rw [show (fun T : ℝ => -T - -1 * T) = fun _ => 0 from funext fun T => by ring,
    show (fun T : ℝ => T - -1 * T) = fun T => 2 * T from funext fun T => by ring] at hnear
  obtain ⟨Φ, Λ, hΦD, hΛc, hΦl, hΦc, hΦv, hΛr, hdΦ⟩ := exists_orderThreeFieldMaps H
  have hΦr := eq_of_movingTerm_values H hΦc hΦv
  obtain ⟨B₁, hB₁, honto, k, hk0, hkv, hkw, hker⟩ := exists_frameTrajectoryPiece (e := e)
    hA hη hβ hregA hidx hinjη hinjβ (n := 3) (by norm_num) (linearTerm_late H hdΦ)
  obtain ⟨μ, -, hdec⟩ := exists_isDecayingPiece_frameTrajectory (e := e) hA hη hβ
  obtain ⟨C, hdec, -⟩ := hdec 3
  let p₁ : ℝ →ᵇ Completion (PairFields e) :=
    .ofNormedAddCommGroup _ hdec.continuous C hdec.norm_le
  obtain ⟨Q, r, -, -, -, hQk, hQr, -, -⟩ := exists_borderedPiece honto hkw hk0 hker
  obtain ⟨R₁, hR₁⟩ := exists_borderedOperator (A := fun _ => orderOperator (trivialScale e) 3
    (-frameHessian e e')) (fun φ => continuous_const) honto hkw hker Q (by rw [hQk]; norm_num)
  obtain ⟨p, hp⟩ := exists_pieceFields H hL hα hη 3
  obtain ⟨B', R₀, hB', hR₀⟩ := exists_regularPiece_moving H hΦD hΛc hΦl hΦr hdΦ hL hp hB h0
  obtain ⟨c, L₀, ξ₀, -, hL₀, hξ₀, hbd⟩ := exists_bound_lateBorder hR₀ hR₁
    (continuous_movingOrderHessian e H.frame H.smooth_frame 3)
    (fun t ht => by rw [movingOrderHessian, H.frame_right t ht]) hQr
  obtain ⟨hEc, P₀, hP₀, hside⟩ := exists_fields_near H hα hE hL.1 hA.1 hnear
  have hleft : ∀ ρ, ∀ ξ > 0, ∀ᶠ T in atTop, ∀ t ∈ Iic (T + ρ), ‖P₀ T t - p t‖ ≤ ξ :=
    fun ρ ξ hξ => by
    filter_upwards [hside ρ ξ hξ] with T hT t ht
    rw [hp t]
    simpa only [sub_zero] using hT.1 t (by linarith [mem_Iic.1 ht]) _ rfl
  have hright : ∀ ρ, ∀ ξ > 0, ∀ᶠ T in atTop, ∀ t ∈ Ici (T - ρ),
      ‖P₀ T t - p₁ (t - 2 * T)‖ ≤ ξ := fun ρ ξ hξ => by
    filter_upwards [hside ρ ξ hξ, eventually_ge_atTop (ρ + 1)] with T hT hTρ t ht
    exact hT.2 t (by linarith [mem_Ici.1 ht]) e' (H.frame_right t (by linarith [mem_Ici.1 ht]))
  refine eventually_kernel_near_velocity H hΦc hΦD hΛc hΦl hΦv hdΦ (by norm_num)
    (f := e') (fun s => isConnection_vectorField P' π' (hA.1 s)) hk0 hkw hkv (p₁ := p₁) hB₁
    (a := fun T => 2 * T) (fun ρ => ?_) hα (S := E) (P₀ := P₀)
    (.of_forall fun T => ⟨?_, fun t _ => hP₀ T t⟩) (fun ρ ξ hξ => ?_) (c := c)
    (Q := fun T => Q.comp (shiftPath (2 * T))) ?_ R hε
  · refine (eventually_ge_atTop ((|ρ| + 1) / 2)).mono fun T hT s hs => ?_
    have hs1 : 1 ≤ s := by linarith [(abs_le.1 hs).1, le_abs_self ρ]
    exact ⟨H.frame_right s hs1, by rw [movingOrderHessian, H.frame_right s hs1], hΦr.1 s hs1,
      hΛr.1 s hs1⟩
  · obtain ⟨γ', hγ', h1, h2, -, h4, h5⟩ := hE T
    exact ⟨γ', hγ', h1, h2, h4, h5⟩
  · filter_upwards [hright 0 ξ hξ, eventually_ge_atTop |ρ|] with T hT hTρ s hs
    exact hT s (mem_Ici.2 (by linarith [(abs_le.1 hs).1, le_abs_self ρ]))
  · filter_upwards [eventually_norm_term_sub_le hΦl (q := fun _ t => p t)
      (fun _ t => p.norm_coe_le_norm t) (hleft (L₀ + 1)) hξ₀,
      eventually_norm_term_sub_le hΦl (q := fun T t => p₁ (t - 2 * T))
        (fun T t => p₁.norm_coe_le_norm _) (hright (L₀ + 1)) hξ₀,
      eventually_ge_atTop (L₀ + |r| + 2)] with T hl hr hT B'' hB''
    refine fun g v hv => hbd T hT B'' (fun t ht => ?_) (fun t ht => ?_) g v hv
    · rw [hB'' t, hB']
      exact hl t ht
    · have ht1 : 1 ≤ t := by linarith [abs_nonneg r]
      have h := hr t ht
      rw [hB'' t, hB₁, hΦr.1 t ht1, hΛr.1 t ht1]
      rw [hΦr.1 t ht1, hΛr.1 t ht1] at h
      exact h

variable {H} {d : OrientationData P π} {d' : OrientationData P' π'}
  {a : IrreducibleCriticalClass P π} {c : IrreducibleCriticalClass P' π'}
  {δ T₁ : ℝ} {ρ : ℝ → ℝ} {v : ℝ → PairPath M} {E : ℝ → moduliSpace H d d' a c}
  {g : ℝ → ℝ → M → ℍ[ℝ]}
  (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M) (hπ : IsAdmissible P π)
  (hπ' : IsAdmissible P' π') (hreg : H.IsRegular)

omit [CompactSpace M] [T2Space M] [ConnectedSpace M] in
/-- The glued points are solutions from the representative of the first class. -/
theorem exists_isFlowLine_pathForm (F : moduliSpace H d d' a c) :
    ∃ γ, IsConnection γ ∧ H.IsFlowLine (d.rep a) γ (pathForm F.1) := by
  obtain ⟨B, k, hk, hB, hFB⟩ := F.2
  rw [show pathForm F.1 = B from funext fun t => funext fun i => funext fun x => hFB t x i]
  exact ⟨_, isConnection_gaugeTransform e' hk (isConnection_rep d' c), hB.1⟩

include hM hπ hπ' hreg in
/-- **The kernel at the points before concentrates** on the velocity of the trajectory. -/
theorem IsGluedHalfLine.kernel_near_velocity_before (p : brokenBefore H d d' a c) {A : ℝ → Form M}
    {h k₁ : M → ℍ[ℝ]} (hA : (A, h) ∈ indexOneTrajectories d a p.1.1)
    (hk : (p.1.2.2, k₁) ∈ H.indexZeroSolutions d d' p.1.1 c)
    (hE : IsGluedHalfLine (fun T t => preglue (gaugeTransform e h (d.rep p.1.1)) A
      (fun s => gaugeTransform (H.frame s) h (p.1.2.2 s)) T (t + T)) δ T₁ ρ v E g) :
    ∀ r, ∀ ε > 0, ∀ᶠ T in atTop, ∀ k ∈ sections e, k ≠ 0 →
      H.linearizedOperator (pathForm (E T).1) k = 0 → ∃ l : ℝ, l ≠ 0 ∧
        ∀ r' ∈ Icc (-r) r, ∀ y, ‖(k (-2 * T + r')).1 y‖ ≤ ε * |l| ∧
          ∀ i, ‖(k (-2 * T + r')).2 i y - l • vectorField P π (A r') i y‖ ≤ ε * |l| := by
  have hb := rep_mem_criticalSet d p.1.1
  have hc := rep_mem_criticalSet d' c
  have hη : gaugeTransform e h (d.rep p.1.1) ∈ criticalSet P π ∧
      IsIrreducible e (gaugeTransform e h (d.rep p.1.1)) :=
    ⟨gaugeTransform_mem_criticalSet P π hA.1 hb,
      isIrreducible_gaugeTransform (isIrreducible_rep d p.1.1) hA.1⟩
  have hγ : gaugeTransform e' h (gaugeTransform e' k₁ (d'.rep c)) ∈ criticalSet P' π' ∧
      IsIrreducible e' (gaugeTransform e' h (gaugeTransform e' k₁ (d'.rep c))) :=
    ⟨gaugeTransform_mem_criticalSet P' π' hA.1 (gaugeTransform_mem_criticalSet P' π' hk.1 hc),
      isIrreducible_gaugeTransform (isIrreducible_gaugeTransform (isIrreducible_rep d' c) hk.1)
        hA.1⟩
  have ha := rep_mem_criticalSet d a
  have hai := isIrreducible_rep d a
  have := finite_irreducibleCriticalClass_of_isGeneric P π hπ.2
  have := finite_irreducibleCriticalClass_of_isGeneric P' π' hπ'.2
  obtain ⟨δ₀, hδ₀⟩ := exists_isShift P π fun A hA _ => hπ.2.1 A hA
  obtain ⟨δ₁, hδ₁⟩ := exists_isShift P' π' fun A hA _ => hπ'.2.1 A hA
  have hflow := homotopy_isFlowLine_gaugeTransform H hA.1 (isConnection_rep d p.1.1)
    (isConnection_gaugeTransform e' hk.1 (isConnection_rep d' c)) hk.2.1
  obtain ⟨B, hB, h0⟩ := exists_orderZeroInverse H hM hη hγ hδ₀ hδ₁ hreg hflow
    (kernel_gaugeTransform_eq_zero H hA.1 hk.2.1.1 hk.2.2)
  exact fun r ε hε => eventually_kernel_near_velocity_before H hA.2.1 hflow ha.1 hη.1.1 hγ.1.1
    (hπ.2.2 _ ha _ hη.1 _ hA.2.1) hA.2.2
    (injective_hessianEnd_of_isNondegenerate ha.1 hai (hπ.2.1 _ ha))
    (injective_hessianEnd_of_isNondegenerate hη.1.1 hη.2 (hπ.2.1 _ hη.1)) hB h0
    (fun T => exists_isFlowLine_pathForm (E T)) (hE.isNearPieces_before p hA).2 r hε

include hM hπ hπ' hreg in
/-- **The kernel at the points after concentrates** on the velocity of the trajectory. -/
theorem IsGluedHalfLine.kernel_near_velocity_after {f f' : Form M → ℝ}
    (hpot : IsFlowPotentialPair H f f') (p : brokenAfter H d d' a c) {A : ℝ → Form M}
    {h k₀ : M → ℍ[ℝ]} (hA : (A, h) ∈ indexOneTrajectories d' p.1.1 c)
    (hk : (p.1.2.1, k₀) ∈ H.indexZeroSolutions d d' a p.1.1)
    (hE : IsGluedHalfLine (fun T t => preglue (gaugeTransform e' k₀ (d'.rep p.1.1)) p.1.2.1
      (fun s => gaugeTransform e' k₀ (A s)) T (t - T)) δ T₁ ρ v E g) :
    ∀ r, ∀ ε > 0, ∀ᶠ T in atTop, ∀ k ∈ sections e, k ≠ 0 →
      H.linearizedOperator (pathForm (E T).1) k = 0 → ∃ l : ℝ, l ≠ 0 ∧
        ∀ r' ∈ Icc (-r) r, ∀ y, ‖(k (2 * T + r')).1 y‖ ≤ ε * |l| ∧
          ∀ i, ‖(k (2 * T + r')).2 i y -
            l • vectorField P' π' (gaugeTransform e' k₀ (A r')) i y‖ ≤ ε * |l| := by
  have hb := rep_mem_criticalSet d' p.1.1
  have hα := rep_mem_criticalSet d a
  have hhc := gaugeTransform_mem_criticalSet P' π' hA.1 (rep_mem_criticalSet d' c)
  have hη := gaugeTransform_mem_criticalSet P' π' hk.1 hb
  have hγ := gaugeTransform_mem_criticalSet P' π' hk.1 hhc
  have hηi := isIrreducible_gaugeTransform (isIrreducible_rep d' p.1.1) hk.1
  have hγi := isIrreducible_gaugeTransform
    (isIrreducible_gaugeTransform (isIrreducible_rep d' c) hA.1) hk.1
  have hflow := isFlowLine_gaugeTransform hk.1 hb.1 hhc.1 hA.2.1
  have hidx : HasIndexOne P' π' fun s => gaugeTransform e' k₀ (A s) := by
    refine (hpot.hasIndexOne_iff' _ hη hηi _ hγ hγi _ hflow).2 ?_
    rw [hpot.invariant' _ hk.1 _ hb.1, hpot.invariant' _ hk.1 _ hhc.1,
      perturbedChernSimons_gaugeTransform P' π' hb.1 hk.1,
      perturbedChernSimons_gaugeTransform P' π' hhc.1 hk.1]
    have h₁ := hpot.indexOneTrajectories_value' d' hA
    dsimp only at h₁
    linarith
  have := finite_irreducibleCriticalClass_of_isGeneric P π hπ.2
  have := finite_irreducibleCriticalClass_of_isGeneric P' π' hπ'.2
  obtain ⟨δ₀, hδ₀⟩ := exists_isShift P π fun A hA _ => hπ.2.1 A hA
  obtain ⟨δ₁, hδ₁⟩ := exists_isShift P' π' fun A hA _ => hπ'.2.1 A hA
  obtain ⟨B, hB, h0⟩ := exists_orderZeroInverse H hM ⟨hα, isIrreducible_rep d a⟩ ⟨hη, hηi⟩ hδ₀
    hδ₁ hreg hk.2.1 hk.2.2
  exact fun r ε hε => eventually_kernel_near_velocity_after H hk.2.1 hflow hα.1 hη.1 hγ.1
    (hπ'.2.2 _ hη _ hγ _ hflow) hidx
    (injective_hessianEnd_of_isNondegenerate hη.1 hηi (hπ'.2.1 _ hη))
    (injective_hessianEnd_of_isNondegenerate hγ.1 hγi (hπ'.2.1 _ hγ)) hB h0
    (fun T => exists_isFlowLine_pathForm (E T)) (hE.isNearPieces_after p hA hk).2 r hε

end FarTopology.InstantonClosed

end
