/-
Weighted corrections at a solution of index one as points of the moduli space.
-/
import Canon.InstantonFloer.Closed.Proofs.Gluing.ConstantEnd
import Canon.InstantonFloer.Closed.Proofs.Gluing.EndWeightExponent
import Canon.InstantonFloer.Closed.Proofs.Gluing.GluedCorrections
import Canon.InstantonFloer.Closed.Proofs.Gluing.SectionPoint
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.EndPathSpeed
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.NearIndexOne
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.PointMap
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.HomotopyNoBreaking

/-!
# Weighted corrections at a solution of index one

At a solution of interpolating data of index one the small paths of an order which, after a weight
growing at both ends, solve the equation with gauge fixing at the solution are fields of decaying
sections, and these give points of the moduli space, continuous in the path, with the solution
itself at zero and read to first order by the forms orthogonal to the orbit of the solution.

## Main definitions

* `FarTopology.InstantonClosed.IsWeightedCorrection`: the weighted equation at a piece.

## Main results

* `FarTopology.InstantonClosed.exists_endWeight`: weights of small slope growing at both ends.
* `FarTopology.InstantonClosed.exists_correctionLines`: small corrections are decaying sections
  with one line of kernel.
* `FarTopology.InstantonClosed.exists_correctionPoints`: the map to the moduli space.
-/

open Set Filter Topology UniformSpace InstantonFloer.Closed
open SpectralFlow (SolvableOperator)
open FarTopology.InstantonClosed.Cylinder
open scoped Manifold ContDiff Quaternion RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

/-- **The weights**: as flat as wished, not negative and growing linearly at both ends. -/
theorem exists_endWeight {ε : ℝ} (hε : 0 < ε) :
    ∃ (φ d : ℝ → ℝ) (δ : ℝ), 0 < δ ∧ (∀ t, HasDerivAt φ (d t) t) ∧ (∀ j, IsBddSmooth j d) ∧
      (∀ t, |d t| ≤ ε) ∧ (∀ t, 0 ≤ φ t) ∧ ∀ t, δ * |t| - δ ≤ φ t := by
  obtain ⟨C, hC⟩ := (isBddSmooth_deriv_weightExponent (-1) 1 0).exists_bound
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  set δ := ε / (C + 1)
  have hδ : 0 < δ := by positivity
  have hd : ∀ t, HasDerivAt (fun s => δ * weightExponent (-1) 1 s)
      (δ * deriv (weightExponent (-1) 1) t) t := fun t =>
    (((contDiff_weightExponent (-1) 1).differentiable (by simp)) t).hasDerivAt.const_mul δ
  have hlow : ∀ t, 0 ≤ weightExponent (-1) 1 t ∧ |t| - 1 ≤ weightExponent (-1) 1 t := fun t => by
    obtain ⟨h1, h2, -⟩ := weightExponent_zero_one_bounds t
    obtain ⟨h3, h4, -⟩ := weightExponent_zero_one_bounds (-t)
    rw [← weightExponent_neg_one_zero] at h3 h4
    have h := weightExponent_add (-1) 0 0 1 t
    simp only [add_zero, zero_add] at h
    rcases abs_choice t with ht | ht <;> rw [ht] <;> constructor <;> linarith
  refine ⟨_, _, δ, hδ, hd,
    fun j => (isBddSmooth_deriv_weightExponent (-1) 1 j).map (δ • ContinuousLinearMap.id ℝ ℝ),
    fun t => ?_, fun t => mul_nonneg hδ.le (hlow t).1, fun t => ?_⟩
  · rw [abs_mul, abs_of_pos hδ]
    refine (mul_le_mul_of_nonneg_left ((hC t).trans (le_add_of_nonneg_right zero_le_one))
      hδ.le).trans_eq ?_
    exact div_mul_cancel₀ ε (by positivity)
  · nlinarith [(hlow t).2]

/-- A reading with an error of second order is a reading with as small a slope as wished. -/
theorem exists_radius_reading {E : Type*} [NormedAddCommGroup E] {W : Set E} {N : E → E → ℝ}
    {C ρ' ρ₀ : ℝ} (hρ' : 0 < ρ') (hρ₀ : 0 < ρ₀) {Sol : E → Prop}
    (hW : ∀ w, ‖w‖ ≤ ρ₀ → Sol w → w ∈ W)
    (h : ∀ w ∈ W, ∀ w' ∈ W, ‖w‖ ≤ ρ' → ‖w'‖ ≤ ρ' → N w w' ≤ C * max ‖w‖ ‖w'‖ * ‖w - w'‖)
    {η : ℝ} (hη : 0 < η) :
    ∃ ρ > 0, ∀ w w', ‖w‖ ≤ ρ → ‖w'‖ ≤ ρ → Sol w → Sol w' → N w w' ≤ η * ‖w - w'‖ := by
  refine ⟨min (min ρ₀ ρ') (η / (|C| + 1)), lt_min (lt_min hρ₀ hρ') (by positivity),
    fun w w' hw hw' hs hs' => ?_⟩
  simp only [le_min_iff] at hw hw'
  refine (h w (hW w hw.1.1 hs) w' (hW w' hw'.1.1 hs') hw.1.2 hw'.1.2).trans
    (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  refine (mul_le_mul_of_nonneg_right (le_abs_self C) (le_max_of_le_left (norm_nonneg _))).trans
    ((mul_le_mul_of_nonneg_left (max_le hw.2 hw'.2) (abs_nonneg _)).trans ?_)
  rw [mul_div_assoc', div_le_iff₀ (by positivity)]
  nlinarith [hη.le, abs_nonneg C]

section Equation

variable {S X : Type*} [AddCommGroup S] [Module ℝ S] [NormedAddCommGroup X]
  [InnerProductSpace ℝ X] (i : S →ₗ[ℝ] X) (A : ℝ → S →ₗ[ℝ] X)

/-- The weighted path `w` solves, beside the piece `p`, the forced equation with the brackets. -/
def IsWeightedCorrection (G : ℝ → X → X) (E : ℝ → X →L[ℝ] X) (g p : ℝ → X) (φ : ℝ → ℝ)
    (w : ℝ → X) : Prop :=
  IsWeakPath i A 0
    (fun t => g t - G t (p t + Real.exp (-φ t) • w t) - E t (Real.exp (-φ t) • w t))
    fun t => p t + Real.exp (-φ t) • w t

end Equation

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}
  {P : PerturbationFamily e} {π : P.Element} {P' : PerturbationFamily e'} {π' : P'.Element}

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] [ConnectedSpace M] in
/-- The transform to the temporal gauge of the zero section is the path itself. -/
theorem gaugeTransform_of_zero_section {F : ℝ → OrientedFrame o} {A : ℝ → Form M}
    {v : PairPath M} (hv : ∀ t y, (v t).1 y = 0 ∧ ∀ i, (v t).2 i y = 0) {u : ℝ → M → ℍ[ℝ]}
    (hud : ∀ t y, HasDerivAt (fun s => u s y) (-(v t).1 y * u t y) t)
    (hlim : ∀ y, Tendsto (fun t => u t y) atBot (𝓝 1)) (t : ℝ) (y : M) (i : Fin 3) :
    gaugeTransform (F t) (u t) (A t + (v t).2) i y = A t i y := by
  have hu1 : ∀ z, u t z = 1 := fun z => by
    have hc : ∀ s, u s z = u t z := fun s => is_const_of_deriv_eq_zero
      (fun r => (hud r z).differentiableAt)
      (fun r => by rw [(hud r z).deriv, (hv r z).1]; simp) s t
    exact tendsto_nhds_unique ((tendsto_congr hc).2 tendsto_const_nhds) (hlim z)
  rw [show u t = (1 : M → ℍ[ℝ]) from funext hu1, gaugeTransform_one_apply, Pi.add_apply,
    Pi.add_apply, (hv t y).2 i, add_zero]

variable (H : Homotopy P π P' π')

omit [ConnectedSpace M] in
/-- **Points from corrections**, for corrections indexed by a normed group: the point map, with
the path itself at zero and readings of as small a slope as wished. -/
theorem exists_correctionPoints {X : Type*} [NormedAddCommGroup X] {D : OrientationData P π}
    {D' : OrientationData P' π'} {a : IrreducibleCriticalClass P π}
    {c : IrreducibleCriticalClass P' π'} {g₀ : M → ℍ[ℝ]} (hg₀ : g₀ ∈ gaugeGroup M)
    {A : ℝ → Form M} (hone : IsIndexOneSolution H (D.rep a) (gaugeTransform e' g₀ (D'.rep c)) A)
    (x : moduliSpace H D D' a c) (hx : pathForm x.1 = A) {Sol : X → Prop} (h0 : Sol 0)
    (v : X → PairPath M) {C δ ρ₀ Ha : ℝ} (hC : 0 ≤ C) (hδ : 0 < δ) (hρ₀ : 0 < ρ₀)
    (hHa : ∀ t i y, ‖A t i y‖ ≤ Ha)
    (hv : ∀ w, Sol w → v w ∈ sections e ∧
      (∀ t i x, deriv (fun s => A s i x) t - pathField e H.frame H.baseGradient t (A t) i x +
        (H.linearizedOperator A (v w) t).2 i x -
          (pathRemainder e H.frame H.baseGradient t (A t) (v w t)).2 i x = 0) ∧
      (∀ t x, ‖(v w t).1 x‖ ≤ C * ‖w‖ * Real.exp (-δ * |t|) ∧
        ∀ i, ‖e.deriv i (v w t).1 x‖ ≤ C * ‖w‖ * Real.exp (-δ * |t|) ∧
          ‖(v w t).2 i x‖ ≤ C * ‖w‖) ∧
      (‖w‖ ≤ ρ₀ → ∃ k ∈ sections e, k ≠ 0 ∧
        H.linearizedOperator (fun t => A t + (v w t).2) k + timeBracket (fun t => (v w t).1) k = 0 ∧
        ∀ l ∈ sections e, H.linearizedOperator (fun t => A t + (v w t).2) l +
          timeBracket (fun t => (v w t).1) l = 0 → ∃ r : ℝ, l = r • k))
    (hdiff : ∀ w w', Sol w → Sol w' → ∀ t x,
      ‖(v w t).1 x - (v w' t).1 x‖ ≤ C * ‖w - w'‖ * Real.exp (-δ * |t|) ∧
      ∀ i, ‖e.deriv i (v w t).1 x - e.deriv i (v w' t).1 x‖ ≤
          C * ‖w - w'‖ * Real.exp (-δ * |t|) ∧
        ‖(v w t).2 i x - (v w' t).2 i x‖ ≤ C * ‖w - w'‖) :
    ∃ Θ : X → moduliSpace H D D' a c,
      (∀ w, ‖w‖ ≤ ρ₀ → Sol w → ∃ u : ℝ → M → ℍ[ℝ], IsSmoothFamily u ∧
        (∀ t, u t ∈ gaugeGroup M) ∧
        (∀ t y, HasDerivAt (fun s => u s y) (-(v w t).1 y * u t y) t) ∧
        (∀ y, Tendsto (fun t => u t y) atBot (𝓝 1)) ∧
        ∀ t y i, (Θ w).1 (t, y) i =
          gaugeTransform (H.frame t) (u t) (A t + (v w t).2) i y) ∧
      ContinuousOn Θ {w | ‖w‖ ≤ ρ₀ ∧ Sol w} ∧ Θ 0 = x ∧
      ∀ t (h : Form M), IsConnection h →
        (∀ ψ : M → ℍ[ℝ], ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ψ →
          l2Inner e (fun i y => covDeriv (H.frame t) (A t) ψ i y) h = 0) →
        ∀ η > 0, ∃ ρ > 0, ∀ w w', ‖w‖ ≤ ρ → ‖w'‖ ≤ ρ → Sol w → Sol w' →
          |l2Inner e (pathForm (Θ w).1 t) h - l2Inner e (pathForm (Θ w').1 t) h -
              l2Inner e ((v w t).2 - (v w' t).2) h| ≤ η * ‖w - w'‖ := by
  have hflow := hone.1
  obtain ⟨Θ, hΘform, -, hΘc, hread⟩ := exists_pointMap H x (isConnection_rep D a)
    (isConnection_rep D' c) hg₀ hflow.1 hflow.2.1 hflow.2.2.2.1 hflow.2.2.2.2 hHa
    (W := {w | ‖w‖ ≤ ρ₀ ∧ Sol w}) v hδ hC (fun w hw => (hv w hw.2).1)
    (fun w hw => (hv w hw.2).2.1) (fun w hw => (hv w hw.2).2.2.2 hw.1)
    (fun w hw => (hv w hw.2).2.2.1) fun w hw w' hw' => hdiff w w' hw.2 hw'.2
  refine ⟨Θ, fun w hw hw' => hΘform w ⟨hw, hw'⟩, hΘc, ?_, fun t h hh horth η hη => ?_⟩
  · obtain ⟨u, -, -, hud, hlim, hform⟩ := hΘform 0 ⟨by simpa using hρ₀.le, h0⟩
    refine Subtype.ext (ContinuousMap.ext fun q => funext fun i => ?_)
    obtain ⟨t, y⟩ := q
    rw [hform, gaugeTransform_of_zero_section (fun r z => ⟨norm_le_zero_iff.1 (by
      simpa using ((hv 0 h0).2.2.1 r z).1), fun i => norm_le_zero_iff.1 (by
        simpa using (((hv 0 h0).2.2.1 r z).2 i).2)⟩) hud hlim, ← hx]
    rfl
  · obtain ⟨C', ρ', hρ', hC'⟩ := hread t h hh horth
    exact exists_radius_reading hρ' hρ₀ (Sol := Sol) (W := {w | ‖w‖ ≤ ρ₀ ∧ Sol w})
      (fun w hw hs => ⟨hw, hs⟩) hC' hη

variable {Φ : ℕ → ℝ × Completion (PairFields e) → Completion (PairFields e)}
  {Λ : ℕ → ℝ → Completion (PairFields e) →L[ℝ]
    Completion (PairFields e) →L[ℝ] Completion (PairFields e)}
  (hΦc : ∀ k, 2 ≤ k → ContDiff ℝ ∞ (Φ k))
  (hΦb : ∀ k, 2 ≤ k → ∀ (l : ℕ) (r : ℝ), ∃ C, ∀ z : ℝ × Completion (PairFields e), ‖z.2‖ ≤ r →
    ‖iteratedFDeriv ℝ l (Φ k) z‖ ≤ C)
  (hΦ : ∀ k, 2 ≤ k → ∀ t u,
    Φ k (t, (solvableOperator_extendedHessianEnd isConnection_trivial).embed k u) =
      (solvableOperator_extendedHessianEnd isConnection_trivial).embed k
        (movingTerm e H.frame H.smooth_frame (fun s _ hb => isConnection_baseGradient H s hb) t u))
  (hΦR : ∀ k, 2 ≤ k → ∀ t x,
    (solvableOperator_extendedHessianEnd isConnection_trivial).inclusion (Φ (k + 1) (t, x)) =
      Φ k (t, (solvableOperator_extendedHessianEnd isConnection_trivial).inclusion x))
  (hΛs : ∀ k, 2 ≤ k → ∀ j, IsBddSmooth j (Λ k))
  (hΛ : ∀ k, 2 ≤ k → ∀ t u v,
    Λ k t ((solvableOperator_extendedHessianEnd isConnection_trivial).embed k u)
        ((solvableOperator_extendedHessianEnd isConnection_trivial).embed k v) =
      (solvableOperator_extendedHessianEnd isConnection_trivial).embed k
        (mulField _ (contMDiff_slice (isSmoothFamily_multipliers H.frame H.smooth_frame).2.1 t)
          (bracketMap u v - formPart (bracketMap u v))))
  (hΛR : ∀ k, 2 ≤ k → ∀ t x y,
    (solvableOperator_extendedHessianEnd isConnection_trivial).inclusion (Λ (k + 1) t x y) =
      Λ k t ((solvableOperator_extendedHessianEnd isConnection_trivial).inclusion x)
        ((solvableOperator_extendedHessianEnd isConnection_trivial).inclusion y))
  {n : ℕ} (hn : 3 ≤ n) {φ d : ℝ → ℝ} {δ c₀ : ℝ} (hφ : ∀ t, HasDerivAt φ (d t) t)
  (hd : ∀ j, IsBddSmooth j d) (hδ : 0 < δ) (hφδ : ∀ t, δ * |t| - c₀ ≤ φ t)
  {A : ℝ → Form M} (hA : ∀ t, IsConnection (A t))
  {g : ℝ → Completion (PairFields e)} {p : ℝ →ᵇ Completion (PairFields e)}
  (hg : ∀ t, g t = (solvableOperator_extendedHessianEnd isConnection_trivial).embed n
    (formPart (frameHessian e (H.frame t)
        (frameFields e (H.frame t) (formField (H.frame t) (A t) (hA t)))) -
      frameHessian e (H.frame t)
        (frameFields e (H.frame t) (formField (H.frame t) (A t) (hA t)))))
  (hp : ∀ t, p t = (solvableOperator_extendedHessianEnd isConnection_trivial).embed n
    (frameFields e (H.frame t) (formField (H.frame t) (A t) (hA t))))

include hΦ hn hg hp in
omit [ConnectedSpace M] in
/-- The fields of a solution solve the forced equation, so zero is a correction. -/
theorem isWeightedCorrection_zero {α β : Form M} (hflow : H.IsFlowLine α β A) :
    IsWeakPath toCompletion (movingOrderHessian e H.frame n) 0
        (fun t => g t - -Φ n (t, p t)) p ∧
      IsWeightedCorrection toCompletion (movingOrderHessian e H.frame n) (fun t x => -Φ n (t, x))
        (fun t => -Λ n t (p t)) g p φ (0 : ℝ →ᵇ Completion (PairFields e)) := by
  have h : IsWeakPath toCompletion (movingOrderHessian e H.frame n) 0
      (fun t => g t - -Φ n (t, p t)) p := by
    have hw := isWeakPath_movingPiece H.smooth_frame
      (fun s _ hb => isConnection_baseGradient H s hb) hA hflow.2.1
      (fun t a x => hflow.2.2.1 t a x) n (Φ := fun t x => Φ n (t, x)) (hΦ n (by omega))
    simp only [← hg, ← hp] at hw
    exact hw
  refine ⟨h, ?_⟩
  simpa [IsWeightedCorrection] using h

include hΦc hΦb hΦ hΦR hΛs hΛ hΛR hn hφ hd hδ hφδ hg hp in
/-- **The sections of the weighted corrections.** -/
theorem exists_weightedSections {α β : Form M} (hflow : H.IsFlowLine α β A) (hα : IsConnection α)
    (hβ : IsConnection β) :
    ∃ v : (ℝ →ᵇ Completion (PairFields e)) → smoothPaths M,
      ∀ w : ℝ →ᵇ Completion (PairFields e),
      IsWeightedCorrection toCompletion (movingOrderHessian e H.frame n) (fun t x => -Φ n (t, x))
        (fun t => -Λ n t (p t)) g p φ w →
      (v w : PairPath M) ∈ sections e ∧
      (∀ t, (solvableOperator_extendedHessianEnd isConnection_trivial).embed n
        (movingField H (v w) t) = Real.exp (-φ t) • w t) ∧
      ∀ t a x, deriv (fun s => A s a x) t - pathField e H.frame H.baseGradient t (A t) a x +
        (H.linearizedOperator A (v w : PairPath M) t).2 a x -
          (pathRemainder e H.frame H.baseGradient t (A t) ((v w : PairPath M) t)).2 a x = 0 := by
  have hφc : Continuous φ := continuous_iff_continuousAt.2 fun t => (hφ t).continuousAt
  have key : ∀ w : ℝ →ᵇ Completion (PairFields e), ∃ u : smoothPaths M,
      IsWeightedCorrection toCompletion (movingOrderHessian e H.frame n) (fun t x => -Φ n (t, x))
        (fun t => -Λ n t (p t)) g p φ w →
      (u : PairPath M) ∈ sections e ∧
      (∀ t, (solvableOperator_extendedHessianEnd isConnection_trivial).embed n
        (movingField H u t) = Real.exp (-φ t) • w t) ∧
      ∀ t a x, deriv (fun s => A s a x) t - pathField e H.frame H.baseGradient t (A t) a x +
        (H.linearizedOperator A (u : PairPath M) t).2 a x -
          (pathRemainder e H.frame H.baseGradient t (A t) ((u : PairPath M) t)).2 a x = 0 := by
    intro w
    by_cases hw : IsWeightedCorrection toCompletion (movingOrderHessian e H.frame n)
      (fun t x => -Φ n (t, x)) (fun t => -Λ n t (p t)) g p φ w
    swap
    · exact ⟨0, fun h => absurd h hw⟩
    let q : ℝ →ᵇ Completion (PairFields e) := BoundedContinuousFunction.ofNormedAddCommGroup
      (fun t => Real.exp (-φ t) • w t) ((Real.continuous_exp.comp hφc.neg).smul w.continuous)
      (Real.exp c₀ * ‖w‖) fun t => by
        rw [norm_smul, Real.norm_eq_abs, Real.abs_exp]
        exact mul_le_mul (Real.exp_le_exp.2 (by linarith [hφδ t, mul_nonneg hδ.le (abs_nonneg t)]))
          (w.norm_coe_le_norm t) (norm_nonneg _) (Real.exp_pos _).le
    obtain ⟨u, hus, huv, hue⟩ := exists_correctionSection H.smooth_frame
      (fun s _ hb => isConnection_baseGradient H s hb) (R := 1)
      (fun t ht => H.frame_left t (by linarith)) H.frame_right hΦc hΦb hΦ hΦR hΛs hΛ hΛR
      (⟨hflow.1, hflow.2.1, hflow.2.2.2.1, hflow.2.2.2.2⟩ : IsEndPath e α β A) hα hβ (r := 0)
      (fun t _ a x => hflow.2.2.1 t a x) hn hφ hd hδ hφδ (u₀ := p + q) (Pn := p) (gn := g)
      (v := fun t => Real.exp (-φ t) • w t) hp hg (fun t => rfl)
      ⟨‖w‖, fun t => by
        rw [norm_smul, Real.norm_eq_abs, Real.abs_exp, ← mul_assoc, ← Real.exp_add,
          add_neg_cancel, Real.exp_zero, one_mul]
        exact w.norm_coe_le_norm t⟩ hw
    exact ⟨u, fun _ => ⟨hus, huv, hue⟩⟩
  choose v hv using key
  exact ⟨v, hv⟩

include hΦc hΦb hΦ hΦR hΛs hΛ hΛR hn hφ hd hδ hφδ hg hp in
/-- **The lines of the corrections**: small corrections are sections of the size of the weighted
path, Lipschitz in it, with one line of kernel. -/
theorem exists_correctionLines {D : OrientationData P π} {D' : OrientationData P' π'}
    {a : IrreducibleCriticalClass P π} {c : IrreducibleCriticalClass P' π'} {f f' : Form M → ℝ}
    {g₀ : M → ℍ[ℝ]} (hg₀ : g₀ ∈ gaugeGroup M)
    (hindex : ∀ g ∈ gaugeGroup M, ∀ w,
      H.IsFlowLine (D.rep a) (gaugeTransform e' g (D'.rep c)) w →
        (IsIndexOneSolution H (D.rep a) (gaugeTransform e' g (D'.rep c)) w ↔
          f (D.rep a) - f' (D'.rep c) + 8 * (perturbedChernSimons P π (D.rep a) -
            perturbedChernSimons P' π' (gaugeTransform e' g (D'.rep c))) = 1))
    (hone : IsIndexOneSolution H (D.rep a) (gaugeTransform e' g₀ (D'.rep c)) A) :
    ∃ (v : (ℝ →ᵇ Completion (PairFields e)) → smoothPaths M) (C ρ₀ Ha : ℝ),
      0 ≤ C ∧ 0 < ρ₀ ∧ (∀ t i y, ‖A t i y‖ ≤ Ha) ∧
      (∀ w : ℝ →ᵇ Completion (PairFields e), IsWeightedCorrection toCompletion
          (movingOrderHessian e H.frame n) (fun t x => -Φ n (t, x)) (fun t => -Λ n t (p t))
          g p φ w →
        (v w : PairPath M) ∈ sections e ∧
        (∀ t, (solvableOperator_extendedHessianEnd isConnection_trivial).embed n
          (movingField H (v w) t) = Real.exp (-φ t) • w t) ∧
        (∀ t a x, deriv (fun s => A s a x) t - pathField e H.frame H.baseGradient t (A t) a x +
          (H.linearizedOperator A (v w : PairPath M) t).2 a x -
            (pathRemainder e H.frame H.baseGradient t (A t) ((v w : PairPath M) t)).2 a x = 0) ∧
        (∀ t x, ‖((v w : PairPath M) t).1 x‖ ≤ C * ‖w‖ * Real.exp (-δ * |t|) ∧
          ∀ i, ‖e.deriv i ((v w : PairPath M) t).1 x‖ ≤ C * ‖w‖ * Real.exp (-δ * |t|) ∧
            ‖((v w : PairPath M) t).2 i x‖ ≤ C * ‖w‖) ∧
        (‖w‖ ≤ ρ₀ → ∃ k ∈ sections e, k ≠ 0 ∧
          H.linearizedOperator (fun t => A t + ((v w : PairPath M) t).2) k +
              timeBracket (fun t => ((v w : PairPath M) t).1) k = 0 ∧
          ∀ l ∈ sections e, H.linearizedOperator (fun t => A t + ((v w : PairPath M) t).2) l +
            timeBracket (fun t => ((v w : PairPath M) t).1) l = 0 → ∃ r : ℝ, l = r • k)) ∧
      ∀ w w' : ℝ →ᵇ Completion (PairFields e),
        IsWeightedCorrection toCompletion (movingOrderHessian e H.frame n)
          (fun t x => -Φ n (t, x)) (fun t => -Λ n t (p t)) g p φ w →
        IsWeightedCorrection toCompletion (movingOrderHessian e H.frame n)
          (fun t x => -Φ n (t, x)) (fun t => -Λ n t (p t)) g p φ w' →
        ∀ t x, ‖((v w : PairPath M) t).1 x - ((v w' : PairPath M) t).1 x‖ ≤
            C * ‖w - w'‖ * Real.exp (-δ * |t|) ∧
          ∀ i, ‖e.deriv i ((v w : PairPath M) t).1 x - e.deriv i ((v w' : PairPath M) t).1 x‖ ≤
              C * ‖w - w'‖ * Real.exp (-δ * |t|) ∧
            ‖((v w : PairPath M) t).2 i x - ((v w' : PairPath M) t).2 i x‖ ≤ C * ‖w - w'‖ := by
  have hflow := hone.1
  have hα := isConnection_rep D a
  have hβ := isConnection_gaugeTransform e' hg₀ (isConnection_rep D' c)
  obtain ⟨v, hv⟩ := exists_weightedSections H hΦc hΦb hΦ hΦR hΛs hΛ hΛR hn hφ hd hδ hφδ hA hg hp
    hflow hα hβ
  obtain ⟨C, hC, hb⟩ := exists_norm_le_weighted_movingField H hn hδ.le hφδ
  obtain ⟨Ha, -, hHa⟩ := exists_bound_isEndPath
    (⟨hflow.1, hflow.2.1, hflow.2.2.2.1, hflow.2.2.2.2⟩ :
      IsEndPath e (D.rep a) (gaugeTransform e' g₀ (D'.rep c)) A) hα hβ
  obtain ⟨ρk, hρk, hker⟩ := exists_radius_kernelLine H hindex hα (rep_mem_criticalSet D' c) hg₀
    ((hindex g₀ hg₀ A hflow).1 hone) hδ Ha
  refine ⟨v, C, ρk / (C + 1), Ha, hC, by positivity, fun t i y => (hHa t i y).1, fun w hw => ?_,
    fun w w' hw hw' t x => ?_⟩
  · obtain ⟨hs, hm, he⟩ := hv w hw
    have hsize : ∀ t x, ‖((v w : PairPath M) t).1 x‖ ≤ C * ‖w‖ * Real.exp (-δ * |t|) ∧
        ∀ i, ‖e.deriv i ((v w : PairPath M) t).1 x‖ ≤ C * ‖w‖ * Real.exp (-δ * |t|) ∧
          ‖((v w : PairPath M) t).2 i x‖ ≤ C * ‖w‖ := fun t x =>
      ⟨(hb (v w) (v w) w w hm hm t x).1.1,
        fun i => ⟨((hb (v w) (v w) w w hm hm t x).1.2 i).1,
          ((hb (v w) (v w) w w hm hm t x).1.2 i).2.1⟩⟩
    refine ⟨hs, hm, he, hsize, fun hρ => hker A hflow.1 hflow.2.1 hflow.2.2.2.1 hflow.2.2.2.2
      (fun t i y => (hHa t i y).1) _ hs (C * ‖w‖) ((mul_le_mul_of_nonneg_left hρ hC).trans ?_)
      hsize he⟩
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith [hρk.le]
  · have h := (hb (v w) (v w') w w' (hv w hw).2.1 (hv w' hw').2.1 t x).2
    exact ⟨h.1, fun i => ⟨(h.2 i).1, (h.2 i).2.1⟩⟩

end FarTopology.InstantonClosed

end
