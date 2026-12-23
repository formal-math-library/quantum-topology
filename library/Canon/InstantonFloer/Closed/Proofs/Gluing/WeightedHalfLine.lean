/-
The bounds of glued corrections along a half-line of lengths.
-/
import Canon.InstantonFloer.Closed.Proofs.Gluing.SectionPoint
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.EndPoints

/-!
# Glued corrections along a half-line

A glued correction at the length `T` is a path with the weight which grows towards `-∞` and,
from the time `2 T`, towards `+∞` (before the solution: towards `+∞` and, from `-2 T`, towards
`-∞`), times a path of the model of size and Lipschitz constant in
`T` at most a multiple of `exp (-μ T)`.  If twice the slope of the weights is below `μ`, its
function with the first derivatives in the weighted supremum and its form in the supremum are
small and slowly moving for large `T`; so spliced paths corrected by it move at a bounded speed.

* `FarTopology.InstantonClosed.exists_weightedHalfLine_bounds_of_sign`: the bounds along frames.
* `FarTopology.InstantonClosed.exists_weightedHalfLine_bounds`,
  `FarTopology.InstantonClosed.exists_weightedHalfLine_bounds_before`: the bounds.
* `FarTopology.InstantonClosed.exists_weightedHalfLine_decay`: the decay of their forms.
* `FarTopology.InstantonClosed.exists_halfLine_speed`: the speed of the corrected paths.
-/

open scoped Manifold ContDiff Quaternion Topology BoundedContinuousFunction
open Set Filter UniformSpace InstantonFloer.Closed FarTopology.InstantonClosed.Cylinder
open SpectralFlow (SolvableOperator)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}

/-- **Corrected paths move at a bounded speed.**  Paths `A T` of bounded size and speed in `T`
corrected by pairs which are at most `ρ` and move at most at the speed `ρ` give the local bounds
of `exists_temporalHalfLine`. -/
theorem exists_halfLine_speed {δ T₁ L₀ : ℝ} {ρ : ℝ → ℝ} {A : ℝ → ℝ → Form M}
    {v : ℝ → PairPath M} (hδ : 0 ≤ δ) (hρ : ∃ K, ∀ T, T₁ ≤ T → ρ T ≤ K)
    (hA : ∀ T T', T₁ ≤ T → T₁ ≤ T' → ∀ t i x,
      ‖A T t i x‖ ≤ L₀ ∧ ‖A T t i x - A T' t i x‖ ≤ L₀ * |T - T'|)
    (hv : ∀ T, T₁ ≤ T → ∀ t x, ‖(v T t).1 x‖ ≤ ρ T * Real.exp (-δ * |t|) ∧
      ∀ i, ‖e.deriv i (v T t).1 x‖ ≤ ρ T * Real.exp (-δ * |t|) ∧ ‖(v T t).2 i x‖ ≤ ρ T)
    (hd : ∀ T, T₁ ≤ T → ∀ T' ∈ Icc T (T + 1), ∀ t x,
      ‖(v T t).1 x - (v T' t).1 x‖ ≤ ρ T * |T - T'| * Real.exp (-δ * |t|) ∧
      ∀ i, ‖e.deriv i (v T t).1 x - e.deriv i (v T' t).1 x‖ ≤
          ρ T * |T - T'| * Real.exp (-δ * |t|) ∧
        ‖(v T t).2 i x - (v T' t).2 i x‖ ≤ ρ T * |T - T'|)
    {T₂ : ℝ} (hT₂ : T₁ ≤ T₂) : ∃ L, 0 ≤ L ∧ ∀ᶠ T in 𝓝[Ici T₁] T₂, ∀ t x,
      ‖(v T t).1 x - (v T₂ t).1 x‖ ≤ L * |T - T₂| * Real.exp (-δ * |t|) ∧
      ∀ i, ‖e.deriv i (v T t).1 x‖ ≤ L * Real.exp (-δ * |t|) ∧
        ‖e.deriv i (v T t).1 x - e.deriv i (v T₂ t).1 x‖ ≤
          L * |T - T₂| * Real.exp (-δ * |t|) ∧
        ‖(A T₂ t + (v T₂ t).2) i x‖ ≤ L ∧
        ‖(A T t + (v T t).2) i x - (A T₂ t + (v T₂ t).2) i x‖ ≤ L * |T - T₂| := by
  obtain ⟨K, hK⟩ := hρ
  refine ⟨|L₀| + |K|, by positivity, ?_⟩
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Metric.closedBall_mem_nhds T₂ one_pos)] with T hT hT' t x
  rw [Metric.mem_closedBall, Real.dist_eq] at hT'
  have hle : ∀ S, T₁ ≤ S → ρ S ≤ |L₀| + |K| := fun S hS =>
    ((hK S hS).trans (le_abs_self K)).trans (le_add_of_nonneg_left (abs_nonneg L₀))
  have hexp : Real.exp (-δ * |t|) ≤ 1 :=
    Real.exp_le_one_iff.2 (by nlinarith [mul_nonneg hδ (abs_nonneg t)])
  -- the bounds from the smaller length
  have hdiff : ‖(v T t).1 x - (v T₂ t).1 x‖ ≤ (|L₀| + |K|) * |T - T₂| * Real.exp (-δ * |t|) ∧
      ∀ i, ‖e.deriv i (v T t).1 x - e.deriv i (v T₂ t).1 x‖ ≤
          (|L₀| + |K|) * |T - T₂| * Real.exp (-δ * |t|) ∧
        ‖(v T t).2 i x - (v T₂ t).2 i x‖ ≤ |K| * |T - T₂| := by
    obtain ⟨S, hS, h1, h2⟩ : ∃ S, T₁ ≤ S ∧
        ‖(v T t).1 x - (v T₂ t).1 x‖ ≤ ρ S * |T - T₂| * Real.exp (-δ * |t|) ∧
        ∀ i, ‖e.deriv i (v T t).1 x - e.deriv i (v T₂ t).1 x‖ ≤
            ρ S * |T - T₂| * Real.exp (-δ * |t|) ∧
          ‖(v T t).2 i x - (v T₂ t).2 i x‖ ≤ ρ S * |T - T₂| := by
      rcases le_total T T₂ with h | h
      · obtain ⟨h1, h2⟩ := hd T hT T₂ ⟨h, by linarith [(abs_le.1 hT').1]⟩ t x
        exact ⟨T, hT, h1, h2⟩
      · obtain ⟨h1, h2⟩ := hd T₂ hT₂ T ⟨h, by linarith [(abs_le.1 hT').2]⟩ t x
        refine ⟨T₂, hT₂, ?_, fun i => ⟨?_, ?_⟩⟩ <;> rw [norm_sub_rev, abs_sub_comm]
        exacts [h1, (h2 i).1, (h2 i).2]
    have hm : ρ S * |T - T₂| * Real.exp (-δ * |t|) ≤
        (|L₀| + |K|) * |T - T₂| * Real.exp (-δ * |t|) := by gcongr; exact hle S hS
    exact ⟨h1.trans hm, fun i => ⟨(h2 i).1.trans hm, (h2 i).2.trans
      (mul_le_mul_of_nonneg_right ((hK S hS).trans (le_abs_self K)) (abs_nonneg _))⟩⟩
  refine ⟨hdiff.1, fun i => ⟨((hv T hT t x).2 i).1.trans
    (mul_le_mul_of_nonneg_right (hle T hT) (Real.exp_pos _).le), (hdiff.2 i).1, ?_, ?_⟩⟩
  · exact (norm_add_le _ _).trans (add_le_add (((hA T₂ T₂ hT₂ hT₂ t i x).1).trans (le_abs_self _))
      (((hv T₂ hT₂ t x).2 i).2.trans ((hK T₂ hT₂).trans (le_abs_self K))))
  · rw [Pi.add_apply, Pi.add_apply, Pi.add_apply, Pi.add_apply, add_sub_add_comm, add_mul]
    exact (norm_add_le _ _).trans (add_le_add (((hA T T₂ hT hT₂ t i x).2).trans
      (mul_le_mul_of_nonneg_right (le_abs_self _) (abs_nonneg _))) (hdiff.2 i).2)

variable [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] [ConnectedSpace M]
  {e' : OrientedFrame o} {P : PerturbationFamily e} {π : P.Element}
  {P' : PerturbationFamily e'} {π' : P'.Element} (H : Homotopy P π P' π')

/-- **The bounds of glued corrections along frames resting at both ends**, for weights read in the
direction `σ`.  The bound `ρ` depends on the weights and the constants alone and tends to zero. -/
theorem exists_weightedHalfLine_bounds_of_sign {F : ℝ → OrientedFrame o}
    (hF : ∀ a b, IsSmoothFamily fun t x => e.transition (F t) x a b) {R₀ : ℝ}
    (hFl : ∀ t, t ≤ -R₀ → F t = F (-R₀)) (hFr : ∀ t, R₀ ≤ t → F t = F R₀)
    {σ : ℝ} (hσ : |σ| = 1) {n : ℕ} (hn : 3 ≤ n)
    {φ₀ φ₁ d₁ : ℝ → ℝ}
    {δ C₀ D μ C' : ℝ} (hδ : 0 ≤ δ) (hμ : 2 * δ < μ)
    (h₀ : ∀ s, 0 ≤ φ₀ s ∧ -δ * s - C₀ ≤ φ₀ s) (h₁ : ∀ s, 0 ≤ φ₁ s ∧ δ * s - C₀ ≤ φ₁ s)
    (hd : ∀ s, HasDerivAt φ₁ (d₁ s) s ∧ |d₁ s| ≤ D) :
    ∃ ρ : ℝ → ℝ, Tendsto ρ atTop (𝓝 0) ∧ Antitone ρ ∧
      ∀ (T₀ : ℝ) (u : ℝ → smoothPaths M) (w : ℝ → ℝ →ᵇ Completion (PairFields e)), 0 ≤ T₀ →
      (∀ T, T₀ ≤ T → ∀ t, (solvableOperator_extendedHessianEnd isConnection_trivial).embed n
        (pathPairFields e F (u T) t) = Real.exp (-(φ₀ (σ * t) + φ₁ (σ * t - 2 * T))) • w T t) →
      (∀ T, T₀ ≤ T → ‖w T‖ ≤ C' * Real.exp (-μ * T)) →
      (∀ T T', T₀ ≤ T → T ≤ T' → ‖w T - w T'‖ ≤ C' * Real.exp (-μ * T) * |T - T'|) →
      ∀ T, T₀ ≤ T → (∀ t x,
          ‖((u T : PairPath M) t).1 x‖ ≤ ρ T * Real.exp (-δ * |t|) ∧
          ∀ i, ‖e.deriv i ((u T : PairPath M) t).1 x‖ ≤ ρ T * Real.exp (-δ * |t|) ∧
            ‖((u T : PairPath M) t).2 i x‖ ≤ ρ T ∧
            ∀ a, ‖e.deriv a (((u T : PairPath M) t).2 i) x‖ ≤ ρ T) ∧
        ∀ T' ∈ Icc T (T + 1), ∀ t x,
          ‖((u T : PairPath M) t).1 x - ((u T' : PairPath M) t).1 x‖ ≤
            ρ T * |T - T'| * Real.exp (-δ * |t|) ∧
          ∀ i, ‖e.deriv i ((u T : PairPath M) t).1 x - e.deriv i ((u T' : PairPath M) t).1 x‖ ≤
              ρ T * |T - T'| * Real.exp (-δ * |t|) ∧
            ‖((u T : PairPath M) t).2 i x - ((u T' : PairPath M) t).2 i x‖ ≤
              ρ T * |T - T'| ∧
            ∀ a, ‖e.deriv a (((u T : PairPath M) t).2 i) x -
              e.deriv a (((u T' : PairPath M) t).2 i) x‖ ≤ ρ T * |T - T'| := by
  obtain ⟨C, hC, hb⟩ := exists_norm_le_embed_pathPairFields hF hFl hFr hn
  set K := C * Real.exp (C₀ + 2 * δ) * ((1 + 2 * |D|) * |C'|) with hKdef
  have hK : 0 ≤ K := by positivity
  have hcμ : 0 < μ - 2 * δ := sub_pos.2 hμ
  refine ⟨fun T => K * Real.exp (-(μ - 2 * δ) * T), ?_, fun a b hab => ?_,
    fun T₀ u w hT₀ hu hw hwd T hT => ?_⟩
  · simpa using (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 hcμ))).const_mul K
  · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) hK
  set hS := solvableOperator_extendedHessianEnd (e := e) (isConnection_trivial (M := M))
  set N := |C'| * Real.exp (-μ * T)
  have hN : ‖w T‖ ≤ N :=
    (hw T hT).trans (mul_le_mul_of_nonneg_right (le_abs_self C') (Real.exp_pos _).le)
  have hN0 : 0 ≤ N := (norm_nonneg _).trans hN
  have hρ : C * (Real.exp (C₀ + δ * (2 * T + 2)) * ((1 + 2 * |D|) * N)) =
      K * Real.exp (-(μ - 2 * δ) * T) := by
    rw [show C₀ + δ * (2 * T + 2) = C₀ + 2 * δ + 2 * δ * T by ring,
      show -(μ - 2 * δ) * T = 2 * δ * T + -μ * T by ring, hKdef,
      show N = |C'| * Real.exp (-μ * T) from rfl]
    simp only [Real.exp_add]
    ring
  have hflat : ∀ t, Real.exp (-δ * |t|) ≤ 1 := fun t =>
    Real.exp_le_one_iff.2 (by nlinarith [mul_nonneg hδ (abs_nonneg t)])
  have habs : ∀ t, |σ * t| = |t| := fun t => by rw [abs_mul, hσ, one_mul]
  refine ⟨fun t x => ?_, fun T' hT' t x => ?_⟩
  · have hle : C * ‖hS.embed n (pathPairFields e F (u T) t)‖ ≤
        K * Real.exp (-(μ - 2 * δ) * T) * Real.exp (-δ * |t|) := by
      rw [hu T hT t, ← hρ, ← habs t, mul_assoc C]
      refine mul_le_mul_of_nonneg_left ((norm_weighted_le hδ h₀ h₁ (by linarith : 0 ≤ 2 * T)
        (((w T).norm_coe_le_norm t).trans hN) (σ * t)).trans (mul_le_mul_of_nonneg_right ?_
          (Real.exp_pos _).le)) hC
      refine mul_le_mul (Real.exp_le_exp.2 (by linarith)) ?_ hN0 (Real.exp_pos _).le
      nlinarith [mul_nonneg (abs_nonneg D) hN0]
    obtain ⟨h1, h2⟩ := hb (u T) t x
    exact ⟨h1.trans hle, fun i => ⟨(h2 i).1.trans hle, ((h2 i).2.1.trans hle).trans
      (mul_le_of_le_one_right (by positivity) (hflat t)), fun a => (((h2 i).2.2 a).trans hle).trans
      (mul_le_of_le_one_right (by positivity) (hflat t))⟩⟩
  obtain ⟨h1, h2⟩ := hb (u T - u T') t x
  have hT'0 : T₀ ≤ T' := hT.trans hT'.1
  have hab : |2 * T - 2 * T'| = 2 * |T - T'| := by
    rw [← mul_sub, abs_mul, abs_two]
  have hle : C * ‖hS.embed n (pathPairFields e F (u T - u T') t)‖ ≤
      K * Real.exp (-(μ - 2 * δ) * T) * |T - T'| * Real.exp (-δ * |t|) := by
    have he : hS.embed n (pathPairFields e F (u T - u T') t) =
        Real.exp (-(φ₀ (σ * t) + φ₁ (σ * t - 2 * T))) • w T t -
          Real.exp (-(φ₀ (σ * t) + φ₁ (σ * t - 2 * T'))) • w T' t := by
      rw [← hu T hT, ← hu T' hT'0]
      simp [map_sub]
    rw [he, ← hρ, ← habs t, mul_assoc, mul_assoc C]
    refine mul_le_mul_of_nonneg_left ((norm_weighted_sub_le (D := |D|) (E := N * |T - T'|) hδ h₀ h₁
      (fun s => ⟨(hd s).1, (hd s).2.trans (le_abs_self D)⟩) (H := 2 * T + 2)
      (by linarith) (by linarith) (by linarith) (by linarith [hT'.2])
      (((w T).norm_coe_le_norm t).trans hN) ?_ (σ * t)).trans_eq ?_) hC
    · rw [← Pi.sub_apply, ← BoundedContinuousFunction.coe_sub]
      exact ((w T - w T').norm_coe_le_norm t).trans ((hwd T T' hT hT'.1).trans
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_abs_self C') (Real.exp_pos _).le) (abs_nonneg _)))
    · rw [hab]; ring
  have hs := fun v : smoothPaths M => isSmoothPair_slice v.2 t
  refine ⟨h1.trans hle, fun i => ⟨?_,
    ((h2 i).2.1.trans hle).trans (mul_le_of_le_one_right (by positivity) (hflat t)), fun a => ?_⟩⟩
  · rw [← deriv_fun_sub_apply ((hs _).1.mdifferentiableAt (by simp))
      ((hs _).1.mdifferentiableAt (by simp)) i]
    exact (h2 i).1.trans hle
  · rw [← deriv_fun_sub_apply (((hs _).2.2 i).1.mdifferentiableAt (by simp))
      (((hs _).2.2 i).1.mdifferentiableAt (by simp)) a]
    exact (((h2 i).2.2 a).trans hle).trans (mul_le_of_le_one_right (by positivity) (hflat t))

/-- **The bounds of glued corrections after.**  The bound `ρ` depends on the weights and the
constants alone and tends to zero. -/
theorem exists_weightedHalfLine_bounds {n : ℕ} (hn : 3 ≤ n) {φ₀ φ₁ d₁ : ℝ → ℝ}
    {δ C₀ D μ C' : ℝ} (hδ : 0 ≤ δ) (hμ : 2 * δ < μ)
    (h₀ : ∀ s, 0 ≤ φ₀ s ∧ -δ * s - C₀ ≤ φ₀ s) (h₁ : ∀ s, 0 ≤ φ₁ s ∧ δ * s - C₀ ≤ φ₁ s)
    (hd : ∀ s, HasDerivAt φ₁ (d₁ s) s ∧ |d₁ s| ≤ D) :
    ∃ ρ : ℝ → ℝ, Tendsto ρ atTop (𝓝 0) ∧ Antitone ρ ∧
      ∀ (T₀ : ℝ) (u : ℝ → smoothPaths M) (w : ℝ → ℝ →ᵇ Completion (PairFields e)), 0 ≤ T₀ →
      (∀ T, T₀ ≤ T → ∀ t, (solvableOperator_extendedHessianEnd isConnection_trivial).embed n
        (movingField H (u T) t) = Real.exp (-(φ₀ t + φ₁ (t - 2 * T))) • w T t) →
      (∀ T, T₀ ≤ T → ‖w T‖ ≤ C' * Real.exp (-μ * T)) →
      (∀ T T', T₀ ≤ T → T ≤ T' → ‖w T - w T'‖ ≤ C' * Real.exp (-μ * T) * |T - T'|) →
      ∀ T, T₀ ≤ T → (∀ t x,
          ‖((u T : PairPath M) t).1 x‖ ≤ ρ T * Real.exp (-δ * |t|) ∧
          ∀ i, ‖e.deriv i ((u T : PairPath M) t).1 x‖ ≤ ρ T * Real.exp (-δ * |t|) ∧
            ‖((u T : PairPath M) t).2 i x‖ ≤ ρ T ∧
            ∀ a, ‖e.deriv a (((u T : PairPath M) t).2 i) x‖ ≤ ρ T) ∧
        ∀ T' ∈ Icc T (T + 1), ∀ t x,
          ‖((u T : PairPath M) t).1 x - ((u T' : PairPath M) t).1 x‖ ≤
            ρ T * |T - T'| * Real.exp (-δ * |t|) ∧
          ∀ i, ‖e.deriv i ((u T : PairPath M) t).1 x - e.deriv i ((u T' : PairPath M) t).1 x‖ ≤
              ρ T * |T - T'| * Real.exp (-δ * |t|) ∧
            ‖((u T : PairPath M) t).2 i x - ((u T' : PairPath M) t).2 i x‖ ≤
              ρ T * |T - T'| ∧
            ∀ a, ‖e.deriv a (((u T : PairPath M) t).2 i) x -
              e.deriv a (((u T' : PairPath M) t).2 i) x‖ ≤ ρ T * |T - T'| := by
  obtain ⟨ρ, h, ha, hb⟩ := exists_weightedHalfLine_bounds_of_sign (C' := C') H.smooth_frame
    (R₀ := 1) (fun t ht => by rw [H.frame_left t (by linarith), H.frame_left (-1) (by norm_num)])
    (fun t ht => by rw [H.frame_right t ht, H.frame_right 1 le_rfl]) (abs_one (α := ℝ))
    hn hδ hμ h₀ h₁ hd
  exact ⟨ρ, h, ha, fun T₀ u w hT₀ hu => hb T₀ u w hT₀ fun T hT t => by
    rw [one_mul]
    exact hu T hT t⟩

/-- **The bounds of glued corrections before.**  The weights grow towards `+∞` and, from the
time `-2 T`, towards `-∞`. -/
theorem exists_weightedHalfLine_bounds_before {n : ℕ} (hn : 3 ≤ n) {φ₀ φ₁ d₁ : ℝ → ℝ}
    {δ C₀ D μ C' : ℝ} (hδ : 0 ≤ δ) (hμ : 2 * δ < μ)
    (h₀ : ∀ s, 0 ≤ φ₀ s ∧ δ * s - C₀ ≤ φ₀ s) (h₁ : ∀ s, 0 ≤ φ₁ s ∧ -δ * s - C₀ ≤ φ₁ s)
    (hd : ∀ s, HasDerivAt φ₁ (d₁ s) s ∧ |d₁ s| ≤ D) :
    ∃ ρ : ℝ → ℝ, Tendsto ρ atTop (𝓝 0) ∧ Antitone ρ ∧
      ∀ (T₀ : ℝ) (u : ℝ → smoothPaths M) (w : ℝ → ℝ →ᵇ Completion (PairFields e)), 0 ≤ T₀ →
      (∀ T, T₀ ≤ T → ∀ t, (solvableOperator_extendedHessianEnd isConnection_trivial).embed n
        (movingField H (u T) t) = Real.exp (-(φ₀ t + φ₁ (t + 2 * T))) • w T t) →
      (∀ T, T₀ ≤ T → ‖w T‖ ≤ C' * Real.exp (-μ * T)) →
      (∀ T T', T₀ ≤ T → T ≤ T' → ‖w T - w T'‖ ≤ C' * Real.exp (-μ * T) * |T - T'|) →
      ∀ T, T₀ ≤ T → (∀ t x,
          ‖((u T : PairPath M) t).1 x‖ ≤ ρ T * Real.exp (-δ * |t|) ∧
          ∀ i, ‖e.deriv i ((u T : PairPath M) t).1 x‖ ≤ ρ T * Real.exp (-δ * |t|) ∧
            ‖((u T : PairPath M) t).2 i x‖ ≤ ρ T ∧
            ∀ a, ‖e.deriv a (((u T : PairPath M) t).2 i) x‖ ≤ ρ T) ∧
        ∀ T' ∈ Icc T (T + 1), ∀ t x,
          ‖((u T : PairPath M) t).1 x - ((u T' : PairPath M) t).1 x‖ ≤
            ρ T * |T - T'| * Real.exp (-δ * |t|) ∧
          ∀ i, ‖e.deriv i ((u T : PairPath M) t).1 x - e.deriv i ((u T' : PairPath M) t).1 x‖ ≤
              ρ T * |T - T'| * Real.exp (-δ * |t|) ∧
            ‖((u T : PairPath M) t).2 i x - ((u T' : PairPath M) t).2 i x‖ ≤
              ρ T * |T - T'| ∧
            ∀ a, ‖e.deriv a (((u T : PairPath M) t).2 i) x -
              e.deriv a (((u T' : PairPath M) t).2 i) x‖ ≤ ρ T * |T - T'| := by
  obtain ⟨ρ, h, ha, hb⟩ := exists_weightedHalfLine_bounds_of_sign (C' := C') H.smooth_frame
    (R₀ := 1) (fun t ht => by rw [H.frame_left t (by linarith), H.frame_left (-1) (by norm_num)])
    (fun t ht => by rw [H.frame_right t ht, H.frame_right 1 le_rfl])
    (φ₀ := fun s => φ₀ (-s)) (φ₁ := fun s => φ₁ (-s)) (d₁ := fun s => -d₁ (-s)) (σ := -1)
    (by simp) hn hδ hμ (fun s => by simpa using h₀ (-s)) (fun s => by simpa using h₁ (-s))
    fun s => ⟨((hd (-s)).1.comp s (hasDerivAt_neg s)).congr_deriv (mul_neg_one _),
      by simpa using (hd (-s)).2⟩
  exact ⟨ρ, h, ha, fun T₀ u w hT₀ hu => hb T₀ u w hT₀ fun T hT t =>
    (hu T hT t).trans (by simp [add_comm])⟩

/-- **The decay of glued corrections.**  Their forms and the derivatives of these decay about the
time `0` alone, uniformly in the length, for weights at least `δ |t| - C₀ - 2 δ T`: those which
grow towards both infinities from `0` and from `2 T`, or from `-2 T` and from `0`. -/
theorem exists_weightedHalfLine_decay {n : ℕ} (hn : 3 ≤ n) {φ : ℝ → ℝ → ℝ}
    {δ C₀ μ C' : ℝ} (hμ : 2 * δ ≤ μ)
    (hφ : ∀ T, 0 ≤ T → ∀ t, δ * |t| - C₀ - 2 * δ * T ≤ φ T t) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ (T₀ : ℝ) (u : ℝ → smoothPaths M) (w : ℝ → ℝ →ᵇ Completion (PairFields e)),
      0 ≤ T₀ →
      (∀ T, T₀ ≤ T → ∀ t, (solvableOperator_extendedHessianEnd isConnection_trivial).embed n
        (movingField H (u T) t) = Real.exp (-φ T t) • w T t) →
      (∀ T, T₀ ≤ T → ‖w T‖ ≤ C' * Real.exp (-μ * T)) →
      ∀ T, T₀ ≤ T → ∀ t i x, ‖((u T : PairPath M) t).2 i x‖ ≤ R * Real.exp (-δ * |t|) ∧
        ∀ a, ‖e.deriv a (((u T : PairPath M) t).2 i) x‖ ≤ R * Real.exp (-δ * |t|) := by
  obtain ⟨C, hC, hb⟩ := exists_norm_le_embed_movingField H hn
  refine ⟨C * (Real.exp C₀ * |C'|), by positivity, fun T₀ u w hT₀ hu hw T hT t i x => ?_⟩
  set hS := solvableOperator_extendedHessianEnd (e := e) (isConnection_trivial (M := M))
  have hle : C * ‖hS.embed n (movingField H (u T) t)‖ ≤
      C * (Real.exp C₀ * |C'|) * Real.exp (-δ * |t|) := by
    rw [hu T hT t, mul_assoc C, norm_smul, Real.norm_eq_abs, Real.abs_exp]
    refine mul_le_mul_of_nonneg_left ?_ hC
    refine (mul_le_mul (Real.exp_le_exp.2 (neg_le_neg (hφ T (hT₀.trans hT) t)))
      (((w T).norm_coe_le_norm t).trans ((hw T hT).trans (mul_le_mul_of_nonneg_right
        (le_abs_self C') (Real.exp_pos _).le))) (norm_nonneg _) (Real.exp_pos _).le).trans ?_
    rw [mul_left_comm, ← Real.exp_add, mul_comm (Real.exp C₀), mul_assoc |C'|, ← Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith [hT₀.trans hT]))
      (abs_nonneg C')
  exact ⟨((hb (u T) t x).2 i).2.1.trans hle,
    fun a => (((hb (u T) t x).2 i).2.2 a).trans hle⟩

end FarTopology.InstantonClosed

end
