/-
The half-line of glued corrections of a solution followed by a trajectory.
-/
import Canon.InstantonFloer.Closed.Proofs.Gluing.GluedCorrections
import Canon.InstantonFloer.Closed.Proofs.Gluing.GluedFieldsAfter
import Canon.InstantonFloer.Closed.Proofs.Gluing.HomotopyFieldData
import Canon.InstantonFloer.Closed.Proofs.Gluing.WeightedHalfLine

/-!
# The glued corrections after

With the field maps of interpolating data, a solution with a uniquely solvable linearised equation
followed by a regular trajectory of index one of the late data has for all long spliced paths a
correction in the third order.  These are decaying sections which solve the equation near the
spliced paths, small and slowly moving in the length, with forms decaying about the time zero
uniformly in the length: the inputs of the half-line of glued points.

## Main results

* `FarTopology.InstantonClosed.exists_gluedSolutions_after`: the corrections.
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
  {P : PerturbationFamily e} {π : P.Element} {P' : PerturbationFamily e'} {π' : P'.Element}
  {α η γ : Form M} {L L' : ℝ → Form M} (H : Homotopy P π P' π')

/-- **The glued corrections of a solution followed by a trajectory**, as the half-line of points
takes them. -/
theorem exists_gluedSolutions_after (hL : H.IsFlowLine α η L) (hL' : IsFlowLine P' π' η γ L')
    (hα : IsConnection α) (hη : IsConnection η) (hγ : IsConnection γ) (hreg : IsRegular P' π' L')
    (hidx : HasIndexOne P' π' L') (hinjη : Function.Injective (hessianEnd P' π' hη))
    (hinjγ : Function.Injective (hessianEnd P' π' hγ))
    {B : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
    (hB : ∀ t (v : PairFields e), B t (v : Completion (PairFields e)) =
      (homotopyTerm H t (hL.1 t) v : Completion (PairFields e)))
    (h0 : ∀ f : ℝ →ᵇ Completion (PairFields e), ∃! v : ℝ →ᵇ Completion (PairFields e),
      IsWeakPath toCompletion (Cylinder.movingHessian e H.frame) B f v) :
    ∃ (δ T₁ R : ℝ) (v : ℝ → PairPath M) (ρ : ℝ → ℝ), 0 < δ ∧ 2 ≤ T₁ ∧ 0 ≤ R ∧
      Tendsto ρ atTop (𝓝 0) ∧ (∃ K, ∀ T, T₁ ≤ T → ρ T ≤ K) ∧
      ∀ T, T₁ ≤ T → v T ∈ sections e ∧
        (∀ t i x, deriv (fun s => preglue η L L' T (s - T) i x) t -
            pathField e H.frame H.baseGradient t (preglue η L L' T (t - T)) i x +
          (H.linearizedOperator (fun s => preglue η L L' T (s - T)) (v T) t).2 i x -
            (pathRemainder e H.frame H.baseGradient t (preglue η L L' T (t - T)) (v T t)).2 i x =
          0) ∧
        (∀ t x, ‖(v T t).1 x‖ ≤ ρ T * Real.exp (-δ * |t|) ∧
          ∀ i, ‖e.deriv i (v T t).1 x‖ ≤ ρ T * Real.exp (-δ * |t|) ∧ ‖(v T t).2 i x‖ ≤ ρ T ∧
            ∀ k, ‖e.deriv k ((v T t).2 i) x‖ ≤ ρ T) ∧
        (∀ t i x, ‖(v T t).2 i x‖ ≤ R * Real.exp (-δ * |t|) ∧
          ∀ k, ‖e.deriv k ((v T t).2 i) x‖ ≤ R * Real.exp (-δ * |t|)) ∧
        ∀ T' ∈ Icc T (T + 1), ∀ t x,
          ‖(v T t).1 x - (v T' t).1 x‖ ≤ ρ T * |T - T'| * Real.exp (-δ * |t|) ∧
          ∀ i, ‖e.deriv i (v T t).1 x - e.deriv i (v T' t).1 x‖ ≤
              ρ T * |T - T'| * Real.exp (-δ * |t|) ∧
            ‖(v T t).2 i x - (v T' t).2 i x‖ ≤ ρ T * |T - T'| ∧
            ∀ k, ‖e.deriv k ((v T t).2 i) x - e.deriv k ((v T' t).2 i) x‖ ≤
              ρ T * |T - T'| := by
  obtain ⟨Φ, Λ, hF⟩ := exists_homotopyFieldData H
  obtain ⟨hΦs, -, hΦv, hΛs, hΛv, -, -, hΦd, hΦD, hΦl, -, -, -, hdΦ⟩ := hF 3 (by norm_num)
  obtain ⟨δ, μ, _, _, _, _, w, v, P₁, T₀, C, _, _, hδ, hμ, -, -, -, -, -, hT₀, -, -, hglue⟩ :=
    exists_gluedFields_after H hL hL' hα hη hγ hreg hidx hinjη hinjγ (n := 3) (by norm_num) hB h0
      (Φ := fun t x => Φ 3 (t, x)) (Λ := Λ 3) hΦd hΦs.continuous hΦD
      (hΛs 0).continuous hΦl hΦv hΛv hdΦ
  obtain ⟨D, -, hwb⟩ := exists_weightExponent_end_bounds
  obtain ⟨u, hu⟩ := exists_correctionSections_after H (fun k hk => (hF k hk).1)
    (fun k hk => (hF k hk).2.1) (fun k hk => (hF k hk).2.2.1)
    (fun k hk => (hF k hk).2.2.2.2.2.1) (fun k hk => (hF k hk).2.2.2.1)
    (fun k hk => (hF k hk).2.2.2.2.1)
    (fun k hk => (hF k hk).2.2.2.2.2.2.1) hη hα hγ (n := 3) le_rfl hδ
    (φ₀ := weightExponent (-δ) 0) (φ₁ := weightExponent 0 δ) (C₀ := δ)
    (fun s => ⟨(hwb δ hδ.le s).1.1, (hwb δ hδ.le s).1.2.1⟩)
    (fun s => ⟨(hwb δ hδ.le s).2.1.1, (hwb δ hδ.le s).2.1.2.1⟩)
    (isBddSmooth_deriv_weightExponent _ _) (isBddSmooth_deriv_weightExponent _ _) hT₀ hL hL'
    (fun s => (hwb δ hδ.le s).1.2.2.1) (fun s => (hwb δ hδ.le s).2.1.2.2.1)
    (fun T hT => ⟨(hglue T hT).1, (hglue T hT).2.1, (hglue T hT).2.2.1⟩)
  have hφ₀ : ∀ s, 0 ≤ weightExponent (-δ) 0 s ∧ -δ * s - δ ≤ weightExponent (-δ) 0 s :=
    fun s => ⟨(hwb δ hδ.le s).1.2.1, (hwb δ hδ.le s).1.2.2.1⟩
  have hφ₁ : ∀ s, 0 ≤ weightExponent 0 δ s ∧ δ * s - δ ≤ weightExponent 0 δ s :=
    fun s => ⟨(hwb δ hδ.le s).2.1.2.1, (hwb δ hδ.le s).2.1.2.2.1⟩
  obtain ⟨ρ, hρ, hρa, hsize⟩ := exists_weightedHalfLine_bounds (C' := C) H (n := 3) le_rfl hδ.le hμ
    hφ₀ hφ₁ fun s => ⟨(hwb δ hδ.le s).2.1.1, (hwb δ hδ.le s).2.1.2.2.2.1⟩
  obtain ⟨R, hR, hdec⟩ := exists_weightedHalfLine_decay (C' := C) H (n := 3) le_rfl
    (φ := fun T t => weightExponent (-δ) 0 t + weightExponent 0 δ (t - 2 * T)) (C₀ := δ) hμ.le
    fun T hT t => by
      rcases abs_choice t with h | h <;> rw [h]
      · linarith [(hφ₁ (t - 2 * T)).2, (hφ₀ t).1, mul_sub δ t (2 * T)]
      · linarith [(hφ₀ t).2, (hφ₁ (t - 2 * T)).1, mul_nonneg hδ.le hT, mul_neg δ t,
          neg_mul δ t]
  have hT₀' : 0 ≤ T₀ := by linarith
  have hw : ∀ T, T₀ ≤ T → ‖w T‖ ≤ C * Real.exp (-μ * T) := fun T hT => (hglue T hT).2.2.2.1
  have hall := hsize T₀ u w hT₀' (fun T hT => (hu T hT).2.1) hw
    fun T T' hT hT' => ((hglue T hT).2.2.2.2.2.1 T' hT').1
  have hdec' := hdec T₀ u w hT₀' (fun T hT => (hu T hT).2.1) hw
  exact ⟨δ, T₀, R, fun T => u T, ρ, hδ, hT₀, hR, hρ, ⟨ρ T₀, fun T hT => hρa hT⟩, fun T hT =>
    ⟨(hu T hT).1, (hu T hT).2.2, (hall T hT).1, hdec' T hT, (hall T hT).2⟩⟩

end FarTopology.InstantonClosed

end
