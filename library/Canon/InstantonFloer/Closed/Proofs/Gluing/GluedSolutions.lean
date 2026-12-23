/-
The sections of solutions glued to a trajectory, with their bounds along the half-line of lengths.
-/
import Canon.InstantonFloer.Closed.Proofs.Compact.CriticalClassFinite
import Canon.InstantonFloer.Closed.Proofs.Cylinder.AuxiliaryPair
import Canon.InstantonFloer.Closed.Proofs.Gluing.GluedCorrections
import Canon.InstantonFloer.Closed.Proofs.Gluing.GluedFieldsBefore
import Canon.InstantonFloer.Closed.Proofs.Gluing.HomotopyFieldData
import Canon.InstantonFloer.Closed.Proofs.Gluing.WeightedHalfLine
import Canon.InstantonFloer.Closed.Proofs.Grading.Inputs
import Canon.InstantonFloer.Closed.Proofs.Spectral.Shift
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.BrokenPairs
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.OrbitSign
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.HomotopyNoBreaking

/-!
# Glued solutions

A trajectory of index one, regular and with nondegenerate ends, and a solution without kernel in
the order zero give, for every large length, a section over the spliced path which solves the
equation near it.  The sections are small, move slowly with the length and their forms decay about
the time `0` at one rate: the inputs of the half-lines of points.

## Main results

* `FarTopology.InstantonClosed.exists_gluedSolutions_before`: a trajectory first.
* `FarTopology.InstantonClosed.exists_orderZeroInverse`: the order zero along a solution without
  kernel.
* `FarTopology.InstantonClosed.exists_gluedSolutions_of_index_before`: for index one and zero.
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
  (H : Homotopy P π P' π') {α η γ : Form M} {L L' : ℝ → Form M}

/-- **The solutions glued to a trajectory before them.**  At all large lengths `T` a section over
the spliced path solves the equation near it; it is at most `ρ T` and moves at most at that speed,
with weight `exp (-δ |t|)` on the functions, where `ρ` tends to zero; the forms and their
derivatives are at most `R exp (-δ |t|)`. -/
theorem exists_gluedSolutions_before (hL : InstantonFloer.Closed.IsFlowLine P π α η L)
    (hL' : H.IsFlowLine η γ L') (hα : IsConnection α) (hη : IsConnection η) (hγ : IsConnection γ)
    (hreg : IsRegular P π L) (hidx : HasIndexOne P π L)
    (hinjα : Function.Injective (hessianEnd P π hα))
    (hinjη : Function.Injective (hessianEnd P π hη))
    {B : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
    (hB : ∀ t (v : PairFields e), B t (v : Completion (PairFields e)) =
      (homotopyTerm H t (hL'.1 t) v : Completion (PairFields e)))
    (h0 : ∀ f : ℝ →ᵇ Completion (PairFields e), ∃! v : ℝ →ᵇ Completion (PairFields e),
      IsWeakPath toCompletion (Cylinder.movingHessian e H.frame) B f v) :
    ∃ (δ T₁ R : ℝ) (v : ℝ → PairPath M) (ρ : ℝ → ℝ), 0 < δ ∧ 2 ≤ T₁ ∧ 0 ≤ R ∧
      Tendsto ρ atTop (𝓝 0) ∧ (∃ K, ∀ T, T₁ ≤ T → ρ T ≤ K) ∧
      ∀ T, T₁ ≤ T → v T ∈ sections e ∧
        (∀ t i x, deriv (fun s => preglue η L L' T (s + T) i x) t -
            pathField e H.frame H.baseGradient t (preglue η L L' T (t + T)) i x +
          (H.linearizedOperator (fun s => preglue η L L' T (s + T)) (v T) t).2 i x -
            (pathRemainder e H.frame H.baseGradient t (preglue η L L' T (t + T)) (v T t)).2 i x =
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
  obtain ⟨Φ, Λ, hd⟩ := exists_homotopyFieldData H
  obtain ⟨hc, -, hval, hΛs, hΛv, -, -, hΦd, hΦD, hLip, -, -, -, hdΦ⟩ := hd 3 (by norm_num)
  obtain ⟨δ, μ, r, q, Q₁, k, w, u₀, P₀, T₀, C, c, ρ₀, hδ, hμ, -, -, -, -, -, hT₀, -, -, hG⟩ :=
    exists_gluedFields_before H hL hL' hα hη hγ hreg hidx hinjα hinjη (n := 3) (by norm_num) hB h0
      (Φ := fun t x => Φ 3 (t, x)) (Λ := Λ 3) hΦd hc.continuous hΦD
      (contDiff_of_forall_isBddSmooth hΛs).continuous hLip hval hΛv hdΦ
  obtain ⟨D, -, hend⟩ := exists_weightExponent_end_bounds
  have hw := fun s => hend δ hδ.le s
  obtain ⟨u, hu⟩ := exists_correctionSections_before (C₀ := δ) H
    (fun k hk => (hd k hk).1) (fun k hk => (hd k hk).2.1) (fun k hk => (hd k hk).2.2.1)
    (fun k hk => (hd k hk).2.2.2.2.2.1) (fun k hk => (hd k hk).2.2.2.1)
    (fun k hk => (hd k hk).2.2.2.2.1) (fun k hk => (hd k hk).2.2.2.2.2.2.1)
    hη hα hγ (n := 3) le_rfl hδ
    (fun s => ⟨(hw s).2.1.1, (hw s).2.1.2.1⟩) (fun s => ⟨(hw s).1.1, (hw s).1.2.1⟩)
    (isBddSmooth_deriv_weightExponent 0 δ) (isBddSmooth_deriv_weightExponent (-δ) 0) hT₀
    hL hL' (fun s => (hw s).2.1.2.2.1) (fun s => (hw s).1.2.2.1)
    (fun T hT => ⟨(hG T hT).1, (hG T hT).2.1, (hG T hT).2.2.1⟩)
  obtain ⟨ρ, hρ, hanti, hb⟩ := exists_weightedHalfLine_bounds_before H (n := 3) le_rfl
    (φ₀ := weightExponent 0 δ) (φ₁ := weightExponent (-δ) 0)
    (d₁ := deriv (weightExponent (-δ) 0)) (δ := δ) (C₀ := δ) (D := D * δ) (μ := μ) (C' := C)
    hδ.le hμ (fun s => ⟨(hw s).2.1.2.1, (hw s).2.1.2.2.1⟩)
    (fun s => ⟨(hw s).1.2.1, (hw s).1.2.2.1⟩) (fun s => ⟨(hw s).1.1, (hw s).1.2.2.2.1⟩)
  obtain ⟨R, hR, hdec⟩ := exists_weightedHalfLine_decay H (n := 3) le_rfl
    (φ := fun T t => weightExponent 0 δ t + weightExponent (-δ) 0 (t + 2 * T))
    (δ := δ) (C₀ := δ) (C' := C) hμ.le fun T hT t => by
      obtain ⟨-, h1, h2, -⟩ := (hw t).2.1
      obtain ⟨-, h3, h4, -⟩ := (hw (t + 2 * T)).1
      rcases abs_choice t with h | h <;> rw [h] <;>
        nlinarith [mul_nonneg hδ.le hT]
  have h0T : 0 ≤ T₀ := by linarith
  have hwb : ∀ T, T₀ ≤ T → ‖w T‖ ≤ C * Real.exp (-μ * T) := fun T hT => (hG T hT).2.2.2.1
  have hb' := hb T₀ u w h0T (fun T hT => (hu T hT).2.1) hwb
    fun T T' hT hTT => ((hG T hT).2.2.2.2.2.1 T' hTT).1
  have hdec' := hdec T₀ u w h0T (fun T hT => (hu T hT).2.1) hwb
  exact ⟨δ, T₀, R, fun T => (u T : PairPath M), ρ, hδ, hT₀, hR, hρ,
    ⟨ρ T₀, fun T hT => hanti hT⟩, fun T hT =>
      ⟨(hu T hT).1, (hu T hT).2.2, (hb' T hT).1, hdec' T hT, (hb' T hT).2⟩⟩

/-- **The order zero along a solution without kernel of regular data**: the term beside the moving
Hessian is a bounded path and the equation is uniquely solvable. -/
theorem exists_orderZeroInverse (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M)
    (hα : α ∈ criticalSet P π ∧ IsIrreducible e α)
    (hβ : γ ∈ criticalSet P' π' ∧ IsIrreducible e' γ) {δ δ' : ℝ} (hδ : IsShift P π δ)
    (hδ' : IsShift P' π' δ') (hreg : H.IsRegular) (hflow : H.IsFlowLine α γ L)
    (hker : ∀ u ∈ sections e, H.linearizedOperator L u = 0 → u = 0) :
    ∃ B : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e)),
      (∀ t (v : PairFields e), B t (v : Completion (PairFields e)) =
        (homotopyTerm H t (hflow.1 t) v : Completion (PairFields e))) ∧
      ∀ f : ℝ →ᵇ Completion (PairFields e), ∃! v : ℝ →ᵇ Completion (PairFields e),
        IsWeakPath toCompletion (Cylinder.movingHessian e H.frame) B f v := by
  obtain ⟨B, hB, hm, hpl, hsec, hsec'⟩ := exists_homotopyPath_sections H hα hβ hflow hδ hδ'
  have htop := pathRightHandSides_eq_top_of_isRegular H hflow.1 hB.apply_coe hM hα hβ hflow hreg
    (fun _ hu => linearizedOperator_mem_smoothPaths H hflow.1 hB hu) (endTerm_coe hα.1.1)
    (endTerm_coe hβ.1.1) hm hpl hsec hsec' hδ hδ'
  have hzero : ∀ v : ℝ →ᵇ Completion (PairFields e),
      IsWeakPath toCompletion (Cylinder.movingHessian e H.frame) B 0 v → v = 0 := fun v hv => by
    obtain ⟨u, hu, hu0, huv⟩ := hsec v hv
    obtain rfl : u = 0 := Subtype.ext (hker _ hu (funext hu0))
    refine BoundedContinuousFunction.ext fun t => ?_
    rw [← huv t, movingField, map_zero, Pi.zero_apply, map_zero, Completion.coe_zero]
    rfl
  refine ⟨B, hB.apply_coe, fun f => ?_⟩
  obtain ⟨v, hv⟩ := mem_pathRightHandSides.1 (htop ▸ Submodule.mem_top (x := f))
  exact ⟨v, hv, fun w hw => sub_eq_zero.1 (hzero (w - v) (by simpa using hw.sub hv))⟩

variable (d : OrientationData P π) (d' : OrientationData P' π') {a b : IrreducibleCriticalClass P π}
  {c : IrreducibleCriticalClass P' π'} {A : ℝ → Form M} {h k : M → ℍ[ℝ]}

/-- **The solutions glued to a trajectory of index one before a solution of index zero** of regular
data between admissible ends, along the spliced paths through one connection. -/
theorem exists_gluedSolutions_of_index_before (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M)
    (hπ : IsAdmissible P π) (hπ' : IsAdmissible P' π') (hreg : H.IsRegular)
    (hA : (A, h) ∈ indexOneTrajectories d a b) (hL : (L, k) ∈ H.indexZeroSolutions d d' b c) :
    ∃ (δ T₁ R : ℝ) (v : ℝ → PairPath M) (ρ : ℝ → ℝ), 0 < δ ∧ 2 ≤ T₁ ∧ 0 ≤ R ∧
      Tendsto ρ atTop (𝓝 0) ∧ (∃ K, ∀ T, T₁ ≤ T → ρ T ≤ K) ∧
      ∀ T, T₁ ≤ T → v T ∈ sections e ∧
        (∀ t i x, deriv (fun s => preglue (gaugeTransform e h (d.rep b)) A
            (fun r => gaugeTransform (H.frame r) h (L r)) T (s + T) i x) t -
            pathField e H.frame H.baseGradient t (preglue (gaugeTransform e h (d.rep b)) A
              (fun r => gaugeTransform (H.frame r) h (L r)) T (t + T)) i x +
          (H.linearizedOperator (fun s => preglue (gaugeTransform e h (d.rep b)) A
            (fun r => gaugeTransform (H.frame r) h (L r)) T (s + T)) (v T) t).2 i x -
            (pathRemainder e H.frame H.baseGradient t (preglue (gaugeTransform e h (d.rep b)) A
              (fun r => gaugeTransform (H.frame r) h (L r)) T (t + T)) (v T t)).2 i x = 0) ∧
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
  have hb := rep_mem_criticalSet d b
  have hc := rep_mem_criticalSet d' c
  have hη : gaugeTransform e h (d.rep b) ∈ criticalSet P π ∧
      IsIrreducible e (gaugeTransform e h (d.rep b)) :=
    ⟨gaugeTransform_mem_criticalSet P π hA.1 hb,
      isIrreducible_gaugeTransform (isIrreducible_rep d b) hA.1⟩
  have hγ : gaugeTransform e' h (gaugeTransform e' k (d'.rep c)) ∈ criticalSet P' π' ∧
      IsIrreducible e' (gaugeTransform e' h (gaugeTransform e' k (d'.rep c))) :=
    ⟨gaugeTransform_mem_criticalSet P' π' hA.1 (gaugeTransform_mem_criticalSet P' π' hL.1 hc),
      isIrreducible_gaugeTransform (isIrreducible_gaugeTransform (isIrreducible_rep d' c) hL.1)
        hA.1⟩
  have ha := rep_mem_criticalSet d a
  have hai := isIrreducible_rep d a
  have := finite_irreducibleCriticalClass_of_isGeneric P π hπ.2
  have := finite_irreducibleCriticalClass_of_isGeneric P' π' hπ'.2
  obtain ⟨δ₀, hδ₀⟩ := exists_isShift P π fun A hA _ => hπ.2.1 A hA
  obtain ⟨δ₁, hδ₁⟩ := exists_isShift P' π' fun A hA _ => hπ'.2.1 A hA
  have hflow := homotopy_isFlowLine_gaugeTransform H hA.1 (isConnection_rep d b)
    (isConnection_gaugeTransform e' hL.1 (isConnection_rep d' c)) hL.2.1
  obtain ⟨B, hB, h0⟩ := exists_orderZeroInverse H hM hη hγ hδ₀ hδ₁ hreg hflow
    (kernel_gaugeTransform_eq_zero H hA.1 hL.2.1.1 hL.2.2)
  exact exists_gluedSolutions_before H hA.2.1 hflow ha.1 hη.1.1 hγ.1.1
    (hπ.2.2 _ ha _ hη.1 _ hA.2.1) hA.2.2
    (injective_hessianEnd_of_isNondegenerate ha.1 hai (hπ.2.1 _ ha))
    (injective_hessianEnd_of_isNondegenerate hη.1.1 hη.2 (hπ.2.1 _ hη.1)) hB h0

end FarTopology.InstantonClosed

end
