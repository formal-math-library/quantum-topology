/-
Solutions of the equation of a bundle along a curve that are linearly independent at a point.
-/
import Canon.Lemmas.BareCurves.Linear.Continuation
import Canon.Lemmas.BareCurves.Linear.GivenPotentials
import Canon.Lemmas.Manifold.MFDerivZero

/-!
# Linearly independent solutions

Two solutions of the equation of a bundle along a curve are linearly independent at some point of
each open set where the first one is not zero, unless the second one is a multiple of the first.

## Main results

* `BareCurves.bundleOperator_smul_apply`: the product rule.
* `BareCurves.exists_linearIndependent_apply`
-/

open Filter Manifold Metric Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} {i : M → X} {u : S → X}
  {π : S → E →L[ℝ] E}
  {A : S → E →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] E}

/-- **The product rule** for the operators of a bundle. -/
theorem bundleOperator_smul_apply (hπ : IsSubbundle J i u π) {f : S → ℝ}
    (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ) ∞ f) {w : S → E} (hw : IsSmoothAlong u w)
    (hwπ : ∀ p, π p (w p) = w p) (p : S) (v : EuclideanSpace ℝ (Fin 2)) :
    bundleOperator J u π A (fun q => f q • w q) p v = f p • bundleOperator J u π A w p v +
      (mvfderiv (𝓡∂ 2) f p v • w p + mvfderiv (𝓡∂ 2) f p (turn v) • structureAt J (u p) (w p)) := by
  have h1 : bundleOperator J u π A (fun q => f q • w q) p v =
      π p (linearisedEquation J u (fun q => f q • w q) p v) + A p (f p • w p) v := rfl
  have h2 : bundleOperator J u π A w p v = π p (linearisedEquation J u w p v) + A p (w p) v := rfl
  rw [h1, h2, linearisedEquation_smul_apply hf hw]
  simp only [map_add, map_smul, hπ.map_structure, hwπ, smul_apply, smul_add]
  abel

variable [BorderedRiemannSurface S] [CompactSpace S] [FiniteDimensional ℝ E]

/-- **Solutions are linearly independent at some point** of an open set, unless one is a multiple of
the other. -/
theorem exists_linearIndependent_apply [PreconnectedSpace S] (hu : IsBorderedCurve J i u)
    (hπ : IsSubbundle J i u π) (hA : A ∈ bundlePotentials J u π) {w w' : sectionSpace hu π}
    (hw : operatorMap hu hπ hA w = 0) (hw' : operatorMap hu hπ hA w' = 0) {O : Set S}
    (hO : IsOpen O) {p : S} (hpO : p ∈ O) (hp : w.1 p ≠ 0) (h : ∀ c : ℝ, w' ≠ c • w) :
    ∃ q ∈ O, LinearIndependent ℝ ![w.1 q, w'.1 q] := by
  by_contra! H
  have h0 {w} (hw : operatorMap hu hπ hA w = 0) (q : S) (v : EuclideanSpace ℝ (Fin 2)) :
      bundleOperator J u π A w.1 q v = 0 :=
    DFunLike.congr_fun (congrFun (congrArg Subtype.val hw) q) v
  have hO' : IsOpen (O ∩ {q | w.1 q = 0}ᶜ) := hO.inter
    (isClosed_iff_frequently.2 fun _ => eq_zero_of_frequently w.2.1).isOpen_compl
  obtain ⟨C, hC, hCc, hCO⟩ := exists_mem_nhds_isClosed_subset (hO'.mem_nhds ⟨hpO, hp⟩)
  have hJ (q) (hq : q ∈ C) := linearIndependent_structureAt hu.isAlmostComplexStructure (u q)
    (hCO hq).2
  obtain ⟨θ, hθ, hθw⟩ := exists_fieldCovector_apply_eq hu hπ w.2.1
    (isSmoothAlong_structureAt hu w.2.1) hCc fun q hq => by
      rw [hπ.map_structure, w.2.2.1]
      exact hJ q hq
  have h1 : ∀ q ∈ C, w'.1 q = θ q (w'.1 q) • w.1 q := fun q hq => by
    have h2 := H q (hCO hq).1
    rw [LinearIndependent.pair_iff' (hCO hq).2] at h2
    push Not at h2
    obtain ⟨c, hc⟩ := h2
    rw [← hc, map_smul, (hθw q hq).1, smul_eq_mul, mul_one]
  have h2 := eventually_eq_of_mfderiv_eq_zero (I := 𝓡∂ 2) isOpen_interior
    (fun q _ => (hθ _ w'.2.1 q).mdifferentiableAt (by simp)) (fun q hq =>
      ContinuousLinearMap.ext fun v : EuclideanSpace ℝ (Fin 2) => by
        have h2 := bundleOperator_smul_apply (A := A) hπ (hθ _ w'.2.1) w.2.1 w.2.2.1 q v
        rw [← bundleOperator_congr (J := J) (u := u) (π := π) (A := A)
          (eventually_of_mem (mem_interior_iff_mem_nhds.1 hq) h1), h0 hw, h0 hw', smul_zero,
          zero_add] at h2
        exact (LinearIndependent.pair_iff.1 (hJ q (interior_subset hq)) _ _ h2.symm).1)
    (mem_interior_iff_mem_nhds.2 hC)
  refine h (θ p (w'.1 p)) (sub_eq_zero.1 (Subtype.ext (funext fun q => ?_)))
  have h4 := (w' - θ p (w'.1 p) • w).2
  refine eq_zero_of_eventually_eq_zero hu hπ hA finite_empty (fun q _ => h4.1 q)
    (fun q _ => h4.2.1 q) (fun q _ => ?_) (p := p) ?_ q
    (PreconnectedSpace.connectedComponent_eq_univ p ▸ mem_univ q) (notMem_empty q)
  · have h5 : operatorMap hu hπ hA (w' - θ p (w'.1 p) • w) = 0 := by
      rw [map_sub, map_smul, hw, hw', smul_zero, sub_zero]
    exact congrFun (congrArg Subtype.val h5) q
  · filter_upwards [h2, hC] with q hq hqC _
    change w'.1 q - θ p (w'.1 p) • w.1 q = 0
    rw [← hq, ← h1 q hqC, sub_self]

end BareCurves
