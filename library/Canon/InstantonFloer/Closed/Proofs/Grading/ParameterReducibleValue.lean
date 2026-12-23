/-
The value of a solution that is onto with a column, between any critical points.
-/
import Canon.InstantonFloer.Closed.Proofs.Grading.ParameterValue
import Canon.InstantonFloer.Closed.Proofs.Grading.PathReducibleValue

/-!
# The value with a column at reducible ends

Let a solution of moving frames and coefficients between non-degenerate critical points, which may
be reducible, have a decaying column with which the 1-form row of its linearised operator is onto.
With a negative damping of the functions the right hand sides of bounded solutions and the column
span everything, so the index of the damped equation, and with it the value, is at least minus
one.

## Main results

* `FarTopology.InstantonClosed.neg_one_le_twoGradient_value`: the value is at least minus one.
* `FarTopology.InstantonClosed.two_le_twoGradient_value_of_reducible`: from an irreducible into a
  reducible point it is at least two.
-/

open Set Module Filter Topology MeasureTheory UniformSpace InstantonFloer.Closed
open scoped Manifold ContDiff Quaternion RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

open Cylinder

/-- Where the range and one more vector span everything, the index is at least minus one. -/
theorem neg_one_le_index_of_sup_eq_top {U W : Type*} [AddCommGroup U] [Module ℝ U]
    [AddCommGroup W] [Module ℝ W] (D : U →ₗ[ℝ] W) [FiniteDimensional ℝ D.ker]
    [FiniteDimensional ℝ (W ⧸ D.range)] {c : W} (h : D.range ⊔ ℝ ∙ c = ⊤) : -1 ≤ D.index := by
  have hc : Function.Surjective (D.coprod (LinearMap.toSpanSingleton ℝ W c)) := by
    rw [← LinearMap.range_eq_top, LinearMap.range_coprod, LinearMap.range_toSpanSingleton, h]
  obtain ⟨-, hdim⟩ := finrank_ker_coprod_eq D c hc
  omega

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [ConnectedSpace M] [MeasurableSpace M]
  [BorelSpace M] {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}
  {P : PerturbationFamily e} {π : P.Element} {F : ℝ → OrientedFrame o}
  (hF : ∀ i j, IsSmoothFamily fun t x => e.transition (F t) x i j) {a : ℝ} (ha : 0 ≤ a)
  (hFe : ∀ t, a ≤ |t| → F t = e) {P' : PerturbationFamily e'} {η : ℝ → P.Element}
  {η' : ℝ → P'.Element} {G : ℝ → Form M → Form M}
  (hG : ∀ t B, IsConnection B → G t B = P.gradient (η t) B + matForm (cofactorField e' e)
    (P'.gradient (η' t) (matForm (e.transition e') B)))
  (hη : ∀ j, IsBddSmooth j η) (hη' : ∀ j, IsBddSmooth j η') (hηπ : ∀ t, a < |t| → η t = π)
  (hη0 : ∀ t, a < |t| → η' t = 0) {α β : Form M} {A : ℝ → Form M}
  (hA : IsPathSolution e F G α β A) (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M) {δ : ℝ}
  (hδ : IsShift P π δ) (hπ : IsSmall P π) (hred : HasOnlyTrivialReducible P π)
  (hαc : α ∈ criticalSet P π) (hβc : β ∈ criticalSet P π) (hαn : IsNondegenerate P π α)
  (hβn : IsNondegenerate P π β) {f : Form M → ℝ}
  (hadd : ∀ A A' C (n : ℤ), IsPath A A' C →
    SpectralFlow.IsSpectralFlow (fun t => shiftedHessian P π δ (C t)) 0 1 n →
      (n : ℝ) + 8 * (perturbedChernSimons P π A - perturbedChernSimons P π A') = f A' - f A)

include hF ha hFe hG hη hη' hηπ hη0 hA hM hαn hβn hαc hβc

/-- **The damped index of a solution that is onto with a column is at least minus one.** -/
theorem exists_damped_neg_one_le_index {col : PairPath M} (hcol : col ∈ sections e)
    (honto : ∀ w ∈ sections e, ∃ τ : ℝ, ∃ u ∈ sections e, ∀ t,
      (pathLinearization e F G A u t + τ • col t).2 = (w t).2)
    {d : ℝ → ℝ} {dm dp R : ℝ} (hd : ∀ j, IsBddSmooth j d)
    (hdm : ∀ t, t ≤ -R → d t = dm) (hdp : ∀ t, R ≤ t → d t = dp)
    (hrate : ∀ t x, deriv d t ≤ d t * (pathVelocity e F t x).trace)
    (hαi : Function.Injective (shiftedHessianEnd P π hαc.1 dm 0))
    (hβi : Function.Injective (shiftedHessianEnd P π hβc.1 dp 0)) :
    ∃ B : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e)),
      Tendsto B atBot (𝓝 (shiftedEndTerm P π hαc.1 dm)) ∧
      Tendsto B atTop (𝓝 (shiftedEndTerm P π hβc.1 dp)) ∧
      -1 ≤ pathIndex toCompletion (movingHessian e F) B := by
  obtain ⟨K, B, C, κ, hκ, hB, hKm, hKp, htm, htp, hD, K', B', hK', hadj⟩ :=
    exists_dampedPathTerm hF ha hFe hG hη hη' hηπ hη0 hαc.1 hβc.1 hA hd hdm hdp
  refine ⟨B, htm, htp, ?_⟩
  have hla : a ≤ |(-a)| := by rw [abs_neg, abs_of_nonneg ha]
  have hl : ∀ t, t ≤ -a → F t = F (-a) := fun t ht => by
    rw [hFe t (by rw [abs_of_nonpos (by linarith)]; linarith), hFe (-a) hla]
  have hr : ∀ t, a ≤ t → F t = F a := fun t ht => by
    rw [hFe t (ht.trans (le_abs_self t)), hFe a (le_abs_self a)]
  obtain ⟨⟨μm, hgm⟩, Gm, hGm⟩ := exists_isEndGap_shiftedEndTerm_of_rest hαc.1 hαn hαi
    (hFe (-a) hla)
  obtain ⟨⟨μp, hgp⟩, Gp, hGp⟩ := exists_isEndGap_shiftedEndTerm_of_rest hβc.1 hβn hβi
    (hFe a (le_abs_self a))
  have hsym : ∀ {c : Form M} (hc : IsConnection c) r p q,
      ⟪shiftedEndTerm P π hc r p, q⟫ = ⟪p, shiftedEndTerm P π hc r q⟫ := fun hc r p q => by
    rw [← ContinuousLinearMap.adjoint_inner_right, adjoint_shiftedEndTerm hc r]
  obtain ⟨cb, hcb⟩ := exists_boundedPath_fields hF hl hr
    (u := ⟨col, ⟨⟨hcol.1, hcol.2.1⟩, hcol.2.2.1⟩⟩) hcol
  have hdc : ContDiff ℝ ∞ d := contDiff_of_forall_isBddSmooth hd
  obtain ⟨Qd, hQd⟩ := (hd 0).exists_bound
  have htop := pathRightHandSides_damped_sup_column_eq_top hF ha hl hr hκ hgp hgm hB hKp hKm
    (col := ⟨col, ⟨⟨hcol.1, hcol.2.1⟩, hcol.2.2.1⟩⟩) hcb hM (hasChainRule_twoGradient hG F)
    (fun g hg t X hX => twoGradient_gaugeTransform hG hg t hX) hA
    (fun t => (hdc.differentiable (by simp) t).hasDerivAt) (hdc.continuous_deriv (by simp)) hrate
    ⟨Qd, fun t => by simpa [Real.norm_eq_abs] using hQd t⟩ hD hK' hadj (hsym hβc.1 dp)
    (hsym hαc.1 dm) honto
  have hfred := isFredholm_graphMap_comp (inner_movingHessian (e := e) F)
    (eventually_norm_movingHessian_sub_le F hF) (exists_eigenBasis_movingHessian F) hGp hGm htp htm
    (θ := fun t => max (-a) (min a t)) (a := a) (by fun_prop)
    (fun t ht => by rw [min_eq_right (by linarith), max_eq_left ht])
    (fun t ht => by rw [min_eq_left ht, max_eq_right (by linarith)])
  rw [← movingHessian_eq_clamp (e := e) ha hFe] at hfred
  have := hfred.finite_ker
  have := hfred.finite_coker
  rw [pathIndex_eq_index_graphMap]
  exact neg_one_le_index_of_sup_eq_top _ (c := cb) (by rw [range_graphMap, htop])

include hδ hπ hred hadd

/-- **The value of a solution that is onto with a column is at least minus one**, also where its
ends are reducible. -/
theorem neg_one_le_twoGradient_value {col : PairPath M} (hcol : col ∈ sections e)
    (honto : ∀ w ∈ sections e, ∃ τ : ℝ, ∃ u ∈ sections e, ∀ t,
      (pathLinearization e F G A u t + τ • col t).2 = (w t).2) :
    -1 ≤ pathValue P π f α β :=
  le_of_eq_of_le (by norm_num) (le_pathValue_of_damped (N := -1) hF ha hFe hM hαn hβn hδ hπ hred
    hαc hβc hadd fun _ _ _ _ hd hdm hdp hrate hαi hβi =>
      exists_damped_neg_one_le_index hF ha hFe hG hη hη' hηπ hη0 hA hM hαc hβc hαn hβn hcol honto
        hd hdm hdp hrate hαi hβi)

/-- **The value of a solution that is onto with a column from an irreducible into a reducible
critical point is at least two.** -/
theorem two_le_twoGradient_value_of_reducible (hαi : IsIrreducible e α)
    (hβi : ¬ IsIrreducible e β) {col : PairPath M} (hcol : col ∈ sections e)
    (honto : ∀ w ∈ sections e, ∃ τ : ℝ, ∃ u ∈ sections e, ∀ t,
      (pathLinearization e F G A u t + τ • col t).2 = (w t).2) :
    2 ≤ pathValue P π f α β :=
  le_of_eq_of_le (by norm_num) (add_three_le_pathValue_of_damped (N := -1) hF ha hFe hM hαn hβn hδ
    hπ hred hαc hβc hadd hαi hβi fun _ _ _ _ hd hdm hdp hrate hia hib =>
      exists_damped_neg_one_le_index hF ha hFe hG hη hη' hηπ hη0 hA hM hαc hβc hαn hβn hcol honto
        hd hdm hdp hrate hia hib)

end FarTopology.InstantonClosed

end
