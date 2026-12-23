/-
A parametrix of the Cauchy-Riemann operators on a compact surface with boundary.
-/
import Canon.Lemmas.BareCurves.Linear.LocalSolution

/-!
# A parametrix

Two Cauchy-Riemann operators on a compact Riemann surface with boundary differ by a compact
operator.  Every form that vanishes near the boundary is in their range up to a compact operator: it
is a sum of forms with support in charts, where the equation has solutions.

## Main results

* `BareCurves.isCompactOperator_sub`: the difference of two operators is compact.
* `BareCurves.exists_parametrix`: the operator is onto up to a compact operator.
-/

open Filter MeasureTheory Metric Set SkeinCount Topology
open scoped ContDiff ENNReal Manifold NNReal

noncomputable section

namespace BareCurves

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [BorderedRiemannSurface S] [CompactSpace S] {n : ℕ}

/-- Two operators differ by a compact one. -/
theorem isCompactOperator_sub (A B : potentials S n) :
    IsCompactOperator (operator A - operator B) := by
  let M : potentials S n → C(S, Fin n → ℂ) →L[ℝ] FormData S n := fun A =>
    ContinuousLinearMap.pi fun x => (pull x.1).comp (evalMap (symbol x.1 A))
  have h1 : IsCompactOperator ((M A - M B) ∘ inclusion S n) :=
    (isCompactOperator_inclusion S n).clm_comp (M A - M B)
  have h2 : ∀ u, (M A - M B) (inclusion S n u) = ((operator A - operator B) u).1 := fun u => by
    refine Eq.trans ?_ (add_sub_add_left_eq_sub (M A (inclusion S n u)) (M B (inclusion S n u))
      (fun x : Centre S => postcomp (conjPart n) x.1 (chartGradient x u))).symm
    rfl
  have h3 : ∀ u, ((M A - M B) ∘ inclusion S n) u ∈
      ((LinearMap.range (formData S n)).topologicalClosure : Submodule ℝ (FormData S n)) := by
    intro u
    rw [Function.comp_apply, h2]
    exact ((operator A - operator B) u).2
  have h4 : Set.codRestrict ((M A - M B) ∘ inclusion S n) _ h3 = operator A - operator B :=
    funext fun u => Subtype.ext (h2 u)
  exact h4 ▸ h1.codRestrict h3 (Submodule.isClosed_topologicalClosure _)

/-- **A bounded solution in a chart**, up to an error off the support of the right-hand side. -/
theorem exists_bounded_solution (n : ℕ) (x : Centre S) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ η : antilinearForms S n, (∀ᶠ p in 𝓝ˢ ((𝓡∂ 2).boundary S), η.1 p = 0) →
      (∀ p, η.1 p ≠ 0 → bump x.1 p = 1) → ∃ w : realFunctions S n,
        ‖ofMap S n w‖ ≤ C * ‖ofForm S n η‖ ∧
          ∀ p, bump x.1 =ᶠ[𝓝 p] 1 → dbar w.1 p = η.1 p := by
  obtain ⟨C, hC⟩ := exists_chart_solution n x.1
  obtain ⟨C₀, hC₀⟩ := exists_norm_le S n
  let A : potentials S n := ⟨gradTerm n (bump x.1), gradTerm_mem (bump x.1).contMDiff⟩
  set B : ℝ := ∑ y : Centre S, ‖pull (F := Fin n → ℂ) y.1‖ * ‖symbol y.1 A‖ with hB
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun y _ => by positivity
  refine ⟨max C₀ 0 * (C + (1 + B * C)), by positivity, fun η hη hηx => ?_⟩
  obtain ⟨u, w, hw, hu, hd⟩ := hC η hη hηx
  refine ⟨w, ?_, fun p hp => ?_⟩
  · have h1 : ‖pull x.1 (component x.1 η)‖ ≤ ‖ofForm S n η‖ := norm_chartForm_le x (ofForm S n η)
    have h2 : ∀ q, ‖u q‖ ≤ C * ‖ofForm S n η‖ := fun q =>
      (hu q).trans (mul_le_mul_of_nonneg_left h1 C.2)
    have h3 : ‖toMap w‖ ≤ C * ‖ofForm S n η‖ := by
      refine (ContinuousMap.norm_le _ (by positivity)).2 fun p => ?_
      have h4 : toMap w p = bump x.1 p • u (coord x.1 p) := hw p
      rw [h4, norm_smul, Real.norm_of_nonneg (bump x.1).nonneg]
      exact (mul_le_of_le_one_left (norm_nonneg _) (bump x.1).le_one).trans (h2 _)
    have h5 : ‖ofForm S n (dbarForm w)‖ ≤ (1 + B * C) * ‖ofForm S n η‖ := by
      refine norm_form_le (by positivity) fun y => ?_
      set θ := component y.1 (dbarForm w) - component y.1 η with hθ
      have h7 : ‖θ‖ ≤ ‖symbol y.1 A‖ * (C * ‖ofForm S n η‖) := by
        refine (ContinuousMap.norm_le _ (by positivity)).2 fun p => ?_
        have h8 : θ p = symbol y.1 A p (u (coord x.1 p)) := by
          have h9 : θ p = bump y.1 p • dbar w.1 p (inward y.1 p) -
            bump y.1 p • η.1 p (inward y.1 p) := rfl
          rw [h9, hd, ← smul_sub, add_apply, add_sub_cancel_left]
          rfl
        rw [h8]
        exact ((symbol y.1 A p).le_opNorm _).trans (mul_le_mul ((symbol y.1 A).norm_coe_le_norm p)
          (h2 _) (norm_nonneg _) (norm_nonneg (symbol y.1 A)))
      have h8 : chartForm y (ofForm S n (dbarForm w)) =
          chartForm y (ofForm S n η) + pull y.1 θ := by
        rw [chartForm_ofForm, chartForm_ofForm, ← map_add, hθ, add_sub_cancel]
      have h9 : ‖pull (F := Fin n → ℂ) y.1‖ * ‖symbol y.1 A‖ ≤ B := Finset.single_le_sum
        (f := fun y : Centre S => ‖pull (F := Fin n → ℂ) y.1‖ * ‖symbol y.1 A‖)
          (fun y _ => by positivity) (Finset.mem_univ y)
      rw [h8, add_mul, one_mul]
      refine (norm_add_le _ _).trans (add_le_add (norm_chartForm_le y _) ?_)
      refine ((pull y.1).le_opNorm θ).trans
        ((mul_le_mul_of_nonneg_left h7 (norm_nonneg _)).trans ?_)
      rw [← mul_assoc, mul_assoc B]
      exact mul_le_mul_of_nonneg_right h9 (by positivity)
    have h6 := hC₀ (ofMap S n w)
    rw [operator_zero_ofMap, inclusion_ofMap] at h6
    refine h6.trans ((mul_le_mul (le_max_left C₀ 0) (add_le_add h3 h5) (add_nonneg (norm_nonneg _)
      (norm_nonneg _)) (le_max_right _ _)).trans_eq ?_)
    ring
  · rw [hd, gradTerm_eq_zero (c := 1) hp n]
    simp

omit [BorderedRiemannSurface S] [CompactSpace S] in
/-- A function that is real on the boundary times a smooth real function. -/
theorem smul_mem_functions {φ : S → ℝ} (hφ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ φ) {w : S → Fin n → ℂ}
    (hw : w ∈ realFunctions S n) : (fun p => φ p • w p) ∈ realFunctions S n :=
  ⟨hφ.smul hw.1, fun p hp k => by simp [hw.2 p hp k]⟩

/-- A cut-off function does not increase the norm of a form. -/
theorem norm_ofForm_smul_le {φ : S → ℝ} (hφ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ φ)
    (h01 : ∀ p, φ p ∈ Icc (0 : ℝ) 1) (η : antilinearForms S n) :
    ‖ofForm S n ⟨fun p => φ p • η.1 p, smul_mem_forms hφ η.2⟩‖ ≤ ‖ofForm S n η‖ := by
  refine norm_form_le (norm_nonneg _) fun x => le_trans ?_ (norm_chartForm_le x (ofForm S n η))
  rw [chartForm_ofForm, chartForm_ofForm]
  refine norm_pull_le_norm_pull x.1 fun p => ?_
  have h1 : component x.1 ⟨fun p => φ p • η.1 p, smul_mem_forms hφ η.2⟩ p =
    φ p • component x.1 η p := smul_comm (bump x.1 p) (φ p) (η.1 p (inward x.1 p))
  rw [h1, norm_smul, Real.norm_of_nonneg (h01 p).1]
  exact mul_le_of_le_one_left (norm_nonneg _) (h01 p).2

variable (S n) in
/-- **A parametrix.** The operator is onto up to a compact operator. -/
theorem exists_parametrix :
    ∃ (K : (Centre S → MapSpace S n) →L[ℝ] FormSpace S n) (C : ℝ), IsCompactOperator K ∧
      ∀ η : antilinearForms S n, (∀ᶠ p in 𝓝ˢ ((𝓡∂ 2).boundary S), η.1 p = 0) →
        ∃ u v, ‖v‖ ≤ C * ‖ofForm S n η‖ ∧ operator 0 u = ofForm S n η + K v := by
  set U : Centre S → Set S := fun x => {p | bump x.1 =ᶠ[𝓝 p] 1} with hU
  have hUo : ∀ x, IsOpen (U x) := fun x => isOpen_setOfPred_eventually_nhds
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate (𝓡∂ 2) (isClosed_univ (X := S)) U
    hUo fun p _ => by
      obtain ⟨x, hx, hp⟩ := (exists_centres S).choose_spec p
      exact mem_iUnion.2 ⟨⟨x, hx⟩, hp⟩
  have hψ : ∀ x, ∃ ψ : C^∞⟮𝓡∂ 2, S; 𝓘(ℝ), ℝ⟯, (∀ p ∉ U x, ψ =ᶠ[𝓝 p] fun _ => 0) ∧
      ∀ p, ρ x p ≠ 0 → ψ p = 1 := fun x => by
    obtain ⟨ψ, h0, h1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (𝓡∂ 2) (n := ⊤)
      (hUo x).isClosed_compl (isClosed_tsupport (ρ x)) (disjoint_left.2 fun p hp hp' =>
        hp (hρ x hp'))
    exact ⟨ψ, fun p hp => eventually_nhdsSet_iff_forall.1 h0 p hp, fun p hp =>
      h1.self_of_nhdsSet _ (subset_tsupport _ hp)⟩
  choose ψ hψ0 hψ1 using hψ
  choose C hC0 hC using exists_bounded_solution (S := S) n
  let A : Centre S → potentials S n := fun x => ⟨gradTerm n (ψ x), gradTerm_mem (ψ x).contMDiff⟩
  let K : (Centre S → MapSpace S n) →L[ℝ] FormSpace S n :=
    ∑ x, (operator (A x) - operator 0).comp (ContinuousLinearMap.proj x)
  refine ⟨K, ∑ x, C x, ?_, fun η hη => ?_⟩
  · exact (compactOperator (RingHom.id ℝ) _ _).sum_mem fun x _ =>
      (isCompactOperator_sub (A x) 0).comp_clm _
  let ζ : Centre S → antilinearForms S n := fun x =>
    ⟨fun p => ρ x p • η.1 p, smul_mem_forms (ρ x).contMDiff η.2⟩
  have hζ : ∀ x p, (ζ x).1 p = ρ x p • η.1 p := fun x p => rfl
  have hz : ∀ x p, ρ x p = 0 → (ζ x).1 p = 0 := fun x p hp => by
    rw [hζ, hp]
    exact zero_smul ℝ (η.1 p)
  have hw := fun x => hC x (ζ x) (hη.mono fun p hp => by
    rw [hζ, hp]
    exact smul_zero (A := EuclideanSpace ℝ (Fin 2) →L[ℝ] Fin n → ℂ) (ρ x p)) fun p hp => by
      have h1 : ρ x p ≠ 0 := fun h0 => hp (hz x p h0)
      exact (hρ x (subset_tsupport _ h1)).self_of_nhds
  choose w hwC hwd using hw
  let v : Centre S → realFunctions S n := fun x =>
    ⟨fun p => ψ x p • (w x).1 p, smul_mem_functions (ψ x).contMDiff (w x).2⟩
  have hv : ∀ x p, dbar (v x).1 p = (ζ x).1 p + (A x).1 p ((w x).1 p) := fun x p => by
    by_cases hp : p ∈ U x
    · refine (dbar_smul ((ψ x).contMDiff.mdifferentiable (by simp) p)
        ((w x).2.1.mdifferentiable (by simp) p)).trans ?_
      rw [hwd x p hp]
      have h1 : ψ x p • (ζ x).1 p = (ζ x).1 p := by
        by_cases h0 : ρ x p = 0
        · rw [hz x p h0]
          exact smul_zero (A := EuclideanSpace ℝ (Fin 2) →L[ℝ] Fin n → ℂ) (ψ x p)
        · rw [hψ1 x p h0]
          exact one_smul ℝ ((ζ x).1 p)
      rw [h1]
    · have h1 : ρ x p = 0 := by
        by_contra h0
        exact hp (hρ x (subset_tsupport _ h0))
      have h2 : (A x).1 p = 0 := gradTerm_eq_zero (hψ0 x p hp) n
      have h3 : (v x).1 =ᶠ[𝓝 p] fun _ => 0 := by
        filter_upwards [hψ0 x p hp] with r hr
        show ψ x r • (w x).1 r = 0
        rw [hr, zero_smul]
      rw [dbar_eq_zero_of_eventuallyEq h3, hz x p h1, h2]
      simp
  have hsum : ∀ x, operator 0 (ofMap S n (v x)) = ofForm S n (ζ x) +
      (operator (A x) (ofMap S n (w x)) - operator 0 (ofMap S n (w x))) := fun x => by
    rw [operator_zero_ofMap, operator_zero_ofMap, operator_ofMap, map_add, add_sub_cancel_left,
      ← map_add]
    exact congrArg (ofForm S n) (Subtype.ext (funext fun p => hv x p))
  refine ⟨∑ x, ofMap S n (v x), fun x => ofMap S n (w x), ?_, ?_⟩
  · have h0 : 0 ≤ ∑ x, C x := Finset.sum_nonneg fun x _ => hC0 x
    exact (pi_norm_le_iff_of_nonneg (mul_nonneg h0 (norm_nonneg _))).2 fun x => (hwC x).trans
      (mul_le_mul (Finset.single_le_sum (fun x _ => hC0 x) (Finset.mem_univ x))
        (norm_ofForm_smul_le (ρ x).contMDiff (fun p => ⟨ρ.nonneg x p, ρ.le_one x p⟩) η)
          (norm_nonneg _) h0)
  · have h1 : ∑ x, ofForm S n (ζ x) = ofForm S n η := by
      rw [← map_sum]
      refine congrArg (ofForm S n) (Subtype.ext (funext fun p => ?_))
      have h3 : ∑ x, ρ x p = 1 := by
        rw [← finsum_eq_sum_of_fintype]
        exact ρ.sum_eq_one (mem_univ p)
      rw [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]
      refine (Finset.sum_smul (R := ℝ)
        (M := EuclideanSpace ℝ (Fin 2) →L[ℝ] Fin n → ℂ)).symm.trans ?_
      rw [h3]
      exact one_smul ℝ (η.1 p)
    have h2 : K (fun x => ofMap S n (w x)) =
        ∑ x, (operator (A x) (ofMap S n (w x)) - operator 0 (ofMap S n (w x))) := by
      simp only [K, sum_apply, ContinuousLinearMap.comp_apply, sub_apply,
        ContinuousLinearMap.proj_apply]
    rw [map_sum, h2, ← h1, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => hsum x

end BareCurves

end
