/-
Tests for the symmetry of propagators under the exchange of the two points.
-/
import Canon.FieldTheory.BVBFV.TSymmetry
import Canon.Lemmas.FieldTheory.BVBFV.IntervalGaugeFixing
import Canon.Lemmas.FieldTheory.BVBFV.IntervalPropagator
import Canon.Lemmas.FieldTheory.BVBFV.Propagator.DualBases
import Canon.Lemmas.FieldTheory.BVBFV.Propagator.Opposite
import Canon.Lemmas.QuantisationTheory.BVBFV.SymmetricRepresentatives

/-!
# Tests for `BVBFV.AreTSymmetric`

* every propagator is T-symmetric to one with the opposite boundary conditions, and no sign other
  than `(-1) ^ d` is possible between two such propagators;
* every closed manifold has a propagator with `T*η = (-1) ^ d η`;
* on the interval the form T-symmetric to `H (x - y) + a x + b y + c` is
  `H (x - y) - b x - a y - (1 + c)`: the source's propagators for two ends of one kind and for two
  of the other are T-symmetric, that of the circle is so to itself, and that of an interval with
  ends of both kinds is not;
* a form pulled back from the first point is T-symmetric to one pulled back from the second.
-/

noncomputable section

open Set Filter Module
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

namespace BVBFV.TSymmetrySanity

open Manifold IntervalForms IntervalModel IntervalPropagator

variable {n : ℕ} {P : PolarisedManifold n}

/-- **Every propagator is T-symmetric to a propagator with the opposite boundary conditions.** -/
theorem exists_areTSymmetric_opposite (G : GaugeFixing P) :
    ∃ G' : GaugeFixing P.opposite, AreTSymmetric (P := P) G.propagator G'.propagator := by
  have hs : (-1 : ℝ) ^ (n + 1) * (-1) ^ (n + 1) = 1 := by
    rw [← mul_pow]
    norm_num
  refine ⟨G.opposite, fun x _ w => ?_⟩
  have h : G.opposite.propagator x w =
      (-1) ^ (n + 1) * G.propagator x.swap fun i => ((w i).2, (w i).1) :=
    congrArg ((-1) ^ (n + 1) * ·) (FieldTheoryResults.BVBFV.transposeForm_apply G.propagator x w)
  exact ((congrArg ((-1) ^ (n + 1) * ·) h).trans (by rw [← mul_assoc, hs, one_mul])).symm

/-- The relation is symmetric. -/
theorem areTSymmetric_comm {η η' : P.PairForm n} : AreTSymmetric η η' ↔ AreTSymmetric η' η := by
  have hs : (-1 : ℝ) ^ (n + 1) * (-1) ^ (n + 1) = 1 := by
    rw [← mul_pow]
    norm_num
  have h : ∀ {η η' : P.PairForm n}, AreTSymmetric η η' → AreTSymmetric η' η := fun h x hx w => by
    have h1 := h x.swap hx.symm fun i => ((w i).2, (w i).1)
    exact ((congrArg ((-1) ^ (n + 1) * ·) h1).trans (by rw [← mul_assoc, hs, one_mul])).symm
  exact ⟨h, h⟩

/-- **The sign `(-1) ^ d` is the only one**: if the transpose of a propagator is `c` times a
propagator with the opposite boundary conditions, then `c = (-1) ^ d`. -/
theorem eq_neg_one_pow (G : GaugeFixing P) (G' : GaugeFixing P.opposite) {c : ℝ}
    (h : ∀ x : P.M × P.M, x.1 ≠ x.2 → ∀ w, G.propagator x.swap (fun i => ((w i).2, (w i).1)) =
      c * G'.propagator x w) {y : P.M} (hy : (𝓡∂ (n + 1)).IsInteriorPoint y) :
    c = (-1) ^ (n + 1) := by
  have h1 := FieldTheoryResults.BVBFV.tendsto_integral_spherePair_transposeForm G.isPropagator.1 hy
    (G.isPropagator.2.2.2.2 y hy)
  have h2 := (G'.isPropagator.2.2.2.2 y hy).const_mul c
  rw [mul_one] at h1 h2
  refine tendsto_nhds_unique (h2.congr' ?_) h1
  filter_upwards [eventually_contMDiff_spherePair hy] with r hr
  refine (mul_left_comm _ _ _).trans (congrArg (chartSign P y * ·) ?_)
  refine (LocalCohomology.integral_smul_form (sphereOrientation n) c _
    finrank_euclideanSpace_fin.symm).symm.trans (congrArg (integral (𝓡 n) (sphereOrientation n)) ?_)
  refine funext fun u => ContinuousAlternatingMap.ext fun v => ?_
  refine Eq.trans ?_ (pullback_apply _ _ _ _).symm
  rw [FieldTheoryResults.BVBFV.transposeForm_apply, h _ (hr.2 u)]
  exact congrArg (c * ·) (pullback_apply _ _ _ _)

/-- Representatives relative to equal parts of the boundary are the same maps. -/
theorem heq_repOfEq {s t : TopologicalSpace.Opens P.N} (h : s = t)
    (ρ : ∀ q, P.dirichletCohomology s q →ₗ[ℝ]
      LinearMap.ker (relativeExtDerivLinear (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl s q)) :
    HEq (repOfEq h ρ) ρ := by
  subst h
  rfl

section Mean

variable {repA : ∀ p, P.cohomologyA p →ₗ[ℝ] P.closedA p}
  {repB : ∀ p, P.cohomologyB p →ₗ[ℝ] P.closedB p} {η η' : P.PairForm n}

/-- The mean of two propagators is a propagator. -/
theorem isPropagator_mean (hA : ∀ p x, P.classA p (repA p x) = x)
    (hB : ∀ p x, P.classB p (repB p x) = x) (h : IsPropagator P repA repB η)
    (h' : IsPropagator P repA repB η') :
    IsPropagator P repA repB ((1 / 2 : ℝ) • (η + η')) := by
  set II := (𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))
  obtain ⟨r, eA, eB, hd, hη⟩ := h.2.2.2.1
  refine ⟨isSmoothOnTwoPointsIn_univ_iff.1 (((isSmoothOnTwoPointsIn_univ_iff.2 h.1).add
    (isSmoothOnTwoPointsIn_univ_iff.2 h'.1)).smul _), fun z hz y hy u w => ?_,
    fun z hz x hx u w => ?_, ⟨r, eA, eB, hd, fun x hx w => ?_⟩, fun y hy => ?_⟩
  · show (1 / 2 : ℝ) * (η _ _ + η' _ _) = 0
    rw [h.2.1 z hz y hy u w, h'.2.1 z hz y hy u w, add_zero, mul_zero]
  · show (1 / 2 : ℝ) * (η _ _ + η' _ _) = 0
    rw [h.2.2.1 z hz x hx u w, h'.2.2.1 z hz x hx u w, add_zero, mul_zero]
  · rw [Manifold.extDeriv_smul]
    show (1 / 2 : ℝ) * extDeriv II (η + η') x w = _
    rw [extDeriv_add_apply ((h.1.contDiffWithinAt x hx).differentiableWithinAt (by simp))
      ((h'.1.contDiffWithinAt x hx).differentiableWithinAt (by simp))]
    show (1 / 2 : ℝ) * (extDeriv II η x w + extDeriv II η' x w) = _
    rw [hη x hx w, h'.extDeriv_eq_sum hA hB hd hx w]
    ring
  · have h1 := ((h.2.2.2.2 y hy).add (h'.2.2.2.2 y hy)).const_mul (1 / 2 : ℝ)
    rw [show (1 / 2 : ℝ) * (1 + 1) = 1 by norm_num] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_contMDiff_spherePair hy] with r hr
    have hs : ∀ {θ : P.PairForm n}, IsSmoothOnTwoPoints P θ →
        IsSmoothForm (𝓡 n) (pullback (𝓡 n) II (spherePair P y r) θ) := fun hθ =>
      isSmoothForm_of_forall_contDiffWithinAt fun u => contDiffWithinAt_formInChart_pullback
        (Eventually.of_forall fun u' => hr.1 u') (hθ.contDiffWithinAt _ (hr.2 u))
    have hadd := integral_add_of_continuousInCharts (𝓡 n) (sphereOrientation n)
      (hs h.1).continuousInCharts (hs h'.1).continuousInCharts finrank_euclideanSpace_fin.symm
    rw [← mul_add, ← hadd, mul_left_comm]
    refine congrArg (chartSign P y * ·) ?_
    refine (LocalCohomology.integral_smul_form (sphereOrientation n) _ _
      finrank_euclideanSpace_fin.symm).symm.trans ?_
    refine congrArg (integral (𝓡 n) (sphereOrientation n)) ?_
    rfl

end Mean

/-- **On every closed manifold there is a propagator with `T*η = (-1) ^ d η`.** -/
theorem exists_areTSymmetric_self (P : PolarisedManifold n) [IsEmpty P.N] :
    ∃ G : GaugeFixing P, AreTSymmetric G.propagator G.propagator := by
  have hs : (-1 : ℝ) ^ (n + 1) * (-1) ^ (n + 1) = 1 := by
    rw [← mul_pow]
    norm_num
  choose repA hA hA0 using fun p => P.exists_representatives P.isClopen_aPart p
  have hAB : (⟨P.aPart, P.isClopen_aPart.isOpen⟩ : TopologicalSpace.Opens P.N) =
      ⟨P.bPart, P.isClopen_aPart.compl.isOpen⟩ :=
    TopologicalSpace.Opens.ext (Set.ext fun z => isEmptyElim z)
  set repB : ∀ p, P.cohomologyB p →ₗ[ℝ] P.closedB p := repOfEq hAB repA
  have hB : ∀ p x, P.classB p (repB p x) = x := relativeClass_repOfEq hAB repA hA
  obtain ⟨η, hη, -⟩ := FieldTheoryResults.BVBFV.exists_isPropagator_isSymmetricUpToSmooth P hA hB
    (fun p x z hz => isEmptyElim hz.choose) fun p x z hz => isEmptyElim hz.choose
  have key : ∀ (s : Set P.N) (hs : IsClopen s), s = P.aPart →
      ∀ (rA : ∀ q, ({ P with aPart := s, isClopen_aPart := hs } : PolarisedManifold n).cohomologyA q
          →ₗ[ℝ] ({ P with aPart := s, isClopen_aPart := hs } : PolarisedManifold n).closedA q)
        (rB : ∀ q, ({ P with aPart := s, isClopen_aPart := hs } : PolarisedManifold n).cohomologyB q
          →ₗ[ℝ] ({ P with aPart := s, isClopen_aPart := hs } : PolarisedManifold n).closedB q)
        (θ : P.PairForm n), HEq rA repA → HEq rB repB →
      IsPropagator { P with aPart := s, isClopen_aPart := hs } rA rB θ →
        IsPropagator P repA repB θ := by
    rintro _ hs rfl rA rB θ h1 h2 h
    obtain rfl := eq_of_heq h1
    obtain rfl := eq_of_heq h2
    exact h
  have hop := key P.bPart P.isClopen_aPart.compl (Set.ext fun z => isEmptyElim z) _ _ _
    (heq_repOfEq hAB repA) ((heq_repOfEq _ repA).trans (heq_repOfEq hAB repA).symm) hη.opposite
  refine ⟨⟨repA, hA, repB, hB, _, isPropagator_mean hA hB hη hop⟩, fun x _ w => ?_⟩
  have h1 := FieldTheoryResults.BVBFV.transposeForm_apply η x w
  have h2 : FieldTheoryResults.BVBFV.transposeForm η x.swap (fun i => ((w i).2, (w i).1)) = η x w :=
    FieldTheoryResults.BVBFV.transposeForm_apply η x.swap _
  show (1 / 2 : ℝ) * (η x.swap _ + (-1) ^ (n + 1) * FieldTheoryResults.BVBFV.transposeForm η x.swap _) =
    (-1) ^ (n + 1) * ((1 / 2) * (η x w + (-1) ^ (n + 1) * FieldTheoryResults.BVBFV.transposeForm η x w))
  rw [h1, h2]
  linear_combination (-(1 / 2) * η x.swap fun i => ((w i).2, (w i).1)) * hs

/-- On the interval two functions with a step are T-symmetric if and only if the affine parts
correspond. -/
theorem areTSymmetric_kernel_iff (s : Set Ends) (a b c a' b' c' : ℝ) :
    AreTSymmetric (P := interval s) (kernel s a b c) (kernel s a' b' c') ↔
      a' = -b ∧ b' = -a ∧ c' = -(1 + c) := by
  have key : ∀ x y : unitInterval, x ≠ y →
      ((kernel s a b c (y, x) fun i => i.elim0) =
        (-1) ^ (0 + 1) * kernel s a' b' c' (x, y) (fun i => i.elim0) ↔
      (b + a') * x + (a + b') * y + (c + c' + 1) = 0) := fun x y h => by
    have hne : (x : ℝ) ≠ y := fun h' => h (Subtype.ext h')
    show stepAffine a b c (y, x) = (-1) ^ (0 + 1) * stepAffine a' b' c' (x, y) ↔ _
    rcases lt_or_gt_of_ne hne with h | h
    · rw [stepAffine, stepAffine, if_pos h, if_neg (not_lt.2 h.le)]
      constructor <;> intro h' <;> linear_combination h'
    · rw [stepAffine, stepAffine, if_neg (not_lt.2 h.le), if_pos h]
      constructor <;> intro h' <;> linear_combination h'
  constructor
  · intro h
    have h1 := fun (x y : unitInterval) (hxy : x ≠ y) =>
      (key x y hxy).1 (h (x, y) hxy fun i => i.elim0)
    have h01 := h1 0 1 zero_ne_one
    have h10 := h1 1 0 one_ne_zero
    have hm := h1 ⟨1 / 2, by norm_num, by norm_num⟩ 0 fun h => by
      have := congrArg Subtype.val h
      norm_num at this
    simp only [Icc.coe_zero, Icc.coe_one] at h01 h10 hm
    refine ⟨?_, ?_, ?_⟩ <;> linarith
  · rintro ⟨rfl, rfl, rfl⟩ ⟨x, y⟩ hxy w
    obtain rfl : w = fun i => i.elim0 := funext fun i => i.elim0
    exact (key x y hxy).2 (by ring)

/-- The propagators `H (x - y) - x` of the interval for two `A`-ends and `y - [x ≤ y]` for two
`B`-ends are T-symmetric. -/
theorem areTSymmetric_gaugeA_gauge :
    AreTSymmetric (P := interval univ) gaugeA.propagator gauge.propagator := by
  have h := (areTSymmetric_kernel_iff univ (-1) 0 0 0 1 (-1)).2 (by norm_num)
  intro x hx w
  refine (h x hx w).trans (congrArg ((-1) ^ (0 + 1) * ·) ?_)
  show (if ((show unitInterval from x.2) : ℝ) < (show unitInterval from x.1) then (1 : ℝ) else 0) +
      (0 * ((show unitInterval from x.1) : ℝ) + 1 * ((show unitInterval from x.2) : ℝ) + -1) =
    ((show unitInterval from x.2) : ℝ) -
      if ((show unitInterval from x.2) : ℝ) < (show unitInterval from x.1) then 0 else 1
  split_ifs <;> ring

/-- **With boundary a propagator need not be symmetric**: that of the interval with ends of both
kinds is not T-symmetric to itself. -/
theorem not_areTSymmetric_mixedGauge :
    ¬ AreTSymmetric mixedGauge.propagator mixedGauge.propagator := fun h => by
  have := ((areTSymmetric_kernel_iff leftEnd 0 0 0 0 0 0).1 h).2.2
  norm_num at this

/-- **The propagator `H (x - y) - x + y - 1 / 2` of the circle is T-symmetric to itself**, and no
other constant is possible. -/
theorem areTSymmetric_circle_iff (s : Set Ends) (c : ℝ) :
    AreTSymmetric (P := interval s) (kernel s (-1) 1 c) (kernel s (-1) 1 c) ↔ c = -(1 / 2) := by
  rw [areTSymmetric_kernel_iff]
  constructor
  · rintro ⟨-, -, h⟩
    linarith
  · rintro rfl
    norm_num

/-- A form pulled back from the first point is T-symmetric to one pulled back from the second. -/
theorem areTSymmetric_pullback (a : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin n]→L[ℝ] ℝ) :
    AreTSymmetric (P := P)
      (Manifold.pullback ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (𝓡∂ (n + 1)) Prod.fst a)
      ((-1 : ℝ) ^ (n + 1) •
        Manifold.pullback ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (𝓡∂ (n + 1)) Prod.snd a) := by
  have hs : (-1 : ℝ) ^ (n + 1) * (-1) ^ (n + 1) = 1 := by
    rw [← mul_pow]
    norm_num
  intro x _ w
  show _ = (-1) ^ (n + 1) * ((-1) ^ (n + 1) *
    Manifold.pullback ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (𝓡∂ (n + 1)) Prod.snd a x w)
  rw [← mul_assoc, hs, one_mul, Manifold.pullback_apply, mfderiv_snd]
  refine (Manifold.pullback_apply _ _ _ _).trans ?_
  rw [mfderiv_fst]
  rfl

end BVBFV.TSymmetrySanity

end
