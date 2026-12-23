/-
The Chern–Simons three-form of a one-form with values in a Lie algebra.
-/
import Canon.Lemmas.Gauge.ChernWeilClosed
import Canon.Lemmas.Gauge.FamilyCurvature
import Canon.Lemmas.Geometry.Manifold.LieGroup.WessZuminoForm
import Canon.Lemmas.Manifold.DifferentialForm.WedgeSmooth

/-!
# A primitive of the Chern–Weil four-form

For an invariant quadratic form `⟨ ⟩` and a smooth one-form `θ` with values in the Lie algebra the
three-form `κ = ⟨θ ∧ dθ⟩ + ⅓ ⟨θ ∧ [θ ∧ θ]⟩` has `dκ = ⟨Ω ∧ Ω⟩`.  It is the Chern–Simons form of
`θ`, written without the integral over the segment.

## Main results

* `ChernSimons.Universal.primitiveForm`: the form `κ`.
* `ChernSimons.Universal.extDeriv_primitiveForm`: its differential is the Chern–Weil form.
-/

open Set Filter
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace ChernSimons.Universal

/-- The identity behind `dκ = ⟨Ω ∧ Ω⟩`, for the values `a`, the derivatives `D`, the differential
`C` and the derivatives `T` of the differential of a one-form on four vectors. -/
theorem primitive_algebra {V : Type*} [AddCommGroup V] [Module ℝ V] (P : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (B : V →ₗ[ℝ] V →ₗ[ℝ] V) (hP : ∀ x y, P x y = P y x) (hB : ∀ x y, B y x = -B x y)
    (hPB : ∀ x y z, P x (B y z) = P (B x y) z)
    (hJ : ∀ x y z, B x (B y z) + B y (B z x) + B z (B x y) = 0)
    (a : Fin 4 → V) (D C : Fin 4 → Fin 4 → V) (T : Fin 4 → Fin 4 → Fin 4 → V)
    (hC : ∀ i j, C i j = D i j - D j i)
    (hT : ∀ i j k, i < j → j < k → T i j k - T j i k + T k i j = 0)
    (g h : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (hg : ∀ i p q r, g i p q r = P (D i p) (C q r + (3 : ℝ)⁻¹ • (B (a q) (a r) - B (a r) (a q))) +
      P (a p) (T i q r + (3 : ℝ)⁻¹ •
        (B (D i q) (a r) + B (a q) (D i r) - (B (D i r) (a q) + B (a r) (D i q)))))
    (hh : ∀ i p q r, h i p q r = g i p q r - g i q p r + g i r p q) :
    h 0 1 2 3 - h 1 0 2 3 + h 2 0 1 3 - h 3 0 1 2 =
      2 * (P (C 0 1 + B (a 0) (a 1)) (C 2 3 + B (a 2) (a 3)) -
        P (C 0 2 + B (a 0) (a 2)) (C 1 3 + B (a 1) (a 3)) +
        P (C 0 3 + B (a 0) (a 3)) (C 1 2 + B (a 1) (a 2))) := by
  have n₁ : ∀ p i q r, P (a p) (B (D i q) (a r)) = P (D i q) (B (a r) (a p)) := fun p i q r => by
    rw [hP, ← hPB]
  have n₂ : ∀ p i q r, P (a p) (B (a q) (D i r)) = P (D i r) (B (a p) (a q)) := fun p i q r => by
    rw [hPB, hP]
  have d : ∀ i j, i < j → D j i = D i j - C i j := fun i j _ => by rw [hC, sub_sub_cancel]
  have t₀ := congrArg (P (a 0)) (hT 1 2 3 (by decide) (by decide))
  have t₁ := congrArg (P (a 1)) (hT 0 2 3 (by decide) (by decide))
  have t₂ := congrArg (P (a 2)) (hT 0 1 3 (by decide) (by decide))
  have t₃ := congrArg (P (a 3)) (hT 0 1 2 (by decide) (by decide))
  have b : ∀ i j, i < j → B (a j) (a i) = -B (a i) (a j) := fun i j _ => hB _ _
  have s : ∀ i j k l, i < k → P (C k l) (C i j) = P (C i j) (C k l) := fun i j k l _ => hP _ _
  have e : ∀ x i j, P (B (a i) (a j)) x = P x (B (a i) (a j)) := fun x i j => hP _ _
  have j₀ : P (B (a 0) (a 1)) (B (a 2) (a 3)) - P (B (a 0) (a 2)) (B (a 1) (a 3)) +
      P (B (a 0) (a 3)) (B (a 1) (a 2)) = 0 := by
    rw [← hPB, ← hPB, ← hPB, ← map_sub, ← map_add, hB (a 3) (a 1), map_neg, sub_neg_eq_add,
      hJ, map_zero]
  simp only [hh, hg, map_add, map_sub, map_smul, map_zero, smul_eq_mul,
    LinearMap.add_apply] at t₀ t₁ t₂ t₃ ⊢
  simp only [n₁, n₂]
  simp only [d 0 1 (by decide), d 0 2 (by decide), d 0 3 (by decide), d 1 2 (by decide),
    d 1 3 (by decide), d 2 3 (by decide), b 0 1 (by decide), b 0 2 (by decide), b 0 3 (by decide),
    b 1 2 (by decide), b 1 3 (by decide), b 2 3 (by decide), map_neg, map_sub,
    LinearMap.sub_apply]
  simp only [s 0 1 2 3 (by decide), s 0 2 1 3 (by decide), s 0 3 1 2 (by decide), e (C 1 2), e (C 1 3), e (C 2 3)]
  linear_combination -t₀ + t₁ - t₂ + t₃ - 2 * j₀

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {G : Type} [TopologicalSpace G]
  [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {HX : Type} [TopologicalSpace HX]
  {J : ModelWithCorners ℝ F HX} {X : Type} [TopologicalSpace X] [ChartedSpace HX X]
  [IsManifold J ∞ X]

variable (J) in
/-- The two-form `dθ + ⅓ [θ ∧ θ]`. -/
def primitiveCurvature (Θ : ∀ x : X, TangentSpace J x →L[ℝ] GroupLieAlgebra I G) :
    (x : X) → TangentSpace J x [⋀^Fin 2]→L[ℝ] E :=
  Manifold.extDeriv J (LieGroup.oneForm Θ) + (3 : ℝ)⁻¹ •
    Manifold.wedgeOne J (LieGroup.lieBracketCLM I G) (LieGroup.oneForm Θ) (LieGroup.oneForm Θ)

variable (J) in
/-- The three-form `⟨θ ∧ dθ⟩ + ⅓ ⟨θ ∧ [θ ∧ θ]⟩`. -/
def primitiveForm (pol : LieGroup.InvariantQuadraticForm I G)
    (Θ : ∀ x : X, TangentSpace J x →L[ℝ] GroupLieAlgebra I G) :
    (x : X) → TangentSpace J x [⋀^Fin 3]→L[ℝ] ℝ :=
  Manifold.wedgeOne J pol.trCLM (LieGroup.oneForm Θ) (primitiveCurvature J Θ)

/-- The two-form `dθ + ⅓ [θ ∧ θ]` of a smooth one-form is smooth. -/
theorem isSmoothForm_primitiveCurvature
    {Θ : ∀ x : X, TangentSpace J x →L[ℝ] GroupLieAlgebra I G}
    (hΘ : Manifold.IsSmoothForm J (LieGroup.oneForm Θ)) :
    Manifold.IsSmoothForm J (primitiveCurvature J Θ) :=
  hΘ.extDeriv.add ((hΘ.wedgeOne _ hΘ).const_smul _)

/-- The primitive of a smooth one-form is smooth. -/
theorem isSmoothForm_primitiveForm (pol : LieGroup.InvariantQuadraticForm I G)
    {Θ : ∀ x : X, TangentSpace J x →L[ℝ] GroupLieAlgebra I G}
    (hΘ : Manifold.IsSmoothForm J (LieGroup.oneForm Θ)) :
    Manifold.IsSmoothForm J (primitiveForm J pol Θ) :=
  hΘ.wedgeOne _ (isSmoothForm_primitiveCurvature hΘ)

omit [LieGroup I ∞ G] [IsManifold J ∞ X] [FiniteDimensional ℝ E] in
/-- The one-form on a vector, with the vector as a family. -/
theorem oneForm_apply (Θ : ∀ x : X, TangentSpace J x →L[ℝ] GroupLieAlgebra I G) (x : X)
    (v : Fin 1 → F) : LieGroup.oneForm Θ x v = @id E (Θ x (v 0)) :=
  rfl

/-- The invariant form is invariant under the bracket: `⟨x, [y, z]⟩ = ⟨[x, y], z⟩`. -/
theorem trCLM_lie (pol : LieGroup.InvariantQuadraticForm I G) (x y z : E) :
    pol.trCLM x (LieGroup.lieBracketCLM I G y z) = pol.trCLM (LieGroup.lieBracketCLM I G x y) z := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have h := LieGroup.invariantForms.sum_lie_eq_zero pol (@id (GroupLieAlgebra I G) y)
    ![@id (GroupLieAlgebra I G) x, @id (GroupLieAlgebra I G) z]
  rw [Fin.sum_univ_two, LieGroup.update_zero_pair, LieGroup.update_one_pair] at h
  have hskew : LieGroup.lieBracketCLM I G x y = -LieGroup.lieBracketCLM I G y x :=
    (lie_skew (@id (GroupLieAlgebra I G) x) (@id (GroupLieAlgebra I G) y)).symm
  have h' : pol.trCLM (LieGroup.lieBracketCLM I G y x) z +
      pol.trCLM x (LieGroup.lieBracketCLM I G y z) = 0 := h
  rw [hskew, map_neg, neg_apply]
  linarith

/-- The invariant form is symmetric. -/
theorem trCLM_comm (pol : LieGroup.InvariantQuadraticForm I G) (x y : E) :
    pol.trCLM x y = pol.trCLM y x := by
  show pol.1 ![x, y] = pol.1 ![y, x]
  rw [← pol.2.1 (Equiv.swap 0 1) ![x, y]]
  congr 1
  funext i
  fin_cases i <;> rfl

/-- The Lie bracket is skew. -/
theorem lieBracketCLM_skew (x y : E) :
    LieGroup.lieBracketCLM I G y x = -LieGroup.lieBracketCLM I G x y := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  exact (lie_skew (@id (GroupLieAlgebra I G) y) (@id (GroupLieAlgebra I G) x)).symm

/-- The Jacobi identity of the bracket. -/
theorem lieBracketCLM_jacobi (x y z : E) :
    LieGroup.lieBracketCLM I G x (LieGroup.lieBracketCLM I G y z) +
      LieGroup.lieBracketCLM I G y (LieGroup.lieBracketCLM I G z x) +
        LieGroup.lieBracketCLM I G z (LieGroup.lieBracketCLM I G x y) = 0 := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  exact lie_jacobi (@id (GroupLieAlgebra I G) x) (@id (GroupLieAlgebra I G) y)
    (@id (GroupLieAlgebra I G) z)

/-- The curvature of a smooth one-form through its exterior derivative. -/
theorem curvatureForm_eq_extDeriv
    (Θ : ∀ x : X, TangentSpace J x →L[ℝ] GroupLieAlgebra I G) (x : X) (v w : F) :
    @id E (LieGroup.curvatureForm I J Θ x v w) =
      Manifold.extDeriv J (LieGroup.oneForm Θ) x ![v, w] +
        LieGroup.lieBracketCLM I G (Θ x v) (Θ x w) := by
  show _ = extDerivWithin (Manifold.formInChartB J x (LieGroup.oneForm Θ)) (range J)
    (extChartAt J x x) ![v, w] + _
  rw [(LieGroup.formInChartB_oneForm_eventuallyEq Θ x).extDerivWithin_eq_of_mem (mem_range_self _)]
  rfl

omit [LieGroup I ∞ G] [FiniteDimensional ℝ E] in
/-- The derivative of `⟨A ∧ C⟩` for `C = dA + ⅓ [A ∧ A]`, on a normed space. -/
theorem extDerivWithin_primitive {P : E →L[ℝ] E →L[ℝ] ℝ} {B : E →L[ℝ] E →L[ℝ] E}
    (hP : ∀ x y, P x y = P y x) (hB : ∀ x y, B y x = -B x y)
    (hPB : ∀ x y z, P x (B y z) = P (B x y) z)
    (hJ : ∀ x y z, B x (B y z) + B y (B z x) + B z (B x y) = 0)
    {s : Set F} {z₀ : F} (hs : UniqueDiffOn ℝ s) (hcl : z₀ ∈ closure (interior s)) (hz₀ : z₀ ∈ s)
    {A : F → F [⋀^Fin 1]→L[ℝ] E} (hA : ContDiffWithinAt ℝ 2 A s z₀)
    {C : F → F [⋀^Fin 2]→L[ℝ] E} (hCd : DifferentiableWithinAt ℝ C s z₀)
    (hCv : ∀ q r : F, (fun z => C z ![q, r]) =ᶠ[𝓝[s] z₀] fun z => extDerivWithin A s z ![q, r] +
      (3 : ℝ)⁻¹ • (B (A z ![q]) (A z ![r]) - B (A z ![r]) (A z ![q])))
    {η : F → F [⋀^Fin 3]→L[ℝ] ℝ} (hηd : DifferentiableWithinAt ℝ η s z₀)
    (hη : ∀ p q r : F, (fun z => η z ![p, q, r]) = fun z =>
      P (A z ![p]) (C z ![q, r]) - P (A z ![q]) (C z ![p, r]) + P (A z ![r]) (C z ![p, q]))
    (w : Fin 4 → F) :
    extDerivWithin η s z₀ w =
      2 * (P (extDerivWithin A s z₀ ![w 0, w 1] + B (A z₀ ![w 0]) (A z₀ ![w 1]))
          (extDerivWithin A s z₀ ![w 2, w 3] + B (A z₀ ![w 2]) (A z₀ ![w 3])) -
        P (extDerivWithin A s z₀ ![w 0, w 2] + B (A z₀ ![w 0]) (A z₀ ![w 2]))
          (extDerivWithin A s z₀ ![w 1, w 3] + B (A z₀ ![w 1]) (A z₀ ![w 3])) +
        P (extDerivWithin A s z₀ ![w 0, w 3] + B (A z₀ ![w 0]) (A z₀ ![w 3]))
          (extDerivWithin A s z₀ ![w 1, w 2] + B (A z₀ ![w 1]) (A z₀ ![w 2]))) := by
  have hu : UniqueDiffWithinAt ℝ s z₀ := hs z₀ hz₀
  have hAd : ∀ u, DifferentiableWithinAt ℝ (fun z => A z ![u]) s z₀ := fun u =>
    (hA.differentiableWithinAt (by norm_num)).continuousAlternatingMap_apply_const _
  have hDA : DifferentiableWithinAt ℝ (extDerivWithin A s) s z₀ :=
    (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ F E).differentiableAt
      |>.comp_differentiableWithinAt z₀
        ((hA.fderivWithin_right hs (by norm_num) hz₀).differentiableWithinAt one_ne_zero)
  have hdC : ∀ q r p : F, fderivWithin ℝ (fun z => C z ![q, r]) s z₀ p =
      fderivWithin ℝ (fun z => extDerivWithin A s z ![q, r]) s z₀ p + (3 : ℝ)⁻¹ •
        (B (fderivWithin ℝ (fun z => A z ![q]) s z₀ p) (A z₀ ![r]) +
            B (A z₀ ![q]) (fderivWithin ℝ (fun z => A z ![r]) s z₀ p) -
          (B (fderivWithin ℝ (fun z => A z ![r]) s z₀ p) (A z₀ ![q]) +
            B (A z₀ ![r]) (fderivWithin ℝ (fun z => A z ![q]) s z₀ p))) := by
    intro q r p
    have hd := (hDA.continuousAlternatingMap_apply_const ![q, r]).hasFDerivWithinAt.add
      (((ContinuousLinearMap.hasFDerivWithinAt_of_bilinear (𝕜 := ℝ) B (hAd q).hasFDerivWithinAt
        (hAd r).hasFDerivWithinAt).sub (ContinuousLinearMap.hasFDerivWithinAt_of_bilinear (𝕜 := ℝ) B
          (hAd r).hasFDerivWithinAt (hAd q).hasFDerivWithinAt)).const_smul ((3 : ℝ)⁻¹))
    have hd' := hd.congr_of_eventuallyEq (f₁ := fun z => C z ![q, r])
      (hCv q r) ((hCv q r).self_of_nhdsWithin hz₀)
    rw [hd'.fderivWithin hu]
    simp [add_comm, smul_sub, smul_add]
  let a : Fin 4 → E := fun i => A z₀ ![w i]
  let D : Fin 4 → Fin 4 → E := fun i j => fderivWithin ℝ (fun z => A z ![w j]) s z₀ (w i)
  let C₀ : Fin 4 → Fin 4 → E := fun i j => extDerivWithin A s z₀ ![w i, w j]
  let T : Fin 4 → Fin 4 → Fin 4 → E := fun i j k =>
    fderivWithin ℝ (fun z => extDerivWithin A s z ![w j, w k]) s z₀ (w i)
  let g : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ := fun i p q r =>
    P (D i p) (C₀ q r + (3 : ℝ)⁻¹ • (B (a q) (a r) - B (a r) (a q))) +
      P (a p) (T i q r + (3 : ℝ)⁻¹ •
        (B (D i q) (a r) + B (a q) (D i r) - (B (D i r) (a q) + B (a r) (D i q))))
  let h : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ := fun i p q r => g i p q r - g i q p r + g i r p q
  have hh : ∀ i p q r, fderivWithin ℝ (fun z => η z ![w p, w q, w r]) s z₀ (w i) = h i p q r := by
    intro i p q r
    have hpair : ∀ p q r : Fin 4, fderivWithin ℝ (fun z => P (A z ![w p]) (C z ![w q, w r])) s z₀
        (w i) = g i p q r ∧ DifferentiableWithinAt ℝ (fun z => P (A z ![w p]) (C z ![w q, w r])) s
        z₀ := by
      intro p q r
      have hd := ContinuousLinearMap.hasFDerivWithinAt_of_bilinear (𝕜 := ℝ) P
        (hAd (w p)).hasFDerivWithinAt
        (hCd.continuousAlternatingMap_apply_const ![w q, w r]).hasFDerivWithinAt
      refine ⟨?_, hd.differentiableWithinAt⟩
      rw [hd.fderivWithin hu]
      simp only [g, a, D, C₀, T, add_apply, ContinuousLinearMap.precompR_apply,
        ContinuousLinearMap.precompL_apply]
      have hC := (hCv (w q) (w r)).self_of_nhdsWithin hz₀
      simp only at hC
      rw [hC, ← hdC, add_comm]
      rfl
    have hd := (((hpair p q r).2.hasFDerivWithinAt.fun_sub
      (hpair q p r).2.hasFDerivWithinAt).fun_add (hpair r p q).2.hasFDerivWithinAt)
    rw [hη, hd.fderivWithin hu, add_apply, sub_apply, (hpair p q r).1, (hpair q p r).1,
      (hpair r p q).1]
  have hC₀ : ∀ i j, C₀ i j = D i j - D j i := by
    intro i j
    have hd₁ : DifferentiableWithinAt ℝ A s z₀ := hA.differentiableWithinAt (by norm_num)
    have q0 : Fin.removeNth 0 ![w i, w j] = ![w j] := by funext l; fin_cases l; rfl
    have q1 : Fin.removeNth 1 ![w i, w j] = ![w i] := by funext l; fin_cases l; rfl
    simp only [C₀, D]
    rw [extDerivWithin_apply hd₁ hu, Fin.sum_univ_two, q0, q1]
    simp [sub_eq_add_neg]
  have hT₀ : ∀ i j k, i < j → j < k → T i j k - T j i k + T k i j = 0 := by
    intro i j k _ _
    have hdd : extDerivWithin (extDerivWithin A s) s z₀ ![w i, w j, w k] = 0 := by
      rw [extDerivWithin_extDerivWithin_apply hA (by simp [minSmoothness_of_isRCLikeNormedField])
        hs hcl hz₀]
      rfl
    have r0 : Fin.removeNth 0 ![w i, w j, w k] = ![w j, w k] := by
      funext l; fin_cases l <;> rfl
    have r1 : Fin.removeNth 1 ![w i, w j, w k] = ![w i, w k] := by
      funext l; fin_cases l <;> rfl
    have r2 : Fin.removeNth 2 ![w i, w j, w k] = ![w i, w j] := by
      funext l; fin_cases l <;> rfl
    rw [extDerivWithin_apply hDA hu, Fin.sum_univ_three, r0, r1, r2] at hdd
    simpa [T, sub_eq_add_neg] using hdd
  have halg := primitive_algebra P.toLinearMap₁₂ B.toLinearMap₁₂ hP hB hPB hJ a D C₀ T hC₀ hT₀ g h
    (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
  have r0 : Fin.removeNth 0 w = ![w 1, w 2, w 3] := by funext l; fin_cases l <;> rfl
  have r1 : Fin.removeNth 1 w = ![w 0, w 2, w 3] := by funext l; fin_cases l <;> rfl
  have r2 : Fin.removeNth 2 w = ![w 0, w 1, w 3] := by funext l; fin_cases l <;> rfl
  have r3 : Fin.removeNth 3 w = ![w 0, w 1, w 2] := by funext l; fin_cases l <;> rfl
  rw [extDerivWithin_apply hηd hu, Fin.sum_univ_four, r0, r1, r2, r3, hh, hh, hh, hh]
  refine Eq.trans ?_ halg
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show ((3 : Fin 4) : ℕ) = 3 from rfl,
    zsmul_eq_mul]
  push_cast
  ring

/-- The chart expression of `dθ + ⅓ [θ ∧ θ]` on two vectors. -/
theorem formInChart_primitiveCurvature_apply
    {Θ : ∀ x : X, TangentSpace J x →L[ℝ] GroupLieAlgebra I G}
    (hΘ : Manifold.IsSmoothForm J (LieGroup.oneForm Θ)) (x : X) {z : F}
    (hz : z ∈ (extChartAt J x).target) (q r : F) :
    Manifold.formInChartB J x (primitiveCurvature J Θ) z ![q, r] =
      extDerivWithin (Manifold.formInChartB J x (LieGroup.oneForm Θ)) (range J) z ![q, r] +
        (3 : ℝ)⁻¹ • (LieGroup.lieBracketCLM I G
            (Manifold.formInChartB J x (LieGroup.oneForm Θ) z ![q])
            (Manifold.formInChartB J x (LieGroup.oneForm Θ) z ![r]) -
          LieGroup.lieBracketCLM I G (Manifold.formInChartB J x (LieGroup.oneForm Θ) z ![r])
            (Manifold.formInChartB J x (LieGroup.oneForm Θ) z ![q])) := by
  rw [primitiveCurvature, Manifold.formInChart_add, Pi.add_apply, Manifold.formInChart_smul,
    Pi.smul_apply, Manifold.formInChart_wedgeOne, Manifold.formInChart_extDeriv hΘ x hz]
  generalize extDerivWithin (Manifold.formInChartB J x (LieGroup.oneForm Θ)) (range J) z = d
  generalize Manifold.formInChartB J x (LieGroup.oneForm Θ) z = α
  generalize LieGroup.lieBracketCLM I G = B
  show d ![q, r] + (3 : ℝ)⁻¹ • Manifold.wedgeOneAt B α α ![q, r] = _
  exact congrArg (fun e : E => d ![q, r] + (3 : ℝ)⁻¹ • e)
    (ContinuousAlternatingMap.alternatizeUncurryFin_wedge_apply_one (E := F) B α α q r)

/-- The chart expression of the primitive on three vectors. -/
theorem formInChart_primitiveForm_apply (pol : LieGroup.InvariantQuadraticForm I G)
    (Θ : ∀ x : X, TangentSpace J x →L[ℝ] GroupLieAlgebra I G) (x : X) (z p q r : F) :
    Manifold.formInChartB J x (primitiveForm J pol Θ) z ![p, q, r] =
      pol.trCLM (Manifold.formInChartB J x (LieGroup.oneForm Θ) z ![p])
          (Manifold.formInChartB J x (primitiveCurvature J Θ) z ![q, r]) -
        pol.trCLM (Manifold.formInChartB J x (LieGroup.oneForm Θ) z ![q])
          (Manifold.formInChartB J x (primitiveCurvature J Θ) z ![p, r]) +
        pol.trCLM (Manifold.formInChartB J x (LieGroup.oneForm Θ) z ![r])
          (Manifold.formInChartB J x (primitiveCurvature J Θ) z ![p, q]) := by
  rw [primitiveForm, Manifold.formInChart_wedgeOne]
  exact ContinuousAlternatingMap.alternatizeUncurryFin_wedge_apply_two (E := F) _ _ _ p q r

/-- **The primitive**: `d (⟨θ ∧ dθ⟩ + ⅓ ⟨θ ∧ [θ ∧ θ]⟩) = ⟨Ω ∧ Ω⟩`. -/
theorem extDeriv_primitiveForm (pol : LieGroup.InvariantQuadraticForm I G)
    {Θ : ∀ x : X, TangentSpace J x →L[ℝ] GroupLieAlgebra I G}
    (hΘ : Manifold.IsSmoothForm J (LieGroup.oneForm Θ)) :
    Manifold.extDeriv J (primitiveForm J pol Θ) =
      LieGroup.invariantForms.chernWeilForm I J pol Θ := by
  funext x
  refine ContinuousAlternatingMap.ext fun (w : Fin 4 → TangentSpace J x) => ?_
  have hT : (extChartAt J x).target ∈ 𝓝[range J] (extChartAt J x x) :=
    extChartAt_target_mem_nhdsWithin x
  have hC := isSmoothForm_primitiveCurvature hΘ
  let A : F → F [⋀^Fin 1]→L[ℝ] E := Manifold.formInChartB J x (LieGroup.oneForm Θ)
  let C : F → F [⋀^Fin 2]→L[ℝ] E := Manifold.formInChartB J x (primitiveCurvature J Θ)
  let η : F → F [⋀^Fin 3]→L[ℝ] ℝ := Manifold.formInChartB J x (primitiveForm J pol Θ)
  have hA : ContDiffWithinAt ℝ 2 A (range J) (extChartAt J x x) :=
    ((hΘ x _ (mem_extChartAt_target x)).mono_of_mem_nhdsWithin hT).of_le ENat.LEInfty.out
  have hCv : ∀ q r : F, (fun z => C z ![q, r]) =ᶠ[𝓝[range J] (extChartAt J x x)]
      fun z => extDerivWithin A (range J) z ![q, r] + (3 : ℝ)⁻¹ •
        (LieGroup.lieBracketCLM I G (A z ![q]) (A z ![r]) -
          LieGroup.lieBracketCLM I G (A z ![r]) (A z ![q])) := fun q r =>
    eventually_of_mem hT fun z hz => formInChart_primitiveCurvature_apply hΘ x hz q r
  have hη : ∀ p q r : F, (fun z => η z ![p, q, r]) = fun z =>
      pol.trCLM (A z ![p]) (C z ![q, r]) - pol.trCLM (A z ![q]) (C z ![p, r]) +
        pol.trCLM (A z ![r]) (C z ![p, q]) := fun p q r =>
    funext fun z => formInChart_primitiveForm_apply pol Θ x z p q r
  have key := extDerivWithin_primitive (A := A) (C := C) (η := η) (trCLM_comm pol)
    lieBracketCLM_skew (trCLM_lie pol)
    lieBracketCLM_jacobi J.uniqueDiffOn (J.range_subset_closure_interior (mem_range_self _))
    (mem_range_self _) hA (hC.differentiableWithinAt x) hCv
    ((isSmoothForm_primitiveForm pol hΘ).differentiableWithinAt x) hη (w : Fin 4 → F)
  refine key.trans (Eq.trans ?_ (LieGroup.chernWeilForm_apply_four pol Θ x w).symm)
  have hF : ∀ i j, @id E (LieGroup.curvatureForm I J Θ x (w i) (w j)) =
      extDerivWithin A (range J) (extChartAt J x x) ![(w i : F), w j] +
        LieGroup.lieBracketCLM I G (A (extChartAt J x x) ![(w i : F)])
          (A (extChartAt J x x) ![(w j : F)]) := by
    intro i j
    simp only [A]
    rw [Manifold.formInChart_extChartAt_self]
    exact curvatureForm_eq_extDeriv Θ x (w i) (w j)
  refine congrArg (2 * ·) (congrArg₂ (· + ·) (congrArg₂ (· - ·) ?_ ?_) ?_) <;>
    exact (congrArg₂ (fun u v => pol.trCLM u v) (hF _ _) (hF _ _)).symm

end ChernSimons.Universal
