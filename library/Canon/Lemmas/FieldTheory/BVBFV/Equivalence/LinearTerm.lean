/-
Linear functionals of the boundary fields given by forms.
-/
import Canon.Lemmas.FieldTheory.BVBFV.BoundaryDerivative
import Canon.Lemmas.FieldTheory.BVBFV.Equivalence.Degree
import Canon.Lemmas.FieldTheory.BVBFV.State.Action
import Canon.Lemmas.Manifold.Integral.BoundaryParts

/-!
# Linear boundary terms

A smooth form `γ` on the boundary gives the linear functionals `∫ β ∧ γ` of the `𝔹`-fields and
`∫ γ ∧ α` of the `𝔸`-fields.  They are formal functionals with smooth kernels, and the boundary
derivation sends them to the functionals of `dγ`, up to a sign.

## Main results

* `BVBFV.linearB`, `BVBFV.linearA`: the functionals.
* `BVBFV.derivation_linearB`, `BVBFV.derivation_linearA`: their derivatives.
-/

open scoped Manifold ContDiff
open Module

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n : ℕ} {P : PolarisedManifold n} {V : ℤ → Type} [∀ g, AddCommGroup (V g)]
  [∀ g, Module ℝ (V g)] {e : ℕ}

/-- A functional supported on lists of one entry and linear in it is a formal functional. -/
theorem mem_formalFunctionals_of_linear {W : GradedSpace} {f : List W.Point → ℂ}
    (hf : ∀ l, l.length ≠ 1 → f l = 0)
    (hadd : ∀ (i : W.Index) (v v' : W.space i), f [⟨i, v + v'⟩] = f [⟨i, v⟩] + f [⟨i, v'⟩])
    (hsmul : ∀ (i : W.Index) (c : ℝ) (v : W.space i), f [⟨i, c • v⟩] = c • f [⟨i, v⟩]) :
    f ∈ formalFunctionals W ℂ := by
  refine ⟨fun pre post i v v' => ?_, fun pre post i c v => ?_, fun pre post x y => ?_⟩
  · rcases pre with _ | ⟨a, pre⟩ <;> rcases post with _ | ⟨d, post⟩ <;>
      first
        | exact hadd i v v'
        | simp [hf _ (show (_ :: _ :: _ : List W.Point).length ≠ 1 by simp),
            hf (_ :: (_ ++ _ :: _)) (by simp)]
  · rcases pre with _ | ⟨a, pre⟩ <;> rcases post with _ | ⟨d, post⟩ <;>
      first
        | exact hsmul i c v
        | simp [hf _ (show (_ :: _ :: _ : List W.Point).length ≠ 1 by simp),
            hf (_ :: (_ ++ _ :: _)) (by simp)]
  · rw [hf _ (by simp; omega), hf _ (by simp; omega), mul_zero]

variable (V) in
/-- The functional `β ↦ ∫ β ∧ γ` of the `𝔹`-fields. -/
def linearB (γ : (x : P.N) → TangentSpace (𝓡 n) x [⋀^Fin e]→L[ℝ] ℝ) :
    List ((GradedSpace.ofDegrees V).prod (boundaryFields P)).Point → ℂ
  | [⟨Sum.inr (Sum.inr _), β⟩] => (boundaryWedgeIntegral β.1 γ : ℂ)
  | _ => 0

variable (V) in
/-- The functional `α ↦ ∫ γ ∧ α` of the `𝔸`-fields. -/
def linearA (γ : (x : P.N) → TangentSpace (𝓡 n) x [⋀^Fin e]→L[ℝ] ℝ) :
    List ((GradedSpace.ofDegrees V).prod (boundaryFields P)).Point → ℂ
  | [⟨Sum.inr (Sum.inl _), α⟩] => (boundaryWedgeIntegral γ α.1 : ℂ)
  | _ => 0

variable {γ : (x : P.N) → TangentSpace (𝓡 n) x [⋀^Fin e]→L[ℝ] ℝ}

theorem linearB_of_length (l : List ((GradedSpace.ofDegrees V).prod (boundaryFields P)).Point)
    (hl : l.length ≠ 1) : linearB V γ l = 0 := by
  rcases l with _ | ⟨x, _ | ⟨y, l⟩⟩
  · rfl
  · simp at hl
  · rcases x with ⟨i | q | q, v⟩ <;> rfl

theorem linearA_of_length (l : List ((GradedSpace.ofDegrees V).prod (boundaryFields P)).Point)
    (hl : l.length ≠ 1) : linearA V γ l = 0 := by
  rcases l with _ | ⟨x, _ | ⟨y, l⟩⟩
  · rfl
  · simp at hl
  · rcases x with ⟨i | q | q, v⟩ <;> rfl

/-- The functional of the `𝔹`-fields is a formal functional. -/
theorem linearB_mem (hγ : Manifold.IsSmoothForm (𝓡 n) γ) :
    linearB V γ ∈ formalFunctionals ((GradedSpace.ofDegrees V).prod (boundaryFields P)) ℂ := by
  refine mem_formalFunctionals_of_linear linearB_of_length (fun i v v' => ?_) fun i c v => ?_
  · rcases i with i | q | q
    · exact (add_zero _).symm
    · exact (add_zero _).symm
    · refine (congrArg Complex.ofReal ?_).trans (Complex.ofReal_add _ _)
      exact integral_wedgeForms_add_left _ v.2.1 v'.2.1 hγ
  · rcases i with i | q | q
    · exact (smul_zero _).symm
    · exact (smul_zero _).symm
    · refine (congrArg Complex.ofReal ?_).trans
        ((Complex.ofReal_mul _ _).trans (Complex.real_smul).symm)
      exact integral_wedgeForms_smul_left _ c _ _

/-- The functional of the `𝔸`-fields is a formal functional. -/
theorem linearA_mem (hγ : Manifold.IsSmoothForm (𝓡 n) γ) :
    linearA V γ ∈ formalFunctionals ((GradedSpace.ofDegrees V).prod (boundaryFields P)) ℂ := by
  refine mem_formalFunctionals_of_linear linearA_of_length (fun i v v' => ?_) fun i c v => ?_
  · rcases i with i | q | q
    · exact (add_zero _).symm
    · refine (congrArg Complex.ofReal ?_).trans (Complex.ofReal_add _ _)
      exact integral_wedgeForms_add_right _ hγ v.2.1 v'.2.1
    · exact (add_zero _).symm
  · rcases i with i | q | q
    · exact (smul_zero _).symm
    · refine (congrArg Complex.ofReal ?_).trans
        ((Complex.ofReal_mul _ _).trans (Complex.real_smul).symm)
      exact integral_wedgeForms_smul_right _ c _ _
    · exact (smul_zero _).symm

/-- The degree of the functional of the `𝔹`-fields. -/
theorem hasDegree_linearB : HasDegree ((e : ℤ) - 1) (linearB V γ) := by
  intro l hl
  rcases l with _ | ⟨⟨i | q | q, v⟩, _ | ⟨y, l⟩⟩ <;> try rfl
  show (boundaryWedgeIntegral _ γ : ℂ) = 0
  rw [boundaryWedgeIntegral_eq_zero_of_degree _ _ fun h => hl (by
    show (n : ℤ) - 1 - q + 0 = e - 1
    omega)]
  exact Complex.ofReal_zero

/-- The degree of the functional of the `𝔸`-fields. -/
theorem hasDegree_linearA : HasDegree ((e : ℤ) + 1 - n) (linearA V γ) := by
  intro l hl
  rcases l with _ | ⟨⟨i | q | q, v⟩, _ | ⟨y, l⟩⟩ <;> try rfl
  show (boundaryWedgeIntegral γ _ : ℂ) = 0
  rw [boundaryWedgeIntegral_eq_zero_of_degree _ _ fun h => hl (by
    show (1 : ℤ) - q + 0 = e + 1 - n
    omega)]
  exact Complex.ofReal_zero

/-- The functional of the `𝔹`-fields does not see residual fields. -/
theorem insertion_linearB (g : ℤ) (v : V g) :
    insertion (leftPoint (boundaryFields P) v) (linearB V γ) = 0 := by
  funext l
  rcases l with _ | ⟨y, l⟩ <;> rfl

/-- The functional of the `𝔸`-fields does not see residual fields. -/
theorem insertion_linearA (g : ℤ) (v : V g) :
    insertion (leftPoint (boundaryFields P) v) (linearA V γ) = 0 := by
  funext l
  rcases l with _ | ⟨y, l⟩ <;> rfl

/-- The functional of the `𝔹`-fields has smooth kernels. -/
theorem hasKernels_linearB (hγ : Manifold.IsSmoothForm (𝓡 n) γ) : HasKernels (linearB V γ) := by
  intro r m i
  rcases m with _ | _ | m
  · exact mem_kernelFunctions_zero i _
  · rcases r with _ | ⟨x, r⟩
    · obtain ⟨j, rfl⟩ : ∃ j, i = ![j] := ⟨i 0, funext fun l => by fin_cases l; rfl⟩
      rcases j with p | p
      · exact (kernelFunctions _).zero_mem
      · convert ofReal_mul_mem_kernelFunctions (kernelValue_mem_kernelFunctions
          ![(Sum.inr p : (boundaryFields P).Index)] (isSmoothKernel_singleKernel hγ))
          ((-1) ^ (p * e)) using 1
        funext β
        refine congrArg Complex.ofReal ?_
        rw [kernelValue_singleKernel]
        exact boundaryWedgeIntegral_comm _ _
    · convert (kernelFunctions i).zero_mem using 1
      funext β
      exact linearB_of_length _ (by simp [residualList])
  · convert (kernelFunctions i).zero_mem using 1
    funext β
    exact linearB_of_length _ (by simp [residualList]; omega)

/-- The functional of the `𝔸`-fields has smooth kernels. -/
theorem hasKernels_linearA (hγ : Manifold.IsSmoothForm (𝓡 n) γ) : HasKernels (linearA V γ) := by
  intro r m i
  rcases m with _ | _ | m
  · exact mem_kernelFunctions_zero i _
  · rcases r with _ | ⟨x, r⟩
    · obtain ⟨j, rfl⟩ : ∃ j, i = ![j] := ⟨i 0, funext fun l => by fin_cases l; rfl⟩
      rcases j with q | q
      · convert kernelValue_mem_kernelFunctions
          ![(Sum.inl q : (boundaryFields P).Index)] (isSmoothKernel_singleKernel hγ) using 1
        funext β
        refine congrArg Complex.ofReal ?_
        rw [kernelValue_singleKernel]
        rfl
      · exact (kernelFunctions _).zero_mem
    · convert (kernelFunctions i).zero_mem using 1
      funext β
      exact linearA_of_length _ (by simp [residualList])
  · convert (kernelFunctions i).zero_mem using 1
    funext β
    exact linearA_of_length _ (by simp [residualList]; omega)

/-- Stokes' theorem for two forms on the boundary. -/
theorem boundaryWedgeIntegral_extDeriv {p q : ℕ} (hpq : p + q + 1 = n)
    {β : (x : P.N) → TangentSpace (𝓡 n) x [⋀^Fin p]→L[ℝ] ℝ}
    {α : (x : P.N) → TangentSpace (𝓡 n) x [⋀^Fin q]→L[ℝ] ℝ}
    (hβ : Manifold.IsSmoothForm (𝓡 n) β) (hα : Manifold.IsSmoothForm (𝓡 n) α) :
    boundaryWedgeIntegral (Manifold.extDeriv (𝓡 n) β) α +
      (-1 : ℝ) ^ p * boundaryWedgeIntegral β (Manifold.extDeriv (𝓡 n) α) = 0 := by
  have hdim : p + q + 1 = finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
    rw [finrank_euclideanSpace_fin]; omega
  rw [boundaryWedgeIntegral, boundaryWedgeIntegral,
    ← Manifold.integral_extDeriv_wedgeForms _ hdim hβ hα]
  exact Manifold.integral_extDeriv_eq_zero _ hdim
    (Manifold.WedgeAlgebra.isSmoothForm_wedgeForms hβ hα)

/-- The sign at a boundary point of a functional of forms. -/
theorem boundaryDerivative_sign (a : ℤ) : (((a.negOnePow : ℤˣ) : ℤ) : ℝ) = (-1 : ℝ) ^ a := by
  exact Int.cast_negOnePow ℝ a

/-- **The derivative of a functional of the `𝔹`-fields.** -/
theorem derivation_linearB (hγ : Manifold.IsSmoothForm (𝓡 n) γ) :
    derivation (boundaryDerivative P) (linearB V γ) =
      ((-1 : ℂ) ^ n) • linearB V (Manifold.extDeriv (𝓡 n) γ) := by
  have h1 : ∀ x, derivation (boundaryDerivative (V := V) P) (linearB V γ) [x] =
      (((boundaryDerivative P).apply x).map fun y => linearB V γ [y]).sum := fun x => by
    simp [derivation_cons]
  have h0 := derivation_eq_zero_of_length (boundaryDerivative (V := V) P)
    (linearB_of_length (γ := γ))
  funext l
  by_cases hl : l.length = 1
  swap
  · rw [h0 l hl, Pi.smul_apply, linearB_of_length l hl, smul_zero]
  obtain ⟨⟨i | q | q, v⟩, rfl⟩ := List.length_eq_one_iff.1 hl <;> rw [h1, Pi.smul_apply]
  · simp [boundaryDerivative, GradedMap.apply, linearB]
  · simp [boundaryDerivative, GradedMap.apply, linearB]
  · simp only [boundaryDerivative, GradedMap.apply, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, smul_eq_mul, linearB]
    have hs : boundaryWedgeIntegral
        ((((((n : ℤ) - 1 - q).negOnePow : ℤˣ) : ℤ) •
          formsOnDeriv P P.bPart P.isClopen_aPart.compl q) v).1 γ =
        (-1 : ℝ) ^ ((n : ℤ) - 1 - q) *
          boundaryWedgeIntegral (Manifold.extDeriv (𝓡 n) v.1) γ := by
      rw [← boundaryDerivative_sign, boundaryWedgeIntegral, boundaryWedgeIntegral,
        ← integral_wedgeForms_smul_left]
      refine congrArg (fun θ => Manifold.integral _ _ (Manifold.wedgeForms θ γ)) ?_
      exact (Int.cast_smul_eq_zsmul ℝ _ _).symm
    refine (congrArg (fun r : ℝ => (r : ℂ)) hs).trans ?_
    by_cases hq : q + e + 1 = n
    · have hst := boundaryWedgeIntegral_extDeriv hq v.2.1 hγ
      have hsg : (-1 : ℝ) ^ ((n : ℤ) - 1 - q) = (-1 : ℝ) ^ (e : ℤ) := by
        congr 1; omega
      rw [hsg, zpow_natCast, eq_neg_of_add_eq_zero_left hst,
        show ((-1 : ℂ) ^ n) = (-1) ^ (q + e + 1) by rw [hq]]
      push_cast
      ring
    · rw [boundaryWedgeIntegral_eq_zero_of_degree _ _ (by omega),
        boundaryWedgeIntegral_eq_zero_of_degree _ _ (by omega)]
      simp

/-- **The derivative of a functional of the `𝔸`-fields.** -/
theorem derivation_linearA (hγ : Manifold.IsSmoothForm (𝓡 n) γ) :
    derivation (boundaryDerivative P) (linearA V γ) =
      ((-1 : ℂ) ^ (n + 1)) • linearA V (Manifold.extDeriv (𝓡 n) γ) := by
  have h1 : ∀ x, derivation (boundaryDerivative (V := V) P) (linearA V γ) [x] =
      (((boundaryDerivative P).apply x).map fun y => linearA V γ [y]).sum := fun x => by
    simp [derivation_cons]
  have h0 := derivation_eq_zero_of_length (boundaryDerivative (V := V) P)
    (linearA_of_length (γ := γ))
  funext l
  by_cases hl : l.length = 1
  swap
  · rw [h0 l hl, Pi.smul_apply, linearA_of_length l hl, smul_zero]
  obtain ⟨⟨i | q | q, v⟩, rfl⟩ := List.length_eq_one_iff.1 hl <;> rw [h1, Pi.smul_apply]
  · simp [boundaryDerivative, GradedMap.apply, linearA]
  · simp only [boundaryDerivative, GradedMap.apply, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, smul_eq_mul, linearA]
    have hs : boundaryWedgeIntegral γ
        ((((((1 : ℤ) - q).negOnePow : ℤˣ) : ℤ) •
          formsOnDeriv P P.aPart P.isClopen_aPart q) v).1 =
        (-1 : ℝ) ^ ((1 : ℤ) - q) *
          boundaryWedgeIntegral γ (Manifold.extDeriv (𝓡 n) v.1) := by
      rw [← boundaryDerivative_sign, boundaryWedgeIntegral, boundaryWedgeIntegral,
        ← integral_wedgeForms_smul_right]
      refine congrArg (fun θ => Manifold.integral _ _ (Manifold.wedgeForms γ θ)) ?_
      exact (Int.cast_smul_eq_zsmul ℝ _ _).symm
    refine (congrArg (fun r : ℝ => (r : ℂ)) hs).trans ?_
    by_cases hq : e + q + 1 = n
    · have hst := boundaryWedgeIntegral_extDeriv hq hγ v.2.1
      have hsg : (-1 : ℝ) ^ ((1 : ℤ) - q) = -(-1 : ℝ) ^ q := by
        rw [zpow_sub₀ (by norm_num), zpow_natCast, zpow_one, div_eq_mul_inv, ← inv_pow]
        norm_num
      have he2 : ((-1 : ℝ) ^ e) * (-1) ^ e = 1 := by rw [← mul_pow]; norm_num
      have hst' : boundaryWedgeIntegral γ (Manifold.extDeriv (𝓡 n) v.1) =
          -((-1 : ℝ) ^ e * boundaryWedgeIntegral (Manifold.extDeriv (𝓡 n) γ) v.1) := by
        linear_combination (-1 : ℝ) ^ e * hst -
          boundaryWedgeIntegral γ (Manifold.extDeriv (𝓡 n) v.1) * he2
      rw [hsg, hst', show ((-1 : ℂ) ^ (n + 1)) = (-1) ^ (e + q + 1 + 1) by rw [hq]]
      push_cast
      ring
    · rw [boundaryWedgeIntegral_eq_zero_of_degree _ _ (by omega),
        boundaryWedgeIntegral_eq_zero_of_degree _ _ (by omega)]
      simp
  · simp [boundaryDerivative, GradedMap.apply, linearA]

/-- The functional of a closed form on `𝔹`-fields is killed by the boundary derivation. -/
theorem derivation_linearB_of_closed (hγ : Manifold.IsSmoothForm (𝓡 n) γ)
    (hd : Manifold.extDeriv (𝓡 n) γ = 0) :
    derivation (boundaryDerivative P) (linearB V γ) = 0 := by
  rw [derivation_linearB hγ, hd]
  funext l
  rcases l with _ | ⟨⟨i | q | q, v⟩, _ | ⟨y, l⟩⟩ <;> try simp [linearB]
  rw [boundaryWedgeIntegral, ← zero_smul ℝ (0 : (x : P.N) → TangentSpace (𝓡 n) x
    [⋀^Fin (e + 1)]→L[ℝ] ℝ), integral_wedgeForms_smul_right, zero_mul]

/-- The functional of a closed form on `𝔸`-fields is killed by the boundary derivation. -/
theorem derivation_linearA_of_closed (hγ : Manifold.IsSmoothForm (𝓡 n) γ)
    (hd : Manifold.extDeriv (𝓡 n) γ = 0) :
    derivation (boundaryDerivative P) (linearA V γ) = 0 := by
  rw [derivation_linearA hγ, hd]
  funext l
  rcases l with _ | ⟨⟨i | q | q, v⟩, _ | ⟨y, l⟩⟩ <;> try simp [linearA]
  rw [boundaryWedgeIntegral, ← zero_smul ℝ (0 : (x : P.N) → TangentSpace (𝓡 n) x
    [⋀^Fin (e + 1)]→L[ℝ] ℝ), integral_wedgeForms_smul_left, zero_mul]

end BVBFV
