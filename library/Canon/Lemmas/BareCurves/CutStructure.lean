/-
Almost complex structures that are cut off.
-/
import Canon.Lemmas.BareCurves.Coefficient

/-!
# Structures that are cut off

An almost complex structure near `J` is cut off by a function: the result is this structure where
the function is one, and `J` where the function is zero.

## Main definition

* `BareCurves.cutStructure`: the structure that is cut off.

## Main results

* `BareCurves.isWithin_cutStructure`: it is near `J`.
* `BareCurves.contMDiffAt_cutStructure`: it is smooth.
-/

open Bundle Filter Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X]

/-- The coefficient of the structure `A`, times the function `θ`. -/
def cutCoefficient (J : EndoField E X) (θ : X → ℝ) (A : EndoField E X) : EndoField E X :=
  fun x => θ x • (coefficient (E := E) (J x) (A x) : TangentSpace 𝓘(ℝ, E) x →L[ℝ] _)

/-- The almost complex structure `A`, **cut off** by the function `θ`: it is `A` where `θ` is one,
and `J` where `θ` is zero. -/
def cutStructure (J : EndoField E X) (θ : X → ℝ) (A : EndoField E X) : EndoField E X :=
  fun x => conjugateStructure (E := E) (J x) (cutCoefficient J θ A x)

variable {J A : EndoField E X} {θ : X → ℝ} {x : X}

/-- The structure is `J` where the function is zero, and where it was `J`. -/
theorem cutStructure_eq_left (h : θ x = 0 ∨ A x = J x) : cutStructure J θ A x = J x := by
  have h1 : cutCoefficient J θ A x = 0 := by
    obtain h | h := h
    · exact (congrArg (· • coefficient (structureAt J x) (structureAt A x)) h).trans (zero_smul _ _)
    · have h2 : coefficient (structureAt J x) (structureAt A x) = 0 := by
        rw [coefficient, show structureAt A x = structureAt J x from h, sub_self, mul_zero]
      exact (congrArg (θ x • ·) h2).trans (smul_zero (A := E →L[ℝ] E) _)
  rw [cutStructure, h1]
  exact conjugateStructure_zero _

variable [IsManifold 𝓘(ℝ, E) ∞ X] [FiniteDimensional ℝ E] {σ : SymplecticForm 𝓘(ℝ, E) X} {δ : ℝ}

/-- The sum of two structures that are near each other is invertible. -/
theorem isUnit_add_of_isWithin (hJ : IsAlmostComplexStructure J) (hσ : σ.IsTamed J) (hδ : 0 ≤ δ)
    (hδ' : δ ≤ 1 / 4) (hA : IsWithin σ J δ x (A x) (J x)) :
    IsUnit (structureAt J x + structureAt A x) :=
  isUnit_add (a := 0) (J := structureAt J x) (structureNorm_apply hσ hJ)
    (fun _ => eq_zero_of_structureNorm_eq_zero hσ) (by linarith) (fun v => by simp)
    ((isWithin_iff_structureNorm hσ hδ).1 hA)

/-- The structure does not change where the function is one. -/
theorem cutStructure_eq_right (hJ : IsAlmostComplexStructure J) (hσ : σ.IsTamed J) (hδ : 0 ≤ δ)
    (hδ' : δ ≤ 1 / 4) (hA : IsWithin σ J δ x (A x) (J x)) (hA' : A x ∘L A x = -.id ℝ _)
    (h : θ x = 1) : cutStructure J θ A x = A x := by
  rw [cutStructure, cutCoefficient, h, one_smul]
  exact conjugateStructure_coefficient (E := E) (hJ.comp_self x) hA'
    (isUnit_add_of_isWithin hJ hσ hδ hδ' hA)

section Within

variable (hJ : IsAlmostComplexStructure J) (hσ : σ.IsTamed J) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1 / 4)
  (hA : IsWithin σ J δ x (A x) (J x)) (hθ : θ x ∈ Icc (0 : ℝ) 1)
include hJ hδ hδ' hA hθ

/-- The coefficient stays small. -/
private theorem cutCoefficient_apply_le (v : E) :
    structureNorm hσ x (cutCoefficient J θ A x v) ≤ δ / (2 - δ) * structureNorm hσ x v := by
  have h1 : structureNorm hσ x (θ x • coefficient (structureAt J x) (structureAt A x) v) ≤
      structureNorm hσ x (coefficient (structureAt J x) (structureAt A x) v) := by
    rw [map_smul_eq_mul, Real.norm_of_nonneg hθ.1]
    exact mul_le_of_le_one_left (apply_nonneg _ _) hθ.2
  refine h1.trans ?_
  rw [div_mul_eq_mul_div, le_div_iff₀' (by linarith)]
  exact mul_coefficient_le (structureNorm_apply hσ hJ)
    (fun _ => eq_zero_of_structureNorm_eq_zero hσ) (by linarith)
    ((isWithin_iff_structureNorm hσ hδ).1 hA) v

/-- The sum of the identity and the coefficient is invertible. -/
theorem isUnit_one_add_cutCoefficient (hσ : σ.IsTamed J) :
    IsUnit (1 + structureAt (cutCoefficient J θ A) x) :=
  isUnit_one_add_of_le (fun _ => eq_zero_of_structureNorm_eq_zero hσ)
    ((div_lt_one (by linarith)).2 (by linarith)) (cutCoefficient_apply_le hJ hσ hδ hδ' hA hθ)

/-- **Structures that are cut off** are near `J`. -/
theorem isWithin_cutStructure (hσ : σ.IsTamed J) :
    IsWithin σ J (2 * δ) x (cutStructure J θ A x) (J x) := by
  refine (isWithin_iff_structureNorm hσ (by linarith)).2 fun v => ?_
  have hη : δ / (2 - δ) * (2 - δ) = δ := div_mul_cancel₀ _ (by linarith)
  have h2 := mul_conjugateStructure_sub_le (A := structureAt J x)
    (isUnit_one_add_cutCoefficient hJ hδ hδ' hA hθ hσ) zero_le_one
    (div_nonneg hδ (by linarith)) ((div_le_one (by linarith)).2 (by linarith))
    (fun v => (structureNorm_apply hσ hJ v).trans_le (one_mul _).ge)
    (cutCoefficient_apply_le hJ hσ hδ hδ' hA hθ) v
  have h3 := mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ 2 - δ)
  have h4 := apply_nonneg (structureNorm hσ x) ((cutStructure J θ A x - J x) v)
  have h5 := mul_nonneg hδ (apply_nonneg (structureNorm hσ x) v)
  change (2 - δ) * ((1 - δ / (2 - δ)) * structureNorm hσ x ((cutStructure J θ A x - J x) v)) ≤ _
    at h3
  have h6 : (2 - 2 * δ) * structureNorm hσ x ((cutStructure J θ A x - J x) v) ≤
      2 * δ * structureNorm hσ x v := by
    linear_combination h3 + (structureNorm hσ x ((cutStructure J θ A x - J x) v) +
      2 * structureNorm hσ x v) * hη
  nlinarith

/-- Structures that are cut off are almost complex. -/
theorem cutStructure_comp_self (hσ : σ.IsTamed J) :
    cutStructure J θ A x ∘L cutStructure J θ A x = -.id ℝ _ :=
  conjugateStructure_mul_self (E := E) (isUnit_one_add_cutCoefficient hJ hδ hδ' hA hθ hσ)
    (hJ.comp_self x)

end Within

/-- The coefficient depends continuously on the structure. -/
theorem isWithin_cutCoefficient (hJ : IsAlmostComplexStructure J) (hσ : σ.IsTamed J) (hδ : 0 ≤ δ)
    (hδ' : δ ≤ 1 / 4) (hA : IsWithin σ J (1 / 4) x (A x) (J x)) {A' : EndoField E X}
    (hA' : IsWithin σ J δ x (A' x) (A x)) (hθ : θ x ∈ Icc (0 : ℝ) 1) :
    IsWithin σ J (2 * δ) x (cutCoefficient J θ A' x) (cutCoefficient J θ A x) := by
  refine (isWithin_iff_structureNorm hσ (by linarith)).2 fun v => ?_
  have h0 (v : E) : structureNorm hσ x ((structureAt J x - structureAt J x) v) ≤
      δ * structureNorm hσ x v := by
    rw [sub_self]
    exact (map_zero _).trans_le (mul_nonneg hδ (apply_nonneg _ v))
  have h1 := coefficient_sub_le (structureNorm_apply hσ hJ)
    (fun _ => eq_zero_of_structureNorm_eq_zero hσ) hδ hδ'
    ((isWithin_iff_structureNorm hσ (by norm_num)).1 hA) h0
    ((isWithin_iff_structureNorm hσ hδ).1 hA') v
  have h2 : (cutCoefficient J θ A' x - cutCoefficient J θ A x) v =
      θ x • (coefficient (structureAt J x) (structureAt A' x) -
        coefficient (structureAt J x) (structureAt A x)) v :=
    (smul_sub (θ x) (coefficient (structureAt J x) (structureAt A' x) v) _).symm
  rw [h2, map_smul_eq_mul, Real.norm_of_nonneg hθ.1]
  exact (mul_le_of_le_one_left (apply_nonneg _ _) hθ.2).trans h1

variable {F H Y : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
  {I : ModelWithCorners ℝ F H} [TopologicalSpace Y] [ChartedSpace H Y] {A : Y → EndoField E X}
  {q : Y × X}

omit [FiniteDimensional ℝ E] in
/-- Products of smooth functions and smooth families of endomorphisms are smooth. -/
private theorem contMDiffAt_smul (hθ : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ θ q.2)
    (hA : ContMDiffAt (I.prod 𝓘(ℝ, E)) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun q : Y × X => TotalSpace.mk'
        (E := fun x : X => TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) (E →L[ℝ] E) q.2
        (A q.1 q.2)) q) :
    ContMDiffAt (I.prod 𝓘(ℝ, E)) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun q : Y × X => TotalSpace.mk'
        (E := fun x : X => TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) (E →L[ℝ] E) q.2
        (θ q.2 • A q.1 q.2)) q := by
  refine (contMDiffAt_hom_bundle _).2 ⟨contMDiffAt_snd, ((hθ.comp q contMDiffAt_snd).smul
    ((contMDiffAt_hom_bundle _).1 hA).2).congr_of_eventuallyEq (.of_forall fun q => ?_)⟩
  ext v
  simp [ContinuousLinearMap.inCoordinates]

/-- The coefficient stays smooth. -/
theorem contMDiffAt_cutCoefficient (hθ : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ θ q.2)
    (hJ : IsAlmostComplexStructure J)
    (hA : ContMDiffAt (I.prod 𝓘(ℝ, E)) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun q : Y × X => TotalSpace.mk'
        (E := fun x : X => TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) (E →L[ℝ] E) q.2
        (A q.1 q.2)) q)
    (h : IsUnit (structureAt J q.2 + structureAt (A q.1) q.2)) :
    ContMDiffAt (I.prod 𝓘(ℝ, E)) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun q : Y × X => TotalSpace.mk'
        (E := fun x : X => TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) (E →L[ℝ] E) q.2
        (cutCoefficient J θ (A q.1) q.2)) q := by
  exact contMDiffAt_smul (A := fun y x => coefficient (E := E) (J x) (A y x)) hθ
    (contMDiffAt_coefficient (A := fun _ => J) ((hJ.contMDiff q.2).comp q contMDiffAt_snd) hA h)

/-- **Structures that are cut off** are smooth. -/
theorem contMDiffAt_cutStructure (hθ : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ θ q.2)
    (hJ : IsAlmostComplexStructure J)
    (hA : ContMDiffAt (I.prod 𝓘(ℝ, E)) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun q : Y × X => TotalSpace.mk'
        (E := fun x : X => TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) (E →L[ℝ] E) q.2
        (A q.1 q.2)) q)
    (h : IsUnit (structureAt J q.2 + structureAt (A q.1) q.2))
    (h' : IsUnit (1 + structureAt (cutCoefficient J θ (A q.1)) q.2)) :
    ContMDiffAt (I.prod 𝓘(ℝ, E)) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun q : Y × X => TotalSpace.mk'
        (E := fun x : X => TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) (E →L[ℝ] E) q.2
        (cutStructure J θ (A q.1) q.2)) q := by
  have := FiniteDimensional.complete ℝ E
  refine StatementNotions.OpenModuli.contMDiffAt_of_conj (Φ := conjugateStructure)
    conjugateStructure_conj (fun T => contDiffAt_conjugateStructure ?_)
    ((hJ.contMDiff q.2).comp q contMDiffAt_snd) (contMDiffAt_cutCoefficient hθ hJ hA h)
  have h3 := (MulEquiv.isUnit_map T.conjContinuousAlgEquiv).2 h'
  rwa [map_add, map_one] at h3

/-- An almost complex structure near `J` that is cut off is an almost complex structure. -/
theorem isAlmostComplexStructure_cutStructure {A : EndoField E X} (hJ : IsAlmostComplexStructure J)
    (hσ : σ.IsTamed J) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1 / 4) (hA : IsAlmostComplexStructure A)
    (h : ∀ x, IsWithin σ J δ x (A x) (J x)) (hθ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ θ)
    (hθ' : ∀ x, θ x ∈ Icc (0 : ℝ) 1) : IsAlmostComplexStructure (cutStructure J θ A) where
  comp_self x := cutStructure_comp_self hJ hδ hδ' (h x) (hθ' x) hσ
  contMDiff x := ContMDiffAt.comp x (f := fun x : X => ((0 : ℝ), x))
    (contMDiffAt_cutStructure (I := 𝓘(ℝ, ℝ)) (A := fun _ : ℝ => A) (q := (0, x)) (hθ x) hJ
      ((hA.contMDiff x).comp ((0 : ℝ), x) contMDiffAt_snd)
      (isUnit_add_of_isWithin hJ hσ hδ hδ' (h x))
      (isUnit_one_add_cutCoefficient hJ hδ hδ' (h x) (hθ' x) hσ))
    (contMDiffAt_const.prodMk contMDiffAt_id)

end BareCurves
