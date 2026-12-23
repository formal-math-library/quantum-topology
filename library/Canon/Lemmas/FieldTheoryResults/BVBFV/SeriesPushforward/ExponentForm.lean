/-
The exponent of a series as a bilinear form, and the exponent of a fibre integral.
-/
import Canon.Lemmas.FieldTheoryResults.BVBFV.SeriesPushforward.Average
import Canon.Lemmas.FieldTheoryResults.BVBFV.SeriesPushforward.Stages

/-!
# The exponent of a fibre integral

The exponent of a series is a bilinear form on the residual coordinates.  A fibre integral of the
series over a subspace has an exponent as well: the form on the image of an embedding that is equal
to the given one modulo the subspace and orthogonal to the subspace for the form.

## Main definitions

* `FieldTheoryResults.BVBFV.IsExponentForm`: the form of an exponent.

## Main results

* `FieldTheoryResults.BVBFV.IsFrameAverage.exists_exponent`: the exponent of a fibre integral.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff
open BVBFV QuantisationTheory.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV

variable {n : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] {aPart : Set N} {ι ρ ρ' : Type} [Fintype ι] [Fintype ρ] [Fintype ρ']
  {deg : ρ → ℕ} {deg' : ρ' → ℕ} {M : Bool × ι × ρ' → Bool × ι × ρ → ℝ}
  {L : Submodule ℝ (Bool × ι × ρ → ℝ)} {m : ℕ} {de : Fin m → ℤ}
  {e f : Fin m → Bool × ι × ρ → ℝ} {q : Matrix (Fin m) (Fin m) ℝ}
  {E F : List (compositeSpace n N ι ρ aPart deg).Point → StateRing}
  {B : LinearMap.BilinForm ℝ (Bool × ι × ρ → ℝ)}

/-- The values of `E` on vectors of residual coordinates are `i/ħ` times those of the form `B`. -/
def IsExponentForm (E : List (compositeSpace n N ι ρ aPart deg).Point → StateRing)
    (B : LinearMap.BilinForm ℝ (Bool × ι × ρ → ℝ)) : Prop :=
  ∀ v w, residualDerivative (residualDerivative E v) w [] = actionCoeff (B v w)

/-- The derivatives of a series along two vectors. -/
theorem residualDerivative_residualDerivative
    (E : List (compositeSpace n N ι ρ aPart deg).Point → StateRing) (v w : Bool × ι × ρ → ℝ) :
    residualDerivative (residualDerivative E v) w [] =
      ∑ y, w y • ∑ x, v x • E [⟨Sum.inl x, (1 : ℝ)⟩, ⟨Sum.inl y, (1 : ℝ)⟩] := by
  simp only [residualDerivative, LinearMap.sum_apply, Finset.sum_apply, insertion,
    LinearMap.smulRight_apply, LinearMap.proj_apply, Pi.smul_apply]

/-- **An exponent is a bilinear form.** -/
theorem HasExponent.exists_form {p : (compositeSpace n N ι ρ aPart deg).Point → Prop}
    (h : HasExponent p E F) : ∃ B, IsExponentForm E B := by
  classical
  choose S hS using fun x y : Bool × ι × ρ => h.real ⟨Sum.inl x, (1 : ℝ)⟩ ⟨Sum.inl y, (1 : ℝ)⟩
  refine ⟨Matrix.toBilin' (Matrix.of S), fun v w => ?_⟩
  rw [residualDerivative_residualDerivative, Matrix.toBilin'_apply, Finset.sum_comm, map_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← hS, ← map_smul, ← map_smul, Matrix.of_apply, smul_eq_mul, smul_eq_mul]
  exact congrArg _ (by ring)

section Frame

/-- A restricted series on two vectors. -/
theorem comap_pair_eq_imageDerivative {V V' : GradedSpace.{0}} (K : GradedMap V' V 0)
    (A : List V.Point → StateRing) (x y : V'.Point) :
    comap K A [x, y] = imageDerivative K y (imageDerivative K x A) [] :=
  (congrFun (insertion_comap K x A) [y]).trans ((congrFun (insertion_comap K y _) []).trans
    (comap_nil K _))

variable (hB : IsExponentForm E B) (hE : E ∈ formalFunctions _ StateRing)
  (hM : ∀ x y, coordinateDegree deg y ≠ coordinateDegree deg' x → M x y = 0)
  (he : ∀ r y, coordinateDegree deg y ≠ de r → e r y = 0)

include hB hE he

omit [Fintype ρ'] in
/-- The exponent on two lines. -/
theorem IsExponentForm.apply_lines (r s : Fin m) (t u : ℝ) :
    comap (fibreMap n aPart deg deg' de e M) E [⟨Sum.inr r, t⟩, ⟨Sum.inr s, u⟩] =
      actionCoeff (B (t • e r) (u • e s)) := by
  refine (comap_pair_eq_imageDerivative _ E _ _).trans ?_
  rw [imageDerivative_line (imageDerivative_mem _ _ hE) (he s), imageDerivative_line hE (he r), hB]

include hM

omit [Fintype ρ'] in
/-- The exponent on a line and a coordinate. -/
theorem IsExponentForm.apply_line_coordinate (r : Fin m) (x : Bool × ι × ρ') (t u : ℝ) :
    comap (fibreMap n aPart deg deg' de e M) E [⟨Sum.inr r, t⟩, ⟨Sum.inl (Sum.inl x), u⟩] =
      actionCoeff (B (t • e r) (u • M x)) := by
  refine (comap_pair_eq_imageDerivative _ E _ _).trans ?_
  rw [imageDerivative_coordinate (imageDerivative_mem _ _ hE) (hM x),
    imageDerivative_line hE (he r), hB]

omit he in
/-- **The exponent on the coordinates** is the form on the image. -/
theorem IsExponentForm.restrict : IsExponentForm (fun l : List (compositeSpace n N ι ρ' aPart
      deg').Point => comap (fibreMap n aPart deg deg' de e M) E (l.map (parameter de _)))
    (B.compl₁₂ (Fintype.linearCombination ℝ M) (Fintype.linearCombination ℝ M)) := by
  intro v w
  have h : ∀ x y, comap (fibreMap n aPart deg deg' de e M) E
      [⟨Sum.inl (Sum.inl x), (1 : ℝ)⟩, ⟨Sum.inl (Sum.inl y), (1 : ℝ)⟩] =
        actionCoeff (B (M x) (M y)) := fun x y => by
    refine (comap_pair_eq_imageDerivative _ E _ _).trans ?_
    rw [imageDerivative_coordinate (imageDerivative_mem _ _ hE) (hM y),
      imageDerivative_coordinate hE (hM x), hB, one_smul, one_smul]
  rw [residualDerivative_residualDerivative, LinearMap.compl₁₂_apply,
    Fintype.linearCombination_apply, Fintype.linearCombination_apply, map_sum, map_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [map_smul, map_smul]
  refine congrArg _ ?_
  rw [map_sum, LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [map_smul, LinearMap.smul_apply, map_smul, ← h]
  rfl

end Frame

variable {Ψ : List (compositeSpace n N ι ρ' aPart deg').Point → StateRing}

omit [Fintype ρ'] in
/-- The quadratic weight of a fibre integral is the form on the lines. -/
theorem IsFrameAverage.form_lines (hE : HasExponent IsResidual E F)
    (h0 : PowerSeries.coeff 0 (F []) ≠ 0) (h : IsFrameAverage M L F Ψ de e f q)
    (hB : IsExponentForm E B) (r s : Fin m) : B (e r) (e s) = q r s :=
  actionCoeff_injective (by
    rw [← hE.restrict.apply_lines (fun _ => isMarked_of_isLine) (by rwa [comap_nil]) h.coeff_zero
      (mul_exp_frameFactor fun r s => (h.symm r s).2).symm r s, ← one_smul ℝ (e r),
      ← one_smul ℝ (e s), ← hB.apply_lines hE.mem (fun r y => (h.frame.2.1 r y).1) (M := M)
        (deg' := deg')])

/-- **The exponent of a fibre integral** is the form on the rows of an embedding that is equal to
the given one modulo the subspace and orthogonal to this. -/
theorem IsFrameAverage.exists_exponent (hF : F ∈ formalFunctions _ StateRing)
    (hM : IsSymplecticEmbedding n deg deg' M) (hE : HasExponent IsResidual E F)
    (h0 : PowerSeries.coeff 0 (F []) ≠ 0) (h : IsFrameAverage M L F Ψ de e f q)
    (σ : (Bool × ι × ρ') ⊕ Fin m ⊕ Fin m ≃ Bool × ι × ρ) (hB : IsExponentForm E B) :
    ∃ M₁, IsSymplecticEmbedding n deg deg' M₁ ∧ (∀ x, M₁ x - M x ∈ L) ∧
      (∀ v ∈ L, ∀ x, B v (M₁ x) = 0) ∧ PowerSeries.coeff 0 (Ψ []) = PowerSeries.coeff 0 (F []) ∧
        ∃ E₁, HasExponent IsResidual E₁ Ψ ∧ IsExponentForm E₁ (B.compl₁₂
          (Fintype.linearCombination ℝ M₁) (Fintype.linearCombination ℝ M₁)) := by
  obtain ⟨M₁, f₁, hM₁, hsub, h₁, -, hl⟩ := h.exists_uncoupled hF hM hE h0 σ
  have hg := (mul_exp_frameFactor (deg' := deg') (F := F) (M := M₁) (e := e)
    fun r s => (h.symm r s).2).symm
  refine ⟨M₁, hM₁, hsub, fun v hv x => ?_,
    (hE.restrict.coeff_zero_average h.symm hl hg h₁.average).trans (by rw [comap_nil]), _,
    hE.restrict.average h.symm hl hg h₁.average, hB.restrict hE.mem hM₁.1⟩
  rw [← h.frame.1] at hv
  refine Submodule.span_le (p := LinearMap.ker (B.flip (M₁ x))).2 ?_ hv
  rintro _ ⟨r, rfl⟩
  refine actionCoeff_injective (Eq.trans ?_ (map_zero _).symm)
  have h2 := (hB.apply_line_coordinate hE.mem hM₁.1 (fun r y => (h.frame.2.1 r y).1) r x 1 1).symm
  rw [one_smul, one_smul] at h2
  exact h2.trans ((sub_zero _).symm.trans
    (hl ⟨Sum.inr r, (1 : ℝ)⟩ ⟨Sum.inl (Sum.inl x), (1 : ℝ)⟩ rfl))

end FieldTheoryResults.BVBFV
