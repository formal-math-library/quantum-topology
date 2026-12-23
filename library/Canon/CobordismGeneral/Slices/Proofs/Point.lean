import Canon.CobordismGeneral.Slices.Proofs.Slice
import Canon.Other.Proofs.HigherCategory.Bordism.Point

/-!
# Points with stable frames and their products with the interval

A stable frame makes the point of dimension `n` a family with sliced values: the tangential parts
of the standard vectors and the direction of the frame.  For the frame given by the identity
matrix its product with the interval is the positively framed point of dimension `n + 1`.

## Main definitions

* `CobordismGeneral.Slices.slicedPoint A`: the point with the sliced value of a stable frame.

## Main results

* `CobordismGeneral.Slices.isAdmissible_slicedVectors`: the values of stable frames on spanning
  independent vectors are admissible.
* `CobordismGeneral.Slices.suspension_app_slicedPoint`: the product of the standard point.
-/

open CategoryTheory Simplicial Opposite Set HigherCat HigherBord Canon.Bordism Matrix
open CobordismLow (Opens.fieldBord continuousBord continuousPoint objectIndex)

noncomputable section

namespace CobordismGeneral.Slices

variable {n : ℕ}

/-- **The value of a stable frame on an independent tuple spanning a space is admissible there.** -/
theorem isAdmissible_slicedVectors {W : Submodule ℝ (Ambient n)} {v : Fin n → Ambient n}
    (hli : LinearIndependent ℝ v) (hspan : Submodule.span ℝ (range v) = W) (A : StableFrames n) :
    (slicedType n).IsAdmissible W
      (slicedVectors A v, (StableFrames.direction A).toLastTimes) := by
  have hrow : ∀ i k : Fin (n + 1), ∑ j, A.matrix i j * A.matrix k j =
      if i = k then 1 else 0 := fun i k ↦ by
    have := congrFun (congrFun A.matrix_mul_transpose i) k
    rwa [Matrix.mul_apply, Matrix.one_apply] at this
  have hcomb : ∀ c : Fin (n + 1) → ℝ,
      ∑ j, c j • slicedVectors A v j = ∑ i : Fin n, (∑ j, c j * A.matrix i.castSucc j) • v i :=
    fun c ↦ by
      simp only [slicedVectors, Finset.smul_sum, smul_smul, Finset.sum_smul]
      exact Finset.sum_comm
  refine ⟨le_antisymm (Submodule.span_le.2 ?_) ?_, ?_, fun c hc ↦ ?_⟩
  · rintro _ ⟨j, rfl⟩
    change ∑ i : Fin n, A.matrix i.castSucc j • v i ∈ W
    exact Submodule.sum_mem _ fun i _ ↦
      W.smul_mem _ (hspan ▸ Submodule.subset_span (mem_range_self i))
  · rw [← hspan]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨k, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_span_range_iff_exists_fun]
    refine ⟨A.matrix k.castSucc, (hcomb _).trans ?_⟩
    simp [hrow, Finset.sum_ite_eq, Fin.castSucc_inj]
  · refine (hcomb _).trans (Finset.sum_eq_zero fun i _ ↦ ?_)
    change (∑ j, A.matrix (Fin.last n) j * A.matrix i.castSucc j) • v i = 0
    rw [hrow, if_neg (Fin.castSucc_ne_last i).symm, zero_smul]
  · have h0 := Fintype.linearIndependent_iff.1 hli _ ((hcomb c).symm.trans hc)
    have hAc : A.matrix *ᵥ c = Pi.single (Fin.last n) ((A.matrix *ᵥ c) (Fin.last n)) :=
      funext (Fin.lastCases (by simp) fun i ↦ by
        simp only [Pi.single_eq_of_ne (Fin.castSucc_ne_last i)]
        exact (Finset.sum_congr rfl fun j _ ↦ mul_comm _ _).trans (h0 i))
    refine ⟨(A.matrix *ᵥ c) (Fin.last n), ?_⟩
    calc c = A.matrixᵀ *ᵥ (A.matrix *ᵥ c) := by
          rw [Matrix.mulVec_mulVec, A.transpose_mul_matrix, Matrix.one_mulVec]
      _ = _ := by
          rw [hAc]
          funext j
          simp [StableFrames.direction, Directions.toLastTimes, mul_comm]

/-- The point of dimension `n` with the sliced value of a stable frame on the standard vectors. -/
def slicedPoint (A : StableFrames n) :
    ((Opens.fieldBord (slicedType n)).obj (objectIndex n)) _⦋0⦌ :=
  ⟨BordismFamily.point n 0,
    ({ value := fun p ↦ (slicedVectors A ((Framing.standard n ⦋0⦌).vec p),
          (StableFrames.direction A).toLastTimes)
       continuous_value := continuous_of_const fun _ _ ↦ rfl
       isAdmissible := fun p ↦ isAdmissible_slicedVectors
          ((Framing.standard n ⦋0⦌).linearIndependent p) ((Framing.standard n ⦋0⦌).span_eq p) A } :
      TangentField (slicedType n) (BordismFamily.point n 0).total)⟩

/-- The stable frame given by the identity matrix. -/
theorem matrix_default : (default : StableFrames n).matrix = 1 :=
  rfl

/-- The product of the point with the interval is the point. -/
theorem suspBordism_point (l : ℕ) :
    suspBordism (k := fun _ : Fin (n + 1) ↦ 0) (BordismFamily.point n l) =
      BordismFamily.point (n + 1) l := by
  have hI : suspGrid (k := fun _ : Fin (n + 1) ↦ 0) (BordismFamily.point n l).intervals =
      (BordismFamily.point (n + 1) l).intervals :=
    funext (Fin.lastCases (by rw [suspGrid_last]; rfl) fun j ↦ by rw [suspGrid_castSucc]; rfl)
  exact BordismFamily.ext hI (funext fun _ ↦ Set.ext fun _ ↦
    ⟨fun h ↦ ⟨h.2.1, Fin.lastCases h.1 fun j ↦ h.2.2 j⟩,
      fun h ↦ ⟨h.2 _, h.1, fun j ↦ h.2 j.castSucc⟩⟩)

/-- **The product with the interval of the standard point with the last basis vector as direction
is the positively framed point.** -/
theorem suspension_app_slicedPoint :
    ((suspension (n := n)).app (objectIndex (n + 1))).app (op ⦋0⦌)
      (slicedPoint default) = continuousPoint (n + 1) := by
  change suspFamily (k := fun _ : Fin (n + 1) ↦ 0) (a := ⦋0⦌) (slicedPoint default) = _
  refine StructuredFamily.eq_of_vec_eq (suspBordism_point 0) fun p hp hp' ↦ ?_
  change suspFrame (slicedVectors default (fun i ↦ ((0, Pi.single i 1) : Ambient n)),
    (StableFrames.direction default).toLastTimes) = fun i ↦ ((0, Pi.single i 1) : Ambient (n + 1))
  funext i
  induction i using Fin.lastCases with
  | last =>
    refine Prod.ext ?_ (funext (Fin.lastCases ?_ fun j ↦ ?_))
    · simp [suspFrame, upVec, slicedVectors, matrix_default,
        Fin.castSucc_ne_last]
    · refine (suspFrame_last _ _).trans ?_
      change (default : StableFrames n).matrix (Fin.last n) (Fin.last n) = _
      simp [matrix_default]
    · simp [suspFrame, upVec, slicedVectors, matrix_default,
        Fin.castSucc_ne_last]
  | cast i =>
    refine Prod.ext ?_ (funext (Fin.lastCases ?_ fun j ↦ ?_))
    · simp [suspFrame, upVec, slicedVectors, matrix_default, Matrix.one_apply]
    · refine (suspFrame_last _ _).trans ?_
      change (default : StableFrames n).matrix (Fin.last n) i.castSucc = _
      simp [matrix_default, (Fin.castSucc_ne_last i).symm]
    · simp [suspFrame, upVec, slicedVectors, matrix_default, Matrix.one_apply,
        Pi.single_apply, Fin.castSucc_inj]

end CobordismGeneral.Slices
