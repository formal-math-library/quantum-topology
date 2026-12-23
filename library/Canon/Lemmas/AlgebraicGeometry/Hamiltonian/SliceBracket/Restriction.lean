/-
The coordinates of the product of `SL₃` with the slice inside the cotangent bundle.
-/
import Canon.AlgebraicGeometry.Hamiltonian.Cotangent
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.SliceBracket.Chart
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.SpecialLinearAdjoint

/-!
# Restricting functions on `T*SL₃` to the slice

A Hamiltonian algebra that is the quotient of the functions on `T*SL₃` by those that vanish on the
product of `SL₃` with the slice, with the restricted action and moment map, has the coordinates of
`HamiltonianSlice.SliceChart`, whatever its bracket.

## Main definitions

* `HamiltonianSlice.restrictSlice A`: the restriction to the slice over a point of the group.

## Main results

* `HamiltonianSlice.exists_sliceChart`: the coordinates exist.
-/

noncomputable section

open Matrix HopfAlgebra ComplexAlgebraicGroup TensorProduct
open HopfAlgebra.SpecialLinearFunctions (generic)
open SlThree (mat)
open scoped MatrixGroups

namespace HamiltonianSlice

/-- The inverse of the point of a matrix. -/
theorem pointInv_matrixPoint (A : SL(3, ℂ)) : pointInv (matrixPoint A) = matrixPoint A⁻¹ :=
  SpecialLinearFunctions.algHom_ext fun i j ↦
    (congrArg (matrixPoint A) (SpecialLinearFunctions.antipodeAlg_entry ℂ 3 i j)).trans
      ((matrixPoint_adjugate A i j).trans (SpecialLinearFunctions.lift_entry _ _ i j).symm)

/-- The point of a product of matrices. -/
theorem comp_leftShift (A B : SL(3, ℂ)) :
    (matrixPoint A).comp (leftShift (matrixPoint B)) = matrixPoint (B * A) :=
  SpecialLinearFunctions.algHom_ext fun i j ↦ by
    have h : ∀ (A : SL(3, ℂ)) i j, SpecialLinearFunctions.lift (k := ℂ) A.1 A.2
        (SpecialLinearFunctions.entry ℂ 3 i j) = A.1 i j :=
      fun A ↦ SpecialLinearFunctions.lift_entry A.1 A.2
    change SpecialLinearFunctions.lift (k := ℂ) A.1 A.2
      (Algebra.TensorProduct.lid ℂ (SpecialLinearFunctions ℂ 3)
        (Algebra.TensorProduct.map (SpecialLinearFunctions.lift (k := ℂ) B.1 B.2) (AlgHom.id ℂ _)
          (SpecialLinearFunctions.comulAlg ℂ 3 (SpecialLinearFunctions.entry ℂ 3 i j)))) =
        SpecialLinearFunctions.lift (k := ℂ) (B * A).1 (B * A).2
          (SpecialLinearFunctions.entry ℂ 3 i j)
    rw [h, SpecialLinearFunctions.comulAlg_entry, SpecialLinearGroup.coe_mul, Matrix.mul_apply]
    simp [h]

/-- A point acts on tangent vectors by conjugation. -/
theorem mat_adjoint (A : SL(3, ℂ)) (ξ : SlThree.Lie) :
    mat (PointDerivation.adjoint (pointInv (matrixPoint A)) ξ) = A⁻¹.1 * mat ξ * A.1 := by
  have h : ∀ A : SL(3, ℂ), AlgHom.mapMatrix (SpecialLinearFunctions.lift (k := ℂ) A.1 A.2)
      (generic ℂ 3) = A.1 := fun A ↦ Matrix.ext (SpecialLinearFunctions.lift_entry A.1 A.2)
  have h1 := SpecialLinearFunctions.tangentMatrix_adjoint_point
    (SpecialLinearFunctions.lift (k := ℂ) A⁻¹.1 A⁻¹.2) ξ
  rw [h, ← SpecialLinearGroup.coe_inv, inv_inv] at h1
  rw [pointInv_matrixPoint]
  exact h1

/-- The slice as a family of forms with polynomial coefficients. -/
def sliceForm : SlThree.Lie →ₗ[ℂ] MvPolynomial (Fin 2) ℂ where
  toFun ξ := (sliceMatrix MvPolynomial.X * (mat ξ).map MvPolynomial.C).trace
  map_add' ξ η := by
    rw [map_add, Matrix.map_add _ (map_add _), Matrix.mul_add, trace_add]
  map_smul' r ξ := by
    rw [map_smul, RingHom.id_apply, Matrix.map_smul _ _ fun _ ↦ by
      rw [smul_eq_mul, map_mul, MvPolynomial.C_mul'],
      Matrix.mul_smul, trace_smul]

/-- The values of the slice at a tangent vector. -/
theorem sliceForm_apply (ξ : SlThree.Lie) : sliceForm ξ = MvPolynomial.C (mat ξ 1 0 + mat ξ 2 1) +
    MvPolynomial.C (mat ξ 0 1 + mat ξ 1 2) * MvPolynomial.X 0 +
      MvPolynomial.C (mat ξ 0 2) * MvPolynomial.X 1 := by
  change (sliceMatrix MvPolynomial.X * (mat ξ).map MvPolynomial.C).trace = _
  simp [sliceMatrix, trace_fin_three, vecMul, dotProduct, Fin.sum_univ_three]
  ring

/-- Restriction of functions on the cotangent bundle to the slice over a point. -/
def restrictSlice (A : SL(3, ℂ)) :
    (specialLinear 3).CotangentFunctions →ₐ[ℂ] MvPolynomial (Fin 2) ℂ :=
  (SymmetricAlgebra.lift sliceForm).comp (restrictFibre (matrixPoint A))

/-- The restriction of a function on the group. -/
theorem restrictSlice_base (A : SL(3, ℂ)) (f : (specialLinear 3).functions) :
    restrictSlice A (baseFunction f) = MvPolynomial.C (matrixPoint A f) := by
  simp [restrictSlice, restrictFibre, ← MvPolynomial.algebraMap_eq, Algebra.algebraMap_eq_smul_one]

/-- The restriction of a function along the fibres. -/
theorem restrictSlice_fibre (A : SL(3, ℂ)) (η : SlThree.Lie) :
    restrictSlice A (fibreFunction η) = sliceForm η := by
  simp [restrictSlice, restrictFibre]

/-- The values of a restriction. -/
theorem aeval_restrictSlice (A : SL(3, ℂ)) (p : ℂ × ℂ)
    (x : (specialLinear 3).CotangentFunctions) :
    MvPolynomial.aeval ![p.1, p.2] (restrictSlice A x) =
      (SymmetricAlgebra.lift (traceDual !![0, 1, 0; p.1, 0, 1; p.2, p.1, 0])).comp
        (restrictFibre (matrixPoint A)) x := by
  refine DFunLike.congr_fun (cotangentFunctions_algHom_ext
    (F := (MvPolynomial.aeval ![p.1, p.2]).comp (restrictSlice A)) (fun f ↦ ?_) fun η ↦ ?_) x
  · rw [AlgHom.comp_apply, restrictSlice_base]
    simp [restrictFibre]
  · rw [AlgHom.comp_apply, restrictSlice_fibre]
    have h : traceDual !![0, 1, 0; p.1, 0, 1; p.2, p.1, 0] η =
        (!![0, 1, 0; p.1, 0, 1; p.2, p.1, 0] * mat η).trace := rfl
    simp [restrictFibre, h, sliceForm, sliceMatrix, trace_fin_three, vecMul, dotProduct,
      Fin.sum_univ_three]

variable {T : HamiltonianAlgebra (Sum.elim (fun _ : Unit ↦ specialLinear 3)
    (fun _ : Unit ↦ specialLinear 3))} {e : (specialLinear 3).CotangentFunctions ≃ₐ[ℂ] T.carrier}
  {Z : HamiltonianAlgebra fun _ : Unit ↦ specialLinear 3} {π : T.carrier →ₐ[ℂ] Z.carrier}

/-- The product of `SL₃` with the slice has coordinates, whatever its bracket. -/
theorem exists_sliceChart (hT : T.IsCotangentTrivialization e) (hπ : Function.Surjective π)
    (hker : ∀ x, π (e x) = 0 ↔ ∀ g, ∀ ν ∈ Set.range fun p : ℂ × ℂ ↦
      traceDual !![0, 1, 0; p.1, 0, 1; p.2, p.1, 0],
        (SymmetricAlgebra.lift ν).comp (restrictFibre g) x = 0)
    (hact : ∀ g a, π ((T.action (.inl ())).act g a) = (Z.action ()).act g (π a))
    (hμ : ∀ ξ, π ((T.action (.inl ())).comoment ξ) = (Z.action ()).comoment ξ) :
    Nonempty (SliceChart Z) := by
  let j : (specialLinear 3).CotangentFunctions →ₐ[ℂ] Z.carrier := π.comp e.toAlgHom
  have hj : Function.Surjective j := hπ.comp e.surjective
  have hj0 : ∀ x, j x = 0 ↔ ∀ A, restrictSlice A x = 0 := fun x ↦ by
    refine (hker x).trans ⟨fun h A ↦ MvPolynomial.funext fun p ↦ ?_, fun h g ν hν ↦ ?_⟩
    · obtain ⟨a, b, rfl⟩ : ∃ a b, p = ![a, b] := ⟨p 0, p 1, List.ofFn_inj.1 rfl⟩
      exact (aeval_restrictSlice A (a, b) x).trans ((h _ _ ⟨(a, b), rfl⟩).trans (map_zero _).symm)
    · obtain ⟨p, rfl⟩ := hν
      obtain ⟨A, rfl⟩ := SliceChart.exists_matrixPoint g
      rw [← aeval_restrictSlice, h, map_zero]
  let E : SL(3, ℂ) → Z.carrier →ₐ[ℂ] MvPolynomial (Fin 2) ℂ := fun A ↦
    AlgHom.liftOfSurjective j hj (restrictSlice A) fun x hx ↦ (hj0 x).1 hx A
  have hE : ∀ A x, E A (j x) = restrictSlice A x := fun A x ↦
    AlgHom.liftOfSurjective_apply _ _ _ _ x
  have hext : ∀ {z w}, (∀ A, E A z = E A w) → z = w := fun {z w} h ↦ by
    obtain ⟨x, rfl⟩ := hj z
    obtain ⟨y, rfl⟩ := hj w
    rw [← sub_eq_zero, ← map_sub, hj0]
    intro A
    rw [map_sub, ← hE, ← hE, h, sub_self]
  obtain ⟨v, hv⟩ : ∃ v : SlThree.Lie, mat v = single 0 1 1 :=
    SpecialLinearFunctions.exists_tangent (by simp)
  obtain ⟨w, hw⟩ : ∃ v : SlThree.Lie, mat v = single 0 2 1 :=
    SpecialLinearFunctions.exists_tangent (by simp)
  exact ⟨{
    eval := E
    entry := (generic ℂ 3).map fun f ↦ j (baseFunction (G := specialLinear 3) f)
    param := ![j (fibreFunction v), j (fibreFunction w)]
    ext_eval := hext
    eval_entry := fun A ↦ Matrix.ext fun i k ↦ (hE A _).trans ((restrictSlice_base A _).trans
      (congrArg MvPolynomial.C (SpecialLinearFunctions.lift_entry A.1 A.2 i k)))
    eval_param := fun A m ↦ by
      fin_cases m
      · exact (hE A _).trans ((restrictSlice_fibre A v).trans (by simp [sliceForm_apply, hv]))
      · exact (hE A _).trans ((restrictSlice_fibre A w).trans (by simp [sliceForm_apply, hw]))
    eval_act := fun A B z ↦ by
      obtain ⟨x, rfl⟩ := hj z
      refine DFunLike.congr_fun (cotangentFunctions_algHom_ext
        (F := (E A).comp (((Z.action ()).act (matrixPoint B)).comp j))
        (F' := (E (B⁻¹ * A)).comp j) (fun f ↦ ?_) fun η ↦ ?_) x
      · refine (congrArg (E A) ((hact _ _).symm.trans (congrArg π (hT.act_left_base _ f)))).trans ?_
        refine (hE A _).trans ((restrictSlice_base _ _).trans ?_)
        refine Eq.trans ?_ ((hE _ _).trans (restrictSlice_base _ _)).symm
        rw [pointInv_matrixPoint, ← comp_leftShift]
        rfl
      · exact (congrArg (E A) ((hact _ _).symm.trans (congrArg π (hT.act_left_fibre _ η)))).trans
          ((hE A _).trans ((restrictSlice_fibre _ _).trans
            ((hE _ _).trans (restrictSlice_fibre _ _)).symm))
    eval_comoment := fun A ξ ↦ by
      refine (congrArg (E A) ((hμ ξ).symm.trans
        (congrArg π (e.apply_symm_apply _).symm))).trans ((hE A _).trans ?_)
      refine (congrArg (SymmetricAlgebra.lift sliceForm) (hT.comoment_left _ ξ)).trans ?_
      rw [SymmetricAlgebra.lift_ι_apply]
      exact congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ ↦
        (sliceMatrix MvPolynomial.X * M.map MvPolynomial.C).trace) (mat_adjoint A ξ)
    algHom_ext := fun {f f'} h h' ↦ by
      have hfib : ∀ η : SlThree.Lie, j (fibreFunction η) = algebraMap ℂ _ (mat η 1 0 + mat η 2 1) +
          (mat η 0 1 + mat η 1 2) • j (fibreFunction v) + mat η 0 2 • j (fibreFunction w) :=
        fun η ↦ hext fun A ↦ by
        rw [map_add, map_add, map_smul, map_smul, AlgHom.commutes]
        simp only [hE, restrictSlice_fibre, sliceForm_apply, hv, hw, MvPolynomial.C_mul']
        simp
      let b : (specialLinear 3).functions →ₐ[ℂ] Z.carrier :=
        j.comp Algebra.TensorProduct.includeLeft
      have hb : f.comp b = f'.comp b :=
        SpecialLinearFunctions.algHom_ext fun i k ↦ congrFun (congrFun h i) k
      have h1 : f.comp j = f'.comp j := cotangentFunctions_algHom_ext
        (fun x ↦ DFunLike.congr_fun hb x) fun η ↦ by
        have h0 : f (j (fibreFunction v)) = f' (j (fibreFunction v)) := h' 0
        have h2 : f (j (fibreFunction w)) = f' (j (fibreFunction w)) := h' 1
        change f (j (fibreFunction η)) = f' (j (fibreFunction η))
        rw [hfib]
        simp only [map_add, map_smul, AlgHom.commutes, h0, h2]
      refine AlgHom.ext fun z ↦ ?_
      obtain ⟨x, rfl⟩ := hj z
      exact DFunLike.congr_fun h1 x }⟩

end HamiltonianSlice

end
