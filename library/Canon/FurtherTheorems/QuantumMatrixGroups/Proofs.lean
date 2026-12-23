/-
The quantum special linear group is a coquasitriangular Hopf algebra: proofs.
-/
import Canon.Lemmas.FurtherTheorems.QuantumMatrixGroups.CoRMatrix
import Canon.Lemmas.FurtherTheorems.QuantumMatrixGroups.Determinant
import Canon.FurtherTheorems.QuantumMatrixGroups.Statements

/-!
# The quantum special linear group: proofs

* `FurtherTheorems.exists_hopfAlgebra_quantumSL_proved`: the quantum determinant is unique and central,
  and the quotient `SL_n^q` is a Hopf algebra for every non-zero `q`.
* `FurtherTheorems.existsUnique_isCoquasitriangular_quantumSL_proved`: its coquasitriangular form.
-/

open ClassicalSeries TensorProduct

open FurtherTheorems.QuantumMatrixGroups

namespace FurtherTheorems

/-- `SL_n^q` is a Hopf algebra for every non-zero `q`.

Route: As in the literature. The top quantum exterior power is a line, so the quantum determinant is
the signed sum over the permutations (`ClassicalSeries.isQuantumDeterminant_A_iff`). It is central,
by its expansions along rows and columns (`QuantumMatrixGroups.qdet_gen_mem_center`, from
`QuantumGroup.IsQMatrix.qdet_commute`), and group-like, by its multiplicativity
(`QuantumMatrixGroups.isGroupLikeElem_qdet_gen`, from `QuantumGroup.IsQMatrix.qdet_tmul`), hence the
ideal is a coideal (`QuantumMatrixGroups.isCoideal_span_sub_one`). The quotient is the Hopf algebra
`QuantumGroup.OqSL`, whose antipode is the matrix of cofactors
(`ClassicalSeries.exists_equiv_oqSL_A`, `QuantumMatrixGroups.exists_bialgHom_oqSL`). No
departure. -/
theorem exists_hopfAlgebra_quantumSL_proved {n : ℕ} (_hn : 2 ≤ n) (q : ℂˣ) :
    (∃! D, A.IsQuantumDeterminant n q⁻¹ D) ∧
      (∀ D, A.IsQuantumDeterminant n q⁻¹ D →
        D ∈ Subalgebra.center ℂ (FRTBialgebra (A.rMatrix n q⁻¹)) ∧
          ((TwoSidedIdeal.span {D - 1}).asIdeal.restrictScalars ℂ).IsCoideal) ∧
      ∃ (H : HopfAlgCat.{0} ℂ) (e : A.CoordinateAlgebra n q⁻¹ ≃ₐ[ℂ] H)
        (π : FRTBialgebra (A.rMatrix n q⁻¹) →ₐc[ℂ] H),
        ∀ i j, π (FRTBialgebra.gen (A.rMatrix n q⁻¹) i j) =
          e (CoordinateAlgebra.gen A n q⁻¹ i j) := by
  refine ⟨⟨_, (isQuantumDeterminant_A_iff _).2 rfl, fun D => (isQuantumDeterminant_A_iff D).1⟩,
    fun D hD => ?_, ?_⟩
  · obtain rfl := (isQuantumDeterminant_A_iff D).1 hD
    exact ⟨qdet_gen_mem_center, isCoideal_span_sub_one isGroupLikeElem_qdet_gen⟩
  · obtain ⟨e, he⟩ := exists_equiv_oqSL_A (k := ℂ) (n := n) (t := q⁻¹)
    obtain ⟨π, hπ⟩ := exists_bialgHom_oqSL (k := ℂ) (n := n) (t := q⁻¹)
    exact ⟨.of ℂ (QuantumGroup.OqSL ℂ (q⁻¹)⁻¹ (A.dim n)).1, e, π,
      fun i j => (hπ i j).trans (he i j).symm⟩

/-- `SL_n^q` is cobraided.

Route: As in the literature. The values on the generators extend to a form of the quotient because
they satisfy the exchange relations and the matrix has quantum determinant `1`
(`QuantumGroup.OqSL.rForm`, `QuantumMatrixGroups.isCoquasitriangular_coRForm`). The inverse is the
form composed with the antipode (`QuantumMatrixGroups.convMul_comp_antipode`), with the entries of
the inverse matrix as values (`QuantumMatrixGroups.apply_x_of_convMul_eq_one`), and the generators
determine both (`QuantumMatrixGroups.existsUnique_isCoquasitriangular`). No departure. -/
theorem existsUnique_isCoquasitriangular_quantumSL_proved {n : ℕ} (_hn : 2 ≤ n) (q c : ℂˣ)
    (hc : c ^ n = q) :
    let value := fun (t : ℂˣ) (k l m p : Fin n) =>
      (if k = l ∧ m = p then if k = m then (t : ℂ) else 1 else 0) +
        if k < l ∧ m = l ∧ p = k then (t : ℂ) - ↑t⁻¹ else 0
    ∃ (H : HopfAlgCat.{0} ℂ) (e : A.CoordinateAlgebra n q⁻¹ ≃ₐ[ℂ] H)
      (π : FRTBialgebra (A.rMatrix n q⁻¹) →ₐc[ℂ] H),
      (∀ i j, π (FRTBialgebra.gen (A.rMatrix n q⁻¹) i j) =
        e (CoordinateAlgebra.gen A n q⁻¹ i j)) ∧
      ∃! r : (H →ₗ[ℂ] H →ₗ[ℂ] ℂ) × (H →ₗ[ℂ] H →ₗ[ℂ] ℂ),
        HopfAlgebra.IsCoquasitriangular r.1 ∧
        convolution (lift r.1) (lift r.2) = Coalgebra.counit ∧
        convolution (lift r.2) (lift r.1) = Coalgebra.counit ∧
        ∀ k l m p,
          r.1 (e (CoordinateAlgebra.gen A n q⁻¹ k l)) (e (CoordinateAlgebra.gen A n q⁻¹ m p)) =
              ↑c⁻¹ * value q k l m p ∧
            r.2 (e (CoordinateAlgebra.gen A n q⁻¹ k l)) (e (CoordinateAlgebra.gen A n q⁻¹ m p)) =
              ↑c * value q⁻¹ k l m p := by
  intro value
  obtain ⟨e, he⟩ := exists_equiv_oqSL_A (k := ℂ) (n := n) (t := q⁻¹)
  obtain ⟨π, hπ⟩ := exists_bialgHom_oqSL (k := ℂ) (n := n) (t := q⁻¹)
  refine ⟨.of ℂ (QuantumGroup.OqSL ℂ (q⁻¹)⁻¹ (A.dim n)).1, e, π,
    fun i j => (hπ i j).trans (he i j).symm, ?_⟩
  have hval : ∀ (t : ℂˣ) (s : ℂ) (k l m p : Fin n),
      QuantumGroup.rMat t s k l m p = s * value t k l m p := fun t s k l m p => by
    rw [QuantumGroup.rMat_apply]
    simp only [value, mul_add, mul_ite, mul_one, mul_zero]
    refine congrArg₂ (· + ·) (ite_congr rfl (fun h => ?_) fun _ => rfl)
      (if_congr ⟨fun h => ?_, fun h => ?_⟩ rfl rfl)
    · rw [h.1, h.2]
      simp only [eq_comm]
    · obtain ⟨⟨rfl, rfl⟩, h⟩ := h
      exact ⟨h, rfl, rfl⟩
    · obtain ⟨h, rfl, rfl⟩ := h
      exact ⟨⟨rfl, rfl⟩, h⟩
  have hx : ∀ k l m p : Fin (A.dim n), QuantumGroup.rMat (q⁻¹)⁻¹ ↑c⁻¹ k l m p =
      ↑c⁻¹ * value q k l m p ∧ QuantumGroup.rMat ((q⁻¹)⁻¹)⁻¹ ↑c k l m p = ↑c * value q⁻¹ k l m p :=
    fun k l m p => ⟨by rw [inv_inv]; exact hval _ _ k l m p,
      by rw [inv_inv]; exact hval _ _ k l m p⟩
  refine (existsUnique_congr fun r => and_congr_right' (and_congr WithConv.toConv_injective.eq_iff
    (and_congr WithConv.toConv_injective.eq_iff (forall₄_congr fun k l m p => ?_)))).1
    (existsUnique_isCoquasitriangular (n := A.dim n) (hc.trans (inv_inv q).symm))
  rw [(hx k l m p).1, (hx k l m p).2, he, he]

end FurtherTheorems
