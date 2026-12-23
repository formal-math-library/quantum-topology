/-
Coordinates of the product of `SL₃` with the slice, and a second bracket on it.
-/
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.Evaluation
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.SliceBracket.AddFields
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.SliceBracket.Centralizer
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.SlThreeLie
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.AdjugateTangent

/-!
# A second bracket on the product of `SL₃` with the slice

An isomorphism of `SL₃` times the slice with itself that respects the action and the moment map
is the action of a central element.  So adding to the bracket the product of the fields of the two
parameters, which keeps the action and the moment map, gives another Hamiltonian algebra.

## Main definitions

* `HamiltonianSlice.SliceChart Z`: coordinates of `SL₃` times the slice.
* `HamiltonianSlice.SliceChart.twist`: the Hamiltonian algebra with the other bracket.

## Main results

* `HamiltonianSlice.SliceChart.exists_eq_act`: the automorphisms are actions of points.
* `HamiltonianSlice.SliceChart.not_isomorphic_twist`: the two are not isomorphic.
-/

noncomputable section

open Matrix HopfAlgebra ComplexAlgebraicGroup TensorProduct
open HopfAlgebra.SpecialLinearFunctions (generic)
open SlThree (mat)
open scoped MatrixGroups

namespace HamiltonianSlice

/-- A traceless matrix that is orthogonal to the traceless complex ones vanishes. -/
theorem eq_zero_of_trace_mul {A : Type*} [CommRing A] [Algebra ℂ A]
    {N : Matrix (Fin 3) (Fin 3) A} (h0 : N.trace = 0)
    (h : ∀ ξ : Matrix (Fin 3) (Fin 3) ℂ, ξ.trace = 0 → (N * ξ.map (algebraMap ℂ A)).trace = 0) :
    N = 0 := by
  have hij : ∀ i j, i ≠ j → N i j = 0 := fun i j hij ↦ by
    have h1 := h (single j i 1) (trace_single_eq_of_ne _ _ _ hij.symm)
    rw [map_single _ _ _ (algebraMap ℂ A)] at h1
    simpa [trace_mul_single] using h1
  have hii : ∀ i, N i i = N 0 0 := fun i ↦ by
    have h1 := h (single i i 1 - single 0 0 1) (by simp)
    rw [Matrix.map_sub _ (map_sub _)] at h1
    simpa [Matrix.mul_sub, trace_mul_single, sub_eq_zero] using h1
  have h3 : (3 : ℂ) • N 0 0 = 0 := by
    rw [trace_fin_three, hii 1, hii 2] at h0
    rw [Algebra.smul_def, map_ofNat, ← h0]
    ring
  ext i j
  rcases eq_or_ne i j with rfl | hne
  · exact (hii i).trans ((smul_eq_zero.1 h3).resolve_left (by norm_num))
  · exact hij i j hne

/-- The point of a matrix of determinant one. -/
def matrixPoint (A : SL(3, ℂ)) : (specialLinear 3).Point :=
  SpecialLinearFunctions.lift A.1 A.2

/-- The point of a matrix at the entries of the inverse. -/
theorem matrixPoint_adjugate (A : SL(3, ℂ)) (i j : Fin 3) :
    matrixPoint A ((generic ℂ 3).adjugate i j) = A⁻¹.1 i j := by
  have h := AlgHom.map_adjugate (SpecialLinearFunctions.lift (k := ℂ) A.1 A.2) (generic ℂ 3)
  rw [show AlgHom.mapMatrix (SpecialLinearFunctions.lift (k := ℂ) A.1 A.2) (generic ℂ 3) = A.1
    from Matrix.ext (SpecialLinearFunctions.lift_entry A.1 A.2)] at h
  exact SpecialLinearGroup.coe_inv A ▸ congrFun (congrFun h i) j

/-- Coordinates of the product of `SL₃` with the slice: the entries of the group and the parameters,
with their restrictions to the slices over the points of the group. -/
structure SliceChart (Z : HamiltonianAlgebra fun _ : Unit ↦ specialLinear 3) where
  /-- The restriction to the slice over a point of the group. -/
  eval : SL(3, ℂ) → Z.carrier →ₐ[ℂ] MvPolynomial (Fin 2) ℂ
  /-- The entries of the group. -/
  entry : Matrix (Fin 3) (Fin 3) Z.carrier
  /-- The parameters. -/
  param : Fin 2 → Z.carrier
  /-- The restrictions separate functions. -/
  ext_eval : ∀ {z w}, (∀ A, eval A z = eval A w) → z = w
  /-- The entries at a point. -/
  eval_entry : ∀ A, entry.map (eval A) = A.1.map MvPolynomial.C
  /-- The parameters at a point. -/
  eval_param : ∀ A m, eval A (param m) = MvPolynomial.X m
  /-- The group translates on the left. -/
  eval_act : ∀ A B z, eval A ((Z.action ()).act (matrixPoint B) z) = eval (B⁻¹ * A) z
  /-- The moment map. -/
  eval_comoment : ∀ A ξ, eval A ((Z.action ()).comoment ξ) =
    (sliceMatrix MvPolynomial.X * (A⁻¹.1 * mat ξ * A.1).map MvPolynomial.C).trace
  /-- The entries and the parameters generate. -/
  algHom_ext : ∀ {f f' : Z.carrier →ₐ[ℂ] MvPolynomial (Fin 2) ℂ}, entry.map f = entry.map f' →
    (∀ m, f (param m) = f' (param m)) → f = f'

variable {Z : HamiltonianAlgebra fun _ : Unit ↦ specialLinear 3} (c : SliceChart Z)

namespace SliceChart

/-- The matrix of the entries has determinant one. -/
theorem det_entry : c.entry.det = 1 := c.ext_eval fun A ↦ by
  rw [AlgHom.map_det, AlgHom.mapMatrix_apply, c.eval_entry, map_one]
  exact (RingHom.map_det MvPolynomial.C A.1).symm.trans (by rw [A.2, map_one])

/-- The matrix of the parameters at a point. -/
theorem eval_sliceMatrix (A : SL(3, ℂ)) :
    (sliceMatrix c.param).map (c.eval A) = sliceMatrix MvPolynomial.X := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sliceMatrix, c.eval_param]

/-- The moment map as a matrix. -/
def moment : Matrix (Fin 3) (Fin 3) Z.carrier :=
  c.entry * sliceMatrix c.param * c.entry.adjugate

/-- The moment map at a point. -/
theorem eval_moment (A : SL(3, ℂ)) : c.moment.map (c.eval A) =
    A.1.map MvPolynomial.C * sliceMatrix MvPolynomial.X * A⁻¹.1.map MvPolynomial.C := by
  have h : c.entry.adjugate.map (c.eval A) = A⁻¹.1.map MvPolynomial.C := by
    rw [← AlgHom.mapMatrix_apply, AlgHom.map_adjugate, AlgHom.mapMatrix_apply, c.eval_entry,
      SpecialLinearGroup.coe_inv]
    exact (RingHom.map_adjugate MvPolynomial.C A.1).symm
  rw [moment, Matrix.map_mul, Matrix.map_mul, c.eval_entry, c.eval_sliceMatrix, h]

/-- The comoments are the pairings with the matrix of the moment map. -/
theorem trace_moment_mul (ξ) : (c.moment * (mat ξ).map (algebraMap ℂ Z.carrier)).trace =
    (Z.action ()).comoment ξ := c.ext_eval fun A ↦ by
  have h : ((mat ξ).map (algebraMap ℂ Z.carrier)).map (c.eval A) = (mat ξ).map MvPolynomial.C := by
    ext i j
    simp
  rw [c.eval_comoment, AddMonoidHom.map_trace, Matrix.map_mul, h, c.eval_moment, Matrix.map_mul,
    Matrix.map_mul, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

/-- Conjugates by the entries multiply as the conjugated matrices. -/
theorem conj_mul_conj (A B : Matrix (Fin 3) (Fin 3) Z.carrier) :
    c.entry * A * c.entry.adjugate * (c.entry * B * c.entry.adjugate) =
      c.entry * (A * B) * c.entry.adjugate := by
  have h : c.entry.adjugate * c.entry = 1 := by rw [adjugate_mul, c.det_entry, one_smul]
  calc _ = c.entry * A * (c.entry.adjugate * c.entry) * B * c.entry.adjugate := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [h, Matrix.mul_one, Matrix.mul_assoc c.entry A B]

/-- Conjugation keeps the trace. -/
theorem trace_conj (A : Matrix (Fin 3) (Fin 3) Z.carrier) :
    (c.entry * A * c.entry.adjugate).trace = A.trace := by
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, adjugate_mul, c.det_entry, one_smul,
    Matrix.one_mul]

/-- The moment map is traceless. -/
theorem trace_moment : c.moment.trace = 0 := by
  rw [moment, trace_conj]
  simp [sliceMatrix, trace_fin_three]

/-- The first parameter is a quarter of the trace of the square. -/
theorem trace_sq : (c.moment * c.moment).trace = (4 : ℂ) • c.param 0 := by
  rw [moment, conj_mul_conj, trace_conj, Algebra.smul_def, map_ofNat]
  simp [sliceMatrix, trace_fin_three]
  ring

/-- The second parameter is a third of the trace of the cube. -/
theorem trace_cube : (c.moment * c.moment * c.moment).trace = (3 : ℂ) • c.param 1 := by
  rw [moment, conj_mul_conj, conj_mul_conj, trace_conj, Algebra.smul_def, map_ofNat]
  simp [sliceMatrix, trace_fin_three]
  ring

section Linear

variable {B : Type*} [CommRing B] [Algebra ℂ B] {δ : Z.carrier →ₗ[ℂ] B}

/-- A linear map is determined on the matrix of the moment map by its values at the comoments. -/
theorem map_moment {E : Matrix (Fin 3) (Fin 3) B} (hE : E.trace = 0)
    (h : ∀ ξ, δ ((Z.action ()).comoment ξ) = (E * (mat ξ).map (algebraMap ℂ B)).trace) :
    c.moment.map δ = E := by
  refine sub_eq_zero.1 (eq_zero_of_trace_mul ?_ fun M hM ↦ ?_)
  · rw [trace_sub, hE, ← AddMonoidHom.map_trace, c.trace_moment, map_zero, sub_zero]
  · obtain ⟨ξ, rfl⟩ : ∃ ξ, mat ξ = M := SpecialLinearFunctions.exists_tangent hM
    rw [Matrix.sub_mul, trace_sub, ← h, ← c.trace_moment_mul, AddMonoidHom.map_trace, sub_eq_zero]
    congr 1
    ext i j
    simp only [Matrix.mul_apply, Matrix.map_apply, map_sum, ← Algebra.commutes, ← Algebra.smul_def,
      map_smul]

variable {F : Z.carrier →ₐ[ℂ] B} (hδ : ∀ a b, δ (a * b) = F a * δ b + F b * δ a)
include hδ

/-- A derivation at a product of matrices. -/
theorem map_matrix_mul (M N : Matrix (Fin 3) (Fin 3) Z.carrier) :
    (M * N).map δ = M.map F * N.map δ + M.map δ * N.map F := by
  ext i j
  simp [Matrix.mul_apply, hδ, Finset.sum_add_distrib, mul_comm]

/-- A derivation at the first parameter. -/
theorem map_param_zero :
    (2 : ℂ) • δ (c.param 0) = (c.moment.map F * c.moment.map δ).trace := by
  have h := congrArg δ c.trace_sq
  rw [AddMonoidHom.map_trace, map_matrix_mul hδ, trace_add,
    Matrix.trace_mul_comm (c.moment.map δ), ← two_smul ℂ, map_smul,
    show (4 : ℂ) = 2 * 2 by norm_num, mul_smul] at h
  exact (smul_right_injective B (two_ne_zero' ℂ) h).symm

/-- A derivation at the second parameter. -/
theorem map_param_one :
    δ (c.param 1) = (c.moment.map F * c.moment.map F * c.moment.map δ).trace := by
  have h := congrArg δ c.trace_cube
  rw [AddMonoidHom.map_trace, map_matrix_mul hδ, map_matrix_mul hδ, trace_add, Matrix.map_mul,
    Matrix.add_mul, trace_add, Matrix.trace_mul_cycle (c.moment.map F) (c.moment.map δ),
    Matrix.trace_mul_cycle (c.moment.map δ),
    Matrix.trace_mul_cycle (c.moment.map F) (c.moment.map δ), map_smul] at h
  exact smul_right_injective B (by norm_num : (3 : ℂ) ≠ 0) (h.symm.trans (by module))

end Linear

/-- Every point is that of a matrix. -/
theorem exists_matrixPoint (g : (specialLinear 3).Point) : ∃ A, matrixPoint A = g :=
  ⟨⟨AlgHom.mapMatrix (g : SpecialLinearFunctions ℂ 3 →ₐ[ℂ] ℂ) (generic ℂ 3),
    (AlgHom.map_det _ _).symm.trans
      ((congrArg g (SpecialLinearFunctions.det_generic ℂ 3)).trans (map_one g))⟩,
    SpecialLinearFunctions.algHom_ext fun i j ↦ SpecialLinearFunctions.lift_entry _ _ i j⟩

/-- The parameters are invariant. -/
theorem act_param (g : (specialLinear 3).Point) (m : Fin 2) :
    (Z.action ()).act g (c.param m) = c.param m := c.ext_eval fun A ↦ by
  obtain ⟨B, rfl⟩ := exists_matrixPoint g
  rw [c.eval_act, c.eval_param, c.eval_param]

/-- The group moves the entries. -/
theorem act_entry (B : SL(3, ℂ)) (i j : Fin 3) :
    (Z.action ()).act (matrixPoint B) (c.entry i j) = ∑ l, B⁻¹.1 i l • c.entry l j :=
  c.ext_eval fun A ↦ by
  have h : ∀ A i j, c.eval A (c.entry i j) = MvPolynomial.C (A.1 i j) := fun A i j ↦
    congrFun (congrFun (c.eval_entry A) i) j
  rw [c.eval_act, h, SpecialLinearGroup.coe_mul, Matrix.mul_apply, map_sum, map_sum]
  exact Finset.sum_congr rfl fun l _ ↦ by rw [map_smul, h, map_mul, MvPolynomial.C_mul']

/-- The parameters commute with the comoments. -/
theorem bracket_param_comoment (m : Fin 2) (ξ) :
    Z.poisson.bracket (c.param m) ((Z.action ()).comoment ξ) = 0 := by
  have : Algebra.Smooth ℂ (specialLinear 3).functions := SpecialLinearFunctions.smooth
  rw [Z.poisson.bracket_skew_and_leibniz.1, (Z.action ()).bracket_comoment_eq_infinitesimal,
    RightComodule.infinitesimal_of_mem_invariants _ (HamiltonianAction.isPointDerivation_toForm ξ)
    ((Z.action ()).mem_invariants fun g ↦ c.act_param g m), neg_zero]

/-- The parameters commute. -/
theorem bracket_param : Z.poisson.bracket (c.param 0) (c.param 1) = 0 := by
  have h := c.map_param_one (δ := Z.poisson.bracket (c.param 0)) (F := AlgHom.id ℂ _) fun a b ↦ by
    rw [Z.poisson.leibniz, AlgHom.id_apply, AlgHom.id_apply]
    ring
  rw [h, c.map_moment (E := 0) (trace_zero _ _) fun ξ ↦ by
    simp [c.bracket_param_comoment], Matrix.mul_zero, trace_zero]

/-- The comoments differentiate the entries by left translation. -/
theorem bracket_comoment_entry (ξ : SlThree.Lie) (i j : Fin 3) :
    Z.poisson.bracket ((Z.action ()).comoment ξ) (c.entry i j) =
      -∑ l, mat ξ i l • c.entry l j := by
  have : Algebra.Smooth ℂ (specialLinear 3).functions := SpecialLinearFunctions.smooth
  let S : Fin 3 → Fin 3 → (specialLinear 3).functions := fun i l ↦ (generic ℂ 3).adjugate i l
  have h : (Z.action ()).coaction.coact (c.entry i j) = ∑ l, c.entry l j ⊗ₜ[ℂ] S i l := by
    refine evalPoint_ext fun g ↦ ?_
    obtain ⟨B, rfl⟩ := exists_matrixPoint g
    rw [(Z.action ()).evalPoint_coact, c.act_entry, map_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [evalPoint_tmul]
    exact congrArg (· • c.entry l j) (matrixPoint_adjugate B i l).symm
  rw [(Z.action ()).bracket_comoment, RightComodule.formAction_apply, h, map_sum, map_sum,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [LinearMap.lTensor_tmul, TensorProduct.rid_tmul, ← neg_smul]
  exact congrArg (· • c.entry l j) (GarsideBaxter.MooreTachikawa.toForm_adjugate_generic ξ i l)

/-- The moment map over the unit. -/
theorem eval_one_moment : c.moment.map (c.eval 1) = sliceMatrix MvPolynomial.X := by
  rw [c.eval_moment, inv_one, SpecialLinearGroup.coe_one, Matrix.map_one _ (map_zero _) (map_one _),
    Matrix.one_mul, Matrix.mul_one]

/-- The brackets of the parameters with an entry off the diagonal, over the unit. -/
theorem eval_bracket_param {i j : Fin 3} (hij : i ≠ j) :
    (2 : ℂ) • c.eval 1 (Z.poisson.bracket (c.param 0) (c.entry i j)) =
        -sliceMatrix MvPolynomial.X i j ∧
      c.eval 1 (Z.poisson.bracket (c.param 1) (c.entry i j)) =
        -(sliceMatrix MvPolynomial.X * sliceMatrix MvPolynomial.X :
          Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 2) ℂ)) i j := by
  let δ : Z.carrier →ₗ[ℂ] MvPolynomial (Fin 2) ℂ :=
    (c.eval 1).toLinearMap ∘ₗ Z.poisson.bracket.flip (c.entry i j)
  have hδ : ∀ a b, δ (a * b) = c.eval 1 a * δ b + c.eval 1 b * δ a := fun a b ↦ by
    simp [δ, Z.poisson.bracket_skew_and_leibniz.2]
  have hN : c.moment.map δ = -single j i 1 := c.map_moment (by simp [hij.symm]) fun ξ ↦ by
    have h : ∀ l, c.eval 1 (c.entry l j) = MvPolynomial.C ((1 : Matrix (Fin 3) (Fin 3) ℂ) l j) :=
      fun l ↦ congrFun (congrFun (c.eval_entry 1) l) j
    simp only [δ, LinearMap.comp_apply, LinearMap.flip_apply, c.bracket_comoment_entry]
    simp [h, trace_single_mul, Matrix.one_apply]
    rw [← MvPolynomial.algebraMap_eq, Algebra.algebraMap_eq_smul_one]
  have h0 := c.map_param_zero hδ
  have h1 := c.map_param_one hδ
  rw [c.eval_one_moment, hN, Matrix.mul_neg, trace_neg, trace_mul_single] at h0 h1
  simpa [δ] using And.intro h0 h1

include c in
/-- An automorphism that respects the action and the moment map is the action of a point. -/
theorem exists_eq_act {φ : Z.carrier ≃ₐ[ℂ] Z.carrier}
    (hact : ∀ g z, φ ((Z.action ()).act g z) = (Z.action ()).act g (φ z))
    (hμ : ∀ ξ, φ ((Z.action ()).comoment ξ) = (Z.action ()).comoment ξ) :
    ∃ g, ∀ z, φ z = (Z.action ()).act g z := by
  have hM : c.moment.map φ = c.moment := c.map_moment (δ := φ.toLinearMap) c.trace_moment
    fun ξ ↦ (hμ ξ).trans (c.trace_moment_mul ξ).symm
  have hp0 : φ (c.param 0) = c.param 0 := by
    have h1 := congrArg φ c.trace_sq
    rw [AddMonoidHom.map_trace, Matrix.map_mul, hM, c.trace_sq, map_smul] at h1
    exact (smul_right_injective _ (by norm_num : (4 : ℂ) ≠ 0) h1).symm
  have hp1 : φ (c.param 1) = c.param 1 := by
    have h1 := congrArg φ c.trace_cube
    rw [AddMonoidHom.map_trace, Matrix.map_mul, Matrix.map_mul, hM, c.trace_cube, map_smul] at h1
    exact (smul_right_injective _ (by norm_num : (3 : ℂ) ≠ 0) h1).symm
  have hs : (sliceMatrix c.param).map φ = sliceMatrix c.param := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [sliceMatrix, hp0, hp1]
  let K : Matrix (Fin 3) (Fin 3) Z.carrier := c.entry.map φ
  have hK : c.moment * K = K * sliceMatrix c.param := by
    have h1 : c.moment * c.entry = c.entry * sliceMatrix c.param := by
      rw [moment, Matrix.mul_assoc, adjugate_mul, c.det_entry, one_smul, Matrix.mul_one]
    have h2 := congrArg (fun N : Matrix (Fin 3) (Fin 3) Z.carrier ↦ N.map φ) h1
    rwa [Matrix.map_mul, Matrix.map_mul, hM, hs] at h2
  have hdet : (K.map (c.eval 1)).det = 1 := by
    have h1 : K.det = 1 := (AlgEquiv.map_det φ c.entry).symm.trans (by rw [c.det_entry, map_one])
    exact (AlgHom.map_det (c.eval 1) K).symm.trans (by rw [h1, map_one])
  obtain ⟨u, hu⟩ := exists_eq_smul_one_of_commute (H := K.map (c.eval 1)) (by
    rw [← c.eval_one_moment, ← Matrix.map_mul, hK, Matrix.map_mul, c.eval_sliceMatrix,
      c.eval_one_moment]) hdet
  have hu3 : (u • (1 : Matrix (Fin 3) (Fin 3) ℂ)).det = 1 := by
    rw [hu, det_smul, det_one, mul_one] at hdet
    rw [det_smul, det_one, mul_one]
    exact MvPolynomial.C_injective (Fin 2) ℂ (by rw [map_pow, map_one]; exact hdet)
  let B : SL(3, ℂ) := ⟨u • 1, hu3⟩
  have hB : (c.eval 1).comp φ.toAlgHom = c.eval B := by
    refine c.algHom_ext ?_ fun m ↦ ?_
    · refine Eq.trans (hu : _ = _) ((c.eval_entry B).trans (Matrix.ext fun i j ↦ ?_)).symm
      simp only [B, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      split_ifs <;> simp
    · refine Eq.trans ?_ (c.eval_param B m).symm
      fin_cases m
      · exact (congrArg (c.eval 1) hp0).trans (c.eval_param 1 0)
      · exact (congrArg (c.eval 1) hp1).trans (c.eval_param 1 1)
  refine ⟨matrixPoint B⁻¹, fun z ↦ c.ext_eval fun A ↦ ?_⟩
  have hAB : A * B = B * A := Subtype.ext (by
    rw [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul]
    simp [B])
  calc c.eval A (φ z) = c.eval 1 ((Z.action ()).act (matrixPoint A⁻¹) (φ z)) := by
        rw [c.eval_act, inv_inv, mul_one]
    _ = c.eval 1 (φ ((Z.action ()).act (matrixPoint A⁻¹) z)) := by rw [hact]
    _ = c.eval B ((Z.action ()).act (matrixPoint A⁻¹) z) := DFunLike.congr_fun hB _
    _ = c.eval A ((Z.action ()).act (matrixPoint B⁻¹) z) := by
        rw [c.eval_act, c.eval_act, inv_inv, inv_inv, hAB]

/-- The Hamiltonian algebra with the fields of the parameters added to its bracket. -/
def twist : HamiltonianAlgebra fun _ : Unit ↦ specialLinear 3 :=
  Z.addFields c.bracket_param (c.act_param · 0) (c.act_param · 1) (c.bracket_param_comoment 0)
    (c.bracket_param_comoment 1)

/-- The bracket is not determined by the action and the moment map. -/
theorem not_isomorphic_twist : ¬ Z.Isomorphic c.twist := fun h ↦ by
  obtain ⟨φ₀, hbr, hact, hμ⟩ := HamiltonianAlgebra.isomorphic_iff.1 h
  let φ : Z.carrier ≃ₐ[ℂ] Z.carrier := φ₀
  obtain ⟨g, hg⟩ := c.exists_eq_act (φ := φ) (hact ()) (hμ ())
  have hD : ∀ a b, Z.poisson.bracket (c.param 0) a * Z.poisson.bracket (c.param 1) b -
      Z.poisson.bracket (c.param 1) a * Z.poisson.bracket (c.param 0) b = 0 := fun a b ↦ by
    obtain ⟨a, rfl⟩ := φ.surjective a
    obtain ⟨b, rfl⟩ := φ.surjective b
    have h1 : φ (Z.poisson.bracket a b) = Z.poisson.bracket (φ a) (φ b) := by
      rw [hg, hg, hg, (Z.action ()).act_bracket_apply]
    exact left_eq_add.1 (h1.symm.trans (hbr a b))
  have h01 := c.eval_bracket_param (show (0 : Fin 3) ≠ 1 by decide)
  have h02 := c.eval_bracket_param (show (0 : Fin 3) ≠ 2 by decide)
  have h := congrArg (c.eval 1) (hD (c.entry 0 1) (c.entry 0 2))
  simp [sliceMatrix] at h01 h02 h
  rw [h02.2, h01.2, zero_mul, sub_zero, mul_neg, mul_one, neg_eq_zero] at h
  rw [h, smul_zero] at h01
  exact one_ne_zero (neg_eq_zero.1 h01.1.symm)

end SliceChart

end HamiltonianSlice

end
