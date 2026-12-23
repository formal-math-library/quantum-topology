/-
Tests for the handle operator of a two-dimensional topological quantum field theory.
-/
import Canon.Bordism.TwoDim.HandleOperator
import Canon.Bordism.TwoDim.HandleElement.Sanity
import Canon.Bordism.TwoDim.OperatorState.Sanity
import Canon.Bordism.TwoDim.CircleAlgebra.Sanity
import Canon.Lemmas.Bordism.CirclePairing

/-!
# Tests for the handle operator

* In terms of the product `μ` and the coproduct `Δ` which the theory induces on its space of
  states, the handle operator is `μ ∘ Δ`.
* It is the operator of the handle element under the operator-state correspondence: it
  multiplies by the handle element, it sends the vacuum to the handle element, and it commutes
  with the operator of every state.
* It is symmetric for the pairing of the sphere with two incoming circles, and the reversed
  disc applied to its value at the vacuum is the value of the theory on the closed torus.
* In a basis `x` of the space of states that is orthonormal for this pairing, its matrix is
  `H_il = ∑_{j,k} C_ijk C_ljk`, where `C_ijk` is the value of the sphere with three incoming
  circles at `x_i ⊗ x_j ⊗ x_k`.
* Examples: in the theory of the algebra of functions on a finite set with weights `θ` the
  indicator functions are eigenvectors with eigenvalues `θ i⁻¹`; in the theory of the dual
  numbers the handle operator is not zero and its square is zero.
* It is not the identity, the map of the cylinder, and not the map of the surface of genus
  two.
-/

namespace BordismB.HandleOperatorSanity

open scoped TensorProduct

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal TQFT

universe u

section Laws

variable {k : Type u} [CommRing k] (Z : TQFT 1 (ModuleCat.{u} k))

/-- The handle operator is the coproduct followed by the product which the theory induces on
its space of states. -/
theorem handleOperator_eq : Z.handleOperator = Z.circleMul ∘ₗ Z.circleComul := by
  have h : Z.map (Hom.mk copants ≫ Hom.mk pants) =
      (Z.map (Hom.mk copants) ≫ δ Z.toFunctor circle circle) ≫
        (μ Z.toFunctor circle circle ≫ Z.map (Hom.mk pants)) := by
    simp only [Functor.map_comp, Category.assoc, Functor.Monoidal.δ_μ_assoc]
  change (Z.map (Hom.mk copants ≫ Hom.mk pants)).hom = _
  rw [h]
  rfl

/-- The handle operator multiplies by the handle element of the theory. -/
theorem handleOperator_apply (φ : Z.obj circle) :
    Z.handleOperator φ = Z.circleMul (Z.handleElement ⊗ₜ[k] φ) := by
  rw [handleOperator_eq, LinearMap.comp_apply, CircleAlgebraSanity.circleMul_circleComul,
    ← HandleElementSanity.handleElement_eq, CircleAlgebraSanity.circleMul_comm]

/-- The handle operator is the operator of the handle element under the operator-state
correspondence. -/
theorem handleOperator_eq_operatorStateCorrespondence :
    Z.handleOperator = Z.operatorStateCorrespondence Z.handleElement :=
  LinearMap.ext fun φ => handleOperator_apply Z φ

/-- The handle operator sends the vacuum, the image of the disc, to the handle element. -/
theorem handleOperator_circleUnit : Z.handleOperator (Z.circleUnit 1) = Z.handleElement := by
  rw [handleOperator_eq_operatorStateCorrespondence,
    OperatorStateSanity.operatorStateCorrespondence_apply_circleUnit]

/-- The handle operator commutes with the operator of every state. -/
theorem commute_handleOperator (φ : Z.obj circle) :
    Commute Z.handleOperator (Z.operatorStateCorrespondence φ) := by
  rw [handleOperator_eq_operatorStateCorrespondence]
  exact OperatorStateSanity.commute_operatorStateCorrespondence Z _ φ

/-- The handle operator is symmetric for the pairing `(φ, ψ) ↦ ε (φ ψ)` of the sphere with two
incoming circles. -/
theorem circleCounit_circleMul_handleOperator (φ ψ : Z.obj circle) :
    Z.circleCounit (Z.circleMul (Z.handleOperator φ ⊗ₜ[k] ψ)) =
      Z.circleCounit (Z.circleMul (φ ⊗ₜ[k] Z.handleOperator ψ)) := by
  rw [handleOperator_apply, handleOperator_apply,
    CircleAlgebraSanity.circleMul_comm Z Z.handleElement φ, CircleAlgebraSanity.circleMul_assoc]

/-- The value of the theory on the closed torus is the reversed disc applied to the image of
the vacuum under the handle operator: the torus is the disc, the surface of genus one with
two boundary circles and the reversed disc, glued in this order. -/
theorem circleCounit_handleOperator_circleUnit :
    Z.circleCounit (Z.handleOperator (Z.circleUnit 1)) =
      (ε Z.toFunctor ≫ Z.map (Hom.mk disc ≫ (Hom.mk copants ≫ Hom.mk pants) ≫ Hom.mk cap) ≫
        η Z.toFunctor).hom 1 := by
  have h : ε Z.toFunctor ≫ Z.map (Hom.mk disc ≫ (Hom.mk copants ≫ Hom.mk pants) ≫ Hom.mk cap) ≫
      η Z.toFunctor = (ε Z.toFunctor ≫ Z.map (Hom.mk disc)) ≫
        Z.map (Hom.mk copants ≫ Hom.mk pants) ≫ (Z.map (Hom.mk cap) ≫ η Z.toFunctor) := by
    simp only [Functor.map_comp, Category.assoc]
  rw [h]
  rfl

/-- Over a field, the value of the theory on the closed torus, computed with the handle
operator, is the dimension of the space of states. -/
theorem circleCounit_handleOperator_circleUnit_eq_finrank {K : Type u} [Field K]
    (Z : TQFT 1 (ModuleCat.{u} K)) :
    Z.circleCounit (Z.handleOperator (Z.circleUnit 1)) =
      (Module.finrank K (Z.obj circle) : K) := by
  rw [handleOperator_circleUnit, HandleElementSanity.circleCounit_handleElement_eq_finrank]

/-- In a basis `x` of the space of states that is orthonormal for the pairing of the sphere with
two incoming circles, the coordinates of a state `a` are its pairings with the basis vectors. -/
theorem repr_eq_circleCounit_circleMul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : Module.Basis ι k (Z.obj circle))
    (hx : ∀ i j, Z.circleCounit (Z.circleMul (x i ⊗ₜ[k] x j)) = if i = j then 1 else 0)
    (a : Z.obj circle) (l : ι) :
    x.repr a l = Z.circleCounit (Z.circleMul (a ⊗ₜ[k] x l)) := by
  conv_rhs => rw [← x.sum_repr a]
  simp only [TensorProduct.sum_tmul, ← TensorProduct.smul_tmul', map_sum, map_smul, hx,
    smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- In a basis `x` of the space of states that is orthonormal for the pairing of the sphere with
two incoming circles, the handle element is the sum of the squares of the basis vectors. -/
theorem handleElement_eq_sum_circleMul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : Module.Basis ι k (Z.obj circle))
    (hx : ∀ i j, Z.circleCounit (Z.circleMul (x i ⊗ₜ[k] x j)) = if i = j then 1 else 0) :
    Z.handleElement = ∑ j, Z.circleMul (x j ⊗ₜ[k] x j) := by
  have hc : ∀ i j, (x.tensorProduct x).repr (Z.circleComul (Z.circleUnit 1)) (i, j) =
      if i = j then 1 else 0 := fun i j => by
    have h := Z.sum_circleCounit_circleMul_mul_repr x (x i) j
    simp only [hx, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true,
      Module.Basis.repr_self, Finsupp.single_apply] at h
    exact h
  have hΔ : Z.circleComul (Z.circleUnit 1) = ∑ j, x j ⊗ₜ[k] x j := by
    rw [← (x.tensorProduct x).sum_repr (Z.circleComul (Z.circleUnit 1)), Fintype.sum_prod_type]
    simp only [hc, Module.Basis.tensorProduct_apply, ite_smul, one_smul, zero_smul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [HandleElementSanity.handleElement_eq, hΔ, map_sum]

/-- The source's formula for the handle operator.  Let `x` be a basis of the space of states
that is orthonormal for the pairing of the sphere with two incoming circles, and let
`C_ijk = ε ((x_i x_j) x_k)` be the value of the sphere with three incoming circles at
`x_i ⊗ x_j ⊗ x_k`.  Then the matrix of the handle operator in the basis `x` has the entries
`H_il = ∑_{j,k} C_ijk C_ljk`: the coordinate of `H x_i` along `x_l` is this sum. -/
theorem repr_handleOperator {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : Module.Basis ι k (Z.obj circle))
    (hx : ∀ i j, Z.circleCounit (Z.circleMul (x i ⊗ₜ[k] x j)) = if i = j then 1 else 0)
    (i l : ι) :
    x.repr (Z.handleOperator (x i)) l =
      ∑ j, ∑ m, Z.circleCounit (Z.circleMul (Z.circleMul (x i ⊗ₜ[k] x j) ⊗ₜ[k] x m)) *
        Z.circleCounit (Z.circleMul (Z.circleMul (x l ⊗ₜ[k] x j) ⊗ₜ[k] x m)) := by
  have key : ∀ j, Z.circleCounit (Z.circleMul (Z.circleMul (x i ⊗ₜ[k] x j) ⊗ₜ[k]
      Z.circleMul (x l ⊗ₜ[k] x j))) =
      ∑ m, Z.circleCounit (Z.circleMul (Z.circleMul (x i ⊗ₜ[k] x j) ⊗ₜ[k] x m)) *
        Z.circleCounit (Z.circleMul (Z.circleMul (x l ⊗ₜ[k] x j) ⊗ₜ[k] x m)) := fun j => by
    conv_lhs => rw [← x.sum_repr (Z.circleMul (x l ⊗ₜ[k] x j))]
    simp only [TensorProduct.tmul_sum, TensorProduct.tmul_smul, map_sum, map_smul, smul_eq_mul,
      repr_eq_circleCounit_circleMul Z x hx]
    exact Finset.sum_congr rfl fun m _ => mul_comm _ _
  rw [repr_eq_circleCounit_circleMul Z x hx, handleOperator_apply,
    handleElement_eq_sum_circleMul Z x hx]
  simp only [TensorProduct.sum_tmul, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← key j]
  congr 1
  rw [CircleAlgebraSanity.circleMul_comm Z (Z.circleMul (x j ⊗ₜ[k] x j)) (x i),
    ← CircleAlgebraSanity.circleMul_assoc Z (x i) (x j) (x j),
    CircleAlgebraSanity.circleMul_assoc Z (Z.circleMul (x i ⊗ₜ[k] x j)) (x j) (x l),
    CircleAlgebraSanity.circleMul_comm Z (x j) (x l)]

end Laws

/-! ### Examples -/

/-- The theory of `n` colours.  Over every commutative ring `k`, for every family `N` of units
indexed by a finite set `ι`, there is a two-dimensional theory with a basis `x` of its space of
states that is orthonormal for the pairing of the sphere with two incoming circles, in which
the sphere with three incoming circles has the value `N i⁻¹` at `x_i ⊗ x_i ⊗ x_i` and zero at
the other triples of basis vectors, and the handle operator is diagonal: `H x_i = N i⁻² x_i`,
in accordance with the formula `H_il = ∑_{j,k} C_ijk C_ljk`. -/
theorem exists_handleOperator_diagonal (k : Type u) [CommRing k] {ι : Type} [Fintype ι]
    [DecidableEq ι] (N : ι → kˣ) :
    ∃ (Z : TQFT 1 (ModuleCat.{u} k)) (x : Module.Basis ι k (Z.obj circle)),
      (∀ i j, Z.circleCounit (Z.circleMul (x i ⊗ₜ[k] x j)) = if i = j then 1 else 0) ∧
      (∀ i j l, Z.circleCounit (Z.circleMul (Z.circleMul (x i ⊗ₜ[k] x j) ⊗ₜ[k] x l)) =
        if i = j ∧ j = l then (↑(N i)⁻¹ : k) else 0) ∧
      ∀ i, Z.handleOperator (x i) = (↑((N i)⁻¹ * (N i)⁻¹) : k) • x i := by
  obtain ⟨Z, e, hmul, -, hcounit, hcomul⟩ := TQFT.exists_basis_weighted k fun i => N i * N i
  have hx : ∀ i, e.unitsSMul (fun i => (N i)⁻¹) i = (↑(N i)⁻¹ : k) • e i := fun i => by
    rw [Module.Basis.unitsSMul_apply, Units.smul_def]
  have hm : ∀ i j, Z.circleMul (e.unitsSMul (fun i => (N i)⁻¹) i ⊗ₜ[k]
      e.unitsSMul (fun i => (N i)⁻¹) j) =
        if i = j then (↑((N i)⁻¹ * (N i)⁻¹) : k) • e i else 0 := fun i j => by
    rw [hx, hx, TensorProduct.smul_tmul_smul, map_smul, hmul]
    by_cases hij : i = j
    · subst hij
      rw [if_pos rfl, if_pos rfl, Units.val_mul]
    · rw [if_neg hij, if_neg hij, smul_zero]
  refine ⟨Z, e.unitsSMul fun i => (N i)⁻¹, fun i j => ?_, fun i j l => ?_, fun i => ?_⟩
  · rw [hm]
    by_cases hij : i = j
    · rw [if_pos hij, if_pos hij, map_smul, hcounit, smul_eq_mul, ← Units.val_mul]
      simp
    · rw [if_neg hij, if_neg hij, map_zero]
  · rw [hm]
    by_cases hij : i = j
    · subst hij
      rw [if_pos rfl, hx, TensorProduct.smul_tmul_smul, map_smul, hmul]
      by_cases hil : i = l
      · subst hil
        rw [if_pos rfl, if_pos ⟨rfl, rfl⟩, map_smul, hcounit, smul_eq_mul]
        simp only [← Units.val_mul]
        congr 1
        group
      · rw [if_neg hil, if_neg (fun h => hil h.2), smul_zero, map_zero]
    · rw [if_neg hij, if_neg (fun h => hij h.1), TensorProduct.zero_tmul, map_zero, map_zero]
  · rw [hx, map_smul, handleOperator_eq, LinearMap.comp_apply, hcomul, map_smul, hmul,
      if_pos rfl, smul_smul, smul_smul]
    simp only [← Units.val_mul]
    congr 2
    group

/-- A theory that is not semisimple.  Over every commutative ring `k` there is a
two-dimensional theory whose space of states is the algebra `k[X]/(X²)` of dual numbers and
whose handle operator is multiplication by `2 X`: its square is zero, and it is not zero as
soon as `2` is not zero in `k`. -/
theorem exists_handleOperator_dualNumber (k : Type u) [CommRing k] :
    ∃ (Z : TQFT 1 (ModuleCat.{u} k)) (e : Z.obj circle ≃ₗ[k] DualNumber k),
      (∀ φ, e (Z.handleOperator φ) = 2 • (DualNumber.eps : DualNumber k) * e φ) ∧
      Z.handleOperator ∘ₗ Z.handleOperator = 0 ∧ ((2 : k) ≠ 0 → Z.handleOperator ≠ 0) := by
  obtain ⟨Z, e, h₁, h₂, -, -, -, h₆⟩ := CircleAlgebraSanity.exists_tqft_dualNumber k
  have hv : Z.circleUnit 1 = e.symm 1 := e.injective (h₂.trans (e.apply_symm_apply 1).symm)
  have hH : ∀ φ, e (Z.handleOperator φ) = 2 • (DualNumber.eps : DualNumber k) * e φ :=
    fun φ => by
      rw [handleOperator_apply, h₁, HandleElementSanity.handleElement_eq, hv, h₆]
  refine ⟨Z, e, hH, LinearMap.ext fun φ => e.injective ?_, fun h2 h0 => h2 ?_⟩
  · rw [LinearMap.comp_apply, hH, hH, ← mul_assoc, smul_mul_smul_comm, DualNumber.eps_mul_eps,
      smul_zero, zero_mul, LinearMap.zero_apply, map_zero]
  · have h1 := congrArg (fun a => TrivSqZeroExt.snd (e a)) (LinearMap.congr_fun h0 (e.symm 1))
    simp only [hH, LinearEquiv.apply_symm_apply, mul_one, LinearMap.zero_apply, map_zero,
      TrivSqZeroExt.snd_zero, two_smul, TrivSqZeroExt.snd_add, DualNumber.snd_eps] at h1
    rw [← one_add_one_eq_two]
    exact h1

/-! ### What the handle operator is not -/

/-- The handle operator is not the map of the cylinder, the surface of genus zero with the same
boundary: in a theory of the dual numbers over the integers it is not the identity. -/
theorem exists_handleOperator_ne_id :
    ∃ Z : TQFT 1 (ModuleCat.{0} ℤ), Z.handleOperator ≠ LinearMap.id := by
  obtain ⟨Z, e, hH, -, -⟩ := exists_handleOperator_dualNumber ℤ
  refine ⟨Z, fun h => ?_⟩
  have h1 := congrArg (fun a => TrivSqZeroExt.fst (e a)) (LinearMap.congr_fun h (e.symm 1))
  simp [hH] at h1

/-- The handle operator is not the map of the surface of genus two with the same boundary, its
own square: in a theory of the dual numbers over the integers the square is zero and the
handle operator is not. -/
theorem exists_handleOperator_ne_comp_self :
    ∃ Z : TQFT 1 (ModuleCat.{0} ℤ), Z.handleOperator ≠ Z.handleOperator ∘ₗ Z.handleOperator := by
  obtain ⟨Z, e, -, h0, hne⟩ := exists_handleOperator_dualNumber ℤ
  exact ⟨Z, fun h => hne (by norm_num) (h.trans h0)⟩

end BordismB.HandleOperatorSanity
