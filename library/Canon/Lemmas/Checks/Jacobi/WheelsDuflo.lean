/-
The wheels element under the weight system of a Lie algebra.
-/
import Canon.Jacobi.FullWheels
import Canon.Lemmas.Jacobi.EpsilonWeight
import Canon.Lemmas.Jacobi.FullWheels
import Canon.Lemmas.Jacobi.StateSumValues
import Canon.Lemmas.Jacobi.TensorSum
import Canon.Lemmas.LieSuper.SlTwoPairing.Wheel
import Canon.Lemmas.LieSuper.KillingTensor
import Canon.Lemmas.Checks.DufloDeterminant

/-!
# The wheels element is the square root of the Duflo function

The wheels element `Ω` of open Jacobi diagrams is said to be the diagrammatic analogue of the
power series `j^(1/2)` on a Lie algebra.  This is made precise here.  The structure constants of a
Lie algebra with an invariant form and an orthonormal basis give a linear functional on the space
of all open diagrams for every vector `x` of the Lie algebra: they are put on the trivalent
vertices, and `x` is put on the legs.  It is an algebra map, it sends the wheel with `n` spokes to
the trace of `(ad x) ^ n`, and it sends `Ω` to `j^(1/2)` at `x`, degree by degree.

## Main results

* `Checks.WheelsDuflo.weight`: the algebra map.
* `Checks.WheelsDuflo.value_wheelGraph`: its values on the wheels.
* `Checks.WheelsDuflo.weightSeries_wheels_eq`: the wheels element goes to `j^(1/2)`.
-/

noncomputable section

namespace Checks.WheelsDuflo

open Jacobi Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {R : Type*} [CommRing R]

section Weight

/-- The value of a graph for a tensor `f` at a vector `x`: the sum over the colourings of the edges
of the products of the values of the tensor at the vertices and of the coordinates of the vector at
the legs. -/
def value (f : ι → ι → ι → R) (x : ι → R) {V L : Type*} [Fintype V] [DecidableEq V] [Fintype L]
    [DecidableEq L] (D : Diagram V L) : R :=
  ∑ c : L → ι, (∏ l, x (c l)) * D.stateSum f c

variable (f : ι → ι → ι → R) (x : ι → R) {V L W M : Type*} [Fintype V] [DecidableEq V] [Fintype L]
  [DecidableEq L] [Fintype W] [DecidableEq W] [Fintype M] [DecidableEq M]

/-- The value does not depend on the names of the vertices and legs. -/
theorem value_rename (D : Diagram V L) (e : V ≃ W) (g : L ≃ M) :
    value f x ((D.relabel e).relabelLegs g) = value f x D := by
  refine Fintype.sum_equiv (Equiv.arrowCongr g.symm (Equiv.refl ι)) _ _ fun c => ?_
  rw [Diagram.stateSum_relabelLegs, Diagram.stateSum_relabel]
  congr 1
  exact (Fintype.prod_equiv g _ _ fun l => rfl).symm

/-- The value of a disjoint union is the product of the values. -/
theorem value_sum (D : Diagram V L) (E : Diagram W M) :
    value f x (D.sum E) = value f x D * value f x E := by
  rw [value, value, value, sum_mul_sum, ← sum_product']
  refine Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow L M ι) _ _ fun c => ?_
  have h : (D.sum E).stateSum f c = D.stateSum f (c ∘ Sum.inl) * E.stateSum f (c ∘ Sum.inr) := by
    rw [← Diagram.stateSum_sum, Sum.elim_comp_inl_inr]
  rw [h, Fintype.prod_sum_type]
  exact mul_mul_mul_comm _ _ _ _

/-- The value of the empty graph. -/
theorem value_nil : value f x (Diagram.nil (Fin 0) (Fin 0)) = 1 := by
  simp only [value, Fintype.sum_unique, univ_eq_empty, prod_empty, one_mul, Diagram.stateSum,
    Diagram.vertexProd]
  exact if_pos ⟨fun x => congrArg _ (Subsingleton.elim _ _), fun l => isEmptyElim l⟩

variable {f} (hf : IsStructureTensor f)

include hf in
/-- The value changes sign when two half-edges at a vertex are exchanged. -/
theorem value_swap (D : Diagram V L) (v : V) {i j : Fin 3} (hij : i ≠ j) :
    value f x (D.conj (Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j)))) = -value f x D := by
  simp only [value, D.stateSum_swap_slots f hf.swap12 hf.swap23 v hij, mul_neg, sum_neg_distrib]

include hf in
/-- The value satisfies the relation IHX. -/
theorem value_ihx (D : Diagram V L) {v w : V} (hvw : v ≠ w)
    (h : D.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)) :
    value f x D = value f x (D.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, 1)))) +
      value f x (D.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, 2)))) := by
  simp only [value, D.stateSum_ihx f hf.jacobi hvw h, mul_add, sum_add_distrib]

/-- The weight system of a structure tensor at a vector, as a linear map on the space of all open
diagrams. -/
def linearWeight : FullOpenSpace R →ₗ[R] R :=
  FullOpenSpace.lift (fun _ _ D => value f x D) (fun _ _ D e g => value_rename f x D e g)
    (fun _ _ D v _ _ hij => value_swap x hf D v hij) (fun _ _ D _ _ hvw h => value_ihx x hf D hvw h)

/-- The value of the linear map on the class of a graph. -/
theorem linearWeight_of (n m : ℕ) (D : Diagram (Fin n) (Fin m)) :
    linearWeight x hf (FullOpenSpace.of R n m D) = value f x D :=
  FullOpenSpace.lift_of _ _ _ _ n m D

/-- The weight system of a structure tensor at a vector, as an algebra map on the space of all open
diagrams. -/
def weight : FullOpenSpace R →ₐ[R] R :=
  AlgHom.ofLinearMap (linearWeight x hf) ((linearWeight_of x hf 0 0 _).trans (value_nil f x))
    (fun a b => by
      induction a using FullOpenSpace.induction_on with
      | h0 => simp
      | hadd a a' ha ha' => simp only [add_mul, map_add, ha, ha']
      | hsmul r a ha => simp only [smul_mul_assoc, map_smul, ha]
      | hof n m D =>
        induction b using FullOpenSpace.induction_on with
        | h0 => simp
        | hadd b b' hb hb' => simp only [mul_add, map_add, hb, hb']
        | hsmul r b hb => simp only [mul_smul_comm, map_smul, hb]
        | hof n' m' E =>
          rw [FullOpenSpace.of_mul_of, FullOpenSpace.cls, linearWeight_of, linearWeight_of,
            linearWeight_of, value_rename, value_sum])

/-- The value of the weight system on the class of a graph. -/
theorem weight_of (n m : ℕ) (D : Diagram (Fin n) (Fin m)) :
    weight x hf (FullOpenSpace.of R n m D) = value f x D :=
  linearWeight_of x hf n m D

end Weight

/-- The matrix of a tensor at a vector: two indices of the tensor are left. -/
def rim (f : ι → ι → ι → R) (x : ι → R) : Matrix ι ι R := Matrix.of fun a b => ∑ e, f e b a * x e

/-- The value of a wheel is the trace of a power of the matrix of the tensor at the vector. -/
theorem value_wheelGraph (f : ι → ι → ι → R) (x : ι → R) (n : ℕ) [NeZero n] :
    value f x (wheelGraph n) = (rim f x ^ n).trace := by
  have hN : rim f x ^ n = (List.ofFn fun _ : Fin n => rim f x).prod := by simp
  rw [hN, Matrix.trace_list_prod_ofFn, value]
  simp only [Diagram.stateSum_eq_sum_comp f (wheelGraph n) _ (wheelEdge n)
    (wheelEdge_surjective n) (wheelEdge_eq_iff n), mul_sum, mul_ite, mul_zero]
  rw [sum_comm]
  simp only [show ∀ (k : Fin n ⊕ Fin n → ι) (col : Fin n → ι),
    (∀ l, k (wheelEdge n (Sum.inr l)) = col l) ↔ k ∘ Sum.inl = col from
      fun _ _ => funext_iff.symm, sum_ite_eq, mem_univ, if_true]
  rw [← (Equiv.sumArrowEquivProdArrow (Fin n) (Fin n) ι).symm.sum_comp,
    Fintype.sum_prod_type, sum_comm]
  refine sum_congr rfl fun k _ => ?_
  simp only [rim, Matrix.of_apply, prod_univ_sum, Fintype.piFinset_univ]
  rw [← (Equiv.arrowCongr (finRotate n) (Equiv.refl ι)).sum_comp]
  refine sum_congr rfl fun e _ => ?_
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  rw [Diagram.vertexProd, ← prod_mul_distrib]
  refine (Equiv.prod_comp (finRotate (j + 1)) _).symm.trans (prod_congr rfl fun i _ => ?_)
  simp [wheelEdge, Equiv.arrowCongr, mul_comm]

section Wheels

variable {K : Type*} [Field K] [CharZero K] {f : ι → ι → ι → K} (hf : IsStructureTensor f)
  (x : ι → K)

/-- The values of the terms of a series of open diagrams under the weight system of a structure
tensor at a vector, as the coefficients of a power series. -/
def weightSeries : FullOpenSpace.Completed K →+* PowerSeries K :=
  (PowerSeries.map (weight x hf).toRingHom).comp
    (GradedCompletion (FullOpenSpace.degreePart K)).val.toRingHom

omit [CharZero K] in
/-- The coefficients of the series of the values. -/
theorem coeff_weightSeries (y : FullOpenSpace.Completed K) (d : ℕ) :
    PowerSeries.coeff d (weightSeries hf x y) =
      weight x hf (GradedCompletion.component (FullOpenSpace.degreePart K) d y) := by
  rw [weightSeries, RingHom.comp_apply, PowerSeries.coeff_map]
  rfl

/-- The values of the terms of the wheels element are the coefficients of an exponential. -/
theorem weightSeries_wheels : weightSeries hf x (FullOpenSpace.wheels K) =
    (PowerSeries.exp K).subst (PowerSeries.mk fun d =>
      algebraMap ℚ K (modifiedBernoulli d) * (rim f x ^ d).trace) := by
  set G : PowerSeries K := PowerSeries.mk fun d =>
    algebraMap ℚ K (modifiedBernoulli d) * (rim f x ^ d).trace with hG
  have hG0 : PowerSeries.constantCoeff G = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hG, PowerSeries.coeff_mk,
      modifiedBernoulli_zero, map_zero, zero_mul]
  have h : weightSeries hf x (FullOpenSpace.wheelSeries K) = G := by
    ext d
    rw [coeff_weightSeries, hG, PowerSeries.coeff_mk, FullOpenSpace.component_wheelSeries,
      map_smul, smul_eq_mul]
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · rw [modifiedBernoulli_zero, map_zero, zero_mul, zero_mul]
    · have : NeZero d := ⟨hd.ne'⟩
      rw [FullOpenSpace.wheel, weight_of, value_wheelGraph]
  ext d
  rw [PowerSeries.coeff_exp_subst hG0, ← Nat.range_succ_eq_Iic, ← h, coeff_weightSeries,
    FullOpenSpace.wheels, GradedCompletion.component_apply, GradedCompletion.exp]
  simp only [PowerSeries.coeff_mk, map_sum, map_smul, ← map_pow (weightSeries hf x),
    coeff_weightSeries, smul_eq_mul, map_inv₀, map_natCast]
  refine sum_congr rfl fun n _ => ?_
  rw [GradedCompletion.component_apply, SubmonoidClass.coe_pow]

end Wheels

section Lie

open LieSuperalgebraB

variable {K L : Type*} [Field K] [AddCommGroup L] [Module K L] {g : LieSuperalgebraB K L}
  {B : LinearMap.BilinForm K L} (w : Module.Basis ι K L)

/-- The structure constants of a Lie algebra with an invariant form, all three indices below. -/
def structureTensor (g : LieSuperalgebraB K L) (B : LinearMap.BilinForm K L)
    (w : Module.Basis ι K L) (i j k : ι) : K :=
  B (g.bracket (w i) (w j)) (w k)

/-- The product of two vectors in coordinates. -/
theorem sum_mul_of_orthonormal (h : g.IsMetrized B) (hodd : g.part 1 = ⊥)
    (hw : ∀ i j, B (w i) (w j) = if i = j then 1 else 0) (u v : L) :
    ∑ e, B (w e) u * B (w e) v = B u v := by
  have hs (x y : L) : B x y = B y x := by
    simpa using h.supersymmetric 0 0 x y (mem_part_zero_of_part_one_eq_bot hodd x)
      (mem_part_zero_of_part_one_eq_bot hodd y)
  conv_rhs => rw [← w.sum_repr u]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    repr_eq_of_orthonormal w hw]
  exact sum_congr rfl fun e _ => by rw [hs]

/-- The structure constants form a structure tensor. -/
theorem isStructureTensor (h : g.IsMetrized B) (hodd : g.part 1 = ⊥)
    (hw : ∀ i j, B (w i) (w j) = if i = j then 1 else 0) :
    IsStructureTensor (structureTensor g B w) where
  swap12 a b c := by
    rw [structureTensor, bracket_skew_of_part_one_eq_bot hodd, map_neg, LinearMap.neg_apply]
    rfl
  swap23 a b c := by
    rw [structureTensor, structureTensor, h.invariant, bracket_skew_of_part_one_eq_bot hodd,
      map_neg, h.invariant]
  jacobi a b c d := by
    have hj := g.jacobi 0 0 0 (w b) (w c) (w d) (mem_part_zero_of_part_one_eq_bot hodd _)
      (mem_part_zero_of_part_one_eq_bot hodd _) (mem_part_zero_of_part_one_eq_bot hodd _)
    simp only [ZMod.val_zero, mul_zero, pow_zero, one_smul] at hj
    simp only [structureTensor, h.invariant (w _) (w _) (w _), sum_mul_of_orthonormal w h hodd hw,
      h.invariant (w a), ← map_add]
    congr 1
    rw [bracket_skew_of_part_one_eq_bot hodd (w c) (w b), map_neg,
      bracket_skew_of_part_one_eq_bot hodd (w b) (w d), map_neg]
    linear_combination (norm := module) hj

variable [CharZero K] [FiniteDimensional K L]

/-- **The wheels element is the diagrammatic square root of the Duflo function.**  For a Lie algebra
with an invariant form and an orthonormal basis, the weight system carries the wheels element to
`j^(1/2)`. -/
theorem weightSeries_wheels_eq (h : g.IsMetrized B) (hodd : g.part 1 = ⊥)
    (hw : ∀ i j, B (w i) (w j) = if i = j then 1 else 0) (x : L) :
    weightSeries (isStructureTensor w h hodd hw) (w.repr x) (FullOpenSpace.wheels K) =
      DufloDeterminant.alongLine (LieSuper.dufloSqrt g) x := by
  have hrim : rim (structureTensor g B w) (w.repr x) = LinearMap.toMatrix w w (g.bracket x) := by
    ext a b
    rw [toMatrix_bracket_apply w hw, rim, Matrix.of_apply]
    conv_rhs => rw [← w.sum_repr x]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      structureTensor]
    exact sum_congr rfl fun e _ => mul_comm _ _
  have hx := mem_part_zero_of_part_one_eq_bot hodd x
  rw [weightSeries_wheels, DufloDeterminant.alongLine_dufloSqrt hx,
    DufloDeterminant.alongLine_dufloLog hx, hrim]
  congr 2
  funext d
  rw [LinearMap.toMatrix_pow, ← LinearMap.trace_eq_matrix_trace, eq_ratCast]
  exact congrArg _ (LieSuper.supertrace_eq_trace_of_even _ _
    (mem_part_zero_of_part_one_eq_bot hodd) _).symm

end Lie

end Checks.WheelsDuflo
