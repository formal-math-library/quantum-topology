/-
The subset net on the `2 × 2` matrices.
-/
import Canon.ConformalNet.Axioms
import Canon.Lemmas.ConformalNet.SubsetNet
import Canon.Lemmas.VonNeumann.MatrixStandardForm

/-!
# The subset net on the matrices

All intervals see the empty and the full set of points.  The values at these two sets make a
diagonal `2 × 2` matrix of a function on sets, compatibly with all embeddings.  These diagonal
matrices are not central.  Yet their actions from the left and from the right on the standard form
of the matrices extend to the double of an interval, which sees the sets that are empty or full on
each half.

## Main definitions

* `ConformalNet.SubsetNet.matrices`: the algebra of all operators on the plane.
* `ConformalNet.SubsetNet.transposePower`: the transposition that a bit prescribes.
* `ConformalNet.SubsetNet.toMatrices`: the diagonal matrix of a function on sets.

## Main results

* `ConformalNet.SubsetNet.extendsToDouble_toMatrices`: the two actions extend to a double.
-/

open VonNeumannAlgebra VonNeumannAlgebra.Plane

noncomputable section

namespace ConformalNet.SubsetNet

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar

/-- All operators on the plane. -/
abbrev matrices : VonNeumannAlgCat.{0} := { space := Space, alg := allOperators Space }

/-- The transposition that a bit prescribes. -/
def transposePower (b : Bool) : matrices.Elements →ₗ[ℂ] matrices.Elements where
  toFun x := ⟨(bif b then transpose else LinearMap.id) x.1, mem_allOperators (H := Space) _⟩
  map_add' x y := Subtype.ext (map_add (bif b then transpose else LinearMap.id) x.1 y.1)
  map_smul' c x := Subtype.ext (map_smul (bif b then transpose else LinearMap.id) c x.1)

/-- Transpositions add. -/
theorem transposePower_transposePower : ∀ (a b : Bool) (x : matrices.Elements),
    transposePower a (transposePower b x) = transposePower (xor a b) x
  | false, false, _ => rfl
  | false, true, _ => rfl
  | true, false, _ => rfl
  | true, true, x => Subtype.ext (transpose_transpose x.1)

/-- They are bijective. -/
theorem transposePower_bijective (b : Bool) : Function.Bijective (transposePower b) :=
  Function.Involutive.bijective fun x => by
    rw [transposePower_transposePower, Bool.xor_self]
    rfl

/-- They preserve the unit. -/
theorem transposePower_one : ∀ b, transposePower b 1 = 1
  | false => rfl
  | true => Subtype.ext transpose_one

/-- They commute with the adjoint. -/
theorem transposePower_star : ∀ b x, transposePower b (star x) = star (transposePower b x)
  | false, _ => rfl
  | true, x => Subtype.ext (transpose_star x.1)

/-- The transposition reverses products. -/
theorem transposePower_true_mul (x y : matrices.Elements) :
    transposePower true (x * y) = transposePower true y * transposePower true x :=
  Subtype.ext (transpose_mul x.1 y.1)

/-- They are normal. -/
theorem isNormalMap_transposePower (b : Bool) : IsNormalMap fun x =>
    ((transposePower b x : matrices.Elements) : matrices.space →L[ℂ] matrices.space) := by
  refine isNormalMap_of_finiteDimensional (H := Space) (K := Space)
    ((bif b then transpose else LinearMap.id).comp
      (allOperators Space).toStarSubalgebra.subtype.toAlgHom.toLinearMap) fun x => ?_
  cases b
  · exact le_rfl
  · exact norm_transpose_le x.1

/-- A pair of numbers as a diagonal matrix. -/
def diagonal : (Fin 2 → ℂ) →⋆ₐ[ℂ] matrices.Elements :=
  (op.toStarAlgHom.comp ⟨Matrix.diagonalAlgHom ℂ,
    fun d => (Matrix.diagonal_conjTranspose d).symm⟩).codRestrict _
      fun _ => mem_allOperators (H := Space) _

/-- The values of a function at a family of sets. -/
def values {D : Interval} {κ : Type} (ω : κ → Index D) : (net.alg D).Elements →⋆ₐ[ℂ] (κ → ℂ) where
  toFun F k := value (ω k) F
  map_one' := funext fun k => map_one (value (ω k))
  map_mul' F G := funext fun k => map_mul (value (ω k)) F G
  map_zero' := funext fun k => map_zero (value (ω k))
  map_add' F G := funext fun k => map_add (value (ω k)) F G
  commutes' c := funext fun k => AlgHomClass.commutes (value (ω k)) c
  map_star' F := funext fun k => map_star (value (ω k)) F

/-- The values at a pull back. -/
theorem values_map {I J : Interval} {κ : Type} (f : Interval.Emb I J) {ω : κ → Index J}
    {ω' : κ → Index I} (h : ∀ k, preimage f (ω k) = ω' k) (x) :
    values ω (net.map f x) = values ω' x :=
  funext fun k => (value_pullback (preimage f) x (ω k)).trans (congrArg (value · x) (h k))

/-- What depends linearly on finitely many values is normal. -/
theorem isNormalMap_values {D : Interval} {κ : Type} [Fintype κ] {H : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (ω : κ → Index D)
    (Ψ : (κ → ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H)) : IsNormalMap fun F => Ψ (values ω F) := by
  refine ⟨fun F => ?_, fun F _ => ?_⟩
  · refine (NonUnitalStarAlgHom.norm_apply_le Ψ _).trans ?_
    exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun k => norm_entry_le F _
  · let L : (κ → ℂ) →ₗ[ℂ] (H →WOT[ℂ] H) :=
      { toFun := fun d => ContinuousLinearMapWOT.ofCLM (Ψ d)
        map_add' := fun d e => by rw [map_add]; rfl
        map_smul' := fun c d => by rw [map_smul]; rfl }
    exact ((L.continuous_of_finiteDimensional.tendsto _).comp
      (tendsto_pi_nhds.2 fun k => tendsto_value (ω k) F)).mono_left inf_le_left

/-- The empty and the full set of interior points. -/
def state (K : Interval) (i : Fin 2) : Index K := ({_x | i = 1} : Set (Point K))

/-- The two sets are different. -/
theorem state_ne (K : Interval) : state K 1 ≠ state K 0 := fun e => by
  obtain ⟨x, hx⟩ := exists_between K.lt
  have h : (⟨x, hx⟩ : Point K) ∈ (show Set (Point K) from state K 1) := rfl
  rw [e] at h
  exact zero_ne_one h

/-- The diagonal matrix of a function on sets: its values at the empty and at the full set. -/
def toMatrices (K : Interval) : (net.alg K).Elements →⋆ₐ[ℂ] matrices.Elements :=
  diagonal.comp (values (state K))

/-- An embedding does not change the matrix. -/
theorem toMatrices_map {I J : Interval} (f : Interval.Emb I J) (x) :
    toMatrices J (net.map f x) = toMatrices I x :=
  congrArg diagonal (values_map f (fun _ => rfl) x)

/-- Diagonal matrices commute. -/
theorem toMatrices_mul_comm {K L : Interval} (x : (net.alg K).Elements) (y : (net.alg L).Elements) :
    toMatrices K x * toMatrices L y = toMatrices L y * toMatrices K x := by
  show diagonal _ * diagonal _ = diagonal _ * diagonal _
  rw [← map_mul, mul_comm, map_mul]

/-- Diagonal matrices are symmetric. -/
theorem transposePower_toMatrices (b : Bool) (K : Interval) (x) :
    transposePower b (toMatrices K x) = toMatrices K x := by
  cases b
  · rfl
  · refine Subtype.ext ?_
    show op (mat (op _)).transpose = op _
    rw [mat_op]
    exact congrArg op (Matrix.diagonal_transpose _)

/-- The matrix is a normal function. -/
theorem isNormalMap_toMatrices (K : Interval) : IsNormalMap fun x =>
    ((toMatrices K x : matrices.Elements) : matrices.space →L[ℂ] matrices.space) :=
  isNormalMap_values (state K) ((allOperators Space).toStarSubalgebra.subtype.comp diagonal)

/-- Some function has the matrix `diag(1, 0)`. -/
theorem exists_toMatrices_eq (K : Interval) :
    ∃ x, toMatrices K x = ⟨first, mem_allOperators (H := Space) _⟩ := by
  obtain ⟨x, hx, -⟩ := exists_element
    (fun s : Index K => if s = state K 0 then (1 : ℂ) else 0) 1 fun s => by split <;> simp
  refine ⟨x, (congrArg diagonal (funext fun i => ?_) : _ = diagonal ![1, 0])⟩
  show entry x (state K i) = _
  rw [hx]
  fin_cases i <;> simp [state_ne]

/-- **The two actions extend to a double**: if two embeddings of an interval have no interior point
in common, then the actions of its functions on the standard form of the matrices from the left and
from the right extend to the larger interval. -/
theorem extendsToDouble_toMatrices {J D : Interval} {σ τ : Interval.Emb J D}
    (h : ∀ x y, point σ x ≠ point τ y) :
    net.ExtendsToDouble matrices (toMatrices J) σ τ := by
  obtain ⟨S⟩ := nonempty_standardForm_allOperators
  let L : (Fin 2 → ℂ) →⋆ₐ[ℂ] (S.space →L[ℂ] S.space) := S.rep.comp diagonal
  let R : (Fin 2 → ℂ) →⋆ₐ[ℂ] (S.space →L[ℂ] S.space) :=
    { toFun := fun d => (S.right (diagonal d)).unop
      map_one' := by rw [map_one, map_one, MulOpposite.unop_one]
      map_mul' := fun d e => by
        rw [mul_comm, map_mul, map_mul, MulOpposite.unop_mul]
      map_zero' := by rw [map_zero, map_zero, MulOpposite.unop_zero]
      map_add' := fun d e => by rw [map_add, map_add, MulOpposite.unop_add]
      commutes' := fun c => by
        rw [AlgHomClass.commutes, AlgHomClass.commutes]
        rfl
      map_star' := fun d => by rw [map_star, map_star, MulOpposite.unop_star] }
  have hc (d e) : R d * L e = L e * R d := ((S.mem_commutant _).2 ⟨_, rfl⟩ _ ⟨_, rfl⟩).symm
  have hL : ∑ i, L (Pi.single i 1) = 1 := by
    rw [← map_sum, Finset.univ_sum_single fun _ : Fin 2 => (1 : ℂ)]
    exact map_one L
  have hm (i k) (d e) : L (Pi.single i 1) * R d * (L (Pi.single k 1) * R e) =
      if i = k then L (Pi.single i 1) * R (d * e) else 0 := by
    rw [mul_assoc, ← mul_assoc (R d), hc, mul_assoc, ← mul_assoc, ← map_mul L, ← map_mul R]
    split_ifs with h
    · rw [h, ← Pi.single_mul, mul_one]
    · rw [show (Pi.single i 1 * Pi.single k 1 : Fin 2 → ℂ) = 0 from funext fun l => by
        by_cases hl : l = i <;> simp [Pi.single_apply, hl, h], map_zero, zero_mul]
  let Ψ : (Fin 2 × Fin 2 → ℂ) →⋆ₐ[ℂ] (S.space →L[ℂ] S.space) :=
    { toFun := fun d => ∑ i, L (Pi.single i 1) * R fun j => d (i, j)
      map_one' := by
        show ∑ i, L (Pi.single i 1) * R 1 = 1
        rw [← Finset.sum_mul, hL, map_one, mul_one]
      map_mul' := fun d e => by
        rw [Finset.sum_mul_sum]
        simp only [hm, Finset.sum_ite_eq, Finset.mem_univ, if_true]
        rfl
      map_zero' := by
        show ∑ i, L (Pi.single i 1) * R 0 = 0
        rw [← Finset.sum_mul, map_zero, mul_zero]
      map_add' := fun d e => by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => (congrArg _ (map_add R _ _)).trans (mul_add _ _ _)
      commutes' := fun c => by
        show ∑ i, L (Pi.single i 1) * R (algebraMap ℂ _ c) = _
        rw [← Finset.sum_mul, hL, AlgHomClass.commutes, one_mul]
      map_star' := fun d => by
        rw [star_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [star_mul, ← map_star, ← map_star, hc, ← Pi.single_star, star_one]
        rfl }
  let ω : Fin 2 × Fin 2 → Index D := fun k =>
    ({z | (z ∈ Set.range (point σ) ∧ k.1 = 1) ∨ (z ∈ Set.range (point τ) ∧ k.2 = 1)} :
      Set (Point D))
  have hσ (k) : preimage σ (ω k) = state J k.1 := Set.ext fun z => by
    have hz : point σ z ∉ Set.range (point τ) := fun ⟨y, hy⟩ => h z y hy.symm
    show (point σ z ∈ Set.range (point σ) ∧ _) ∨ (point σ z ∈ Set.range (point τ) ∧ _) ↔ k.1 = 1
    simp [hz]
  have hτ (k) : preimage τ (ω k) = state J k.2 := Set.ext fun z => by
    have hz : point τ z ∉ Set.range (point σ) := fun ⟨y, hy⟩ => h y z hy
    show (point τ z ∈ Set.range (point σ) ∧ _) ∨ (point τ z ∈ Set.range (point τ) ∧ _) ↔ k.2 = 1
    simp [hz]
  refine ⟨S, Ψ.comp (values ω), isNormalMap_values ω Ψ, fun x => ?_, fun x => ?_⟩
  · refine (congrArg Ψ (values_map σ hσ x)).trans ?_
    show ∑ i, L (Pi.single i 1) * R (fun _ => values (state J) x i) = L (values (state J) x)
    have hR (c : ℂ) : R (fun _ => c) = algebraMap ℂ _ c := AlgHomClass.commutes R c
    simp only [hR, ← Algebra.commutes, ← Algebra.smul_def, ← map_smul, ← map_sum]
    exact congrArg L (pi_eq_sum_univ' _).symm
  · refine (congrArg Ψ (values_map τ hτ x)).trans ?_
    show ∑ i, L (Pi.single i 1) * R (values (state J) x) = R (values (state J) x)
    rw [← Finset.sum_mul, hL, one_mul]

end ConformalNet.SubsetNet

end
