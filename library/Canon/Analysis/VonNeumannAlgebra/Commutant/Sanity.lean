/-
Tests for the commutant of a set of bounded operators.
-/
import Canon.Analysis.VonNeumannAlgebra.Commutant
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.LinearMap

/-!
# Tests for the commutant

Values: the commutant of all bounded operators is the scalars, the commutant of the scalars (and of
the empty set) is everything, and on `ℂ²` the commutant of the projection onto the first
coordinate is the set of diagonal operators. Non-example: the nilpotent matrix unit does not
commute with that projection. Properties: the commutant reverses inclusions, `S ⊆ S''`,
`S''' = S'`, the commutant is a norm-closed unital subalgebra, closed under adjoints when `S` is,
and a set lies in its own commutant exactly when its elements commute. Links: Mathlib's
`Set.centralizer` and the commutant of a von Neumann algebra.
-/

namespace ContinuousLinearMap

namespace CommutantSanity

open Matrix

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-! ### Links with Mathlib -/

/-- The commutant is Mathlib's centralizer in the monoid of bounded operators. -/
theorem commutant_eq_centralizer (S : Set (H →L[ℂ] H)) : commutant S = Set.centralizer S := by
  ext x
  exact forall₂_congr fun _ _ => eq_comm

/-- The commutant of a von Neumann algebra, as a set, is the commutant of its set of operators. -/
theorem coe_vonNeumannAlgebra_commutant [CompleteSpace H] (M : VonNeumannAlgebra H) :
    (M.commutant : Set (H →L[ℂ] H)) = commutant (M : Set (H →L[ℂ] H)) := by
  rw [VonNeumannAlgebra.coe_commutant, commutant_eq_centralizer]

/-- The double commutant of a von Neumann algebra is the algebra itself. -/
theorem commutant_commutant_vonNeumannAlgebra [CompleteSpace H] (M : VonNeumannAlgebra H) :
    commutant (commutant (M : Set (H →L[ℂ] H))) = M := by
  rw [commutant_eq_centralizer, commutant_eq_centralizer, VonNeumannAlgebra.centralizer_centralizer]

/-! ### Values -/

/-- Nothing is asked of an operator by the empty set. -/
theorem commutant_empty : commutant (∅ : Set (H →L[ℂ] H)) = Set.univ :=
  Set.eq_univ_of_forall fun _ _ hy => absurd hy (Set.notMem_empty _)

/-- Every operator commutes with the scalars. -/
theorem commutant_range_algebraMap :
    commutant (Set.range (algebraMap ℂ (H →L[ℂ] H))) = Set.univ := by
  refine Set.eq_univ_of_forall fun x y hy => ?_
  obtain ⟨c, rfl⟩ := hy
  exact (Algebra.commutes c x).symm

/-- Only the scalars commute with every bounded operator. -/
theorem commutant_univ :
    commutant (Set.univ : Set (H →L[ℂ] H)) = Set.range (algebraMap ℂ (H →L[ℂ] H)) := by
  ext x
  constructor
  · intro hx
    rcases subsingleton_or_nontrivial H with hH | hH
    · exact ⟨0, ContinuousLinearMap.ext fun v => Subsingleton.elim _ _⟩
    · obtain ⟨w, hw⟩ := exists_ne (0 : H)
      have hww : (inner ℂ w w : ℂ) ≠ 0 := inner_self_ne_zero.2 hw
      refine ⟨inner ℂ w (x w) / inner ℂ w w, ?_⟩
      ext v
      have h := DFunLike.congr_fun (hx (InnerProductSpace.rankOne ℂ v w) (Set.mem_univ _)) w
      simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
        InnerProductSpace.rankOne_apply, map_smul] at h
      rw [Algebra.algebraMap_eq_smul_one, _root_.smul_apply, one_apply_eq_self, div_eq_inv_mul,
        mul_smul, ← h,
        smul_smul, inv_mul_cancel₀ hww, one_smul]
  · rintro ⟨c, rfl⟩ y -
    exact Algebra.commutes c y

/-! ### The plane `ℂ²` -/

/-- On `ℂⁿ`, a matrix operator lies in the commutant of a set of matrix operators exactly when
the matrices commute. -/
theorem toEuclideanCLM_mem_commutant_image_iff {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (T : Set (Matrix n n ℂ)) :
    toEuclideanCLM (𝕜 := ℂ) A ∈ commutant (toEuclideanCLM (𝕜 := ℂ) '' T) ↔
      ∀ B ∈ T, A * B = B * A := by
  constructor
  · intro h B hB
    apply (toEuclideanCLM (n := n) (𝕜 := ℂ)).injective
    rw [map_mul, map_mul]
    exact h _ ⟨B, hB, rfl⟩
  · rintro h _ ⟨B, hB, rfl⟩
    rw [← map_mul, ← map_mul, h B hB]

/-- On `ℂ²`, the operators commuting with the projection onto the first coordinate are the
diagonal ones. -/
theorem toEuclideanCLM_mem_commutant_projection_iff (A : Matrix (Fin 2) (Fin 2) ℂ) :
    toEuclideanCLM (𝕜 := ℂ) A ∈ commutant {toEuclideanCLM (𝕜 := ℂ) !![1, 0; 0, 0]} ↔
      A 0 1 = 0 ∧ A 1 0 = 0 := by
  rw [← Set.image_singleton, toEuclideanCLM_mem_commutant_image_iff]
  simp only [Set.mem_singleton_iff, forall_eq]
  constructor
  · intro h
    have h01 := congrFun (congrFun h 0) 1
    have h10 := congrFun (congrFun h 1) 0
    simp [Matrix.mul_apply, Fin.sum_univ_two] at h01 h10
    exact ⟨h01.symm, h10⟩
  · rintro ⟨h01, h10⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, h01, h10]

/-- The diagonal operator with entries `2` and `3` commutes with the projection onto the first
coordinate of `ℂ²`. -/
theorem diagonal_mem_commutant_projection :
    toEuclideanCLM (𝕜 := ℂ) !![2, 0; 0, 3] ∈
      commutant {toEuclideanCLM (𝕜 := ℂ) (n := Fin 2) !![1, 0; 0, 0]} := by
  rw [toEuclideanCLM_mem_commutant_projection_iff]
  simp

/-- The nilpotent matrix unit does not commute with the projection onto the first coordinate of
`ℂ²`. -/
theorem nilpotent_notMem_commutant_projection :
    toEuclideanCLM (𝕜 := ℂ) !![0, 1; 0, 0] ∉
      commutant {toEuclideanCLM (𝕜 := ℂ) (n := Fin 2) !![1, 0; 0, 0]} := by
  rw [toEuclideanCLM_mem_commutant_projection_iff]
  simp

/-- An invertible operator on `ℂ²` that is not a scalar does not commute with every operator. -/
theorem diagonal_notMem_commutant_univ :
    toEuclideanCLM (𝕜 := ℂ) (n := Fin 2) !![1, 0; 0, 2] ∉
      commutant (Set.univ : Set (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))) := by
  intro h
  have h' := h (toEuclideanCLM (𝕜 := ℂ) (n := Fin 2) !![0, 1; 0, 0]) (Set.mem_univ _)
  rw [← map_mul (toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)),
    ← map_mul (toEuclideanCLM (n := Fin 2) (𝕜 := ℂ))] at h'
  have h01 := congrFun (congrFun ((toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)).injective h') 0) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h01

/-- The nilpotent matrix unit on `ℂ²` lies in its own commutant, although it does not commute
with its adjoint. -/
theorem nilpotent_mem_commutant_self :
    toEuclideanCLM (𝕜 := ℂ) !![0, 1; 0, 0] ∈
      commutant {toEuclideanCLM (𝕜 := ℂ) (n := Fin 2) !![0, 1; 0, 0]} := by
  intro y hy
  rw [Set.mem_singleton_iff.1 hy]

/-- The identity of `ℂ²` commutes with the nilpotent matrix unit. -/
theorem one_mem_commutant_nilpotent :
    (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) ∈
      commutant {toEuclideanCLM (𝕜 := ℂ) (n := Fin 2) !![0, 1; 0, 0]} := by
  intro _ _
  rw [one_mul, mul_one]

/-! ### Properties -/

/-- The commutant reverses inclusions. -/
theorem commutant_subset_commutant {S T : Set (H →L[ℂ] H)} (h : S ⊆ T) :
    commutant T ⊆ commutant S :=
  fun _ hx y hy => hx y (h hy)

/-- Every set lies in its double commutant. -/
theorem subset_commutant_commutant (S : Set (H →L[ℂ] H)) : S ⊆ commutant (commutant S) :=
  fun _ hx _ hy => (hy _ hx).symm

/-- The triple commutant is the commutant. -/
theorem commutant_commutant_commutant (S : Set (H →L[ℂ] H)) :
    commutant (commutant (commutant S)) = commutant S :=
  Set.Subset.antisymm (commutant_subset_commutant (subset_commutant_commutant S))
    (subset_commutant_commutant (commutant S))

/-- The commutant of a union is the intersection of the commutants. -/
theorem commutant_union (S T : Set (H →L[ℂ] H)) :
    commutant (S ∪ T) = commutant S ∩ commutant T := by
  ext x
  exact ⟨fun h => ⟨fun y hy => h y (Or.inl hy), fun y hy => h y (Or.inr hy)⟩,
    fun h y hy => hy.elim (h.1 y) (h.2 y)⟩

/-- A set lies in its own commutant exactly when any two of its elements commute. -/
theorem subset_commutant_self_iff (S : Set (H →L[ℂ] H)) :
    S ⊆ commutant S ↔ ∀ x ∈ S, ∀ y ∈ S, x * y = y * x :=
  Iff.rfl

/-- The identity operator lies in every commutant. -/
theorem one_mem_commutant (S : Set (H →L[ℂ] H)) : (1 : H →L[ℂ] H) ∈ commutant S := by
  intro y _
  rw [one_mul, mul_one]

/-- Scalar operators lie in every commutant. -/
theorem algebraMap_mem_commutant (S : Set (H →L[ℂ] H)) (c : ℂ) :
    algebraMap ℂ (H →L[ℂ] H) c ∈ commutant S :=
  fun y _ => Algebra.commutes c y

/-- A commutant is closed under sums. -/
theorem add_mem_commutant {S : Set (H →L[ℂ] H)} {x z : H →L[ℂ] H} (hx : x ∈ commutant S)
    (hz : z ∈ commutant S) : x + z ∈ commutant S := by
  intro y hy
  rw [add_mul, mul_add, hx y hy, hz y hy]

/-- A commutant is closed under products. -/
theorem mul_mem_commutant {S : Set (H →L[ℂ] H)} {x z : H →L[ℂ] H} (hx : x ∈ commutant S)
    (hz : z ∈ commutant S) : x * z ∈ commutant S := by
  intro y hy
  rw [mul_assoc, hz y hy, ← mul_assoc, hx y hy, mul_assoc]

/-- A commutant is closed under scalar multiples. -/
theorem smul_mem_commutant {S : Set (H →L[ℂ] H)} (c : ℂ) {x : H →L[ℂ] H}
    (hx : x ∈ commutant S) : c • x ∈ commutant S := by
  intro y hy
  rw [smul_mul_assoc, mul_smul_comm, hx y hy]

/-- The commutant of a set closed under adjoints is closed under adjoints. -/
theorem star_mem_commutant [CompleteSpace H] {S : Set (H →L[ℂ] H)} (hS : ∀ y ∈ S, star y ∈ S) {x : H →L[ℂ] H}
    (hx : x ∈ commutant S) : star x ∈ commutant S := by
  intro y hy
  have h := congrArg star (hx (star y) (hS y hy))
  rw [star_mul, star_mul, star_star] at h
  exact h.symm

/-- A commutant is closed in the norm topology. -/
theorem isClosed_commutant (S : Set (H →L[ℂ] H)) : IsClosed (commutant S) := by
  have h : commutant S = ⋂ y ∈ S, {x : H →L[ℂ] H | x * y = y * x} := by
    ext x
    simp [commutant]
  rw [h]
  exact isClosed_biInter fun y _ =>
    isClosed_eq (continuous_id.mul continuous_const) (continuous_const.mul continuous_id)

end CommutantSanity

end ContinuousLinearMap
