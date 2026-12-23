import Canon.Cluster.FeedXVariety
import Canon.Cluster.SeedTorusMutation
import Canon.Cluster.XMutation
import Canon.Lemmas.Poisson.RationalPlane
import Canon.RingTheory.Poisson.DeformationQuantization
import Canon.Skein.Cluster.Ensemble.Seed
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for the cluster `X`-mutation of coordinates

The new coordinate at `k` is the inverse of the old one; for `i ≠ k` the new coordinate is
`X_i (1 + X_k⁻¹) ^ (-ε_ik)` when `ε_ik > 0`, `X_i (1 + X_k) ^ (-ε_ik)` when `ε_ik < 0`, and `X_i`
when `ε_ik = 0`.  Values are computed for the matrices of types `A₂` and `B₂` and for a matrix
of size three.

The mutation is a rational automorphism: mutating twice in the direction `k`, the second time
for a matrix with the opposite column `k`, such as the mutated matrix, gives the coordinates
back.  Mutations can be iterated: five alternating mutations for the matrix of type `A₂` and
its mutated matrices exchange the two coordinates.

For a Poisson bracket on the field with `{X_i, X_j} = ε_ij X_i X_j` and `ε` skew-symmetric, the
new coordinates satisfy `{X_i', X_j'} = ε_ij' X_i' X_j'`, where `ε'` is the matrix obtained from
`ε` by matrix mutation in the direction `k`.

The mutation in the direction `k` of a field of rational functions with coordinates and a
Poisson bracket is unique, and it exists when the index set is finite.  The new coordinates are
again coordinates, and the identity is not a mutation.  In characteristic zero the matrix of a
mutation is skew-symmetric, the new coordinates have the brackets of the mutated matrix, and the
mutation of the new coordinates in the direction `k` is the inverse automorphism.  On the plane
with `{X₀, X₁} = X₀ X₁` the mutation in the direction `0` sends `X₀` to `X₀⁻¹` and `X₁` to
`X₁ (1 + X₀)`; there is none for the zero matrix nor, over the rational numbers, for the
opposite matrix.

The mutation agrees with the mutations of the feed `X`-tori and of the seed `X`-tori on
coordinates.
-/

namespace Cluster.XMutationSanity

open RationalFeed.ClusterTransformation (mutationMatrix)

section Values

variable {I : Type*} [DecidableEq I] {K : Type*} [Field K]

/-- The new coordinate at `k` is the inverse of the old one. -/
theorem xMutation_self (ε : Matrix I I ℤ) (k : I) (x : I → K) :
    xMutationValue ε k x k = (x k)⁻¹ := by
  simp [xMutationValue]

/-- For `i ≠ k` with `ε i k > 0` the new coordinate is `x i * (1 + (x k)⁻¹) ^ (-ε i k)`. -/
theorem xMutation_of_pos (ε : Matrix I I ℤ) {k i : I} (x : I → K) (hik : i ≠ k)
    (h : 0 < ε i k) : xMutationValue ε k x i = x i * (1 + (x k)⁻¹) ^ (-ε i k) := by
  simp [xMutationValue, hik, Int.sign_eq_one_of_pos h]

/-- For `i ≠ k` with `ε i k > 0` and `x k ≠ 0` the new coordinate is
`x i * x k ^ ε i k * (1 + x k) ^ (-ε i k)`. -/
theorem xMutation_of_pos' (ε : Matrix I I ℤ) {k i : I} (x : I → K) (hik : i ≠ k)
    (h : 0 < ε i k) (hk : x k ≠ 0) :
    xMutationValue ε k x i = x i * x k ^ ε i k * (1 + x k) ^ (-ε i k) := by
  rw [xMutation_of_pos ε x hik h]
  have h1 : 1 + (x k)⁻¹ = (1 + x k) * (x k)⁻¹ := by
    field_simp
    ring
  rw [h1, mul_zpow, inv_zpow', neg_neg]
  ring

/-- For `i ≠ k` with `ε i k < 0` the new coordinate is `x i * (1 + x k) ^ (-ε i k)`. -/
theorem xMutation_of_neg (ε : Matrix I I ℤ) {k i : I} (x : I → K) (hik : i ≠ k)
    (h : ε i k < 0) : xMutationValue ε k x i = x i * (1 + x k) ^ (-ε i k) := by
  simp [xMutationValue, hik, Int.sign_eq_neg_one_of_neg h]

/-- For `i ≠ k` with `ε i k = 0` the coordinate is kept. -/
theorem xMutation_of_eq_zero (ε : Matrix I I ℤ) {k i : I} (x : I → K) (hik : i ≠ k)
    (h : ε i k = 0) : xMutationValue ε k x i = x i := by
  simp [xMutationValue, hik, h]

/-- Type `A₂`, direction `0`: the point `(2, 3)` goes to `(1 / 2, 9)`. -/
theorem xMutation_typeA2_zero :
    xMutationValue !![0, 1; -1, 0] 0 ![(2 : ℚ), 3] = ![1 / 2, 9] := by
  funext i
  fin_cases i <;> norm_num [xMutationValue]

/-- Type `A₂`, direction `1`: the point `(2, 3)` goes to `(3 / 2, 1 / 3)`. -/
theorem xMutation_typeA2_one :
    xMutationValue !![0, 1; -1, 0] 1 ![(2 : ℚ), 3] = ![3 / 2, 1 / 3] := by
  funext i
  fin_cases i <;> norm_num [xMutationValue]

/-- Type `B₂`, direction `1`: the point `(2, 3)` goes to `(9 / 8, 1 / 3)`. -/
theorem xMutation_typeB2_one :
    xMutationValue !![0, 2; -1, 0] 1 ![(2 : ℚ), 3] = ![9 / 8, 1 / 3] := by
  funext i
  fin_cases i <;> norm_num [xMutationValue, show Int.sign 2 = 1 from rfl]

/-- A matrix of size three, direction `0`: the point `(2, 3, 5)` goes to `(1 / 2, 9, 10 / 3)`. -/
theorem xMutation_three :
    xMutationValue !![0, 1, -1; -1, 0, 1; 1, -1, 0] 0 ![(2 : ℚ), 3, 5] = ![1 / 2, 9, 10 / 3] := by
  funext i
  fin_cases i <;> norm_num [xMutationValue]

end Values

section Automorphism

variable {I : Type*} [DecidableEq I] {K : Type*} [Field K]

/-- Mutating twice in the direction `k`, the second time for a matrix whose column `k` is the
opposite of that of the first, gives the coordinates back where `x k` and `1 + x k` are not
zero: the mutation is invertible as a rational map. -/
theorem xMutation_xMutation (ε ε' : Matrix I I ℤ) (k : I) (h : ∀ i, ε' i k = -ε i k)
    (x : I → K) (hk : x k ≠ 0) (hk1 : 1 + x k ≠ 0) :
    xMutationValue ε' k (xMutationValue ε k x) = x := by
  funext i
  by_cases hik : i = k
  · subst hik
    simp [xMutationValue]
  · have hinv : 1 + (x k)⁻¹ ≠ 0 := by
      have h1 : 1 + (x k)⁻¹ = (1 + x k) * (x k)⁻¹ := by
        field_simp
        ring
      rw [h1]
      exact mul_ne_zero hk1 (inv_ne_zero hk)
    simp only [xMutationValue, if_neg hik, if_true, h i, Int.sign_neg, neg_neg, inv_zpow', neg_neg]
    rcases lt_trichotomy (ε i k) 0 with hneg | hzero | hpos
    · rw [Int.sign_eq_neg_one_of_neg hneg, neg_neg, zpow_one, mul_assoc,
        ← zpow_add₀ hk1, neg_add_cancel, zpow_zero, mul_one]
    · simp [hzero]
    · rw [Int.sign_eq_one_of_pos hpos, zpow_neg_one, mul_assoc, ← zpow_add₀ hinv,
        neg_add_cancel, zpow_zero, mul_one]

/-- The inverse of the mutation in the direction `k` is the mutation in the direction `k` for
the mutated matrix. -/
theorem xMutation_mutationMatrix_xMutation (ε : Matrix I I ℤ) (k : I) (x : I → K)
    (hk : x k ≠ 0) (hk1 : 1 + x k ≠ 0) :
    xMutationValue (mutationMatrix ε k) k (xMutationValue ε k x) = x :=
  xMutation_xMutation ε _ k (fun i => by simp [mutationMatrix]) x hk hk1

/-- The matrix of type `A₂` changes sign under matrix mutation in the direction `0`. -/
theorem mutationMatrix_typeA2_zero :
    mutationMatrix !![0, 1; -1, 0] 0 = !![0, -1; 1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mutationMatrix]

/-- The opposite of the matrix of type `A₂` changes sign under matrix mutation in the
direction `1`. -/
theorem mutationMatrix_neg_typeA2_one :
    mutationMatrix !![0, -1; 1, 0] 1 = !![0, 1; -1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mutationMatrix]

/-- Mutations are iterated: five mutations in the directions `0, 1, 0, 1, 0`, beginning with the
matrix of type `A₂`, each for the mutated matrix of the one before, exchange the two coordinates
of the point `(2, 3)`. -/
theorem xMutation_pentagon :
    xMutationValue !![0, 1; -1, 0] 0 (xMutationValue !![0, -1; 1, 0] 1
      (xMutationValue !![0, 1; -1, 0] 0 (xMutationValue !![0, -1; 1, 0] 1
        (xMutationValue !![0, 1; -1, 0] 0 ![(2 : ℚ), 3])))) = ![3, 2] := by
  funext i
  fin_cases i <;> norm_num [xMutationValue]

end Automorphism

section Bracket

variable {F : Type*} [CommRing F] {K : Type*} [Field K] [Algebra F K]

/-- A Poisson bracket is skew-symmetric. -/
theorem bracket_skew (P : PoissonAlgebra F K) (a b : K) : P.bracket a b = -P.bracket b a := by
  have h := P.bracket_self (a + b)
  simp only [map_add, LinearMap.add_apply, P.bracket_self, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_right h

/-- The bracket with a fixed element, as a derivation. -/
def bracketDerivation (P : PoissonAlgebra F K) (a : K) : Derivation F K K :=
  Derivation.mk' (P.bracket a) fun b c => by
    rw [P.leibniz, smul_eq_mul, smul_eq_mul]
    ring

/-- The value of a derivation on the factor `(1 + u ^ (-sgn e)) ^ (-e)` of the mutation. -/
theorem derivation_factor (D : Derivation F K K) {u : K} (hu : u ≠ 0) (hu1 : 1 + u ≠ 0)
    (e : ℤ) :
    D ((1 + u ^ (-Int.sign e)) ^ (-e)) =
      (1 + u ^ (-Int.sign e)) ^ (-e) *
        (((e.toNat : K) + ((-e).toNat : K) * u) / (1 + u)) * u⁻¹ * D u := by
  rcases lt_trichotomy e 0 with h | h | h
  · have h1 : D (1 + u) = D u := by rw [map_add, Derivation.map_one_eq_zero, zero_add]
    have h2 : (((-e).toNat : ℤ) : K) = ((-e : ℤ) : K) := by
      rw [Int.toNat_of_nonneg (by omega)]
    have h3 : e.toNat = 0 := Int.toNat_eq_zero.2 h.le
    rw [Int.sign_eq_neg_one_of_neg h, neg_neg, zpow_one, Derivation.leibniz_zpow, h1,
      zpow_sub_one₀ hu1, h3, ← Int.cast_natCast (-e).toNat, h2]
    simp only [smul_eq_mul, zsmul_eq_mul, Nat.cast_zero, zero_add]
    field_simp
  · subst h
    simp
  · have h0 : 1 + u⁻¹ = (1 + u) * u⁻¹ := by
      field_simp
      ring
    have hne : 1 + u⁻¹ ≠ 0 := by
      rw [h0]
      exact mul_ne_zero hu1 (inv_ne_zero hu)
    have h1 : D (1 + u⁻¹) = -u⁻¹ ^ 2 * D u := by
      rw [map_add, Derivation.map_one_eq_zero, zero_add, Derivation.leibniz_inv, smul_eq_mul]
    have h2 : ((e.toNat : ℤ) : K) = (e : K) := by
      rw [Int.toNat_of_nonneg h.le]
    have h3 : (-e).toNat = 0 := Int.toNat_eq_zero.2 (by omega)
    have h4 : (1 + u⁻¹)⁻¹ = u * (1 + u)⁻¹ := by
      rw [h0, mul_inv, inv_inv, mul_comm]
    rw [Int.sign_eq_one_of_pos h, zpow_neg_one, Derivation.leibniz_zpow, h1,
      zpow_sub_one₀ hne, h4, h3, ← Int.cast_natCast e.toNat, h2]
    generalize (1 + u⁻¹) ^ (-e) = w
    simp only [smul_eq_mul, zsmul_eq_mul, Nat.cast_zero, zero_mul, add_zero, Int.cast_neg]
    field_simp

/-- The integer of the matrix mutation, by positive and negative parts. -/
theorem abs_mul_add_mul_abs_div_two (a b : ℤ) :
    (|a| * b + a * |b|) / 2 =
      (a.toNat : ℤ) * (b.toNat : ℤ) - ((-a).toNat : ℤ) * ((-b).toNat : ℤ) := by
  rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
  · rw [abs_of_nonneg ha, abs_of_nonneg hb, Int.toNat_of_nonneg ha, Int.toNat_of_nonneg hb,
      Int.toNat_eq_zero.2 (neg_nonpos.2 ha), ← two_mul, Int.mul_ediv_cancel_left _ two_ne_zero]
    simp
  · rw [abs_of_nonneg ha, abs_of_nonpos hb, Int.toNat_eq_zero.2 hb,
      Int.toNat_eq_zero.2 (neg_nonpos.2 ha)]
    simp
  · rw [abs_of_nonpos ha, abs_of_nonneg hb, Int.toNat_eq_zero.2 ha,
      Int.toNat_eq_zero.2 (neg_nonpos.2 hb)]
    simp
  · rw [abs_of_nonpos ha, abs_of_nonpos hb, Int.toNat_eq_zero.2 ha,
      Int.toNat_of_nonneg (neg_nonneg.2 ha), Int.toNat_of_nonneg (neg_nonneg.2 hb)]
    have h0 : -a * b + a * -b = 2 * -(a * b) := by ring
    rw [h0, Int.mul_ediv_cancel_left _ two_ne_zero]
    simp

/-- The bracket of an element with the factor `(1 + u ^ (-sgn e)) ^ (-e)` of the mutation. -/
theorem bracket_factor (P : PoissonAlgebra F K) (a : K) {u : K} (hu : u ≠ 0) (hu1 : 1 + u ≠ 0)
    (e : ℤ) :
    P.bracket a ((1 + u ^ (-Int.sign e)) ^ (-e)) =
      (1 + u ^ (-Int.sign e)) ^ (-e) *
        (((e.toNat : K) + ((-e).toNat : K) * u) / (1 + u)) * u⁻¹ * P.bracket a u :=
  derivation_factor (bracketDerivation P a) hu hu1 e

/-- The bracket of a factor of the mutation with an element. -/
theorem bracket_factor_left (P : PoissonAlgebra F K) (a : K) {u : K} (hu : u ≠ 0)
    (hu1 : 1 + u ≠ 0) (e : ℤ) :
    P.bracket ((1 + u ^ (-Int.sign e)) ^ (-e)) a =
      -((1 + u ^ (-Int.sign e)) ^ (-e) *
        (((e.toNat : K) + ((-e).toNat : K) * u) / (1 + u)) * u⁻¹ * P.bracket a u) := by
  rw [bracket_skew, bracket_factor P a hu hu1]

/-- The Leibniz rule in the first argument. -/
theorem bracket_mul_left (P : PoissonAlgebra F K) (a b c : K) :
    P.bracket (a * b) c = P.bracket a c * b + a * P.bracket b c := by
  rw [bracket_skew, P.leibniz, bracket_skew P c a, bracket_skew P c b]
  ring

/-- The bracket with an inverse. -/
theorem bracket_inv (P : PoissonAlgebra F K) (a u : K) :
    P.bracket a u⁻¹ = -u⁻¹ ^ 2 * P.bracket a u :=
  (bracketDerivation P a).leibniz_inv u

/-- The brackets of the new coordinates keep their form, for the mutated matrix: if
`{X_i, X_j} = ε_ij X_i X_j` for a skew-symmetric integer matrix `ε`, then
`{X_i', X_j'} = ε_ij' X_i' X_j'` for the new coordinates `X_i' = μ_k^* X_i`, where `ε'` is
obtained from `ε` by matrix mutation in the direction `k`: `ε_ij' = -ε_ij` if `i = k` or
`j = k`, and `ε_ij' = ε_ij + (|ε_ik| ε_kj + ε_ik |ε_kj|) / 2` otherwise. -/
theorem bracket_xMutation {I : Type*} [DecidableEq I] (P : PoissonAlgebra F K)
    (ε : Matrix I I ℤ) (hε : ∀ i j, ε j i = -ε i j) (x : I → K)
    (hx : ∀ i j, P.bracket (x i) (x j) = (ε i j : K) * (x i * x j)) (k : I) (hk : x k ≠ 0)
    (hk1 : 1 + x k ≠ 0) (i j : I) :
    P.bracket (xMutationValue ε k x i) (xMutationValue ε k x j) =
      (mutationMatrix ε k i j : K) * (xMutationValue ε k x i * xMutationValue ε k x j) := by
  have hkk : ε k k = 0 := by
    have h := hε k k
    omega
  by_cases hi : i = k <;> by_cases hj : j = k
  · subst hi
    subst hj
    simp [xMutationValue, mutationMatrix, P.bracket_self, hkk]
  · subst hi
    have hm : mutationMatrix ε i i j = -ε i j := by simp [mutationMatrix]
    simp only [xMutationValue, if_neg hj, if_true, hm]
    rw [bracket_skew, bracket_mul_left, bracket_inv, bracket_inv, hx j i,
      bracket_factor_left P (x i) hk hk1, P.bracket_self, hε i j]
    push_cast
    field_simp
    ring
  · subst hj
    have hm : mutationMatrix ε j i j = -ε i j := by simp [mutationMatrix]
    simp only [xMutationValue, if_neg hi, if_true, hm]
    rw [bracket_mul_left, bracket_inv, bracket_inv, hx i j,
      bracket_factor_left P (x j) hk hk1, P.bracket_self]
    push_cast
    field_simp
    ring
  · have hm : mutationMatrix ε k i j =
        ε i j + (((ε i k).toNat : ℤ) * ((ε k j).toNat : ℤ) -
          ((-ε i k).toNat : ℤ) * ((-ε k j).toNat : ℤ)) := by
      simp only [mutationMatrix, Matrix.of_apply]
      rw [if_neg (by tauto), abs_mul_add_mul_abs_div_two]
    have hik : (ε i k : K) = ((ε i k).toNat : K) - ((-ε i k).toNat : K) := by
      have h := Int.toNat_sub_toNat_neg (ε i k)
      exact_mod_cast congrArg (Int.cast : ℤ → K) h.symm
    have hkj : (ε k j : K) = ((ε k j).toNat : K) - ((-ε k j).toNat : K) := by
      have h := Int.toNat_sub_toNat_neg (ε k j)
      exact_mod_cast congrArg (Int.cast : ℤ → K) h.symm
    simp only [xMutationValue, if_neg hi, if_neg hj, hm]
    rw [bracket_mul_left, P.leibniz, P.leibniz, hx i j, bracket_factor P (x i) hk hk1,
      bracket_factor_left P (x j) hk hk1, bracket_factor_left P _ hk hk1,
      bracket_factor_left P (x k) hk hk1, P.bracket_self, hx i k, hx j k]
    generalize (1 + x k ^ (-Int.sign (ε i k))) ^ (-ε i k) = wi
    generalize (1 + x k ^ (-Int.sign (ε j k))) ^ (-ε j k) = wj
    rw [hε k j, neg_neg]
    push_cast
    rw [hik, hkj]
    generalize ((ε i k).toNat : K) = a
    generalize ((-ε i k).toNat : K) = a'
    generalize ((ε k j).toNat : K) = b
    generalize ((-ε k j).toNat : K) = b'
    field_simp
    ring

end Bracket

section Mutation

variable {F K : Type*} [Field F] [Field K] [Algebra F K] {I : Type*} [DecidableEq I]
  {P : PoissonAlgebra F K} {ε : Matrix I I ℤ} {x : I → K} {k : I} {μ ν : K ≃ₐ[F] K}

/-- The mutated functions lie in every subfield that contains the coordinates. -/
theorem xMutation_mem (L : IntermediateField F K) (ε : Matrix I I ℤ) (k : I) {y : I → K}
    (hy : ∀ j, y j ∈ L) (i : I) : xMutationValue ε k y i ∈ L := by
  unfold xMutationValue
  split_ifs
  · exact L.inv_mem (hy k)
  · exact L.mul_mem (hy i) (zpow_mem (L.add_mem L.one_mem (zpow_mem (hy k) _)) _)

/-- The mutated functions of a family that generates the field generate the field. -/
theorem adjoin_range_xMutation (ε : Matrix I I ℤ) (k : I) {x : I → K} (hk : x k ≠ 0)
    (hk1 : 1 + x k ≠ 0) (hxt : IntermediateField.adjoin F (Set.range x) = ⊤) :
    IntermediateField.adjoin F (Set.range (xMutationValue ε k x)) = ⊤ := by
  rw [eq_top_iff, ← hxt, IntermediateField.adjoin_le_iff]
  rintro _ ⟨i, rfl⟩
  have h := congrFun (xMutation_xMutation ε (-ε) k (fun _ => rfl) x hk hk1) i
  rw [← h]
  exact xMutation_mem _ (-ε) k
    (fun j => IntermediateField.subset_adjoin F _ (Set.mem_range_self j)) i

variable [CharZero F]

/-- The mutation in a direction is unique: an automorphism is determined by its values on the
coordinates. -/
theorem isXMutation_unique (hμ : IsXMutation P ε x k μ) (hν : IsXMutation P ε x k ν) : μ = ν :=
  IntermediateField.algEquiv_ext_of_adjoin_eq_top hμ.adjoin_eq_top fun i =>
    (hμ.apply_eq i).trans (hν.apply_eq i).symm

/-- The mutation exists: for coordinates indexed by a finite set whose brackets are quadratic
with the coefficients `ε`, there is an automorphism that sends them to their mutations. -/
theorem exists_isXMutation [Finite I] (P : PoissonAlgebra F K) (ε : Matrix I I ℤ) {x : I → K}
    (k : I) (hx : AlgebraicIndependent F x)
    (hxt : IntermediateField.adjoin F (Set.range x) = ⊤)
    (hb : ∀ i j, P.bracket (x i) (x j) = (ε i j : K) * (x i * x j)) :
    ∃ μ : K ≃ₐ[F] K, IsXMutation P ε x k μ := by
  have hyt := adjoin_range_xMutation ε k (hx.ne_zero k) (hx.one_add_ne_zero k) hxt
  have hy := hx.of_adjoin_eq_top hxt hyt
  exact ⟨hx.coordAut hxt hy hyt, hx, hxt, hb, fun i => hx.coordAut_apply hxt hy hyt i⟩

/-- The mutation in the direction `k` inverts the coordinate `X_k`. -/
theorem isXMutation_apply_self (h : IsXMutation P ε x k μ) : μ (x k) = (x k)⁻¹ := by
  rw [h.apply_eq, xMutation_self]

/-- The mutation in the direction `k` moves the coordinate `X_k`. -/
theorem isXMutation_apply_ne (h : IsXMutation P ε x k μ) : μ (x k) ≠ x k := by
  rw [isXMutation_apply_self h]
  intro h1
  have hk := h.algebraicIndependent.ne_zero k
  have h2 : (x k - 1) * (1 + x k) = 0 := by
    have h3 : x k * x k = 1 := by
      nth_rewrite 1 [← h1]
      exact inv_mul_cancel₀ hk
    linear_combination h3
  rcases mul_eq_zero.1 h2 with h3 | h3
  · exact h.algebraicIndependent.ne_one k (sub_eq_zero.1 h3)
  · exact h.algebraicIndependent.one_add_ne_zero k h3

/-- The identity is not a mutation. -/
theorem not_isXMutation_refl : ¬ IsXMutation P ε x k AlgEquiv.refl := fun h =>
  isXMutation_apply_ne h rfl

/-- Distinct indices give distinct coordinates. -/
theorem isXMutation_injective (h : IsXMutation P ε x k μ) : Function.Injective x :=
  h.algebraicIndependent.injective

/-- In characteristic zero the quadratic brackets force the matrix to be skew-symmetric. -/
theorem skew_of_bracket_eq (hx : AlgebraicIndependent F x)
    (hb : ∀ i j, P.bracket (x i) (x j) = (ε i j : K) * (x i * x j)) (i j : I) :
    ε j i = -ε i j := by
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  have h1 := hb j i
  rw [bracket_skew, hb i j] at h1
  have h2 : ((ε j i : K) + (ε i j : K)) * (x i * x j) = 0 := by linear_combination -h1
  have h3 : (ε j i : K) + (ε i j : K) = 0 :=
    (mul_eq_zero.1 h2).resolve_right (mul_ne_zero (hx.ne_zero i) (hx.ne_zero j))
  have h4 : ε j i + ε i j = 0 := by exact_mod_cast h3
  omega

/-- The matrix of a mutation is skew-symmetric. -/
theorem isXMutation_skew (h : IsXMutation P ε x k μ) (i j : I) : ε j i = -ε i j :=
  skew_of_bracket_eq h.algebraicIndependent h.bracket_eq i j

/-- The new coordinates `X_i' = μ X_i` are again a system of coordinates. -/
theorem isXMutation_coordinates (h : IsXMutation P ε x k μ) :
    AlgebraicIndependent F (fun i => μ (x i)) ∧
      IntermediateField.adjoin F (Set.range fun i => μ (x i)) = ⊤ := by
  refine ⟨h.algebraicIndependent.map' (f := (μ : K →ₐ[F] K)) μ.injective, ?_⟩
  have hfun : (fun i => μ (x i)) = xMutationValue ε k x := funext h.apply_eq
  rw [hfun]
  exact adjoin_range_xMutation ε k (h.algebraicIndependent.ne_zero k)
    (h.algebraicIndependent.one_add_ne_zero k) h.adjoin_eq_top

/-- The brackets of the new coordinates `X_i' = μ X_i` are quadratic, with the coefficients of
the matrix obtained from `ε` by matrix mutation in the direction `k`. -/
theorem isXMutation_bracket (h : IsXMutation P ε x k μ) (i j : I) :
    P.bracket (μ (x i)) (μ (x j)) = (mutationMatrix ε k i j : K) * (μ (x i) * μ (x j)) := by
  rw [h.apply_eq, h.apply_eq]
  exact bracket_xMutation P ε (fun i j => isXMutation_skew h i j) x h.bracket_eq k
    (h.algebraicIndependent.ne_zero k) (h.algebraicIndependent.one_add_ne_zero k) i j

/-- Mutations can be iterated: for the new coordinates and the mutated matrix, the mutation in
the direction `k` is the inverse automorphism, so mutating twice in one direction gives the
coordinates back. -/
theorem isXMutation_symm (h : IsXMutation P ε x k μ) :
    IsXMutation P (mutationMatrix ε k) (fun i => μ (x i)) k μ.symm := by
  obtain ⟨hind, hgen⟩ := isXMutation_coordinates h
  refine ⟨hind, hgen, fun i j => isXMutation_bracket h i j,
    fun i => ?_⟩
  have hfun : (fun i => μ (x i)) = xMutationValue ε k x := funext h.apply_eq
  rw [AlgEquiv.symm_apply_apply, hfun,
    xMutation_mutationMatrix_xMutation ε k x (h.algebraicIndependent.ne_zero k)
      (h.algebraicIndependent.one_add_ne_zero k)]

/-- For `i ≠ k` with `ε_ik > 0` the mutation in the direction `k` sends `X_i` to
`X_i (1 + X_k⁻¹) ^ (-ε_ik)`. -/
theorem isXMutation_apply_of_pos (h : IsXMutation P ε x k μ) {i : I} (hik : i ≠ k)
    (hpos : 0 < ε i k) : μ (x i) = x i * (1 + (x k)⁻¹) ^ (-ε i k) := by
  rw [h.apply_eq, xMutation_of_pos ε x hik hpos]

/-- For `i ≠ k` with `ε_ik < 0` the mutation in the direction `k` sends `X_i` to
`X_i (1 + X_k) ^ (-ε_ik)`. -/
theorem isXMutation_apply_of_neg (h : IsXMutation P ε x k μ) {i : I} (hik : i ≠ k)
    (hneg : ε i k < 0) : μ (x i) = x i * (1 + x k) ^ (-ε i k) := by
  rw [h.apply_eq, xMutation_of_neg ε x hik hneg]

/-- For `i ≠ k` with `ε_ik = 0` the mutation in the direction `k` fixes `X_i`. -/
theorem isXMutation_apply_of_eq_zero (h : IsXMutation P ε x k μ) {i : I} (hik : i ≠ k)
    (h0 : ε i k = 0) : μ (x i) = x i := by
  rw [h.apply_eq, xMutation_of_eq_zero ε x hik h0]

end Mutation

section Plane

open RationalPlane

variable (F : Type*) [Field F] [CharZero F]

/-- On the plane with the bracket `{X₀, X₁} = X₀ X₁` the mutation in the direction `0` exists;
it sends `X₀` to `X₀⁻¹` and `X₁` to `X₁ (1 + X₀)`. -/
theorem exists_isXMutation_plane :
    ∃ μ : FunctionField F ≃ₐ[F] FunctionField F,
      IsXMutation (poisson F) !![0, 1; -1, 0] (coord F) 0 μ ∧
        μ (coord F 0) = (coord F 0)⁻¹ ∧ μ (coord F 1) = coord F 1 * (1 + coord F 0) := by
  obtain ⟨μ, hμ⟩ := exists_isXMutation (poisson F) !![0, 1; -1, 0] 0
    (algebraicIndependent_coord F) (adjoin_range_coord F) (poisson_bracket_coord F)
  refine ⟨μ, hμ, isXMutation_apply_self hμ, ?_⟩
  rw [hμ.apply_eq]
  simp [xMutationValue]

/-- The bracket of the two coordinates of the plane is not zero. -/
theorem poisson_bracket_coord_ne_zero :
    (poisson F).bracket (coord F 0) (coord F 1) ≠ 0 := by
  rw [poisson_bracket_coord]
  simpa using
    ⟨(algebraicIndependent_coord F).ne_zero 0, (algebraicIndependent_coord F).ne_zero 1⟩

/-- For the zero matrix the plane with the bracket `{X₀, X₁} = X₀ X₁` has no mutation: the
brackets of the coordinates are not those of the matrix. -/
theorem not_isXMutation_plane_zero (k : Fin 2) (μ : FunctionField F ≃ₐ[F] FunctionField F) :
    ¬ IsXMutation (poisson F) 0 (coord F) k μ := fun h =>
  poisson_bracket_coord_ne_zero F (by simpa using h.bracket_eq 0 1)

/-- For the opposite matrix the plane with the bracket `{X₀, X₁} = X₀ X₁`, over a field in
which `2` is not zero, has no mutation. -/
theorem not_isXMutation_plane_neg (h2F : (2 : F) ≠ 0) (k : Fin 2)
    (μ : FunctionField F ≃ₐ[F] FunctionField F) :
    ¬ IsXMutation (poisson F) !![0, -1; 1, 0] (coord F) k μ := fun h => by
  have h1 := h.bracket_eq 0 1
  rw [poisson_bracket_coord] at h1
  have h2 : (2 : FunctionField F) * (coord F 0 * coord F 1) = 0 := by
    simp at h1
    linear_combination h1
  have h3 := (algebraicIndependent_coord F).ne_zero 0
  have h4 := (algebraicIndependent_coord F).ne_zero 1
  have h5 : (2 : FunctionField F) ≠ 0 := by
    have h6 : (2 : FunctionField F) = algebraMap F (FunctionField F) 2 := by simp [map_ofNat]
    rw [h6]
    exact (map_ne_zero _).2 h2F
  exact mul_ne_zero h5 (mul_ne_zero h3 h4) h2

/-- A matrix that is not skew-symmetric has no mutation. -/
theorem not_isXMutation_plane_symmetric (k : Fin 2)
    (μ : FunctionField F ≃ₐ[F] FunctionField F) :
    ¬ IsXMutation (poisson F) !![0, 1; 1, 0] (coord F) k μ := fun h =>
  absurd (isXMutation_skew h 0 1) (by decide)

end Plane

section Links

variable {K : Type*} [Field K]

/-- The mutation of the feed `X`-tori on coordinates is the mutation for the exchange matrix of
the feed. -/
theorem xMutation_eq_mutateX {J : Type*} [Finite J] [DecidableEq J] (g : RationalFeed J) (k : J)
    (x : J → K) : xMutationValue g.ε k x = g.mutateX k x := by
  funext j
  simp only [xMutationValue, RationalFeed.mutateX]
  congr

/-- The mutation of the feed `X`-tori of the older part of the library is the mutation for the exchange
matrix of the feed. -/
theorem xMutation_eq_mutateXCluster {J : Type*} [Fintype J] [DecidableEq J]
    (i : ClusterAlgebra.Feed J) (k : J) (x : J → K) :
    xMutationValue i.ε k x = i.mutateXCluster k x :=
  rfl

/-- The mutation of the seed `X`-torus of a seed with integer exchange function is the mutation
for the matrix of these integers. -/
theorem xMutation_eq_coordinateSeed_xMutation {J : Type*} [Finite J] [DecidableEq J]
    (s : CoordinateSeed J) (ε : Matrix J J ℤ) (h : ∀ i j, s.ε i j = ε i j) (k : J) (x : J → K) :
    xMutationValue ε k x = CoordinateSeed.IsSeedTorusMap.xMutation s k x := by
  funext i
  simp [xMutationValue, CoordinateSeed.IsSeedTorusMap.xMutation, h]

end Links

end Cluster.XMutationSanity
