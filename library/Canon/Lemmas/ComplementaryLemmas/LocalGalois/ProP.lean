import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Ring.Ultra
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.RepresentationTheory.Basic

/-!
# Continuous representations of pro-`p` groups over `ℓ`-adic fields, `ℓ ≠ p`

Let `E` be a field with an ultrametric norm in which `p` has norm `1` (for instance an extension of
`ℚ_ℓ`, `ℓ ≠ p`), and `V` a finite-dimensional continuous representation over `E` of a topological
group `G`. The elements that act trivially modulo the maximal ideal, in some basis, form an open
subgroup, and an element `g` of it with `g^(p^n)` arbitrarily close to `1` acts trivially on `V`
(`exists_isOpen_forall_eq_one`). So a pro-`p` subgroup of `G` acts through a finite quotient.
-/

open Matrix Module

namespace ComplementaryLemmas.LocalGalois

attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

section Matrix

variable {E : Type*} [NormedField E] [IsUltrametricDist E] {n : Type*} [Fintype n]

/-- The largest norm of an entry is submultiplicative over an ultrametric field. -/
theorem norm_mul_le_of_ultrametric (X Y : Matrix n n E) : ‖X * Y‖ ≤ ‖X‖ * ‖Y‖ := by
  refine (Matrix.norm_le_iff (by positivity)).2 fun i j => ?_
  rw [Matrix.mul_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun k _ => ?_
  rw [norm_mul]
  exact mul_le_mul (Matrix.norm_entry_le_entrywise_sup_norm X)
    (Matrix.norm_entry_le_entrywise_sup_norm Y) (norm_nonneg _) (norm_nonneg _)

/-- The largest norm of an entry is ultrametric over an ultrametric field. -/
theorem norm_add_le_max_of_ultrametric (X Y : Matrix n n E) : ‖X + Y‖ ≤ max ‖X‖ ‖Y‖ :=
  (Matrix.norm_le_iff (by positivity)).2 fun i j =>
    (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max
      (Matrix.norm_entry_le_entrywise_sup_norm X) (Matrix.norm_entry_le_entrywise_sup_norm Y))

variable [DecidableEq n]

/-- A matrix `A` with `‖A - 1‖ ≤ 1` has norm at most `1`. -/
theorem norm_le_one_of_norm_sub_one_le {A : Matrix n n E} (hA : ‖A - 1‖ ≤ 1) : ‖A‖ ≤ 1 := by
  have h1 : ‖(1 : Matrix n n E)‖ ≤ 1 := (Matrix.norm_le_iff zero_le_one).2 fun i j => by
    rw [Matrix.one_apply]; split_ifs <;> simp
  calc ‖A‖ = ‖(A - 1) + 1‖ := by rw [sub_add_cancel]
    _ ≤ _ := norm_add_le_max_of_ultrametric _ _
    _ ≤ 1 := max_le hA h1

/-- `(1 + X)^k = 1 + k X` up to a matrix of norm at most `‖X‖^2`, for `‖X‖ ≤ 1`. -/
theorem norm_pow_sub_le {A : Matrix n n E} (hA : ‖A - 1‖ ≤ 1) (k : ℕ) :
    ‖A ^ k - 1 - (k : E) • (A - 1)‖ ≤ ‖A - 1‖ * ‖A - 1‖ := by
  induction k with
  | zero => simpa using mul_nonneg (norm_nonneg (A - 1)) (norm_nonneg (A - 1))
  | succ k ih =>
    have h1 : A ^ (k + 1) - 1 - ((k + 1 : ℕ) : E) • (A - 1) =
        A * (A ^ k - 1 - (k : E) • (A - 1)) + (k : E) • ((A - 1) * (A - 1)) := by
      rw [pow_succ', Nat.cast_succ, add_smul, one_smul, mul_sub, mul_sub, mul_one, mul_smul_comm,
        show A * (A - 1) = (A - 1) * (A - 1) + (A - 1) by noncomm_ring, smul_add]
      abel
    rw [h1]
    refine (norm_add_le_max_of_ultrametric _ _).trans (max_le ?_ ?_)
    · refine (norm_mul_le_of_ultrametric _ _).trans ?_
      exact (mul_le_of_le_one_left (norm_nonneg _) (norm_le_one_of_norm_sub_one_le hA)).trans ih
    · rw [norm_smul]
      exact (mul_le_of_le_one_left (norm_nonneg _)
        (IsUltrametricDist.norm_natCast_le_one E k)).trans (norm_mul_le_of_ultrametric _ _)

/-- If `‖k‖ = 1` and `‖A - 1‖ < 1` then `‖A^k - 1‖ = ‖A - 1‖`. -/
theorem norm_pow_sub_one {A : Matrix n n E} (hA : ‖A - 1‖ < 1) {k : ℕ} (hk : ‖(k : E)‖ = 1) :
    ‖A ^ k - 1‖ = ‖A - 1‖ := by
  have h1 := norm_pow_sub_le hA.le k
  have h2 : ‖(k : E) • (A - 1)‖ = ‖A - 1‖ := by rw [norm_smul, hk, one_mul]
  have h3 : ‖A - 1‖ * ‖A - 1‖ ≤ ‖A - 1‖ := mul_le_of_le_one_left (norm_nonneg _) hA.le
  refine le_antisymm ?_ ?_
  · calc ‖A ^ k - 1‖ = ‖(A ^ k - 1 - (k : E) • (A - 1)) + (k : E) • (A - 1)‖ := by
          rw [sub_add_cancel]
      _ ≤ _ := norm_add_le_max_of_ultrametric _ _
      _ ≤ _ := max_le (h1.trans h3) h2.le
  · by_contra hlt
    push Not at hlt
    have h4 : 0 < ‖A - 1‖ := (norm_nonneg _).trans_lt hlt
    have h5 : ‖A - 1‖ ≤ max ‖A ^ k - 1‖ ‖-(A ^ k - 1 - (k : E) • (A - 1))‖ := by
      calc ‖A - 1‖ = ‖(A ^ k - 1) + -(A ^ k - 1 - (k : E) • (A - 1))‖ := by
            rw [← h2]; congr 1; abel
        _ ≤ _ := norm_add_le_max_of_ultrametric _ _
    rw [norm_neg] at h5
    have h6 : ‖A - 1‖ * ‖A - 1‖ < ‖A - 1‖ := mul_lt_of_lt_one_left h4 hA
    exact absurd h5 (not_le.2 (max_lt hlt (h1.trans_lt h6)))

/-- If `‖p‖ = 1` and `‖A - 1‖ < 1` then `‖A^(p^m) - 1‖ = ‖A - 1‖` for every `m`. -/
theorem norm_pow_pow_sub_one {A : Matrix n n E} (hA : ‖A - 1‖ < 1) {p : ℕ} (hp : ‖(p : E)‖ = 1)
    (m : ℕ) : ‖A ^ p ^ m - 1‖ = ‖A - 1‖ :=
  norm_pow_sub_one hA (by rw [Nat.cast_pow, norm_pow, hp, one_pow])

end Matrix

section Representation

variable {E : Type*} [NormedField E] [IsUltrametricDist E] {G : Type*} [Group G]
  [TopologicalSpace G] {V : Type*} [AddCommGroup V] [Module E V]

/-- Let `V` be a finite-dimensional representation of a topological group `G` with continuous matrix
coefficients, over an ultrametric field in which `p` has norm `1`. There is an open subgroup `U` of
`G` in which every `g` whose powers `g^(p^m)` come arbitrarily close to `1` acts trivially. -/
theorem exists_isOpen_forall_eq_one [FiniteDimensional E V] {p : ℕ} (hp : ‖(p : E)‖ = 1)
    (ρ : Representation E G V) (hρ : ∀ (v : V) (f : V →ₗ[E] E), Continuous fun g => f (ρ g v)) :
    ∃ U : Subgroup G, IsOpen (U : Set G) ∧ ∀ g ∈ U,
      (∀ W : Set G, IsOpen W → 1 ∈ W → ∃ m : ℕ, g ^ p ^ m ∈ W) → ρ g = 1 := by
  classical
  let b := finBasis E V
  let M : G →* Matrix (Fin (finrank E V)) (Fin (finrank E V)) E :=
    (LinearMap.toMatrixAlgEquiv b : (V →ₗ[E] V) →* _).comp ρ
  have hM : ∀ i j, Continuous fun g => M g i j := fun i j => by
    have : (fun g => M g i j) = fun g => b.coord i (ρ g (b j)) := by
      ext g
      exact LinearMap.toMatrixAlgEquiv_apply b (ρ g) i j
    rw [this]
    exact hρ _ _
  have hopen : ∀ r : ℝ, 0 < r → IsOpen {g | ‖M g - 1‖ < r} := fun r hr => by
    have : {g | ‖M g - 1‖ < r} = ⋂ i, ⋂ j, {g | ‖M g i j - (1 : Matrix _ _ E) i j‖ < r} := by
      ext g
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Matrix.norm_lt_iff hr, Matrix.sub_apply]
    rw [this]
    exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      isOpen_lt ((hM i j).sub continuous_const).norm continuous_const
  let U : Subgroup G :=
    { carrier := {g | ‖M g - 1‖ < 1}
      one_mem' := by simp
      mul_mem' := fun {g h} hg hh => by
        have e : M (g * h) - 1 = (M g - 1) * M h + (M h - 1) := by rw [map_mul]; noncomm_ring
        show ‖M (g * h) - 1‖ < 1
        rw [e]
        refine (norm_add_le_max_of_ultrametric _ _).trans_lt (max_lt ?_ hh)
        exact ((norm_mul_le_of_ultrametric _ _).trans (mul_le_of_le_one_right (norm_nonneg _)
          (norm_le_one_of_norm_sub_one_le (le_of_lt hh)))).trans_lt hg
      inv_mem' := fun {g} hg => by
        have hg' : ‖M g - 1‖ < 1 := hg
        have e1 : M g⁻¹ * M g = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
        have e : M g⁻¹ - 1 = -(M g⁻¹ * (M g - 1)) := by rw [mul_sub, e1, mul_one, neg_sub]
        have h1 : ‖M g⁻¹ - 1‖ ≤ ‖M g⁻¹‖ * ‖M g - 1‖ := by
          rw [e, norm_neg]; exact norm_mul_le_of_ultrametric _ _
        have h2 : ‖M g⁻¹‖ ≤ 1 := by
          by_contra hlt
          push Not at hlt
          have h3 : ‖M g⁻¹ - 1‖ < ‖M g⁻¹‖ :=
            h1.trans_lt (mul_lt_of_lt_one_right (zero_lt_one.trans hlt) hg')
          have h4 : ‖M g⁻¹‖ ≤ max ‖M g⁻¹ - 1‖ ‖M 1‖ := by
            conv_lhs => rw [← sub_add_cancel (M g⁻¹) (M 1)]
            exact (norm_add_le_max_of_ultrametric _ _).trans_eq (by rw [map_one])
          have h5 : ‖M 1‖ ≤ 1 := norm_le_one_of_norm_sub_one_le (by simp)
          exact absurd h4 (not_le.2 (max_lt h3 (h5.trans_lt hlt)))
        exact (h1.trans (mul_le_of_le_one_left (norm_nonneg _) h2)).trans_lt hg' }
  refine ⟨U, hopen 1 one_pos, fun g hg hgp => ?_⟩
  have hg' : ‖M g - 1‖ < 1 := hg
  have h1 : M g = 1 := by
    by_contra hne
    have hpos : 0 < ‖M g - 1‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
    obtain ⟨m, hm⟩ := hgp _ (hopen _ hpos) (by simpa using hpos)
    have h2 : ‖M (g ^ p ^ m) - 1‖ < ‖M g - 1‖ := hm
    rw [map_pow, norm_pow_pow_sub_one hg' hp] at h2
    exact lt_irrefl _ h2
  exact (LinearMap.toMatrixAlgEquiv b).injective (by rw [map_one]; exact h1)

/-- A prime `p ≠ ℓ` has norm `1` in every normed extension of `ℚ_ℓ`. -/
theorem norm_natCast_eq_one (E : Type*) [NormedField E] {ℓ : ℕ} [Fact ℓ.Prime]
    [NormedAlgebra ℚ_[ℓ] E] {p : ℕ} (hp : p.Prime) (h : p ≠ ℓ) : ‖(p : E)‖ = 1 := by
  rw [← map_natCast (algebraMap ℚ_[ℓ] E), norm_algebraMap', Padic.norm_natCast_eq_one_iff]
  exact (Nat.coprime_primes Fact.out hp).2 h.symm

end Representation

end ComplementaryLemmas.LocalGalois
