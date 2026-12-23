import Canon.Lemmas.ClassicalLanglands.DetCohomology.Duality.Frame
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Duality.HomForm
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Coordinates on the dual modules of a chart duality

Along a Laurent frame the dual overlap module of a chart duality is a direct summand of a free
module by the values on the frame, and so are the dual charts along adapted frames.

## Main statements

* `ClassicalLanglands.DetCohomology.Lattice.ChartDuality.sum_coeffs`, `sum_coeffs₀`.
-/

open Polynomial
open scoped LaurentPolynomial

universe u v

namespace ClassicalLanglands.DetCohomology.Lattice

variable {R : Type u} [CommRing R] {M M' M₀ M₁ N₀ N₁ : Type v} [AddCommGroup M] [Module R M]
  [AddCommGroup M'] [Module R M'] [AddCommGroup M₀] [Module R M₀] [AddCommGroup M₁] [Module R M₁]
  [AddCommGroup N₀] [Module R N₀] [AddCommGroup N₁] [Module R N₁] {t : M ≃ₗ[R] M}
  {ι : M₀ →ₗ[R] M} {ι' : M₁ →ₗ[R] M} {j : N₀ →ₗ[R] M'} {j' : N₁ →ₗ[R] M'} {k : ℕ}

/-- The coordinate functionals of a frame are bounded. -/
theorem LaurentFrame.isBounded_coord (F : LaurentFrame t k) (p : Fin k × ℤ) :
    IsBounded t (F.coord p) := by
  intro m
  obtain ⟨B, hB⟩ := ((F.c m).support.image fun q : Fin k × ℤ => |q.2|).bddAbove
  refine ⟨(B + |p.2| + 1).toNat, fun i hi => ?_⟩
  show F.c ((t ^ i) m) (p.1, p.2) = 0
  conv_lhs => rw [show p.2 = p.2 - i + i by ring]
  rw [F.coord_zpow]
  by_contra hne
  have : |p.2 - i| ≤ B := hB (Finset.mem_image_of_mem (fun q : Fin k × ℤ => |q.2|)
    (Finsupp.mem_support_iff.2 hne))
  rcases abs_cases (p.2 - i) with ⟨e, _⟩ | ⟨e, _⟩ <;>
    rcases abs_cases i with ⟨e', _⟩ | ⟨e', _⟩ <;>
      rcases abs_cases p.2 with ⟨e'', _⟩ | ⟨e'', _⟩ <;> omega

/-- The values on a frame of a bounded functional have finite support. -/
theorem LaurentFrame.finite_values (F : LaurentFrame t k) {f : M →ₗ[R] R} (hf : IsBounded t f) :
    (Function.support fun p : Fin k × ℤ => f ((t ^ p.2) (F.v p.1))).Finite := by
  choose a ha using fun i => hf (F.v i)
  obtain ⟨A, hA⟩ := (Set.finite_range a).bddAbove
  refine ((Set.finite_univ (α := Fin k)).prod (Set.finite_Icc (-(A : ℤ)) A)).subset fun p hp => ?_
  refine ⟨trivial, ?_⟩
  by_contra hout
  refine hp (ha p.1 p.2 ?_)
  rw [Set.mem_Icc] at hout
  have := hA ⟨p.1, rfl⟩
  rcases abs_cases p.2 with ⟨e, _⟩ | ⟨e, _⟩ <;> omega

namespace ChartDuality

/-- A chart duality with the two charts exchanged. -/
def symm (P : ChartDuality t ι ι' j j') : ChartDuality t.symm ι' ι j' j where
  B := P.B
  bounded n := (P.bounded n).symm
  nondegenerate := P.nondegenerate
  exists_rep f hf := P.exists_rep f (LinearEquiv.symm_symm t ▸ hf.symm)
  perp₀ := P.perp₁
  perp₁ := P.perp₀
  injective₀ := P.injective₁
  injective₁ := P.injective₀

/-- Elements of the dual module with the same pairings are equal. -/
theorem ext_form (P : ChartDuality t ι ι' j j') {n n' : M'} (h : ∀ m, P.B m n = P.B m n') :
    n = n' :=
  sub_eq_zero.1 (P.nondegenerate _ fun m => by rw [map_sub, h, sub_self])

/-- The coordinates on the dual module: the values on the frame. -/
noncomputable def coeffs (P : ChartDuality t ι ι' j j') (F : LaurentFrame t k) :
    M' →ₗ[R] Fin k × ℤ →₀ R where
  toFun n := Finsupp.ofSupportFinite _ (F.finite_values (P.bounded n))
  map_add' a b := Finsupp.ext fun p => by
    show P.B _ (a + b) = P.B _ a + P.B _ b
    rw [map_add]
  map_smul' c a := Finsupp.ext fun p => by
    show P.B _ (c • a) = c • P.B _ a
    rw [map_smul]

/-- The coordinates are the pairings with the frame. -/
theorem coeffs_apply (P : ChartDuality t ι ι' j j') (F : LaurentFrame t k) (n : M')
    (p : Fin k × ℤ) : P.coeffs F n p = P.B ((t ^ p.2) (F.v p.1)) n :=
  rfl

/-- The element of the dual module representing a coordinate functional. -/
noncomputable def dualVec (P : ChartDuality t ι ι' j j') (F : LaurentFrame t k)
    (p : Fin k × ℤ) : M' :=
  (P.exists_rep (F.coord p) (F.isBounded_coord p)).choose

/-- Pairing with a representative of a coordinate gives the coordinate. -/
theorem form_dualVec (P : ChartDuality t ι ι' j j') (F : LaurentFrame t k) (p : Fin k × ℤ)
    (m : M) : P.B m (P.dualVec F p) = F.c m p :=
  ((P.exists_rep (F.coord p) (F.isBounded_coord p)).choose_spec m).symm

/-- An element of the dual module is the combination of the representatives with its values on
the frame. -/
theorem sum_coeffs (P : ChartDuality t ι ι' j j') (F : LaurentFrame t k) (n : M') :
    Finsupp.linearCombination R (P.dualVec F) (P.coeffs F n) = n := by
  classical
  refine P.ext_form fun m => ?_
  conv_rhs => rw [← F.sum_eq m, Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
  rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
  simp only [LinearMap.coe_sum, Finset.sum_apply, map_smul, LinearMap.smul_apply, form_dualVec,
    ← coeffs_apply]
  rw [Finset.sum_subset (s₁ := (P.coeffs F n).support)
      (s₂ := (P.coeffs F n).support ∪ (F.c m).support) Finset.subset_union_left
      (fun p _ hp => by simp [Finsupp.notMem_support_iff.1 hp]),
    Finset.sum_subset (s₁ := (F.c m).support)
      (s₂ := (P.coeffs F n).support ∪ (F.c m).support) Finset.subset_union_right
      (fun p _ hp => by simp [Finsupp.notMem_support_iff.1 hp])]
  exact Finset.sum_congr rfl fun p _ => mul_comm _ _

/-- The coordinates on a dual chart: the values on the negative powers. -/
noncomputable def coeffs₀ (P : ChartDuality t ι ι' j j') (F : LaurentFrame t k) :
    N₀ →ₗ[R] Fin k × ℕ →₀ R :=
  (Finsupp.lcomapDomain (fun p : Fin k × ℕ => ((p.1, -((p.2 : ℤ) + 1)) : Fin k × ℤ))
    fun p q h => by simp [Prod.ext_iff] at h ⊢; exact h).comp ((P.coeffs F).comp j)

/-- The coordinates of a dual chart are the pairings with the negative powers. -/
theorem coeffs₀_apply (P : ChartDuality t ι ι' j j') (F : LaurentFrame t k) (n : N₀)
    (p : Fin k × ℕ) : P.coeffs₀ F n p = P.B ((t ^ (-((p.2 : ℤ) + 1))) (F.v p.1)) (j n) :=
  rfl

/-- The representative of a coordinate of negative degree lies in the dual chart. -/
theorem exists_dualVec₀ (P : ChartDuality t ι ι' j j') {F : LaurentFrame t k}
    (hF : F.IsAdapted ι) (p : Fin k × ℕ) :
    ∃ n : N₀, j n = P.dualVec F (p.1, -((p.2 : ℤ) + 1)) :=
  (P.perp₀ _).1 fun q => by
    rw [P.form_dualVec]
    exact hF.coord_neg q p.1 _ (by omega)

/-- The element of the dual chart representing a coordinate of negative degree. -/
noncomputable def dualVec₀ (P : ChartDuality t ι ι' j j') {F : LaurentFrame t k}
    (hF : F.IsAdapted ι) (p : Fin k × ℕ) : N₀ :=
  (P.exists_dualVec₀ hF p).choose

/-- The image of a representative in the dual chart. -/
theorem map_dualVec₀ (P : ChartDuality t ι ι' j j') {F : LaurentFrame t k} (hF : F.IsAdapted ι)
    (p : Fin k × ℕ) : j (P.dualVec₀ hF p) = P.dualVec F (p.1, -((p.2 : ℤ) + 1)) :=
  (P.exists_dualVec₀ hF p).choose_spec

/-- An element of a dual chart is the combination of the representatives with its coordinates. -/
theorem sum_coeffs₀ (P : ChartDuality t ι ι' j j') {F : LaurentFrame t k} (hF : F.IsAdapted ι)
    (n : N₀) : Finsupp.linearCombination R (P.dualVec₀ hF) (P.coeffs₀ F n) = n := by
  classical
  refine P.injective₀ ?_
  conv_rhs => rw [← P.sum_coeffs F (j n)]
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul, map_dualVec₀]
  refine Finset.sum_bij_ne_zero (fun p _ _ => ((p.1, -((p.2 : ℤ) + 1)) : Fin k × ℤ))
    (fun p hp _ => ?_) (fun p _ _ q _ _ h => ?_) (fun q hq _ => ?_) fun p _ _ => rfl
  · exact Finsupp.mem_support_iff.2 fun h => Finsupp.mem_support_iff.1 hp h
  · simpa [Prod.ext_iff] using h
  · obtain ⟨i, z⟩ := q
    have hne := Finsupp.mem_support_iff.1 hq
    have hz : z < 0 := by
      by_contra hz
      obtain ⟨p, hp⟩ := hF.zpow_mem i z (not_lt.1 hz)
      refine hne ?_
      rw [coeffs_apply]
      show P.B ((t ^ z) (F.v i)) (j n) = 0
      rw [← hp]
      exact (P.perp₀ _).2 ⟨n, rfl⟩ p
    obtain ⟨l, rfl⟩ : ∃ l : ℕ, z = -((l : ℤ) + 1) := ⟨(-z - 1).toNat, by omega⟩
    exact ⟨(i, l), Finsupp.mem_support_iff.2 hne, by assumption, rfl⟩

end ChartDuality

end ClassicalLanglands.DetCohomology.Lattice
