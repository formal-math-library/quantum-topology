/-
Maps from the matrices of supertrace zero to a Lie superalgebra.
-/
import Canon.Lemmas.LieSuper.Kac.SpecialLinearDatum
import Canon.Lemmas.LieSuper.Kac.WeightPairing

/-!
# Matrix units in a Lie superalgebra

The matrices of supertrace zero of a super vector space are spanned by the matrix units `E i j`
with `i ≠ j` and by the differences of the signed diagonal matrix units `(-1)^|i| E i i`.  Vectors
of a Lie superalgebra that satisfy the relations of these matrices are the values of a
homomorphism.

## Main definitions and statements

* `ComparisonTheorems.BasicClassical.IsMatrixUnits g ε E k`: the vectors `E i j` with `i ≠ j` and the
  differences of the vectors `k i` of the Lie superalgebra `g` satisfy the relations of the matrix
  units `E i j` and of the differences of the signed diagonal matrix units.
* `ComparisonTheorems.BasicClassical.IsMatrixUnits.exists_linearMap`: the homomorphism from the matrices
  of supertrace zero.
-/

open Matrix LieSuperalgebraB LieSuper

namespace ComparisonTheorems.BasicClassical

variable {K : Type*} [Field K] {L : Type*} [AddCommGroup L] [Module K L]
  {I : Type*} [DecidableEq I]

/-- The diagonal of the matrix `(-1)^|a| E a a - (-1)^|b| E b b`. -/
def signedDiag (K : Type*) [Field K] (ε : I → ZMod 2) (a b : I) : I → K := fun i =>
  sign K (ε a) * (if i = a then 1 else 0) - sign K (ε b) * (if i = b then 1 else 0)

/-- The vectors `E i j` with `i ≠ j` and the differences of the vectors `k i` of the Lie
superalgebra `g` satisfy the relations of the matrix units `E i j` and of the differences of the
signed diagonal matrix units `(-1)^|i| E i i`, for a super vector space whose basis vectors have
the degrees `ε i`. -/
structure IsMatrixUnits (g : LieSuperalgebraB K L) (ε : I → ZMod 2) (E : I → I → L) (k : I → L) :
    Prop where
  /-- The vector `E i j` has degree `|i| + |j|`. -/
  mem_part : ∀ i j, i ≠ j → E i j ∈ g.part (ε i + ε j)
  /-- The vectors `k i` are even. -/
  diag_mem : ∀ i, k i ∈ g.part 0
  /-- The vectors `k i` commute. -/
  bracket_diag_diag : ∀ i j, g.bracket (k i) (k j) = 0
  /-- The differences of the vectors `k i` act on the vectors `E i j` diagonally. -/
  bracket_diag : ∀ a b i j, i ≠ j → g.bracket (k a - k b) (E i j) =
    (signedDiag K ε a b i - signedDiag K ε a b j) • E i j
  /-- The bracket of opposite matrix units. -/
  bracket_same : ∀ i j, i ≠ j → g.bracket (E i j) (E j i) = sign K (ε i) • (k i - k j)
  /-- The bracket of matrix units that can be composed in one order only. -/
  bracket_comp : ∀ i j l, i ≠ j → j ≠ l → i ≠ l → g.bracket (E i j) (E j l) = E i l
  /-- The bracket of matrix units that cannot be composed. -/
  bracket_of_ne : ∀ i j l m, i ≠ j → l ≠ m → j ≠ l → i ≠ m → g.bracket (E i j) (E l m) = 0

/-- The difference of two signed diagonal matrix units as a diagonal matrix. -/
theorem diagonal_signedDiag (ε : I → ZMod 2) (a b : I) :
    diagonal (signedDiag K ε a b) =
      (-1 : K) ^ (ε a).val • single a a (1 : K) - (-1 : K) ^ (ε b).val • single b b (1 : K) := by
  ext i j
  rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply, single_apply, single_apply,
    diagonal_apply]
  by_cases hij : i = j
  · subst hij
    simp only [signedDiag, sign, if_true, eq_comm, and_self, smul_eq_mul]
  · rw [if_neg hij, if_neg fun h => hij (h.1.symm.trans h.2),
      if_neg fun h => hij (h.1.symm.trans h.2), smul_zero, smul_zero, sub_zero]

namespace IsMatrixUnits

variable [Fintype I] {g : LieSuperalgebraB K L} {ε : I → ZMod 2} {E : I → I → L} {k : I → L}

/-- The linear map from the matrices that sends the matrix unit at `(i, j)` with `i ≠ j` to
`E i j` and the signed diagonal matrix unit at `(i, i)` to `k i`. -/
noncomputable def toLinearMap (ε : I → ZMod 2) (E : I → I → L) (k : I → L) :
    Matrix I I K →ₗ[K] L :=
  Matrix.liftLinear K fun i j =>
    LinearMap.toSpanSingleton K L (if i = j then sign K (ε i) • k i else E i j)

/-- The value on an off-diagonal matrix unit. -/
theorem toLinearMap_single {i j : I} (hij : i ≠ j) :
    toLinearMap ε E k (single i j (1 : K)) = E i j := by
  rw [toLinearMap, Matrix.liftLinear_single, LinearMap.toSpanSingleton_apply, one_smul, if_neg hij]

/-- The value on a difference of two signed diagonal matrix units. -/
theorem toLinearMap_diagonal (a b : I) :
    toLinearMap ε E k (diagonal (signedDiag K ε a b)) = k a - k b := by
  have key : ∀ i : I, toLinearMap ε E k ((-1 : K) ^ (ε i).val • single i i (1 : K)) = k i := by
    intro i
    rw [map_smul, toLinearMap, Matrix.liftLinear_single, LinearMap.toSpanSingleton_apply, one_smul,
      if_pos rfl, smul_smul]
    change (sign K (ε i) * sign K (ε i)) • k i = k i
    rw [sign_mul_self, one_smul]
  rw [diagonal_signedDiag, map_sub, key, key]

/-- The linear map preserves the degree. -/
theorem toLinearMap_mem_part (h : IsMatrixUnits g ε E k) {i : ZMod 2} {X : Matrix I I K}
    (hX : X ∈ parityPart ε i) : toLinearMap ε E k X ∈ g.part i := by
  rw [toLinearMap, Matrix.liftLinear_apply]
  refine Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun b _ => ?_
  rw [LinearMap.toSpanSingleton_apply]
  by_cases hab : ε a + ε b = i
  · refine Submodule.smul_mem _ _ ?_
    split_ifs with h1
    · subst h1
      rw [← hab, CharTwo.add_self_eq_zero]
      exact Submodule.smul_mem _ _ (h.diag_mem a)
    · rw [← hab]
      exact h.mem_part a b h1
  · rw [hX a b hab, zero_smul]
    exact Submodule.zero_mem _

/-- The linear map respects the brackets of two off-diagonal matrix units. -/
theorem toLinearMap_superCommutator_single_single (h : IsMatrixUnits g ε E k) {i j l m : I}
    (hij : i ≠ j) (hlm : l ≠ m) :
    toLinearMap ε E k (superCommutator (parityPart (R := K) ε) (single i j 1) (single l m 1)) =
      g.bracket (E i j) (E l m) := by
  by_cases hjl : j = l
  · subst hjl
    by_cases him : i = m
    · subst him
      have e : single i i (1 : K) - sign K (ε i + ε j) • single j j (1 : K) =
          sign K (ε i) • diagonal (signedDiag K ε i j) := by
        rw [diagonal_signedDiag, smul_sub, smul_smul, smul_smul]
        change _ = (sign K (ε i) * sign K (ε i)) • single i i 1 -
          (sign K (ε i) * sign K (ε j)) • single j j 1
        rw [sign_mul_self, one_smul, sign_add]
      rw [superCommutator_single_single_same, e, map_smul, toLinearMap_diagonal,
        h.bracket_same i j hij]
    · rw [superCommutator_single_single ε (Ne.symm him), toLinearMap_single him,
        h.bracket_comp i j m hij hlm him]
  · by_cases him : i = m
    · subst him
      have h1 := superBracket_skew (p := parityPart (R := K) ε)
        (b := superCommutator (parityPart (R := K) ε))
        (fun _ _ _ _ hx hy => superCommutator_of_mem hx hy) (single_mem_parityPart ε i j)
        (single_mem_parityPart ε l i)
      rw [h1, superCommutator_single_single ε hjl, map_neg, map_smul,
        toLinearMap_single (Ne.symm hjl), g.bracket_skew _ _ _ _ (h.mem_part i j hij)
          (h.mem_part l i hlm), h.bracket_comp l i j hlm hij (Ne.symm hjl)]
    · rw [superCommutator_single_single_of_ne ε hjl (Ne.symm him), map_zero,
        h.bracket_of_ne i j l m hij hlm hjl him]

/-- The linear map respects the bracket of a difference of signed diagonal matrix units with an
off-diagonal matrix unit. -/
theorem toLinearMap_superCommutator_diagonal_single (h : IsMatrixUnits g ε E k) (a b : I)
    {i j : I} (hij : i ≠ j) :
    toLinearMap ε E k (superCommutator (parityPart (R := K) ε) (diagonal (signedDiag K ε a b))
      (single i j 1)) = g.bracket (k a - k b) (E i j) := by
  rw [superCommutator_diagonal_single, map_smul, toLinearMap_single hij, h.bracket_diag a b i j hij]

/-- **The homomorphism given by matrix units.**  The linear map respects the brackets of the
matrices of supertrace zero. -/
theorem toLinearMap_superCommutator (h : IsMatrixUnits g ε E k) {X Y : Matrix I I K}
    (hX : X ∈ LinearMap.ker (Matrix.supertrace (R := K) ε))
    (hY : Y ∈ LinearMap.ker (Matrix.supertrace (R := K) ε)) :
    toLinearMap ε E k (superCommutator (parityPart (R := K) ε) X Y) =
      g.bracket (toLinearMap ε E k X) (toLinearMap ε E k Y) := by
  -- it is enough to check the left argument on the spanning matrices
  have key : ∀ Z : Matrix I I K,
      (∀ i j, i ≠ j → toLinearMap ε E k (superCommutator (parityPart (R := K) ε)
        (single i j 1) Z) = g.bracket (E i j) (toLinearMap ε E k Z)) →
      (∀ a b, toLinearMap ε E k (superCommutator (parityPart (R := K) ε)
        (diagonal (signedDiag K ε a b)) Z) = g.bracket (k a - k b) (toLinearMap ε E k Z)) →
      ∀ X ∈ LinearMap.ker (Matrix.supertrace (R := K) ε),
        toLinearMap ε E k (superCommutator (parityPart (R := K) ε) X Z) =
          g.bracket (toLinearMap ε E k X) (toLinearMap ε E k Z) := by
    intro Z h1 h2 X hX
    have h3 : X ∈ LinearMap.ker ((toLinearMap ε E k).comp
        ((superCommutator (parityPart (R := K) ε)).flip Z) -
          (g.bracket.flip (toLinearMap ε E k Z)).comp (toLinearMap ε E k)) := by
      refine mem_of_single_mem_of_supertrace ε (fun i j hij => ?_) (fun a b => ?_) hX
      · rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]
        refine (h1 i j hij).trans ?_
        rw [LinearMap.comp_apply, toLinearMap_single hij, LinearMap.flip_apply]
      · rw [← diagonal_signedDiag, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]
        refine (h2 a b).trans ?_
        rw [LinearMap.comp_apply, toLinearMap_diagonal, LinearMap.flip_apply]
    rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero] at h3
    exact h3
  have hdiag : ∀ a b, k a - k b ∈ g.part 0 := fun a b =>
    Submodule.sub_mem _ (h.diag_mem a) (h.diag_mem b)
  have h1 : Y ∈ LinearMap.ker ((toLinearMap ε E k).comp
      (superCommutator (parityPart (R := K) ε) X) -
        (g.bracket (toLinearMap ε E k X)).comp (toLinearMap ε E k)) := by
    refine mem_of_single_mem_of_supertrace ε (fun l m hlm => ?_) (fun c d => ?_) hY
    · rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]
      refine key _ (fun i j hij => ?_) (fun a b => ?_) X hX
      · rw [h.toLinearMap_superCommutator_single_single hij hlm, toLinearMap_single hlm]
      · rw [h.toLinearMap_superCommutator_diagonal_single a b hlm, toLinearMap_single hlm]
    · rw [← diagonal_signedDiag, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]
      refine key _ (fun i j hij => ?_) (fun a b => ?_) X hX
      · have h2 := superBracket_skew (p := parityPart (R := K) ε)
          (b := superCommutator (parityPart (R := K) ε))
          (fun _ _ _ _ hx hy => superCommutator_of_mem hx hy)
          (diagonal_mem_parityPart ε (signedDiag K ε c d)) (single_mem_parityPart ε i j)
        rw [ZMod.val_zero, zero_mul, pow_zero, one_smul, ← neg_eq_iff_eq_neg] at h2
        rw [← h2, map_neg, h.toLinearMap_superCommutator_diagonal_single c d hij,
          toLinearMap_diagonal, g.bracket_eq_neg_of_mem_part_zero (hdiag c d), neg_neg]
      · rw [superCommutator_diagonal_diagonal, map_zero, toLinearMap_diagonal]
        simp only [map_sub, LinearMap.sub_apply, h.bracket_diag_diag, sub_self]
  rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero] at h1
  exact h1

end IsMatrixUnits

end ComparisonTheorems.BasicClassical
