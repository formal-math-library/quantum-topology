/-
Matrix units from the root lines of a Lie superalgebra.
-/
import Canon.Lemmas.ComparisonTheorems.BasicClassical.MatrixUnits

/-!
# Matrix units from root lines

Let `H` be a Cartan subspace of a finite-dimensional Lie superalgebra `g` metrized by a form `B`,
and let `ℓ i j`, for two different elements `i`, `j` of a finite set, be lines in `g` that behave
like the lines of the matrix units `E i j` in the matrices of supertrace zero.  Then vectors of
these lines can be chosen that satisfy the relations of the matrix units.

## Main definitions and statements

* `ComparisonTheorems.BasicClassical.IsRootLines g B H ε e c ℓ`: the lines `ℓ i j` of weights
  `e i - e j` behave like the lines of the matrix units.
* `ComparisonTheorems.BasicClassical.IsRootLines.exists_isMatrixUnits`: the choice of the vectors.
-/

open Matrix LieSuperalgebraB LieSuper

namespace ComparisonTheorems.BasicClassical

variable {K : Type*} [Field K] {L : Type*} [AddCommGroup L] [Module K L]
  {g : LieSuperalgebraB K L} {B : LinearMap.BilinForm K L} {H : Submodule K L}
  {I : Type*} [DecidableEq I]

/-- If the bracket of `a` and `y` vanishes, then `[[a, x], y] = [a, [x, y]]` for homogeneous `a`
and `x`. -/
theorem bracket_bracket_of_bracket_eq_zero (g : LieSuperalgebraB K L) {i j : ZMod 2} {a x y : L}
    (ha : a ∈ g.part i) (hx : x ∈ g.part j) (hay : g.bracket a y = 0) :
    g.bracket (g.bracket a x) y = g.bracket a (g.bracket x y) := by
  rw [bracket_bracket_eq_comp_sub ha hx, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, LinearMap.comp_apply, hay, map_zero, smul_zero, sub_zero]

/-- The lines `ℓ i j`, for `i ≠ j`, of a metrized Lie superalgebra `g` with a Cartan subspace `H`
behave like the lines of the matrix units `E i j` of a super vector space whose basis vectors have
the degrees `ε i`: the line `ℓ i j` has the weight `e i - e j`, the pairings of these weights are
those of the matrices, up to the factor `c`, and the brackets of the lines are contained in the
lines in which the brackets of the matrix units lie. -/
structure IsRootLines (g : LieSuperalgebraB K L) (B : LinearMap.BilinForm K L) (H : Submodule K L)
    (ε : I → ZMod 2) (e : I → Module.Dual K H) (c : K) (ℓ : I → I → Submodule K L) : Prop where
  /-- The factor is not zero. -/
  ne_zero : c ≠ 0
  /-- The pairings of the weights. -/
  weightForm_sub : ∀ i j l m, weightForm B H (e i - e j) (e l - e m) =
    c * (signedDiag K ε i j l - signedDiag K ε i j m)
  /-- The line `ℓ i j` has the weight `e i - e j`. -/
  le_weightSpace : ∀ i j, i ≠ j → ℓ i j ≤ g.weightSpace H (e i - e j)
  /-- The line `ℓ i j` has the degree `|i| + |j|`. -/
  le_part : ∀ i j, i ≠ j → ℓ i j ≤ g.part (ε i + ε j)
  /-- The brackets of `ℓ i j` and `ℓ j l` lie in `ℓ i l`. -/
  bracket_mem : ∀ i j l, i ≠ j → j ≠ l → i ≠ l → ∀ u ∈ ℓ i j, ∀ v ∈ ℓ j l, g.bracket u v ∈ ℓ i l
  /-- The brackets of lines of matrix units that cannot be composed vanish. -/
  bracket_eq_zero : ∀ i j l m, i ≠ j → l ≠ m → j ≠ l → i ≠ m → ∀ u ∈ ℓ i j, ∀ v ∈ ℓ l m,
    g.bracket u v = 0
  /-- The form pairs `ℓ i j` with `ℓ j i`. -/
  exists_form_ne_zero : ∀ i j, i ≠ j → ∃ u ∈ ℓ i j, ∃ v ∈ ℓ j i, B u v ≠ 0

namespace IsRootLines

variable {ε : I → ZMod 2} {e : I → Module.Dual K H} {c : K} {ℓ : I → I → Submodule K L}

variable (B) (e) (c) in
/-- The vectors of `H` that stand for the signed diagonal matrix units, up to a common summand. -/
noncomputable def diag (o i : I) : L :=
  c⁻¹ • (coweight B H (e i - e o) : L)

/-- The bracket of `diag i - diag j` with a vector of the line `ℓ l m`. -/
theorem bracket_diag_sub [FiniteDimensional K L] (hH : g.IsCartanSubspace H) (h : g.IsMetrized B)
    (R : IsRootLines g B H ε e c ℓ) (o a b : I) {i j : I} (hij : i ≠ j) {u : L} (hu : u ∈ ℓ i j) :
    g.bracket (diag B e c o a - diag B e c o b) u =
      (signedDiag K ε a b i - signedDiag K ε a b j) • u := by
  have h1 : diag B e c o a - diag B e c o b = c⁻¹ • (coweight B H (e a - e b) : L) := by
    have h2 : e a - e b = (e a - e o) + -(e b - e o) := by abel
    rw [h2, hH.coweight_add h, hH.coweight_neg h, Submodule.coe_add, Submodule.coe_neg, smul_add,
      smul_neg, ← sub_eq_add_neg, diag, diag]
  have h3 : g.bracket (coweight B H (e a - e b) : L) u =
      weightForm B H (e a - e b) (e i - e j) • u := R.le_weightSpace i j hij hu _
  rw [h1, map_smul, LinearMap.smul_apply, h3, R.weightForm_sub, smul_smul,
    inv_mul_cancel_left₀ R.ne_zero]

/-- **Matrix units from root lines.**  In lines that behave like those of the matrix units there
are vectors that satisfy the relations of the matrix units. -/
theorem exists_isMatrixUnits [FiniteDimensional K L] (hH : g.IsCartanSubspace H)
    (h : g.IsMetrized B) (R : IsRootLines g B H ε e c ℓ) {o : I} (ho : ε o = 0) :
    ∃ (E : I → I → L) (k : I → L), IsMatrixUnits g ε E k ∧ (∀ i j, i ≠ j → E i j ∈ ℓ i j) ∧
      (∀ i j, i ≠ j → B (E i j) (E j i) ≠ 0) ∧ ∀ i, k i ∈ H := by
  -- the vectors of the lines `ℓ o i` and `ℓ i o`
  have hex : ∀ i, ∃ x y : L, i ≠ o → x ∈ ℓ o i ∧ y ∈ ℓ i o ∧ B x y = c⁻¹ := by
    intro i
    by_cases hi : i = o
    · exact ⟨0, 0, fun h => absurd hi h⟩
    · obtain ⟨u, hu, v, hv, huv⟩ := R.exists_form_ne_zero o i (Ne.symm hi)
      refine ⟨u, (c * B u v)⁻¹ • v, fun _ => ⟨hu, Submodule.smul_mem _ _ hv, ?_⟩⟩
      rw [map_smul, smul_eq_mul, mul_inv, mul_assoc, inv_mul_cancel₀ huv, mul_one]
  choose x y hxy using hex
  let E : I → I → L := fun i j =>
    if i = o then x j else if j = o then y i else g.bracket (y i) (x j)
  have hEl : ∀ j, E o j = x j := fun j => if_pos rfl
  have hEr : ∀ i, i ≠ o → E i o = y i := fun i hi => (if_neg hi).trans (if_pos rfl)
  have hE : ∀ i j, i ≠ o → j ≠ o → E i j = g.bracket (y i) (x j) := fun i j hi hj =>
    (if_neg hi).trans (if_neg hj)
  have hmem : ∀ i j, i ≠ j → E i j ∈ ℓ i j := by
    intro i j hij
    by_cases hi : i = o
    · subst hi
      rw [hEl]
      exact (hxy j (Ne.symm hij)).1
    by_cases hj : j = o
    · subst hj
      rw [hEr i hi]
      exact (hxy i hi).2.1
    rw [hE i j hi hj]
    exact R.bracket_mem i o j hi (Ne.symm hj) hij _ (hxy i hi).2.1 _ (hxy j hj).1
  -- the bracket of `x i` and `y i`
  have hh : ∀ i, i ≠ o → g.bracket (x i) (y i) = c⁻¹ • (coweight B H (e o - e i) : L) := by
    intro i hi
    rw [hH.bracket_eq_form_smul_coweight h (R.le_weightSpace o i (Ne.symm hi) (hxy i hi).1)
      (by rw [neg_sub]; exact R.le_weightSpace i o hi (hxy i hi).2.1), (hxy i hi).2.2]
  -- the action of `[x j, y j]` on the line `ℓ l m`
  have hact : ∀ j l m, j ≠ o → l ≠ m → ∀ u ∈ ℓ l m,
      g.bracket (g.bracket (x j) (y j)) u =
        (signedDiag K ε o j l - signedDiag K ε o j m) • u := by
    intro j l m hj hlm u hu
    have h1 : g.bracket (coweight B H (e o - e j) : L) u =
        weightForm B H (e o - e j) (e l - e m) • u := R.le_weightSpace l m hlm hu _
    rw [hh j hj, map_smul, LinearMap.smul_apply, h1, R.weightForm_sub, smul_smul,
      inv_mul_cancel_left₀ R.ne_zero]
  have hcomp0 : ∀ j l, j ≠ o → l ≠ o → j ≠ l → g.bracket (x j) (E j l) = x l := by
    intro j l hj hl hjl
    rw [hE j l hj hl, ← bracket_bracket_of_bracket_eq_zero g
      (R.le_part o j (Ne.symm hj) (hxy j hj).1) (R.le_part j o hj (hxy j hj).2.1)
      (R.bracket_eq_zero o j o l (Ne.symm hj) (Ne.symm hl) hj (Ne.symm hl) _ (hxy j hj).1 _
        (hxy l hl).1), hact j o l hj (Ne.symm hl) _ (hxy l hl).1]
    simp [signedDiag, ho, hl, Ne.symm hj, Ne.symm hjl]
  have hcomp : ∀ i j l, i ≠ j → j ≠ l → i ≠ l → g.bracket (E i j) (E j l) = E i l := by
    intro i j l hij hjl hil
    by_cases hj : j = o
    · subst hj
      rw [hEr i hij, hEl, hE i l hij (Ne.symm hjl)]
    by_cases hi : i = o
    · subst hi
      rw [hEl, hEl, hcomp0 j l hj (Ne.symm hil) hjl]
    rw [hE i j hi hj]
    by_cases hl : l = o
    · subst hl
      rw [hEr j hj, hEr i hi, bracket_bracket_of_bracket_eq_zero g
        (R.le_part i l hi (hxy i hi).2.1) (R.le_part l j (Ne.symm hj) (hxy j hj).1)
        (R.bracket_eq_zero i l j l hi hj (Ne.symm hj) hi _ (hxy i hi).2.1 _ (hxy j hj).2.1),
        ← neg_eq_iff_eq_neg.mpr (g.bracket_eq_neg_of_mem_part_zero
          (hh j hj ▸ Submodule.smul_mem _ _ (hH.le_part_zero (Subtype.prop _))) (y i)),
        hact j i l hj hi _ (hxy i hi).2.1]
      simp [signedDiag, ho, hi, Ne.symm hj, hij]
    · rw [bracket_bracket_of_bracket_eq_zero g (R.le_part i o hi (hxy i hi).2.1)
        (R.le_part o j (Ne.symm hj) (hxy j hj).1) (R.bracket_eq_zero i o j l hi hjl (Ne.symm hj) hil
          _ (hxy i hi).2.1 _ (hmem j l hjl)), hcomp0 j l hj hl hjl, hE i l hi hl]
  have hform : ∀ i j, i ≠ j → B (E i j) (E j i) = sign K (ε i) * c⁻¹ := by
    have h0 : ∀ i, i ≠ o → B (y i) (x i) = sign K (ε i) * c⁻¹ := by
      intro i hi
      rw [h.supersymmetric _ _ _ _ (R.le_part i o hi (hxy i hi).2.1)
        (R.le_part o i (Ne.symm hi) (hxy i hi).1), (hxy i hi).2.2, ho, zero_add, add_zero]
      congr 1
      rcases zmod_two_cases (ε i) with h1 | h1 <;> rw [h1] <;> simp [ZMod.val_one]
    intro i j hij
    by_cases hi : i = o
    · subst hi
      rw [hEl, hEr j (Ne.symm hij), (hxy j (Ne.symm hij)).2.2, ho, sign_zero, one_mul]
    by_cases hj : j = o
    · subst hj
      rw [hEl, hEr i hi, h0 i hi]
    · rw [hE i j hi hj, h.invariant, hcomp0 j i hj hi (Ne.symm hij), h0 i hi]
  refine ⟨E, diag B e c o, ⟨fun i j hij => R.le_part i j hij (hmem i j hij), fun i => ?_,
    fun i j => ?_, fun a b i j hij => R.bracket_diag_sub hH h o a b hij (hmem i j hij),
    fun i j hij => ?_, hcomp, fun i j l m hij hlm hjl him =>
      R.bracket_eq_zero i j l m hij hlm hjl him _ (hmem i j hij) _ (hmem l m hlm)⟩, hmem,
    fun i j hij => ?_, fun i => H.smul_mem _ (Subtype.prop _)⟩
  · exact Submodule.smul_mem _ _ (hH.le_part_zero (Subtype.prop _))
  · exact hH.bracket_eq_zero _ (H.smul_mem _ (Subtype.prop _)) _ (H.smul_mem _ (Subtype.prop _))
  · rw [hH.bracket_eq_form_smul_coweight h (R.le_weightSpace i j hij (hmem i j hij))
      (by rw [neg_sub]; exact R.le_weightSpace j i (Ne.symm hij) (hmem j i (Ne.symm hij))),
      hform i j hij, mul_smul]
    congr 1
    have h2 : e i - e j = (e i - e o) + -(e j - e o) := by abel
    rw [h2, hH.coweight_add h, hH.coweight_neg h, Submodule.coe_add, Submodule.coe_neg, smul_add,
      smul_neg, ← sub_eq_add_neg, diag, diag]
  · rw [hform i j hij]
    refine mul_ne_zero (fun h0 => ?_) (inv_ne_zero R.ne_zero)
    have h1 := sign_mul_self K (ε i)
    rw [h0, mul_zero] at h1
    exact zero_ne_one h1

end IsRootLines

end ComparisonTheorems.BasicClassical
