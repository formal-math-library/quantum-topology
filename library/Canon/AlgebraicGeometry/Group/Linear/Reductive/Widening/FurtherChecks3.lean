import Canon.AlgebraicGeometry.Group.Linear.Reductive
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

universe u

namespace AlgebraicGeometry.AffineGroupScheme.ReductiveFurtherChecks3

open Matrix
open scoped commutatorElement

variable {F : Type*} [Field F] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A transvection `1 + c E_ij` is a commutator in `GL_n(F)` when `F` has an element `a ≠ 0, 1`:
it is `[diag(a at i), 1 + (c / (a - 1)) E_ij]`.
See more: getz-hahn, p. 10, prose, unnumbered.
Catalogue: nt-con-derived-subgroup. -/
theorem toGL_transvection_mem_commutator {a : F} (ha0 : a ≠ 0) (ha1 : a ≠ 1) {i j : ι}
    (hij : i ≠ j) (c : F) :
    SpecialLinearGroup.toGL (SpecialLinearGroup.transvection hij c) ∈ commutator (GL ι F) := by
  set d : ι → F := Function.update 1 i a with hd_def
  have hd : (diagonal d).det ≠ 0 := by
    rw [det_diagonal]
    refine Finset.prod_ne_zero_iff.mpr fun k _ => ?_
    by_cases hk : k = i
    · subst hk; simp [d, ha0]
    · simp [d, hk]
  set b : F := c / (a - 1) with hb_def
  have hab : a * b = c + b := by
    rw [hb_def]; field_simp [sub_ne_zero_of_ne ha1]; ring
  have hdi : d i = a := by simp [d]
  have hdj : d j = 1 := by simp [d, Ne.symm hij]
  have key : ⁅GeneralLinearGroup.mkOfDetNeZero (diagonal d) hd,
      SpecialLinearGroup.toGL (SpecialLinearGroup.transvection hij b)⁆ =
      SpecialLinearGroup.toGL (SpecialLinearGroup.transvection hij c) := by
    rw [commutatorElement_def, mul_inv_eq_iff_eq_mul, mul_inv_eq_iff_eq_mul]
    refine Units.ext ?_
    change diagonal d * ((1 : Matrix ι ι F) + single i j b) =
      ((1 : Matrix ι ι F) + single i j c) * ((1 : Matrix ι ι F) + single i j b) * diagonal d
    have hprod : ((1 : Matrix ι ι F) + single i j c) * ((1 : Matrix ι ι F) + single i j b) =
        1 + single i j c + single i j b := by
      rw [mul_add, add_mul, add_mul, one_mul, mul_one, one_mul,
        single_mul_single_of_ne (h := hij.symm), add_zero, add_assoc]
    rw [hprod]
    ext p q
    rw [diagonal_mul, mul_diagonal]
    simp only [Matrix.add_apply, one_apply, single_apply]
    by_cases hp : p = i
    · subst hp
      by_cases hq : q = j
      · subst hq; simp [hij, hdi, hdj, hab]
      · by_cases hpq : p = q
        · subst hpq; simp [Ne.symm hij]
        · simp [Ne.symm hq, hpq]
    · by_cases hpq : p = q
      · subst hpq; simp [Ne.symm hp]
      · simp [Ne.symm hp, hpq]
  rw [← key]
  exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

/-- `diag(c at i, c⁻¹ at j)` is a commutator in `GL_n(F)`: it is `[diag(c at i), P]`, `P` the
permutation matrix of the swap `(i j)`.
See more: getz-hahn, p. 10, prose, unnumbered.
Catalogue: nt-con-derived-subgroup. -/
theorem toGL_diag2n_mem_commutator {i j : ι} (hij : i ≠ j) {c : F} (hc : c ≠ 0) :
    SpecialLinearGroup.toGL (SpecialLinearGroup.diag2n hij c hc) ∈ commutator (GL ι F) := by
  set d : ι → F := Function.update 1 i c with hd_def
  have hd : (diagonal d).det ≠ 0 := by
    rw [det_diagonal]
    refine Finset.prod_ne_zero_iff.mpr fun k _ => ?_
    by_cases hk : k = i
    · subst hk; simp [d, hc]
    · simp [d, hk]
  have hP : ((Equiv.swap i j).permMatrix F).det ≠ 0 := by
    rw [det_permutation]
    rcases Int.units_eq_one_or (Equiv.Perm.sign (Equiv.swap i j)) with h | h <;> simp [h]
  have key : ⁅GeneralLinearGroup.mkOfDetNeZero (diagonal d) hd,
      GeneralLinearGroup.mkOfDetNeZero ((Equiv.swap i j).permMatrix F) hP⁆ =
      SpecialLinearGroup.toGL (SpecialLinearGroup.diag2n hij c hc) := by
    rw [commutatorElement_def, mul_inv_eq_iff_eq_mul, mul_inv_eq_iff_eq_mul]
    refine Units.ext ?_
    change diagonal d * (Equiv.swap i j).permMatrix F =
      diagonal (fun k ↦ if k = i then c else if k = j then c⁻¹ else 1) *
        (Equiv.swap i j).permMatrix F * diagonal d
    ext p q
    rw [diagonal_mul, mul_diagonal, diagonal_mul]
    simp only [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
      Option.mem_def, Option.some.injEq, Equiv.swap_apply_def]
    by_cases hp : p = i
    · subst hp; by_cases hq : q = j
      · subst hq; simp [d, Ne.symm hij]
      · simp [Ne.symm hq]
    · by_cases hp' : p = j
      · subst hp'; by_cases hq : q = i
        · subst hq; simp [d, hp, hc]
        · simp [hp, Ne.symm hq]
      · by_cases hq : q = p
        · subst hq; simp [d, hp, hp']
        · simp [hp, hp', Ne.symm hq]
  rw [← key]
  exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

/-- Every element of `SL_n(F)` lies in the commutator subgroup of `GL_n(F)` when `F` has an
element `a ≠ 0, 1`.
See more: getz-hahn, p. 10, prose, unnumbered.
Catalogue: nt-con-derived-subgroup. -/
theorem toGL_mem_commutator {a : F} (ha0 : a ≠ 0) (ha1 : a ≠ 1) (M : SpecialLinearGroup ι F) :
    SpecialLinearGroup.toGL M ∈ commutator (GL ι F) := by
  rcases subsingleton_or_nontrivial ι with hι | hι
  · have h1 : SpecialLinearGroup.toGL M = 1 := by
      refine Units.ext (Matrix.ext fun p q => ?_)
      obtain rfl : p = q := Subsingleton.elim p q
      let _ : Unique ι := uniqueOfSubsingleton p
      have hM := M.2
      rw [det_unique, show (default : ι) = p from Subsingleton.elim _ _] at hM
      simpa using hM
    rw [h1]
    exact one_mem _
  · refine SpecialLinearGroup.diagonal_transvection_induction'
      (fun A => SpecialLinearGroup.toGL A ∈ commutator (GL ι F)) M ?_ ?_ ?_
    · intro i j hij c hc
      exact toGL_diag2n_mem_commutator hij hc
    · intro i j hij b
      exact toGL_transvection_mem_commutator ha0 ha1 hij b
    · intro A B hA hB
      rw [map_mul]
      exact mul_mem hA hB

/-- The points clause of `GL_n^der = SL_n`: over a field `F` with an element `a ≠ 0, 1`, the
commutator subgroup of `GL_n(F)` is the kernel of the determinant. (Over `F = 𝔽₂`, `n = 2` it
fails: `GL_2(𝔽₂) ≅ S₃` has commutator subgroup of order `3`.)
See more: getz-hahn, p. 10, prose, unnumbered.
Catalogue: nt-con-derived-subgroup. -/
theorem commutator_GL_eq_ker_det {a : F} (ha0 : a ≠ 0) (ha1 : a ≠ 1) :
    commutator (GL ι F) = (GeneralLinearGroup.det : GL ι F →* Fˣ).ker := by
  refine le_antisymm (Abelianization.commutator_subset_ker _) fun g hg => ?_
  have hdet : (g : Matrix ι ι F).det = 1 := by
    simpa using congrArg Units.val (MonoidHom.mem_ker.mp hg)
  have hg' : g = SpecialLinearGroup.toGL ⟨g, hdet⟩ := Units.ext rfl
  rw [hg']
  exact toGL_mem_commutator ha0 ha1 _

/-- The same, in the form `SL_n(F) = [GL_n(F), GL_n(F)]`: the commutator subgroup of `GL_n(F)` is
the image of `SL_n(F)`, for `F` with an element `a ≠ 0, 1`.
See more: getz-hahn, p. 10, prose, unnumbered.
Catalogue: nt-con-derived-subgroup. -/
theorem commutator_GL_eq_range_toGL {a : F} (ha0 : a ≠ 0) (ha1 : a ≠ 1) :
    commutator (GL ι F) =
      (SpecialLinearGroup.toGL : SpecialLinearGroup ι F →* GL ι F).range := by
  refine le_antisymm (fun g hg => ?_) ?_
  · rw [commutator_GL_eq_ker_det ha0 ha1] at hg
    have hdet : (g : Matrix ι ι F).det = 1 := by
      simpa using congrArg Units.val (MonoidHom.mem_ker.mp hg)
    exact ⟨⟨g, hdet⟩, Units.ext rfl⟩
  · rintro _ ⟨M, rfl⟩
    exact toGL_mem_commutator ha0 ha1 M

/-- At `K̄`, the field of the module's `IsDerivedSubgroup`: `[GL_n(K̄), GL_n(K̄)] = SL_n(K̄)`,
`K̄` the algebraic closure of any field `K` (it is infinite, so it has an element `≠ 0, 1`).
See more: getz-hahn, p. 10, prose, unnumbered.
Catalogue: nt-con-derived-subgroup. -/
theorem commutator_GL_algebraicClosure_eq_range_toGL (K : Type u) [Field K] (n : Type u)
    [Fintype n] [DecidableEq n] :
    commutator (GL n (AlgebraicClosure K)) =
      (SpecialLinearGroup.toGL : SpecialLinearGroup n (AlgebraicClosure K) →* _).range := by
  classical
  obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset (AlgebraicClosure K))
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
  exact commutator_GL_eq_range_toGL ha.1 ha.2

end AlgebraicGeometry.AffineGroupScheme.ReductiveFurtherChecks3
