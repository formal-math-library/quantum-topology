/-
Defining systems of Massey products as unitriangular transports along paths.
-/
import Canon.AlgebraicTopology.MasseyProduct
import Canon.Lemmas.AlgebraicTopology.CochainCup
import Canon.Lemmas.FundamentalGroup.CentralExtensionLift
import Mathlib.GroupTheory.Nilpotent
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Defining systems as transports

A family `a i j` of one-cochains has, on every singular one-simplex `σ`, a unitriangular matrix
with entries `-a i j σ` above the diagonal.  The equations of a defining system say that these
matrices multiply around two-simplices, away from the corners not yet solved.  So the cochain
`∑ a 0 l ∪ a l n` is a cocycle, and a system solved at every place gives a homomorphism of the
fundamental group to unitriangular matrices, whose values on the terms of the lower central
series are concentrated far from the diagonal.

## Main results

* `AlgebraicTopology.Massey.singularCoboundary_cupSum_eq_zero`: the cocycle.
* `AlgebraicTopology.Massey.exists_transport`: the homomorphism of a complete system.
* `AlgebraicTopology.Massey.apply_eq_zero_of_mem_lowerCentralSeries`,
  `AlgebraicTopology.Massey.apply_eq_of_quotient_eq`: its values and nilpotent quotients.
* `AlgebraicTopology.Massey.exists_hom_sub_corner`: two systems that agree off the corner on all
  loops differ at the corner by a homomorphism.
-/

open CategoryTheory Simplicial Opposite
open scoped commutatorElement

universe u

namespace AlgebraicTopology.Massey

variable {X : Type u} [TopologicalSpace X]

/-- The cochain `∑_{i<l<j} a i l ∪ a l j`. -/
noncomputable def cupSum (a : ℕ → ℕ → singularCochain X ℤ 1) (i j : ℕ) :
    singularCochain X ℤ 2 :=
  ∑ l ∈ Finset.Ioo i j, cochainCup (LinearMap.mul ℤ ℤ) 1 1 (a i l) (a l j)

/-- The equations `δ (a i j) = ∑ a i l ∪ a l j` hold for `i < j ≤ n` with `j - i ≤ d`. -/
def IsSystem (n d : ℕ) (a : ℕ → ℕ → singularCochain X ℤ 1) : Prop :=
  ∀ i j : ℕ, i < j → j ≤ n → j ≤ i + d → singularCoboundary ℤ X ℤ 1 (a i j) = cupSum a i j

/-- The equations on a range contain those on a smaller range. -/
theorem IsSystem.mono {n n' d d' : ℕ} {a : ℕ → ℕ → singularCochain X ℤ 1} (h : IsSystem n d a)
    (hn : n' ≤ n) (hd : d' ≤ d) : IsSystem n' d' a :=
  fun i j hij hj hji => h i j hij (hj.trans hn) (hji.trans (by omega))

/-- The value of `a ∪ b` on a two-simplex for two one-cochains. -/
theorem cochainCup_one_one_apply (α β : singularCochain X ℤ 1)
    (τ : (TopCat.toSSet.obj (TopCat.of X)) _⦋2⦌) :
    cochainCup (LinearMap.mul ℤ ℤ) 1 1 α β τ =
      α ((TopCat.toSSet.obj (TopCat.of X)).δ 2 τ) *
        β ((TopCat.toSSet.obj (TopCat.of X)).δ 0 τ) := by
  have h1 : frontFace 1 2 = SimplexCategory.δ 2 := simplexHom_ext_val _ _ (by decide)
  have h2 : backFace 1 2 = SimplexCategory.δ 0 := simplexHom_ext_val _ _ (by decide)
  rw [cochainCup_apply]
  change α ((TopCat.toSSet.obj (TopCat.of X)).map (frontFace 1 2).op τ) *
    β ((TopCat.toSSet.obj (TopCat.of X)).map (backFace 1 2).op τ) = _
  rw [h1, h2]
  rfl

/-- The unitriangular matrix of a family of one-cochains on a one-simplex. -/
noncomputable def matrix (n : ℕ) (a : ℕ → ℕ → singularCochain X ℤ 1)
    (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋1⦌) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ :=
  Matrix.of fun i j => if i < j then -a i j σ else if i = j then 1 else 0

variable {n : ℕ} {a : ℕ → ℕ → singularCochain X ℤ 1}

/-- Above the diagonal the matrix of a simplex has the entries `-a i j σ`. -/
theorem matrix_apply_of_lt {σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋1⦌} {i j : Fin (n + 1)}
    (h : i < j) : matrix n a σ i j = -a i j σ := by
  simp [matrix, h]

/-- The matrix of a simplex has ones on the diagonal. -/
theorem matrix_apply_self {σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋1⦌} (i : Fin (n + 1)) :
    matrix n a σ i i = 1 := by
  simp [matrix]

/-- Below the diagonal the matrix of a simplex is zero. -/
theorem matrix_apply_of_gt {σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋1⦌} {i j : Fin (n + 1)}
    (h : j < i) : matrix n a σ i j = 0 := by
  simp [matrix, not_lt.2 h.le, h.ne']

/-- An entry above the diagonal of a product of two matrices of the family. -/
theorem matrix_mul_apply (σ σ' : (TopCat.toSSet.obj (TopCat.of X)) _⦋1⦌) {i j : Fin (n + 1)}
    (h : i < j) : (matrix n a σ * matrix n a σ') i j =
      -a i j σ - a i j σ' + ∑ l ∈ Finset.Ioo (i : ℕ) j, a i l σ * a l j σ' := by
  rw [Matrix.mul_apply]
  let N : ℕ → ℤ := fun l => if (i : ℕ) < l ∧ l < j then a i l σ * a l j σ' else 0
  have hterm : ∀ l : Fin (n + 1), matrix n a σ i l * matrix n a σ' l j =
      (if l = i then -a i j σ' else 0) + (if l = j then -a i j σ else 0) + N l := by
    intro l
    rcases lt_trichotomy l i with hl | hl | hl
    · rw [matrix_apply_of_gt hl, zero_mul, if_neg hl.ne, if_neg (hl.trans h).ne]
      simp [N, not_lt.2 (Fin.le_def.1 hl.le)]
    · subst hl
      rw [matrix_apply_self, matrix_apply_of_lt h, if_pos rfl, if_neg h.ne]
      simp [N]
    · rcases lt_trichotomy l j with hl' | hl' | hl'
      · rw [matrix_apply_of_lt hl, matrix_apply_of_lt hl', if_neg hl.ne', if_neg hl'.ne]
        simp [N, Fin.lt_def.1 hl, Fin.lt_def.1 hl']
      · subst hl'
        rw [matrix_apply_of_lt hl, matrix_apply_self, if_neg hl.ne', if_pos rfl]
        simp [N]
      · rw [matrix_apply_of_gt hl', mul_zero, if_neg hl.ne', if_neg hl'.ne']
        simp [N, not_lt.2 (Fin.le_def.1 hl'.le)]
  rw [Finset.sum_congr rfl fun l _ => hterm l, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_ite_eq' Finset.univ i, Finset.sum_ite_eq' Finset.univ j]
  simp only [Finset.mem_univ, if_true]
  have hN : ∑ l : Fin (n + 1), N l = ∑ l ∈ Finset.Ioo (i : ℕ) j, a i l σ * a l j σ' := by
    rw [Fin.sum_univ_eq_sum_range N (n + 1), ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext l
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioo]
    have := j.isLt
    omega
  rw [hN]
  ring

/-- The defect of multiplicativity around a two-simplex is the defect of the equation. -/
theorem matrix_triangle_apply (τ : (TopCat.toSSet.obj (TopCat.of X)) _⦋2⦌) {i j : Fin (n + 1)}
    (h : i < j) :
    (matrix n a ((TopCat.toSSet.obj (TopCat.of X)).δ 2 τ) *
        matrix n a ((TopCat.toSSet.obj (TopCat.of X)).δ 0 τ)) i j =
      matrix n a ((TopCat.toSSet.obj (TopCat.of X)).δ 1 τ) i j +
        (cupSum a i j τ - singularCoboundary ℤ X ℤ 1 (a i j) τ) := by
  rw [matrix_mul_apply _ _ h, matrix_apply_of_lt h, singularCoboundary_apply_eq_sum,
    Fin.sum_univ_three, cupSum, Finset.sum_apply]
  simp only [cochainCup_one_one_apply]
  simp
  ring

/-- A product of two matrices of the family is lower triangular with ones on the diagonal. -/
theorem matrix_mul_apply_of_not_lt (σ σ' : (TopCat.toSSet.obj (TopCat.of X)) _⦋1⦌)
    {i j : Fin (n + 1)} (h : ¬ i < j) :
    (matrix n a σ * matrix n a σ') i j = if i = j then 1 else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · rcases (not_lt.1 h).lt_or_eq with hji | rfl
    · rw [matrix_apply_of_gt hji, mul_zero, if_neg hji.ne']
    · rw [matrix_apply_self, matrix_apply_self, if_pos rfl, one_mul]
  · intro l _ hl
    rcases lt_or_gt_of_ne hl with hli | hli
    · rw [matrix_apply_of_gt hli, zero_mul]
    · rw [matrix_apply_of_gt ((not_lt.1 h).trans_lt hli), mul_zero]
  · exact fun hi => absurd (Finset.mem_univ i) hi

/-- Where the equations hold the matrices multiply around two-simplices. -/
theorem IsSystem.matrix_mul {d : ℕ} (ha : IsSystem n d a)
    (τ : (TopCat.toSSet.obj (TopCat.of X)) _⦋2⦌) {i j : Fin (n + 1)} (h : (j : ℕ) ≤ i + d) :
    (matrix n a ((TopCat.toSSet.obj (TopCat.of X)).δ 2 τ) *
        matrix n a ((TopCat.toSSet.obj (TopCat.of X)).δ 0 τ)) i j =
      matrix n a ((TopCat.toSSet.obj (TopCat.of X)).δ 1 τ) i j := by
  by_cases hij : i < j
  · rw [matrix_triangle_apply τ hij, ha i j hij (Nat.lt_succ_iff.1 j.isLt) h, sub_self, add_zero]
  · rw [matrix_mul_apply_of_not_lt _ _ hij]
    simp only [matrix, Matrix.of_apply, if_neg hij]

/-- The last sum of a system solved away from the corner is a cocycle. -/
theorem singularCoboundary_cupSum_eq_zero {d : ℕ} (ha : IsSystem (d + 1) d a) :
    singularCoboundary ℤ X ℤ 2 (cupSum a 0 (d + 1)) = 0 := by
  classical
  let a' : ℕ → ℕ → singularCochain X ℤ 1 := fun i j => if i = 0 ∧ j = d + 1 then 0 else a i j
  have hsum : ∀ i j, j ≤ d + 1 → cupSum a' i j = cupSum a i j := fun i j hj => by
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [Finset.mem_Ioo] at hl
    have h1 : a' i l = a i l := if_neg (by omega)
    have h2 : a' l j = a l j := if_neg (by omega)
    rw [h1, h2]
  have ha' : IsSystem (d + 1) d a' := fun i j hij hj hji => by
    rw [hsum i j hj, show a' i j = a i j from if_neg (by omega)]
    exact ha i j hij hj hji
  let T := matrix (d + 1) a'
  let S := TopCat.toSSet.obj (TopCat.of X)
  have key : ∀ τ : S _⦋2⦌, T (S.δ 2 τ) * T (S.δ 0 τ) =
      T (S.δ 1 τ) + Matrix.single (0 : Fin (d + 2)) (Fin.last (d + 1)) (cupSum a 0 (d + 1) τ) := by
    intro τ
    ext i j
    rw [Matrix.add_apply, Matrix.single_apply]
    by_cases hij : 0 = i ∧ Fin.last (d + 1) = j
    · obtain ⟨rfl, rfl⟩ := hij
      rw [if_pos ⟨rfl, rfl⟩, matrix_triangle_apply τ (Fin.last_pos), hsum _ _ (by simp)]
      have h0 : a' ((0 : Fin (d + 2)) : ℕ) (Fin.last (d + 1)) = 0 := if_pos (by simp)
      rw [h0, map_zero]
      simp [T, S]
    · rw [if_neg hij, add_zero]
      refine ha'.matrix_mul τ ?_
      by_contra hji
      refine hij ⟨?_, ?_⟩ <;>
        · ext
          have := j.isLt
          simp
          omega
  funext ρ
  let c := cupSum a 0 (d + 1)
  have h := congrFun (congrFun (mul_assoc (T (S.δ 2 (S.δ 3 ρ))) (T (S.δ 0 (S.δ 3 ρ)))
    (T (S.δ 0 (S.δ 1 ρ)))) 0) (Fin.last (d + 1))
  have e1 : S.δ 0 (S.δ 1 ρ) = S.δ 0 (S.δ 0 ρ) :=
    S.δ_comp_δ_apply (n := 1) (i := 0) (j := 0) le_rfl ρ
  have e2 : S.δ 0 (S.δ 3 ρ) = S.δ 2 (S.δ 0 ρ) :=
    S.δ_comp_δ_apply (n := 1) (i := 0) (j := 2) (by decide) ρ
  have e3 : S.δ 0 (S.δ 2 ρ) = S.δ 1 (S.δ 0 ρ) :=
    S.δ_comp_δ_apply (n := 1) (i := 0) (j := 1) (by decide) ρ
  have e4 : S.δ 1 (S.δ 3 ρ) = S.δ 2 (S.δ 1 ρ) :=
    S.δ_comp_δ_apply (n := 1) (i := 1) (j := 2) (by decide) ρ
  have e5 : S.δ 1 (S.δ 2 ρ) = S.δ 1 (S.δ 1 ρ) :=
    S.δ_comp_δ_apply (n := 1) (i := 1) (j := 1) le_rfl ρ
  have e6 : S.δ 2 (S.δ 3 ρ) = S.δ 2 (S.δ 2 ρ) :=
    S.δ_comp_δ_apply (n := 1) (i := 2) (j := 2) le_rfl ρ
  rw [key (S.δ 3 ρ), add_mul, e4, key (S.δ 1 ρ), e1, e2, key (S.δ 0 ρ), ← e3, mul_add, e6,
    key (S.δ 2 ρ), e5, Matrix.add_apply, Matrix.add_apply, Matrix.add_apply, Matrix.add_apply,
    Matrix.single_mul_apply_same, Matrix.mul_single_apply_same, Matrix.single_apply_same,
    Matrix.single_apply_same] at h
  simp only [T, matrix_apply_self, mul_one, one_mul] at h
  rw [singularCoboundary_apply_eq_sum, Fin.sum_univ_four]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one,
    show ((3 : Fin 4) : ℕ) = 3 from rfl, show ((-1 : ℤ) ^ 2) = 1 by norm_num,
    show ((-1 : ℤ) ^ 3) = -1 by norm_num, one_zsmul, neg_one_zsmul, Pi.zero_apply]
  linarith

/-- Invertible matrices which, with their inverses, agree with the identity within `m` places
above the diagonal and below it. -/
def level (n m : ℕ) : Subgroup (Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)ˣ where
  carrier := {g | ∀ i j : Fin (n + 1), (j : ℕ) ≤ i + m →
    (g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) i j = (1 : Matrix _ _ ℤ) i j ∧
    ((g⁻¹ : (Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)ˣ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) i j =
      (1 : Matrix _ _ ℤ) i j}
  one_mem' := by simp
  inv_mem' := fun {g} hg i j h => by simpa using (hg i j h).symm
  mul_mem' := fun {g g'} hg hg' i j h => by
    have key : ∀ A B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ,
        (∀ p q : Fin (n + 1), (q : ℕ) ≤ p + m → A p q = (1 : Matrix _ _ ℤ) p q) →
        (∀ p q : Fin (n + 1), (q : ℕ) ≤ p + m → B p q = (1 : Matrix _ _ ℤ) p q) →
          (A * B) i j = (1 : Matrix _ _ ℤ) i j := by
      intro A B hA hB
      rw [Matrix.mul_apply, Finset.sum_eq_single i]
      · rw [hA i i (Nat.le_add_right _ _), hB i j h, Matrix.one_apply_eq, one_mul]
      · intro l _ hl
        by_cases hli : (l : ℕ) ≤ i + m
        · rw [hA i l hli, Matrix.one_apply_ne (Ne.symm hl), zero_mul]
        · rw [hB l j (by omega), Matrix.one_apply_ne (fun hlj => hli (by rw [hlj]; exact h)),
            mul_zero]
      · exact fun hi => absurd (Finset.mem_univ i) hi
    refine ⟨?_, ?_⟩
    · rw [Units.val_mul]
      exact key _ _ (fun p q hpq => (hg p q hpq).1) fun p q hpq => (hg' p q hpq).1
    · rw [mul_inv_rev, Units.val_mul]
      exact key _ _ (fun p q hpq => (hg' p q hpq).2) fun p q hpq => (hg p q hpq).2

/-- A commutator with an element of level zero raises the level by one. -/
theorem commutator_mem_level {m : ℕ} {g h : (Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)ˣ}
    (hg : g ∈ level n m) (hh : h ∈ level n 0) : ⁅g, h⁆ ∈ level n (m + 1) := by
  have cm : ∀ A B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ,
      (∀ p q : Fin (n + 1), (q : ℕ) ≤ p + m → A p q = (1 : Matrix _ _ ℤ) p q) →
      (∀ p q : Fin (n + 1), (q : ℕ) ≤ p + 0 → B p q = (1 : Matrix _ _ ℤ) p q) →
      ∀ i j : Fin (n + 1), (j : ℕ) ≤ i + (m + 1) → (A * B) i j = (B * A) i j := by
    intro A B hA hB i j hij
    have e : A * B - B * A = (A - 1) * (B - 1) - (B - 1) * (A - 1) := by noncomm_ring
    have z : ∀ (P Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) (r s : ℕ), r + s = m →
        (∀ p q : Fin (n + 1), (q : ℕ) ≤ p + r → P p q = 0) →
        (∀ p q : Fin (n + 1), (q : ℕ) ≤ p + s → Q p q = 0) → (P * Q) i j = 0 := by
      intro P Q r s hrs hP hQ
      refine (Matrix.mul_apply).trans (Finset.sum_eq_zero fun l _ => ?_)
      by_cases hl : (l : ℕ) ≤ i + r
      · rw [hP i l hl, zero_mul]
      · rw [hQ l j (by omega), mul_zero]
    have hA' : ∀ p q : Fin (n + 1), (q : ℕ) ≤ p + m → (A - 1) p q = 0 := fun p q hpq => by
      rw [Matrix.sub_apply, hA p q hpq, sub_self]
    have hB' : ∀ p q : Fin (n + 1), (q : ℕ) ≤ p + 0 → (B - 1) p q = 0 := fun p q hpq => by
      rw [Matrix.sub_apply, hB p q hpq, sub_self]
    rw [← sub_eq_zero, ← Matrix.sub_apply, e, Matrix.sub_apply,
      z _ _ m 0 rfl hA' hB', z _ _ 0 m (zero_add m) hB' hA', sub_self]
  intro i j hij
  have key : ∀ u v : (Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)ˣ, u ∈ level n 0 → v ∈ level n 0 →
      (∀ p q : Fin (n + 1), (q : ℕ) ≤ p + (m + 1) →
        ((u * v : (Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)ˣ) : Matrix _ _ ℤ) p q =
          ((v * u : (Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)ˣ) : Matrix _ _ ℤ) p q) →
      ((⁅u, v⁆ : (Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)ˣ) : Matrix _ _ ℤ) i j =
        (1 : Matrix _ _ ℤ) i j := by
    intro u v hu hv huv
    have e : ((⁅u, v⁆ : (Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)ˣ) : Matrix _ _ ℤ) =
        1 + (((u * v : (Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)ˣ) : Matrix _ _ ℤ) -
          ((v * u : (Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)ˣ) : Matrix _ _ ℤ)) *
            Units.val (v * u)⁻¹ := by
      rw [sub_mul, Units.mul_inv, add_sub_cancel, ← Units.val_mul, commutatorElement_def,
        mul_inv_rev, ← mul_assoc]
    rw [e, Matrix.add_apply, Matrix.mul_apply, Finset.sum_eq_zero, add_zero]
    intro l _
    by_cases hl : (l : ℕ) ≤ i + (m + 1)
    · rw [Matrix.sub_apply, huv i l hl, sub_self, zero_mul]
    · have hlj : (j : ℕ) ≤ l + 0 := by omega
      rw [((level n 0).inv_mem ((level n 0).mul_mem hv hu) l j hlj).1,
        Matrix.one_apply_ne (fun hlj' => hl (by rw [hlj']; exact hij)), mul_zero]
  have hg0 : g ∈ level n 0 := fun p q hpq => hg p q (by omega)
  have hgh : ∀ p q : Fin (n + 1), (q : ℕ) ≤ p + (m + 1) →
      ((g * h : (Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)ˣ) : Matrix _ _ ℤ) p q =
        ((h * g : (Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)ˣ) : Matrix _ _ ℤ) p q := fun p q hpq => by
    simp only [Units.val_mul]
    exact cm _ _ (fun a b hab => (hg a b hab).1) (fun a b hab => (hh a b hab).1) p q hpq
  refine ⟨key g h hg0 hh hgh, ?_⟩
  rw [commutatorElement_inv]
  exact key h g hh hg0 fun p q hpq => (hgh p q hpq).symm

/-- A homomorphism to unitriangular matrices sends each term of the lower central series into
the corresponding level. -/
theorem map_lowerCentralSeries_le_level {G : Type*} [Group G]
    (θ : G →* (Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)ˣ) (hθ : ∀ x, θ x ∈ level n 0) :
    ∀ m, ∀ x ∈ (⊤ : Subgroup G).lowerCentralSeries m, θ x ∈ level n m := by
  intro m
  induction m with
  | zero => exact fun x _ => hθ x
  | succ m ih =>
    intro x hx
    have hle : ⁅(⊤ : Subgroup G).lowerCentralSeries m, ⊤⁆ ≤ (level n (m + 1)).comap θ := by
      rw [Subgroup.commutator_le]
      intro y hy z _
      rw [Subgroup.mem_comap, map_commutatorElement]
      exact commutator_mem_level (ih y hy) (hθ z)
    exact hle hx

/-- The homomorphism to unitriangular matrices of a complete system: the inverse of the value on
a loop is the matrix of the system on its simplex. -/
theorem exists_transport (ha : IsSystem n n a) (x : X) :
    ∃ θ : FundamentalGroup X x →* (Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)ˣ,
      (∀ g, θ g ∈ level n 0) ∧ ∀ γ : Path x x,
        (((θ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)))⁻¹ :
          (Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)ˣ) : Matrix _ _ ℤ) =
            matrix n a (Hurewicz.pathSimplex γ) := by
  have hdet : ∀ σ, IsUnit (matrix n a σ) := fun σ => by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_of_isUpperTriangular]
    · simp [matrix_apply_self]
    · exact fun i j hij => matrix_apply_of_gt hij
  let e : (TopCat.toSSet.obj (TopCat.of X)) _⦋1⦌ → (Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)ˣ :=
    fun σ => (hdet σ).unit⁻¹
  obtain ⟨θ, hθ⟩ := FundamentalGroup.exists_hom_of_triangle x e fun τ => by
    simp only [e]
    rw [← mul_inv_rev, inv_inj]
    refine Units.ext (Matrix.ext fun i j => ?_)
    simp only [IsUnit.unit_spec, Units.val_mul]
    exact (ha.matrix_mul τ (by omega)).symm
  have hval : ∀ γ : Path x x,
      (((θ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)))⁻¹ :
        (Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)ˣ) : Matrix _ _ ℤ) =
          matrix n a (Hurewicz.pathSimplex γ) := fun γ => by
    simp [hθ, e]
  refine ⟨θ, fun g i j hij => ?_, hval⟩
  obtain ⟨γ, hγ⟩ := Quotient.exists_rep (FundamentalGroup.toPath g)
  obtain rfl : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) = g :=
    congrArg FundamentalGroup.fromPath hγ
  have hT : ∀ (δ : Path x x) (p q : Fin (n + 1)), (q : ℕ) ≤ p + 0 →
      matrix n a (Hurewicz.pathSimplex δ) p q = (1 : Matrix _ _ ℤ) p q := fun δ p q hpq => by
    rcases (show q ≤ p from Fin.le_def.2 (by omega)).lt_or_eq with h | rfl
    · rw [matrix_apply_of_gt h, Matrix.one_apply_ne h.ne']
    · rw [matrix_apply_self, Matrix.one_apply_eq]
  refine ⟨?_, (congrFun (congrFun (hval γ) i) j).trans (hT γ i j hij)⟩
  have hrev := hval γ.symm
  rw [show FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ.symm) =
    (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))⁻¹ from rfl, map_inv, inv_inv] at hrev
  exact (congrFun (congrFun hrev i) j).trans (hT γ.symm i j hij)

/-- A complete system vanishes close to the diagonal on the loops of a term of the lower central
series. -/
theorem apply_eq_zero_of_mem_lowerCentralSeries (ha : IsSystem n n a) {x : X} (γ : Path x x)
    {m : ℕ} (hγ : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) ∈
      (⊤ : Subgroup (FundamentalGroup X x)).lowerCentralSeries m)
    {i j : ℕ} (hij : i < j) (hj : j ≤ n) (hm : j ≤ i + m) :
    a i j (Hurewicz.pathSimplex γ) = 0 := by
  obtain ⟨θ, hθ, hval⟩ := exists_transport ha x
  have h := (map_lowerCentralSeries_le_level θ hθ m _ hγ ⟨i, by omega⟩ ⟨j, by omega⟩ hm).2
  rw [hval γ, matrix_apply_of_lt (show (⟨i, _⟩ : Fin (n + 1)) < ⟨j, _⟩ from hij),
    Matrix.one_apply_ne (Fin.ne_of_lt (show (⟨i, _⟩ : Fin (n + 1)) < ⟨j, _⟩ from hij))] at h
  exact neg_eq_zero.1 h

/-- A complete system takes the same values on loops with the same class modulo a term of the
lower central series beyond its length. -/
theorem apply_eq_of_quotient_eq (ha : IsSystem n n a) {x : X} (γ δ : Path x x)
    (h : (QuotientGroup.mk (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) :
        FundamentalGroup X x ⧸ (⊤ : Subgroup (FundamentalGroup X x)).lowerCentralSeries n) =
      QuotientGroup.mk (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk δ)))
    {i j : ℕ} (hij : i < j) (hj : j ≤ n) :
    a i j (Hurewicz.pathSimplex γ) = a i j (Hurewicz.pathSimplex δ) := by
  obtain ⟨θ, hθ, hval⟩ := exists_transport ha x
  have hmem := map_lowerCentralSeries_le_level θ hθ n _ (QuotientGroup.eq.1 h)
  have h1 : θ ((FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))⁻¹ *
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk δ)) = 1 :=
    Units.ext (Matrix.ext fun p q => (hmem p q (by have := q.isLt; omega)).1)
  rw [map_mul, map_inv, inv_mul_eq_one] at h1
  have h2 := congrFun (congrFun (((hval γ).symm.trans (by rw [h1])).trans (hval δ))
    ⟨i, by omega⟩) ⟨j, by omega⟩
  rw [matrix_apply_of_lt (show (⟨i, _⟩ : Fin (n + 1)) < ⟨j, _⟩ from hij),
    matrix_apply_of_lt (show (⟨i, _⟩ : Fin (n + 1)) < ⟨j, _⟩ from hij)] at h2
  exact neg_inj.1 h2

/-- The value of a complete system on a concatenation of loops. -/
theorem apply_trans (ha : IsSystem n n a) {x : X} (γ δ : Path x x) {i j : ℕ} (hij : i < j)
    (hj : j ≤ n) :
    a i j (Hurewicz.pathSimplex (γ.trans δ)) =
      a i j (Hurewicz.pathSimplex γ) + a i j (Hurewicz.pathSimplex δ) -
        ∑ l ∈ Finset.Ioo i j,
          a i l (Hurewicz.pathSimplex γ) * a l j (Hurewicz.pathSimplex δ) := by
  obtain ⟨θ, -, hval⟩ := exists_transport ha x
  have h : matrix n a (Hurewicz.pathSimplex (γ.trans δ)) =
      matrix n a (Hurewicz.pathSimplex γ) * matrix n a (Hurewicz.pathSimplex δ) := by
    rw [← hval, ← hval, ← hval, ← Units.val_mul, ← mul_inv_rev, ← map_mul]
    rfl
  have hlt : (⟨i, by omega⟩ : Fin (n + 1)) < ⟨j, by omega⟩ := hij
  have h2 := congrFun (congrFun h ⟨i, by omega⟩) ⟨j, by omega⟩
  rw [matrix_apply_of_lt hlt, matrix_mul_apply _ _ hlt] at h2
  simp only at h2
  linarith

/-- Two complete systems that agree off the corner on all loops differ at the corner by a
homomorphism of the fundamental group. -/
theorem exists_hom_sub_corner {b : ℕ → ℕ → singularCochain X ℤ 1} (hn : 0 < n)
    (ha : IsSystem n n a) (hb : IsSystem n n b) (x : X)
    (h : ∀ (γ : Path x x) (i j : ℕ), i < j → j ≤ n → ¬(i = 0 ∧ j = n) →
      a i j (Hurewicz.pathSimplex γ) = b i j (Hurewicz.pathSimplex γ)) :
    ∃ χ : Additive (FundamentalGroup X x) →+ ℤ, ∀ γ : Path x x,
      χ (Additive.ofMul (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))) =
        a 0 n (Hurewicz.pathSimplex γ) - b 0 n (Hurewicz.pathSimplex γ) := by
  obtain ⟨θ, -, hθ⟩ := exists_transport ha x
  obtain ⟨θ', -, hθ'⟩ := exists_transport hb x
  let f : FundamentalGroup X x → ℤ := fun g =>
    ((θ' g)⁻¹ : (Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)ˣ).val 0 (Fin.last n) -
      ((θ g)⁻¹ : (Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)ˣ).val 0 (Fin.last n)
  have hlt : (0 : Fin (n + 1)) < Fin.last n := hn
  have hf : ∀ γ : Path x x, f (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
      a 0 n (Hurewicz.pathSimplex γ) - b 0 n (Hurewicz.pathSimplex γ) := fun γ => by
    simp only [f, hθ, hθ', matrix_apply_of_lt hlt, Fin.val_zero, Fin.val_last]
    ring
  have hmul : ∀ g g', f (g * g') = f g + f g' := by
    intro g g'
    obtain ⟨γ, hγ⟩ := Quotient.exists_rep (FundamentalGroup.toPath g)
    obtain rfl : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) = g :=
      congrArg FundamentalGroup.fromPath hγ
    obtain ⟨δ, hδ⟩ := Quotient.exists_rep (FundamentalGroup.toPath g')
    obtain rfl : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk δ) = g' :=
      congrArg FundamentalGroup.fromPath hδ
    rw [show FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) *
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk δ) =
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (δ.trans γ)) from rfl,
      hf, hf, hf, apply_trans ha δ γ hn le_rfl, apply_trans hb δ γ hn le_rfl]
    have hs : ∑ l ∈ Finset.Ioo 0 n,
          a 0 l (Hurewicz.pathSimplex δ) * a l n (Hurewicz.pathSimplex γ) =
        ∑ l ∈ Finset.Ioo 0 n,
          b 0 l (Hurewicz.pathSimplex δ) * b l n (Hurewicz.pathSimplex γ) :=
      Finset.sum_congr rfl fun l hl => by
        rw [Finset.mem_Ioo] at hl
        rw [h δ 0 l hl.1 hl.2.le (by omega), h γ l n hl.2 le_rfl (by omega)]
    rw [hs]
    ring
  exact ⟨AddMonoidHom.mk' (fun g => f g.toMul) fun g g' => hmul _ _, hf⟩

end AlgebraicTopology.Massey
