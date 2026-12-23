import Canon.Cluster.Scattering.ClassicalConsistent.Sanity
import Canon.Cluster.Scattering.ClusterDiagram
import Canon.Cluster.Scattering.PrincipalCoefficients
import Canon.Lemmas.Cluster.LineDiagram
import Mathlib.Tactic.FinCases

/-!
# Tests for fixed data with principal coefficients

The blocks of the matrix and the lcm of the doubled multipliers; the columns are the exponents
`(p*(e j), e j)`; the doubled data keep skew-symmetry and multipliers and always satisfy the
Injectivity Assumption, also where the given data do not; types `A₁` and `B₂`.
-/

namespace Cluster.PrincipalCoefficientsSanity

open Matrix Cluster.WallSanity Cluster.ConsistentSanity Cluster.ClassicalConsistentSanity

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ex : Finset ι}

/-- The exchangeable index of `Γ_prin` over an exchangeable index `j`. -/
def lifted (j : ex) : (ex.map Function.Embedding.inl : Finset (ι ⊕ ι)) :=
  ⟨Sum.inl j, Finset.mem_map_of_mem _ j.2⟩

omit [Fintype ι] [DecidableEq ι] in
/-- Every exchangeable index of `Γ_prin` lies over one of `Γ`, in the first copy. -/
theorem exists_eq_lifted (j : (ex.map Function.Embedding.inl : Finset (ι ⊕ ι))) :
    ∃ i : ex, j = lifted i := by
  obtain ⟨i, hi, hij⟩ := Finset.mem_map.1 j.2
  exact ⟨⟨i, hi⟩, Subtype.ext hij.symm⟩

/-- The first block is `B`: the form on `N ⊕ 0` is that of `N`. -/
theorem principalCoefficientMatrix_inl (B : Matrix ι ex ℤ) (d : ι → ℕ+) (i : ι) (j : ex) :
    principalCoefficientMatrix B d (Sum.inl i) (lifted j) = B i j := by
  simp [principalCoefficientMatrix, lifted]

/-- The second block is diagonal with the entries `D / d j`: the pairing of `e j` with `f i`. -/
theorem principalCoefficientMatrix_inr (B : Matrix ι ex ℤ) (d : ι → ℕ+) (i : ι) (j : ex) :
    principalCoefficientMatrix B d (Sum.inr i) (lifted j) =
      if i = j then ((multiplierLcm d / d i : ℕ) : ℤ) else 0 := by
  by_cases h : i = j <;> simp [principalCoefficientMatrix, lifted, h]

omit [DecidableEq ι] in
/-- The multipliers on two copies have the same lcm. -/
theorem multiplierLcm_elim (d : ι → ℕ+) : multiplierLcm (Sum.elim d d) = multiplierLcm d := by
  refine Nat.dvd_antisymm (Finset.lcm_dvd fun i _ => ?_) (Finset.lcm_dvd fun i _ => ?_)
  · rcases i with i | i <;> exact dvd_multiplierLcm d i
  · exact dvd_multiplierLcm (Sum.elim d d) (Sum.inl i)

/-- The column of `j` is the point `ṽ j = (v j, e j)` of `M° ⊕ N`, for a column `v j` of `B`
that is the point of `M°` with the coordinates `v`. -/
theorem principalCoefficientMatrix_column (B : Matrix ι ex ℤ) (d : ι → ℕ+) (j : ex) (v : ι → ℤ)
    (hv : ∀ i, B i j = dualBasisPoint d v i) :
    (fun x => principalCoefficientMatrix B d x (lifted j)) =
      dualBasisPoint (Sum.elim d d) (Sum.elim v (Pi.single (j : ι) 1)) := by
  funext x
  rcases x with i | i
  · rw [principalCoefficientMatrix_inl, hv, dualBasisPoint, dualBasisPoint, multiplierLcm_elim]
    rfl
  · rw [principalCoefficientMatrix_inr, dualBasisPoint, multiplierLcm_elim]
    by_cases h : i = j
    · subst h
      simp
    · simp [h]

/-- The doubled data are skew-symmetric on the exchangeable indices and have the multipliers
`d` on both copies, when the given data do. -/
theorem skew_and_hasMultipliers {B : Matrix ι ex ℤ} {d : ι → ℕ+} (hB : HasMultipliers B d)
    (hs : ∀ i j : ex, B i j = -B j i) :
    (∀ i j : (ex.map Function.Embedding.inl : Finset (ι ⊕ ι)),
      principalCoefficientMatrix B d i j = -principalCoefficientMatrix B d j i) ∧
      HasMultipliers (principalCoefficientMatrix B d) (Sum.elim d d) := by
  refine ⟨fun i j => ?_, fun x j => ?_⟩
  · obtain ⟨i, rfl⟩ := exists_eq_lifted i
    obtain ⟨j, rfl⟩ := exists_eq_lifted j
    change principalCoefficientMatrix B d (Sum.inl i.1) (lifted j) =
      -principalCoefficientMatrix B d (Sum.inl j.1) (lifted i)
    rw [principalCoefficientMatrix_inl, principalCoefficientMatrix_inl, hs]
  · obtain ⟨j, rfl⟩ := exists_eq_lifted j
    have hd : ∀ i, (multiplierLcm d : ℤ) ∣ (d i : ℕ) * ((multiplierLcm d / d i : ℕ) : ℤ) := by
      intro i
      rw [← Nat.cast_mul, Nat.mul_div_cancel' (dvd_multiplierLcm d i)]
    rw [multiplierLcm_elim]
    rcases x with i | i
    · rw [principalCoefficientMatrix_inl]
      exact hB i j
    · rw [principalCoefficientMatrix_inr]
      by_cases h : i = j
      · rw [if_pos h, h]
        simpa [lifted] using hd j
      · simp [h]

/-- The Injectivity Assumption holds with principal coefficients, whatever the given data. -/
theorem principalCoefficientMatrix_injective (B : Matrix ι ex ℤ) (d : ι → ℕ+) :
    Function.Injective (principalCoefficientMatrix B d).mulVec := by
  intro x y h
  funext j
  obtain ⟨i, rfl⟩ := exists_eq_lifted j
  have h1 := congrFun h (Sum.inr (i : ι))
  simp only [Matrix.mulVec, dotProduct] at h1
  rw [Finset.sum_eq_single (lifted i), Finset.sum_eq_single (lifted i)] at h1
  · rw [principalCoefficientMatrix_inr, if_pos rfl] at h1
    refine mul_left_cancel₀ ?_ h1
    have h2 : 0 < multiplierLcm d / d (i : ι) := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero
      (by simp [multiplierLcm, Finset.lcm_eq_zero_iff])) (dvd_multiplierLcm d i)) (d i).pos
    exact_mod_cast h2.ne'
  all_goals first
    | intro b _ hb
      obtain ⟨b, rfl⟩ := exists_eq_lifted b
      rw [principalCoefficientMatrix_inr, if_neg, zero_mul]
      exact fun hc => hb (congrArg lifted (Subtype.ext hc.symm))
    | simp

/-- Example. Type `A₁` without coefficients has no wall, as its form is zero, and with principal
coefficients it satisfies the Injectivity Assumption. -/
theorem a1Free_principal :
    ¬ Function.Injective a1FreeB.mulVec ∧
      Function.Injective (principalCoefficientMatrix a1FreeB 1).mulVec := by
  refine ⟨fun h => ?_, principalCoefficientMatrix_injective _ _⟩
  have := @h (fun _ => 1) 0 (by funext i; simp [a1FreeB, Matrix.mulVec, dotProduct])
  exact one_ne_zero (congrFun this ⟨0, Finset.mem_univ _⟩)

/-- Values. In type `B₂`, with the multipliers `(1, 2)`, the new block is `diag (2, 1)`. -/
theorem b2_values :
    principalCoefficientMatrix b2B b2d (Sum.inr 0) (lifted ⟨0, Finset.mem_univ _⟩) = 2 ∧
      principalCoefficientMatrix b2B b2d (Sum.inr 1) (lifted ⟨1, Finset.mem_univ _⟩) = 1 ∧
      principalCoefficientMatrix b2B b2d (Sum.inr 1) (lifted ⟨0, Finset.mem_univ _⟩) = 0 ∧
      principalCoefficientMatrix b2B b2d (Sum.inl 1) (lifted ⟨0, Finset.mem_univ _⟩) =
        b2B 1 ⟨0, Finset.mem_univ _⟩ := by
  simp only [principalCoefficientMatrix_inl, principalCoefficientMatrix_inr, multiplierLcm_b2d]
  simp [b2d]

/-- Value. For the matrix of the line with the multipliers `(1, 2)` the first entry of the new
block is `2`: the multipliers rescale it. -/
theorem line_value :
    principalCoefficientMatrix lineB ![1, 2] (Sum.inr 0) (lifted ⟨0, Finset.mem_univ _⟩) = 2 := by
  rw [principalCoefficientMatrix_inr, if_pos rfl]
  have hD : multiplierLcm (![1, 2] : Fin 2 → ℕ+) = 2 := by decide
  rw [hD]
  rfl

end Cluster.PrincipalCoefficientsSanity
