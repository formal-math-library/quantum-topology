/-
Exponent sums and the homology matrix of a pair of free bases.
-/
import Canon.Casson.Heegaard

/-!
# Exponent sums and the homology matrix

Elementary rules for the exponent sums with respect to a free basis, and the behaviour of the
determinant of the homology matrix of Casson's conventions when the bases are reordered.

## Main results

* `Casson.exponentSum_transvection`: exponent sums after a transvection of the basis.
* `Casson.det_homologyMatrix_reindex`: the homology determinant of reordered bases.
-/

namespace Casson

open IsCassonOrientation

section ExponentSum

variable {g : ℕ} {G : Type*} [Group G] (x : FreeGroupBasis (Fin g) G)

/-- A basis element has exponent sum `1` with respect to itself and `0` with respect to
the others. -/
theorem exponentSum_basis (j : Fin g) : exponentSum x (x j) = Pi.single j 1 := by
  simp [exponentSum]

/-- Exponent sums add up under multiplication. -/
theorem exponentSum_mul (γ δ : G) :
    exponentSum x (γ * δ) = exponentSum x γ + exponentSum x δ := by
  simp [exponentSum]

/-- The unit element has exponent sums `0`. -/
theorem exponentSum_one : exponentSum x (1 : G) = 0 := by
  simp [exponentSum]

/-- Inversion changes the sign of the exponent sums. -/
theorem exponentSum_inv (γ : G) : exponentSum x γ⁻¹ = -exponentSum x γ := by
  simp [exponentSum]

/-- Commutators have exponent sums `0`: the exponent sums only depend on the class in
the abelianisation, the first homology group. -/
theorem exponentSum_commutator (γ δ : G) : exponentSum x (γ * δ * γ⁻¹ * δ⁻¹) = 0 := by
  rw [exponentSum_mul, exponentSum_mul, exponentSum_mul, exponentSum_inv, exponentSum_inv]
  abel

end ExponentSum

variable {g : ℕ} {G : Type*} [Group G]

/-- If the free basis `x'` is obtained from the free basis
`x` by replacing `x j` by `x j * x i`, `i ≠ j`, the exponent sums of an element with respect to
`x` are its exponent sums with respect to `x'`, except that the exponent sum of `x' j` is added
to that of `x' i`. -/
theorem exponentSum_transvection {x x' : FreeGroupBasis (Fin g) G} {i j : Fin g} (hij : i ≠ j)
    (hj : x' j = x j * x i) (hk : ∀ l, l ≠ j → x' l = x l) (γ : G) (q : Fin g) :
    exponentSum x γ q = exponentSum x' γ q + if q = i then exponentSum x' γ j else 0 := by
  let φ₁ : G →* Multiplicative (Fin g → ℤ) :=
    { toFun := fun γ => Multiplicative.ofAdd (exponentSum x γ)
      map_one' := by rw [exponentSum_one]; rfl
      map_mul' := fun a b => by rw [exponentSum_mul]; rfl }
  let φ₂ : G →* Multiplicative (Fin g → ℤ) :=
    { toFun := fun γ => Multiplicative.ofAdd fun q =>
        exponentSum x' γ q + if q = i then exponentSum x' γ j else 0
      map_one' := by
        rw [exponentSum_one]
        exact congrArg Multiplicative.ofAdd (funext fun q => by simp)
      map_mul' := fun a b => by
        rw [exponentSum_mul, ← ofAdd_add]
        refine congrArg Multiplicative.ofAdd (funext fun q => ?_)
        by_cases hq : q = i
        · simp [hq]
          ring
        · simp [hq] }
  have h : φ₁ = φ₂ := x'.ext_hom _ _ fun l => by
    refine congrArg Multiplicative.ofAdd (funext fun q => ?_)
    by_cases hl : l = j
    · subst hl
      rw [hj, exponentSum_mul, exponentSum_basis, exponentSum_basis, ← hj, exponentSum_basis]
      by_cases hq : q = i
      · subst hq
        simp [hij]
      · simp [hq]
    · rw [hk l hl, exponentSum_basis, ← hk l hl, exponentSum_basis]
      by_cases hq : q = i
      · subst hq
        simp [hl]
      · simp [hq]
  exact congrFun (congrArg Multiplicative.toAdd (DFunLike.congr_fun h γ)) q

/-- The exponent sums with respect to a free basis whose elements are
reordered are the exponent sums with respect to the basis, reordered in the same way. -/
theorem exponentSum_reindex (x : FreeGroupBasis (Fin g) G) (e : Fin g ≃ Fin g) (γ : G)
    (q : Fin g) : exponentSum (x.reindex e) γ q = exponentSum x γ (e.symm q) := by
  let φ₁ : G →* Multiplicative (Fin g → ℤ) :=
    { toFun := fun γ => Multiplicative.ofAdd (exponentSum (x.reindex e) γ)
      map_one' := by rw [exponentSum_one]; rfl
      map_mul' := fun a b => by rw [exponentSum_mul]; rfl }
  let φ₂ : G →* Multiplicative (Fin g → ℤ) :=
    { toFun := fun γ => Multiplicative.ofAdd fun q => exponentSum x γ (e.symm q)
      map_one' := by rw [exponentSum_one]; rfl
      map_mul' := fun a b => by rw [exponentSum_mul]; rfl }
  have h : φ₁ = φ₂ := (x.reindex e).ext_hom _ _ fun l => by
    refine congrArg Multiplicative.ofAdd (funext fun q => ?_)
    rw [exponentSum_basis, FreeGroupBasis.reindex_apply, exponentSum_basis]
    by_cases hq : q = l
    · subst hq
      simp
    · have hq' : e.symm q ≠ e.symm l := fun h => hq (e.symm.injective h)
      simp [hq, hq']
  exact congrFun (congrArg Multiplicative.toAdd (DFunLike.congr_fun h γ)) q

/-- When the elements of the free bases of the two groups are reordered
by permutations `e₁`, `e₂`, the rows of the homology matrix are permuted and its determinant is
multiplied by the signs of `e₁` and `e₂`. -/
theorem det_homologyMatrix_reindex {g : ℕ} {F G₁ G₂ : Type*} [Group F] [Group G₁] [Group G₂]
    (c : Fin (2 * g) → F) (x₁ : FreeGroupBasis (Fin g) G₁) (x₂ : FreeGroupBasis (Fin g) G₂)
    (j₁ : F →* G₁) (j₂ : F →* G₂) (e₁ e₂ : Equiv.Perm (Fin g)) :
    (homologyMatrix c (x₁.reindex e₁) (x₂.reindex e₂) j₁ j₂).det =
      Equiv.Perm.sign e₁ * Equiv.Perm.sign e₂ * (homologyMatrix c x₁ x₂ j₁ j₂).det := by
  set τ : Fin g ⊕ Fin g ≃ Fin (2 * g) := finSumFinEquiv.trans (finCongr (two_mul g).symm) with hτ
  have hl : ∀ (y₁ : FreeGroupBasis (Fin g) G₁) (y₂ : FreeGroupBasis (Fin g) G₂) (q : Fin g)
      (s : Fin (2 * g)), homologyMatrix c y₁ y₂ j₁ j₂ (τ (Sum.inl q)) s =
        exponentSum y₁ (j₁ (c s)) q := fun y₁ y₂ q s => by
    have hq : ((τ (Sum.inl q) : Fin (2 * g)) : ℕ) = q := rfl
    have hlt : ((τ (Sum.inl q) : Fin (2 * g)) : ℕ) < g := by rw [hq]; exact q.2
    simp only [homologyMatrix, Matrix.of_apply, dif_pos hlt]
    rfl
  have hr : ∀ (y₁ : FreeGroupBasis (Fin g) G₁) (y₂ : FreeGroupBasis (Fin g) G₂) (q : Fin g)
      (s : Fin (2 * g)), homologyMatrix c y₁ y₂ j₁ j₂ (τ (Sum.inr q)) s =
        exponentSum y₂ (j₂ (c s)) q := fun y₁ y₂ q s => by
    have hq : ((τ (Sum.inr q) : Fin (2 * g)) : ℕ) = g + q := rfl
    have hlt : ¬ ((τ (Sum.inr q) : Fin (2 * g)) : ℕ) < g := by rw [hq]; omega
    simp only [homologyMatrix, Matrix.of_apply, dif_neg hlt]
    congr 1
    exact Fin.ext (by simp [hq])
  have hM : (homologyMatrix c (x₁.reindex e₁) (x₂.reindex e₂) j₁ j₂).submatrix τ τ =
      ((homologyMatrix c x₁ x₂ j₁ j₂).submatrix τ τ).submatrix
        (Equiv.sumCongr e₁.symm e₂.symm) id := by
    ext q s
    rcases q with q | q
    · simp only [Matrix.submatrix_apply, id_eq, Equiv.sumCongr_apply, Sum.map_inl, hl,
        exponentSum_reindex]
    · simp only [Matrix.submatrix_apply, id_eq, Equiv.sumCongr_apply, Sum.map_inr, hr,
        exponentSum_reindex]
  rw [← Matrix.det_submatrix_equiv_self τ, hM, Matrix.det_permute,
    Matrix.det_submatrix_equiv_self, Equiv.Perm.sign_sumCongr]
  simp [Equiv.Perm.sign_symm]

end Casson
