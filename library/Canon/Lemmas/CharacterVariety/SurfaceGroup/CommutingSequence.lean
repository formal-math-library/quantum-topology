/-
A weakly regular sequence vanishing at the representations with commuting handles.
-/
import Canon.Lemmas.CharacterVariety.SurfaceGroup.Equations
import Canon.Lemmas.RingTheory.MvPolynomial.MonicSequence
import Mathlib.Tactic.LinearCombination

/-!
# A regular sequence for the commuting handles

The points of the affine space with coordinates `(Fin g ⊕ Fin g) × Fin 2 × Fin 2` are the
families of `2 g` matrices `A₁, B₁, …, A_g, B_g`.  This file gives a weakly regular sequence of
`4 g` polynomials vanishing at all families of matrices of determinant `1` in which every `Aᵢ`
commutes with `Bᵢ`; so these families form a set of codimension at least `4 g`.

For the handle `A = (a b; c d)`, `B = (p q; r s)` the four polynomials are
`b² r² - (s - p + c) q b r + (d - a) q² r`, the entry `c (p - s) - r (a - d)` of `A B - B A`,
`det A - 1` and `det B - 1`.  After the shear `d ↦ d + a`, `b ↦ b + r`, `s ↦ s + p - c` they are
monic in `r`, `c`, `a`, `p` respectively, and each of them involves neither the pivots of the
later ones nor the variables of the other handles; such a sequence is weakly regular
(`MvPolynomial.isWeaklyRegular_ofFn_of_monic`).

## Main definitions and results

* `CharacterVariety.handleShear`: the shear, an automorphism of the polynomial ring.
* `CharacterVariety.handlePolynomial`: the four polynomials of a handle.
* `CharacterVariety.handleShear_handlePolynomial`: their images under the shear are monic in the
  pivots `CharacterVariety.handlePivot`.
* `CharacterVariety.commutingList`: the `4 g` polynomials of all handles.
* `CharacterVariety.isWeaklyRegular_commutingList`: they form a weakly regular sequence.
* `CharacterVariety.exists_isWeaklyRegular_forall_eval_eq_zero`: the statement used for the
  Jacobian criterion.
-/

namespace CharacterVariety

open MvPolynomial

section Shear

variable (k : Type*) [CommRing k] (g : ℕ)

/-- The shear of the coordinates with parameter `ε`: for each handle `A = (a b; c d)`,
`B = (p q; r s)` it replaces `d` by `d + ε a`, `b` by `b + ε r` and `s` by `s + ε (p - c)`. -/
noncomputable def handleShearVar (ε : k) :
    (Fin g ⊕ Fin g) × Fin 2 × Fin 2 → MvPolynomial ((Fin g ⊕ Fin g) × Fin 2 × Fin 2) k
  | (Sum.inl i, m, n) =>
      if m = 1 ∧ n = 1 then X (Sum.inl i, 1, 1) + C ε * X (Sum.inl i, 0, 0)
      else if m = 0 ∧ n = 1 then X (Sum.inl i, 0, 1) + C ε * X (Sum.inr i, 1, 0)
      else X (Sum.inl i, m, n)
  | (Sum.inr i, m, n) =>
      if m = 1 ∧ n = 1 then
        X (Sum.inr i, 1, 1) + C ε * (X (Sum.inr i, 0, 0) - X (Sum.inl i, 1, 0))
      else X (Sum.inr i, m, n)

/-- The shears with parameters `ε` and `-ε` are inverse to each other. -/
theorem aeval_handleShearVar_neg (ε : k) (x : (Fin g ⊕ Fin g) × Fin 2 × Fin 2) :
    aeval (handleShearVar k g ε) (handleShearVar k g (-ε) x) = X x := by
  rcases x with ⟨i | i, m, n⟩ <;> fin_cases m <;> fin_cases n <;> simp [handleShearVar]

/-- The shear of the coordinates as an automorphism of the polynomial ring. -/
noncomputable def handleShear :
    MvPolynomial ((Fin g ⊕ Fin g) × Fin 2 × Fin 2) k ≃ₐ[k]
      MvPolynomial ((Fin g ⊕ Fin g) × Fin 2 × Fin 2) k :=
  AlgEquiv.ofAlgHom (aeval (handleShearVar k g 1)) (aeval (handleShearVar k g (-1)))
    (algHom_ext fun x => by simpa using aeval_handleShearVar_neg k g 1 x)
    (algHom_ext fun x => by simpa using aeval_handleShearVar_neg k g (-1) x)

/-- The shear on the variables. -/
theorem handleShear_X (x : (Fin g ⊕ Fin g) × Fin 2 × Fin 2) :
    handleShear k g (X x) = handleShearVar k g 1 x := by
  simp [handleShear]

end Shear

section Sequence

variable (k : Type*) [CommRing k] (g : ℕ)

/-- The four polynomials of the handle `i`, with `A = (a b; c d)` and `B = (p q; r s)`:
`b² r² - (s - p + c) q b r + (d - a) q² r`, the entry `c (p - s) - r (a - d)` of `A B - B A`,
and the two determinants minus `1`.  The first one is
`q² (A B - B A)₁₀ + (A B - B A)₀₀ (b r + c q - (s - p + c) q)`. -/
noncomputable def handlePolynomial (i : Fin g) :
    Fin 4 → MvPolynomial ((Fin g ⊕ Fin g) × Fin 2 × Fin 2) k :=
  ![X (Sum.inl i, 0, 1) ^ 2 * X (Sum.inr i, 1, 0) ^ 2 -
      (X (Sum.inr i, 1, 1) - X (Sum.inr i, 0, 0) + X (Sum.inl i, 1, 0)) * X (Sum.inr i, 0, 1) *
        X (Sum.inl i, 0, 1) * X (Sum.inr i, 1, 0) +
      (X (Sum.inl i, 1, 1) - X (Sum.inl i, 0, 0)) * X (Sum.inr i, 0, 1) ^ 2 * X (Sum.inr i, 1, 0),
    X (Sum.inl i, 1, 0) * (X (Sum.inr i, 0, 0) - X (Sum.inr i, 1, 1)) -
      X (Sum.inr i, 1, 0) * (X (Sum.inl i, 0, 0) - X (Sum.inl i, 1, 1)),
    X (Sum.inl i, 0, 0) * X (Sum.inl i, 1, 1) - X (Sum.inl i, 0, 1) * X (Sum.inl i, 1, 0) - 1,
    X (Sum.inr i, 0, 0) * X (Sum.inr i, 1, 1) - X (Sum.inr i, 0, 1) * X (Sum.inr i, 1, 0) - 1]

/-- The variable in which the image of the polynomial `m` of the handle `i` under the shear is
monic: `r`, `c`, `a`, `p`. -/
def handlePivot (i : Fin g) : Fin 4 → (Fin g ⊕ Fin g) × Fin 2 × Fin 2 :=
  ![(Sum.inr i, 1, 0), (Sum.inl i, 1, 0), (Sum.inl i, 0, 0), (Sum.inr i, 0, 0)]

/-- The degree of the image of the polynomial `m` of a handle under the shear, as a polynomial
in its pivot. -/
def handleDegree : Fin 4 → ℕ := ![4, 2, 2, 2]

/-- The coefficient of the `n`-th power of the pivot, below the degree, in the image of the
polynomial `m` of the handle `i` under the shear. -/
noncomputable def handleCoeff (i : Fin g) (m : Fin 4) (n : ℕ) :
    MvPolynomial ((Fin g ⊕ Fin g) × Fin 2 × Fin 2) k :=
  (![[0,
      X (Sum.inl i, 1, 1) * X (Sum.inr i, 0, 1) ^ 2 -
        X (Sum.inr i, 1, 1) * X (Sum.inr i, 0, 1) * X (Sum.inl i, 0, 1),
      X (Sum.inl i, 0, 1) ^ 2 - X (Sum.inr i, 1, 1) * X (Sum.inr i, 0, 1),
      X (Sum.inl i, 0, 1) + X (Sum.inl i, 0, 1)],
    [X (Sum.inr i, 1, 0) * X (Sum.inl i, 1, 1), -X (Sum.inr i, 1, 1)],
    [-((X (Sum.inl i, 0, 1) + X (Sum.inr i, 1, 0)) * X (Sum.inl i, 1, 0)) - 1,
      X (Sum.inl i, 1, 1)],
    [-(X (Sum.inr i, 0, 1) * X (Sum.inr i, 1, 0)) - 1,
      X (Sum.inr i, 1, 1) - X (Sum.inl i, 1, 0)]] m).getD n 0

/-- The image of a polynomial of a handle under the shear is monic in its pivot. -/
theorem handleShear_handlePolynomial (i : Fin g) (m : Fin 4) :
    handleShear k g (handlePolynomial k g i m) =
      X (handlePivot g i m) ^ handleDegree m +
        ∑ n : Fin (handleDegree m), handleCoeff k g i m n * X (handlePivot g i m) ^ (n : ℕ) := by
  rw [Fin.sum_univ_eq_sum_range fun n => handleCoeff k g i m n * X (handlePivot g i m) ^ n]
  fin_cases m <;>
    simp [handlePolynomial, handleShear_X, handleShearVar, handlePivot, handleDegree, handleCoeff,
      Finset.sum_range_succ] <;>
    ring

/-- The pivots of the handle `i` are variables of the handle `i`. -/
theorem handlePivot_fst (i : Fin g) (m : Fin 4) :
    (handlePivot g i m).1 = Sum.inl i ∨ (handlePivot g i m).1 = Sum.inr i := by
  fin_cases m <;> simp [handlePivot]

/-- The pivots of a handle are different variables. -/
theorem handlePivot_injective (i : Fin g) : Function.Injective (handlePivot g i) := by
  intro m m' h
  fin_cases m <;> fin_cases m' <;> simp [handlePivot] at h ⊢

/-- The coefficients of the image of the polynomial `m` of the handle `i` under the shear
involve only the variables of the handle `i`, and neither the pivot of this polynomial nor the
pivots of the later polynomials of the handle. -/
theorem handleCoeff_mem_supported (i : Fin g) (m : Fin 4) (n : ℕ) :
    handleCoeff k g i m n ∈
      supported k {x : (Fin g ⊕ Fin g) × Fin 2 × Fin 2 |
        (x.1 = Sum.inl i ∨ x.1 = Sum.inr i) ∧ ∀ m', m ≤ m' → x ≠ handlePivot g i m'} := by
  fin_cases m <;> rcases n with _ | _ | _ | _ | n <;>
    simp only [handleCoeff, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Fin.isValue, List.getD_cons_zero,
      List.getD_cons_succ, List.getD_nil] <;>
    repeat' first
      | with_reducible apply Subalgebra.pow_mem
      | with_reducible apply Subalgebra.add_mem
      | with_reducible apply Subalgebra.sub_mem
      | with_reducible apply Subalgebra.mul_mem
      | with_reducible apply Subalgebra.neg_mem
      | with_reducible exact Subalgebra.one_mem _
      | with_reducible exact Subalgebra.zero_mem _
      | exact Algebra.subset_adjoin (Set.mem_image_of_mem _
          (by simp [handlePivot, Fin.forall_fin_succ]))

/-- The image of a polynomial of the handle `i` under the shear involves only the variables of
the handle `i`, and not the pivots of the later polynomials of the handle. -/
theorem handleShear_handlePolynomial_mem_supported (i : Fin g) (m : Fin 4) :
    handleShear k g (handlePolynomial k g i m) ∈
      supported k {x : (Fin g ⊕ Fin g) × Fin 2 × Fin 2 |
        (x.1 = Sum.inl i ∨ x.1 = Sum.inr i) ∧ ∀ m', m < m' → x ≠ handlePivot g i m'} := by
  have hX : (X (handlePivot g i m) : MvPolynomial ((Fin g ⊕ Fin g) × Fin 2 × Fin 2) k) ∈
      supported k {x : (Fin g ⊕ Fin g) × Fin 2 × Fin 2 |
        (x.1 = Sum.inl i ∨ x.1 = Sum.inr i) ∧ ∀ m', m < m' → x ≠ handlePivot g i m'} :=
    Algebra.subset_adjoin (Set.mem_image_of_mem _
      ⟨handlePivot_fst g i m, fun m' hm h => hm.ne (handlePivot_injective g i h)⟩)
  rw [handleShear_handlePolynomial]
  refine Subalgebra.add_mem _ (Subalgebra.pow_mem _ hX _) (Subalgebra.sum_mem _ fun n _ =>
    Subalgebra.mul_mem _ (supported_mono ?_ (handleCoeff_mem_supported k g i m n))
      (Subalgebra.pow_mem _ hX _))
  exact fun x hx => ⟨hx.1, fun m' hm => hx.2 m' hm.le⟩

/-- The `4 g` polynomials of all handles, handle after handle. -/
noncomputable def commutingList : List (MvPolynomial ((Fin g ⊕ Fin g) × Fin 2 × Fin 2) k) :=
  List.ofFn fun n : Fin (g * 4) =>
    handlePolynomial k g (finProdFinEquiv.symm n).1 (finProdFinEquiv.symm n).2

/-- The number of polynomials of all handles. -/
theorem length_commutingList : (commutingList k g).length = 4 * g := by
  simp [commutingList, mul_comm]

/-- The polynomials of the handles form a weakly regular sequence: after the shear they are
monic in their pivots, and triangular. -/
theorem isWeaklyRegular_commutingList :
    RingTheory.Sequence.IsWeaklyRegular (MvPolynomial ((Fin g ⊕ Fin g) × Fin 2 × Fin 2) k)
      (commutingList k g) := by
  refine isWeaklyRegular_ofFn_of_monic (handleShear k g) _
    (fun n => handlePivot g (finProdFinEquiv.symm n).1 (finProdFinEquiv.symm n).2)
    (fun n => ?_) (fun n n' hlt => ?_)
  · refine ⟨_, fun m => handleCoeff k g _ _ m, fun m => supported_mono ?_
      (handleCoeff_mem_supported k g _ _ m), handleShear_handlePolynomial k g _ _⟩
    exact fun x hx => hx.2 _ le_rfl
  · refine supported_mono ?_ (handleShear_handlePolynomial_mem_supported k g
      (finProdFinEquiv.symm n').1 (finProdFinEquiv.symm n').2)
    rintro x ⟨hx, hx'⟩ rfl
    by_cases hi : (finProdFinEquiv.symm n').1 = (finProdFinEquiv.symm n).1
    · refine hx' (finProdFinEquiv.symm n).2 ?_ (by rw [hi])
      have h1 := congrArg Fin.val hi
      have h2 : (n' : ℕ) < n := hlt
      simp only [finProdFinEquiv_symm_apply, Fin.coe_divNat] at h1
      rw [Fin.lt_def]
      simp only [finProdFinEquiv_symm_apply, Fin.coe_modNat]
      omega
    · rcases handlePivot_fst g (finProdFinEquiv.symm n).1 (finProdFinEquiv.symm n).2
        with h1 | h1 <;> rcases hx with h2 | h2 <;> rw [h1] at h2 <;> simp_all

end Sequence

/-- The polynomials of a handle vanish at the points whose matrices of the handle commute and
have determinant `1`. -/
theorem eval_handlePolynomial {k : Type*} [CommRing k] {g : ℕ}
    (x : (Fin g ⊕ Fin g) × Fin 2 × Fin 2 → k) (i : Fin g)
    (hA : (pointMatrix x (Sum.inl i)).det = 1) (hB : (pointMatrix x (Sum.inr i)).det = 1)
    (hAB : pointMatrix x (Sum.inl i) * pointMatrix x (Sum.inr i) =
      pointMatrix x (Sum.inr i) * pointMatrix x (Sum.inl i)) (m : Fin 4) :
    eval x (handlePolynomial k g i m) = 0 := by
  have h00 := congrFun (congrFun hAB 0) 0
  have h10 := congrFun (congrFun hAB 1) 0
  rw [Matrix.det_fin_two] at hA hB
  simp only [pointMatrix, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply] at h00 h10 hA hB
  fin_cases m <;> simp [handlePolynomial]
  · linear_combination (x (Sum.inr i, 0, 1)) ^ 2 * h10 +
      (x (Sum.inl i, 0, 1) * x (Sum.inr i, 1, 0) + x (Sum.inl i, 1, 0) * x (Sum.inr i, 0, 1) -
        (x (Sum.inr i, 1, 1) - x (Sum.inr i, 0, 0) + x (Sum.inl i, 1, 0)) * x (Sum.inr i, 0, 1)) *
        h00
  · linear_combination h10
  · linear_combination hA
  · linear_combination hB

/-- There is a weakly regular sequence of `4 g` polynomials that vanish at every family of
matrices of determinant `1` all of whose handles commute. -/
theorem exists_isWeaklyRegular_forall_eval_eq_zero (k : Type*) [CommRing k] (g : ℕ) :
    ∃ hs : List (MvPolynomial ((Fin g ⊕ Fin g) × Fin 2 × Fin 2) k),
      RingTheory.Sequence.IsWeaklyRegular (MvPolynomial ((Fin g ⊕ Fin g) × Fin 2 × Fin 2) k) hs ∧
      hs.length = 4 * g ∧
      ∀ x : (Fin g ⊕ Fin g) × Fin 2 × Fin 2 → k, (∀ a, (pointMatrix x a).det = 1) →
        (∀ i : Fin g, pointMatrix x (Sum.inl i) * pointMatrix x (Sum.inr i) =
          pointMatrix x (Sum.inr i) * pointMatrix x (Sum.inl i)) →
        ∀ h ∈ hs, MvPolynomial.eval x h = 0 := by
  refine ⟨commutingList k g, isWeaklyRegular_commutingList k g, length_commutingList k g,
    fun x hdet hcomm h hh => ?_⟩
  obtain ⟨n, rfl⟩ := (List.mem_ofFn' _ _).1 hh
  exact eval_handlePolynomial x _ (hdet _) (hdet _) (hcomm _) _

end CharacterVariety
