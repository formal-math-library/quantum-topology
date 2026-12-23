/-
The action of the quantum torus on Laurent polynomials in several variables.
-/
import Canon.Lemmas.EllipticHall.Bracket
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.GroupTheory.Perm.Sign

/-!
# The difference operators of the quantum torus

On the Laurent polynomials in `z₁, …, z_N` a vector `(m, n)` acts on each variable by a monomial
times a `q`-shift, and its sum over the variables satisfies the bracket of the power sums of the
skein of the torus.  These operators commute with the permutations of the variables.

## Main definitions

* `EllipticHall.Difference.shift`: the operator of one vector at every variable.
* `EllipticHall.Difference.op`: the sum over the variables of the operators of one vector.
* `EllipticHall.Difference.IsAlternating`: the alternating polynomials.
* `EllipticHall.Difference.vacuum`: the Vandermonde product.

## Main results

* `EllipticHall.Difference.op_commutator`: the bracket.
* `EllipticHall.Difference.IsAlternating.ext`: alternating polynomials are determined by their
  coefficients at decreasing exponents.
-/

noncomputable section

namespace EllipticHall.Difference

open AddMonoidAlgebra

variable {L : Type*} [Field L] (s : Lˣ) {N : ℕ}

/-- The exponent of `s` in the action of `b` on the monomial of exponents `a`. -/
def weight (b : Fin N → ℤ × ℤ) (a : Fin N → ℤ) : ℤ :=
  -∑ i, (b i).2 * (2 * a i + (b i).1 - ((N : ℤ) - 1))

/-- The pairing of two families of vectors: the sum of their determinants. -/
def pairing (b b' : Fin N → ℤ × ℤ) : ℤ :=
  ∑ i, det (b i) (b' i)

/-- The operator of a family of vectors, one for each variable. -/
def shift (b : Fin N → ℤ × ℤ) :
    Module.End L (AddMonoidAlgebra L (Fin N → ℤ)) :=
  (Finsupp.lsum L fun a : Fin N → ℤ =>
    ((s ^ weight b a : Lˣ) : L) • (AddMonoidAlgebra.coeffLinearEquiv L).symm.toLinearMap.comp
      (Finsupp.lsingle (a + fun i => (b i).1))).comp
    (AddMonoidAlgebra.coeffLinearEquiv L).toLinearMap

/-- The operator on a monomial. -/
theorem shift_single (b : Fin N → ℤ × ℤ) (a : Fin N → ℤ) (c : L) :
    shift s b (single a c) = single (a + fun i => (b i).1) (((s ^ weight b a : Lˣ) : L) * c) := by
  simp [shift, smul_single, smul_eq_mul]

/-- The coefficients of the image. -/
theorem coeff_shift (b : Fin N → ℤ × ℤ) (F : AddMonoidAlgebra L (Fin N → ℤ)) (a : Fin N → ℤ) :
    (shift s b F).coeff a =
      ((s ^ weight b (a - fun i => (b i).1) : Lˣ) : L) * F.coeff (a - fun i => (b i).1) := by
  induction F using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add F G hF hG => simp [hF, hG, mul_add]
  | single e c =>
    rw [shift_single, coeff_single, coeff_single, Finsupp.single_apply, Finsupp.single_apply]
    by_cases h : e = a - fun i => (b i).1
    · rw [if_pos h, if_pos (by rw [h]; simp), h]
    · rw [if_neg h, if_neg (fun h' => h (by rw [← h']; simp)), mul_zero]

/-- Two linear maps which agree on monomials are equal. -/
theorem hom_ext {P : Type*} [AddCommGroup P] [Module L P]
    {f g : AddMonoidAlgebra L (Fin N → ℤ) →ₗ[L] P}
    (h : ∀ a c, f (single a c) = g (single a c)) : f = g := by
  refine LinearMap.ext fun F => ?_
  induction F using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add F G hF hG => simp [hF, hG]
  | single e c => exact h e c

/-- The product of two operators. -/
theorem shift_mul (b b' : Fin N → ℤ × ℤ) :
    shift s b * shift s b' = ((s ^ pairing b b' : Lˣ) : L) • shift s (b + b') := by
  refine hom_ext fun a c => ?_
  have hw : weight b' a + weight b (a + fun i => (b' i).1) =
      pairing b b' + weight (b + b') a := by
    simp only [weight, pairing, det, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add]
    ring
  rw [Module.End.mul_apply, shift_single, shift_single, LinearMap.smul_apply, shift_single,
    smul_single, smul_eq_mul, ← mul_assoc, ← mul_assoc, ← Units.val_mul, ← Units.val_mul,
    ← zpow_add, ← zpow_add, add_comm (weight b _), hw]
  congr 1
  funext i
  simp only [Pi.add_apply, Prod.fst_add]
  ring

/-- The operator of the zero family is the identity. -/
theorem shift_zero : shift s (0 : Fin N → ℤ × ℤ) = 1 := by
  refine hom_ext fun a c => ?_
  rw [shift_single, Module.End.one_apply]
  simp [weight]
  congr 1
  funext i
  simp

/-- The sum over the variables of the operators of a vector. -/
def op (x : ℤ × ℤ) : Module.End L (AddMonoidAlgebra L (Fin N → ℤ)) :=
  ∑ i, shift s (Pi.single i x)

/-- The pairing of two vectors at two variables. -/
theorem pairing_single (i j : Fin N) (x y : ℤ × ℤ) :
    pairing (Pi.single i x) (Pi.single j y) = if i = j then det x y else 0 := by
  rw [pairing, Finset.sum_eq_single i]
  · rcases eq_or_ne i j with rfl | h
    · simp
    · simp [h, det]
  · intro k _ hk
    simp [Pi.single_eq_of_ne hk, det]
  · simp

/-- **The bracket of the difference operators.** -/
theorem op_commutator (x y : ℤ × ℤ) :
    (op s x * op s y - op s y * op s x : Module.End L (AddMonoidAlgebra L (Fin N → ℤ))) =
      qDiff s (det x y) • op s (x + y) := by
  simp only [op, Finset.sum_mul, Finset.mul_sum, shift_mul, pairing_single, Finset.smul_sum]
  conv_lhs => arg 2; rw [Finset.sum_comm]
  simp only [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · have h : det y x = -det x y := by simp only [det]; ring
    simp only [if_true, qDiff, add_comm (Pi.single i y : Fin N → ℤ × ℤ), h, ← Pi.single_add]
    exact (sub_smul _ _ (shift s (Pi.single i (x + y)))).symm
  · intro j _ hj
    simp [hj, hj.symm, add_comm]
  · simp

/-- A permutation of the variables. -/
def permute (σ : Equiv.Perm (Fin N)) :
    Module.End L (AddMonoidAlgebra L (Fin N → ℤ)) :=
  AddMonoidAlgebra.mapDomainLinearMap L L fun a => a ∘ σ

/-- The coefficients of a permuted polynomial. -/
theorem coeff_permute (σ : Equiv.Perm (Fin N)) (F : AddMonoidAlgebra L (Fin N → ℤ))
    (a : Fin N → ℤ) : (permute σ F).coeff (a ∘ σ) = F.coeff a := by
  rw [permute, coeff_mapDomainLinearMap,
    Finsupp.mapDomain_apply (fun a b h => σ.surjective.injective_comp_right h)]

/-- Permutations move the operators. -/
theorem permute_shift (σ : Equiv.Perm (Fin N)) (b : Fin N → ℤ × ℤ) :
    permute σ * shift s b = shift s (b ∘ σ) * permute σ := by
  refine hom_ext fun a c => ?_
  have hw : weight (b ∘ σ) (a ∘ σ) = weight b a := by
    simp only [weight, Function.comp_apply]
    rw [Equiv.sum_comp σ fun i => (b i).2 * (2 * a i + (b i).1 - ((N : ℤ) - 1))]
  simp only [Module.End.mul_apply, shift_single, permute, mapDomainLinearMap_single, hw]
  rfl

/-- Permutations commute with the sums over the variables. -/
theorem permute_op (σ : Equiv.Perm (Fin N)) (x : ℤ × ℤ) :
    permute σ * op s x = op s x * permute σ := by
  simp only [op, Finset.mul_sum, Finset.sum_mul, permute_shift]
  refine Fintype.sum_equiv σ.symm _ _ fun i => ?_
  congr 2
  funext j
  simp [Pi.single_apply, Equiv.eq_symm_apply]

/-- A Laurent polynomial is alternating when a permutation of the variables multiplies it by its
sign. -/
def IsAlternating (F : AddMonoidAlgebra L (Fin N → ℤ)) : Prop :=
  ∀ σ : Equiv.Perm (Fin N), permute σ F = ((σ.sign : ℤ) : L) • F

/-- The coefficients of an alternating polynomial. -/
theorem IsAlternating.coeff_comp {F : AddMonoidAlgebra L (Fin N → ℤ)} (h : IsAlternating F)
    (σ : Equiv.Perm (Fin N)) (a : Fin N → ℤ) :
    F.coeff (a ∘ σ) = ((σ.sign : ℤ) : L) * F.coeff a := by
  have h1 := coeff_permute σ F a
  rw [h σ, coeff_smul, Finsupp.smul_apply, smul_eq_mul] at h1
  rw [← h1, ← mul_assoc, ← Int.cast_mul, Int.units_coe_mul_self, Int.cast_one, one_mul]

/-- Operators which commute with permutations preserve alternating polynomials. -/
theorem IsAlternating.map {F : AddMonoidAlgebra L (Fin N → ℤ)} (h : IsAlternating F)
    {T : Module.End L (AddMonoidAlgebra L (Fin N → ℤ))}
    (hT : ∀ σ, permute σ * T = T * permute σ) : IsAlternating (T F) := fun σ => by
  rw [← Module.End.mul_apply, hT, Module.End.mul_apply, h σ, map_smul]

/-- Words in the operators commute with permutations. -/
theorem permute_prod_op (σ : Equiv.Perm (Fin N)) (l : List (ℤ × ℤ)) :
    permute σ * (l.map (op s)).prod =
      ((l.map (op s)).prod : Module.End L (AddMonoidAlgebra L (Fin N → ℤ))) * permute σ := by
  induction l with
  | nil => simp
  | cons x l ih => rw [List.map_cons, List.prod_cons, ← mul_assoc, permute_op, mul_assoc, ih,
      mul_assoc]

/-- An alternating polynomial vanishes at exponents with a repetition. -/
theorem IsAlternating.coeff_eq_zero [CharZero L] {F : AddMonoidAlgebra L (Fin N → ℤ)}
    (h : IsAlternating F) {a : Fin N → ℤ} (ha : ¬Function.Injective a) : F.coeff a = 0 := by
  simp only [Function.Injective, not_forall] at ha
  obtain ⟨i, j, hij, hne⟩ := ha
  have h1 := h.coeff_comp (Equiv.swap i j) a
  rw [show a ∘ Equiv.swap i j = a from funext fun k => by
    rcases eq_or_ne k i with rfl | hki
    · simp [hij]
    · rcases eq_or_ne k j with rfl | hkj
      · simp [hij]
      · simp [Equiv.swap_apply_of_ne_of_ne hki hkj], Equiv.Perm.sign_swap hne] at h1
  simpa [CharZero.eq_neg_self_iff] using h1

/-- Injective exponents are a permutation of decreasing ones. -/
theorem exists_strictAnti_comp {a : Fin N → ℤ} (ha : Function.Injective a) :
    ∃ σ : Equiv.Perm (Fin N), StrictAnti (a ∘ σ) :=
  ⟨Tuple.sort fun i => -a i, fun i j hij => by
    have h := (Tuple.monotone_sort fun i => -a i).strictMono_of_injective
      (((neg_injective.comp ha)).comp (Tuple.sort fun i => -a i).injective) hij
    simpa using h⟩

/-- **Alternating polynomials are determined at decreasing exponents.** -/
theorem IsAlternating.ext [CharZero L] {F G : AddMonoidAlgebra L (Fin N → ℤ)}
    (hF : IsAlternating F) (hG : IsAlternating G)
    (h : ∀ a : Fin N → ℤ, StrictAnti a → F.coeff a = G.coeff a) : F = G := by
  refine AddMonoidAlgebra.ext (Finsupp.ext fun a => ?_)
  by_cases ha : Function.Injective a
  · obtain ⟨σ, hσ⟩ := exists_strictAnti_comp ha
    have h1 := h _ hσ
    rw [hF.coeff_comp, hG.coeff_comp] at h1
    exact mul_left_cancel₀ (by rcases Int.units_eq_one_or σ.sign with e | e <;> simp [e]) h1
  · rw [hF.coeff_eq_zero ha, hG.coeff_eq_zero ha]

/-- The exponents `N - 1, …, 1, 0` of the Vandermonde product. -/
def rho (N : ℕ) (i : Fin N) : ℤ :=
  (N : ℤ) - 1 - (i : ℕ)

/-- The exponents of the Vandermonde product decrease. -/
theorem strictAnti_rho : StrictAnti (rho N) := fun i j h => by
  have : (i : ℕ) < j := h
  simp only [rho]
  omega

/-- The Vandermonde product as an alternating sum of monomials. -/
def vacuum (L : Type*) [Field L] (N : ℕ) : AddMonoidAlgebra L (Fin N → ℤ) :=
  ∑ σ : Equiv.Perm (Fin N), single (rho N ∘ σ) ((σ.sign : ℤ) : L)

/-- The Vandermonde product is alternating. -/
theorem isAlternating_vacuum : IsAlternating (vacuum L N) := fun σ => by
  rw [vacuum, map_sum, Finset.smul_sum]
  refine Fintype.sum_equiv (Equiv.mulRight σ) _ _ fun τ => ?_
  simp only [permute, mapDomainLinearMap_single, Equiv.coe_mulRight, Equiv.Perm.sign_mul,
    smul_single, smul_eq_mul, Units.val_mul, Int.cast_mul]
  rw [mul_left_comm, ← Int.cast_mul ((σ.sign : ℤˣ) : ℤ), Int.units_coe_mul_self, Int.cast_one,
    mul_one]
  rfl

/-- A coefficient of the Vandermonde product at decreasing exponents. -/
theorem coeff_vacuum {a : Fin N → ℤ} (ha : StrictAnti a) :
    (vacuum L N).coeff a = if a = rho N then 1 else 0 := by
  rw [vacuum, coeff_sum, Finsupp.finsetSum_apply, Finset.sum_eq_single 1]
  · simp [Finsupp.single_apply, eq_comm]
  · intro σ _ hσ
    rw [coeff_single, Finsupp.single_apply, if_neg]
    intro h
    refine hσ ?_
    have hm : StrictMono σ := fun i j hij => by
      have := ha hij
      rw [← h] at this
      exact strictAnti_rho.lt_iff_gt.1 this
    exact Equiv.ext fun i => hm.apply_eq
  · simp

end EllipticHall.Difference
