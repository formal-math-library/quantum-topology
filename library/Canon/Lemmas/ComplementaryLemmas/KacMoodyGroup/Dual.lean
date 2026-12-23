import Canon.Lemmas.ComplementaryLemmas.KacMoodyGroup.TensorLattice

/-!
# Dual lattices

An integrable lattice on which the divided powers of the Chevalley generators have only finitely
many nonzero matrix entries in each row has a dual, whose matrix entries are those of the inverse.
-/

noncomputable section

open Finsupp

namespace ComplementaryLemmas.KacMoodyGroup

open IntegrableLattice

/-- The matrices of two operators on a free module are transposes of each other. -/
def IsTranspose {R B : Type*} [CommRing R] (φ ψ : Module.End R (B →₀ R)) : Prop :=
  ∀ b b', φ (single b 1) b' = ψ (single b' 1) b

namespace IsTranspose

variable {R B : Type*} [CommRing R] {φ φ' ψ ψ' : Module.End R (B →₀ R)}

/-- The transpose is unique. -/
lemma eq (h : IsTranspose φ ψ) (h' : IsTranspose φ ψ') : ψ = ψ' :=
  lhom_ext' fun b' ↦ LinearMap.ext_ring (Finsupp.ext fun b ↦ (h b b').symm.trans (h' b b'))

lemma one : IsTranspose (1 : Module.End R (B →₀ R)) 1 := fun b b' ↦ by
  by_cases hb : b = b'
  · rw [hb]
  · rw [Module.End.one_apply, Module.End.one_apply, single_eq_of_ne' hb, single_eq_of_ne hb]

lemma sub (h : IsTranspose φ ψ) (h' : IsTranspose φ' ψ') : IsTranspose (φ - φ') (ψ - ψ') :=
  fun b b' ↦ congrArg₂ (· - ·) (h b b') (h' b b')

lemma smul {S : Type*} [DistribSMul S R] [SMulCommClass R S R] (c : S) (h : IsTranspose φ ψ) :
    IsTranspose (c • φ) (c • ψ) := fun b b' ↦ congrArg (c • ·) (h b b')

lemma sum {ι : Type*} {s : Finset ι} {φ ψ : ι → Module.End R (B →₀ R)}
    (h : ∀ i ∈ s, IsTranspose (φ i) (ψ i)) : IsTranspose (∑ i ∈ s, φ i) (∑ i ∈ s, ψ i) :=
  fun b b' ↦ by
    rw [LinearMap.sum_apply, LinearMap.sum_apply, Finsupp.finsetSum_apply, Finsupp.finsetSum_apply]
    exact Finset.sum_congr rfl fun i hi ↦ h i hi b b'

/-- The transpose of a product. -/
lemma mul (h : IsTranspose φ ψ) (h' : IsTranspose φ' ψ') : IsTranspose (φ * φ') (ψ' * ψ) :=
  fun b b' ↦ by
    classical
    rw [Module.End.mul_apply, Module.End.mul_apply, apply_eq_sum, apply_eq_sum,
      Finsupp.sum_of_support_subset _ (Finset.subset_union_left (s₂ := (ψ (single b' 1)).support)) _
        fun _ _ ↦ zero_mul _,
      Finsupp.sum_of_support_subset _ (Finset.subset_union_right (s₁ := (φ' (single b 1)).support))
        _ fun _ _ ↦ zero_mul _]
    exact Finset.sum_congr rfl fun c _ ↦ by rw [← h, ← h', mul_comm]

end IsTranspose

/-- The transpose of an operator whose matrix has only finitely many nonzero entries in each row. -/
def transpose {R B : Type*} [CommRing R] (φ : Module.End R (B →₀ R))
    (h : ∀ b', {b | φ (single b 1) b' ≠ 0}.Finite) : Module.End R (B →₀ R) :=
  linearCombination R fun b' ↦ ofSupportFinite (fun b ↦ φ (single b 1) b') (h b')

lemma isTranspose_transpose {R B : Type*} [CommRing R] (φ : Module.End R (B →₀ R))
    (h : ∀ b', {b | φ (single b 1) b' ≠ 0}.Finite) : IsTranspose φ (transpose φ h) := fun b b' ↦ by
  rw [transpose, linearCombination_single, one_smul]
  rfl

variable {I X : Type*} [Finite I] [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  {D : KacMoodyRootDatum I X} (L : IntegrableLattice D)
  (hrow : ∀ s i n b', {b | L.divPow s i n (single b 1) b' ≠ 0}.Finite)

/-- The divided powers on the dual lattice. -/
def dualPow (s : ℤˣ) (i : I) (n : ℕ) : Module.End ℤ (L.basis →₀ ℤ) :=
  (-1 : ℤ) ^ n • transpose (L.divPow s i n) (hrow s i n)

lemma isTranspose_dualPow (s : ℤˣ) (i : I) (n : ℕ) :
    IsTranspose ((-1 : ℤ) ^ n • L.divPow s i n) (dualPow L hrow s i n) :=
  (isTranspose_transpose _ _).smul _

/-- The transpose of a product of two divided powers. -/
lemma isTranspose_dualPow_mul (s t : ℤˣ) (i j : I) (m n : ℕ) :
    IsTranspose ((-1 : ℤ) ^ (m + n) • (L.divPow t j n ∘ₗ L.divPow s i m))
      (dualPow L hrow s i m ∘ₗ dualPow L hrow t j n) := by
  have h := (isTranspose_dualPow L hrow t j n).mul (isTranspose_dualPow L hrow s i m)
  rw [smul_mul_smul_comm, ← pow_add, add_comm n] at h
  exact h

/-- The nonzero matrix entries of the divided powers on the dual lattice. -/
lemma divPow_ne_zero {s : ℤˣ} {i : I} {n : ℕ} {b b' : L.basis}
    (h : dualPow L hrow s i n (single b 1) b' ≠ 0) : L.divPow s i n (single b' 1) b ≠ 0 :=
  fun h' ↦ h ((isTranspose_dualPow L hrow s i n b' b).symm.trans (by
    rw [LinearMap.smul_apply, Finsupp.smul_apply, h', smul_zero]))

variable (hnil : ∀ s i b', ∃ N, ∀ n ≥ N, ∀ b, L.divPow s i n (single b 1) b' = 0)

/-- The dual of an integrable lattice. -/
def dualLattice : IntegrableLattice D where
  basis := L.basis
  weight b := -L.weight b
  degree b := -L.degree b
  divPow := dualPow L hrow
  divPow_zero s i := by
    have h := isTranspose_dualPow L hrow s i 0
    rw [pow_zero, one_smul, L.divPow_zero] at h
    exact h.eq .one
  divPow_comp s i m n := by
    refine (isTranspose_dualPow_mul L hrow s s i i m n).eq ?_
    have h := (isTranspose_dualPow L hrow s i (m + n)).smul ((m + n).choose m)
    rwa [L.divPow_comp, add_comm n m, ← Nat.choose_symm_add, smul_comm]
  weight_of_ne_zero s i n b b' h := by
    rw [L.weight_of_ne_zero s i n b' b (divPow_ne_zero L hrow h), neg_add, neg_add_cancel_right]
  degree_of_ne_zero s i n b b' h := by
    rw [L.degree_of_ne_zero s i n b' b (divPow_ne_zero L hrow h), neg_add, neg_add_cancel_right]
  bracket_self i b := by
    have h := (isTranspose_dualPow_mul L hrow 1 (-1) i i 1 1).sub
      (isTranspose_dualPow_mul L hrow (-1) 1 i i 1 1)
    refine Finsupp.ext fun b' ↦ (h b' b).symm.trans ?_
    have h1 := DFunLike.congr_fun (L.bracket_self i b') b
    rw [one_add_one_eq_two, neg_one_sq, one_smul, one_smul, LinearMap.sub_apply, ← neg_sub]
    refine (congrArg Neg.neg h1).trans ?_
    rw [map_neg, neg_smul, Finsupp.neg_apply, neg_inj, Finsupp.smul_apply, Finsupp.smul_apply]
    by_cases hb : b = b'
    · rw [hb]
    · rw [single_eq_of_ne hb, single_eq_of_ne' hb, smul_zero, smul_zero]
  bracket_of_ne h := by
    refine (isTranspose_dualPow_mul L hrow _ _ _ _ 1 1).eq ?_
    rw [← L.bracket_of_ne h]
    exact isTranspose_dualPow_mul L hrow _ _ _ _ 1 1
  serre s i j h := by
    have h1 (p : ℕ × ℕ) := ((isTranspose_dualPow L hrow s i p.2).mul
      (isTranspose_dualPow L hrow s j 1)).mul (isTranspose_dualPow L hrow s i p.1)
    have h2 := IsTranspose.sum fun p (_ : p ∈ Finset.antidiagonal (1 - D.cartan i j).toNat) ↦
      (h1 p).smul ((-1 : ℤ) ^ p.1)
    have h0 : IsTranspose (0 : Module.End ℤ (L.basis →₀ ℤ)) 0 := fun _ _ ↦ rfl
    refine h2.eq ((congrArg (IsTranspose · 0) ?_).mpr h0)
    rw [← smul_zero (-1 : ℤ), ← L.serre s h, ← Finset.Nat.sum_antidiagonal_swap, Finset.smul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have h3 : (-1 : ℤ) ^ p.2 * ((-1) ^ p.1 * (-1) ^ 1 * (-1) ^ p.2) = -1 * (-1) ^ p.1 := by
      rw [mul_comm, mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, mul_one, pow_one, mul_comm]
    rw [Prod.fst_swap, Prod.snd_swap, smul_mul_smul_comm, smul_mul_smul_comm, smul_smul, smul_smul,
      h3]
    rfl
  exists_divPow_eq_zero s i b := by
    obtain ⟨N, hN⟩ := hnil s i b
    refine ⟨N, fun n hn ↦ Finsupp.ext fun b' ↦ ?_⟩
    by_contra h
    exact divPow_ne_zero L hrow h (hN n hn b')

/-- The matrix entries of the inverse of a group element are those of its action on the dual
lattice. -/
theorem isTranspose_rep {k : Type*} [Field k] (g : D.MinimalKacMoodyGroup k) :
    IsTranspose (MinimalKacMoody.rep k L g⁻¹)
      (MinimalKacMoody.rep k (dualLattice L hrow hnil) g) := by
  induction g using MinimalKacMoody.induction_on with
  | torus t =>
    rw [← map_inv, MinimalKacMoody.rep_torus, MinimalKacMoody.rep_torus]
    have h (M : IntegrableLattice D) (t : Multiplicative X →* kˣ) (b : M.basis) :
        M.torusEnd k t (single b 1) = single b (t (.ofAdd (M.weight b)) : k) :=
      (linearCombination_single k 1 b).trans (one_smul k _)
    intro b b'
    refine (DFunLike.congr_fun (h L t⁻¹ b) b').trans (Eq.trans ?_
      (DFunLike.congr_fun (h (dualLattice L hrow hnil) t b') b).symm)
    by_cases hb : b = b'
    · subst hb
      rw [single_eq_same]
      refine Eq.trans ?_ single_eq_same.symm
      change _ = (t (.ofAdd (-L.weight b)) : k)
      rw [ofAdd_neg, map_inv, MonoidHom.inv_apply]
    · rw [single_eq_of_ne' hb]
      exact (single_eq_of_ne hb).symm
  | rootHom s i a =>
    rw [← map_inv, MinimalKacMoody.rep_rootHom, MinimalKacMoody.rep_rootHom]
    intro b b'
    obtain ⟨N, hN⟩ := L.exists_forall_divPow_eq_zero s i (single b (1 : k))
    obtain ⟨N', hN'⟩ := (dualLattice L hrow hnil).exists_forall_divPow_eq_zero s i
      (single b' (1 : k))
    refine (DFunLike.congr_fun (L.rootAction_apply s i a⁻¹.toAdd (N := max N N') fun n hn ↦
      hN n (le_of_max_le_left hn)) b').trans (Eq.trans ?_
        (DFunLike.congr_fun ((dualLattice L hrow hnil).rootAction_apply s i a.toAdd (N := max N N')
          fun n hn ↦ hN' n (le_of_max_le_right hn)) b).symm)
    rw [Finsupp.finsetSum_apply]
    refine Eq.trans ?_ (Finsupp.finsetSum_apply _ _ b).symm
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have h := isTranspose_dualPow L hrow s i n b b'
    have h1 := baseChange_apply (R := k) (L.divPow s i n) b b'
    have h2 := baseChange_apply (R := k) (dualPow L hrow s i n) b' b
    rw [Finsupp.smul_apply, h1]
    refine Eq.trans ?_ (congrArg (a.toAdd ^ n • ·) h2).symm
    rw [← h, toAdd_inv, LinearMap.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, ← mul_assoc, ← mul_pow,
      mul_neg_one]
  | mul g h hg hh =>
    rw [mul_inv_rev, map_mul, map_mul]
    exact hh.mul hg

end ComplementaryLemmas.KacMoodyGroup
