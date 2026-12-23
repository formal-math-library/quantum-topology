/-
The inverse Demazure–Lusztig operators at the extreme exponents of a polynomial.
-/
import Canon.Lemmas.DAHA.TypeA.MacdonaldYInverse
import Canon.Lemmas.DAHA.TypeA.Stable.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Prod.Lex
import Mathlib.GroupTheory.Perm.Sign

/-!
# Extreme exponents

An exponent is measured by its largest pairing with the permutations of a weight and then by its
sum of squares.  The inverse of `T_(i+1)` on a monomial only reaches the exchanged exponent, the
exponent itself and smaller ones, so at the largest exponents it acts by the exchange.  This gives
the action of the Macdonald operator on the extreme coefficients of a symmetric polynomial.

## Main results

* `DAHA.TypeA.coeff_heckeInv`: an inverse `T` at an extreme exponent.
* `DAHA.TypeA.coeff_macdonaldOperator`: the Macdonald operator at an extreme exponent.
-/

noncomputable section

namespace DAHA.TypeA

variable {K : Type*} [Field K] {n : ℕ} {q v : Kˣ}

/-- The largest pairing of an exponent with the permutations of the weight `w`. -/
def weightMax (w a : Exponent n) : ℤ :=
  Finset.univ.sup' Finset.univ_nonempty fun σ : Equiv.Perm (Fin (n + 1)) => ∑ j, w j * a (σ j)

/-- The largest pairing with `w`, then the sum of squares. -/
def potential (w a : Exponent n) : Lex (ℤ × ℤ) :=
  toLex (weightMax w a, ∑ j, a j * a j)

/-- A pairing is at most the largest one. -/
theorem sum_le_weightMax (w a : Exponent n) (σ : Equiv.Perm (Fin (n + 1))) :
    ∑ j, w j * a (σ j) ≤ weightMax w a :=
  Finset.le_sup' (fun σ : Equiv.Perm (Fin (n + 1)) => ∑ j, w j * a (σ j)) (Finset.mem_univ σ)

/-- The potential does not see permutations. -/
theorem potential_comp_perm (w a : Exponent n) (σ : Equiv.Perm (Fin (n + 1))) :
    potential w (a ∘ σ) = potential w a := by
  have key : ∀ (b : Exponent n) (ρ : Equiv.Perm (Fin (n + 1))),
      weightMax w (b ∘ ρ) ≤ weightMax w b := fun b ρ =>
    Finset.sup'_le _ _ fun τ _ => sum_le_weightMax w b (τ.trans ρ)
  have h := key (a ∘ σ) σ.symm
  rw [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id] at h
  rw [potential, potential, le_antisymm (key a σ) h]
  exact congrArg (fun s => toLex (_, s)) (Equiv.sum_comp σ fun j => a j * a j)

/-- The potential does not see the exchange of two entries. -/
theorem potential_swap (w : Exponent n) (i : Fin n) (a : Exponent n) :
    potential w (swapExponent i a) = potential w a :=
  potential_comp_perm w a _

/-- The exchange moves an exponent along the root. -/
theorem swapExponent_eq_add (i : Fin n) (a : Exponent n) :
    swapExponent i a = a + (a i.succ - a i.castSucc) • root i := by
  have hne : i.castSucc ≠ i.succ := Fin.castSucc_lt_succ.ne
  funext j
  show a (Equiv.swap i.castSucc i.succ j) = _
  rcases eq_or_ne j i.castSucc with rfl | h1
  · simp [root, eps, hne]
  rcases eq_or_ne j i.succ with rfl | h2
  · simp [root, eps, hne.symm]
  · simp [root, eps, Equiv.swap_apply_of_ne_of_ne h1 h2, h1, h2]

/-- An exponent strictly between `a` and its exchange has a smaller potential. -/
theorem potential_add_root_lt (w : Exponent n) (i : Fin n) (a : Exponent n) {k : ℤ}
    (hk : k * (k - (a i.succ - a i.castSucc)) < 0) :
    potential w (a + k • root i) < potential w a := by
  set d := a i.succ - a i.castSucc with hd
  have hne : i.castSucc ≠ i.succ := Fin.castSucc_lt_succ.ne
  refine Prod.Lex.toLex_lt_toLex'.2
    ⟨Finset.sup'_le Finset.univ_nonempty _ fun σ _ => ?_, fun _ => ?_⟩
  · set B : ℤ := ∑ j, w j * root i (σ j)
    have hlin : ∀ l : ℤ, ∑ j, w j * (a + l • root i) (σ j) = (∑ j, w j * a (σ j)) + l * B := by
      intro l
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, B, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    have h0 := sum_le_weightMax w a σ
    have h1 : ∑ j, w j * (a + d • root i) (σ j) ≤ weightMax w a := by
      rw [← swapExponent_eq_add]
      exact sum_le_weightMax w a (σ.trans (Equiv.swap i.castSucc i.succ))
    rw [hlin] at h1 ⊢
    rcases lt_trichotomy k 0 with hk0 | rfl | hk0
    · have : d < k := by nlinarith
      nlinarith
    · simp at hk
    · have : k < d := by nlinarith
      nlinarith
  · have hroot : ∑ j, root i j * root i j = 2 := by
      simp [root, eps, Pi.single_apply, mul_sub, Finset.sum_sub_distrib, hne, hne.symm]
    have hcross : ∑ j, a j * root i j = -d := by
      simp [root, eps, Pi.single_apply, mul_sub, Finset.sum_sub_distrib, hd]
    have : ∑ j, (a + k • root i) j * (a + k • root i) j =
        (∑ j, a j * a j) + 2 * k * ∑ j, a j * root i j + k * k * ∑ j, root i j * root i j := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [this, hroot, hcross]
    nlinarith

/-- A polynomial whose exponents have potential at most `M`. -/
def PotentialLE (w : Exponent n) (M : Lex (ℤ × ℤ)) (f : Laurent K n) : Prop :=
  ∀ b, f.coeff b ≠ 0 → potential w b ≤ M

/-- An operator on monomials gives the coefficient of an image. -/
theorem coeff_linear_apply (L : Laurent K n →ₗ[K] Laurent K n) (f : Laurent K n) (b : Exponent n) :
    (L f).coeff b = ∑ a ∈ f.coeff.support, f.coeff a * (L (mon a)).coeff b := by
  conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single f, map_finsuppSum]
  simp only [Finsupp.sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [show (AddMonoidAlgebra.single a (f.coeff a) : Laurent K n) = f.coeff a • mon a by
    simp [mon, AddMonoidAlgebra.smul_single], map_smul]
  rfl

/-- The coefficient of the quotient at an exponent that is not below `a`. -/
theorem coeff_mon_mul_geomQuotient (w : Exponent n) (i : Fin n) (a b : Exponent n)
    (h : ¬ potential w b < potential w a) :
    (mon a * geomQuotient (root i) (a i.succ - a i.castSucc) : Laurent K n).coeff b =
      if a i.castSucc < a i.succ then (if b = a then 1 else 0)
      else if a i.succ < a i.castSucc then (if b = swapExponent i a then -1 else 0) else 0 := by
  classical
  have hout : ∀ k : ℤ, k * (k - (a i.succ - a i.castSucc)) < 0 → b ≠ a + k • root i :=
    fun k hk hb => h (hb ▸ potential_add_root_lt w i a hk)
  rw [swapExponent_eq_add]
  rcases hd : a i.succ - a i.castSucc with d | d <;> simp only [hd] at hout
  · simp only [Int.ofNat_eq_natCast] at hd hout ⊢
    simp only [geomQuotient, Finset.mul_sum, mon_mul]
    simp only [mon, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
      AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    rw [if_neg (show ¬ a i.succ < a i.castSucc by omega)]
    rcases d with - | d
    · rw [if_neg (by omega)]
      simp
    · rw [if_pos (by omega), Finset.sum_eq_single 0]
      · simp [eq_comm]
      · intro k hk hk0
        rw [Finset.mem_range] at hk
        refine if_neg fun hb => hout k ?_ hb.symm
        exact mul_neg_of_pos_of_neg (by omega) (by omega)
      · simp
  · simp only [geomQuotient, mul_neg, Finset.mul_sum, mon_mul]
    simp only [mon, AddMonoidAlgebra.coeff_neg, AddMonoidAlgebra.coeff_sum, Finsupp.neg_apply,
      Finsupp.finsetSum_apply, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    rw [if_neg (show ¬ a i.castSucc < a i.succ by omega),
      if_pos (show a i.succ < a i.castSucc by omega), Finset.sum_eq_single d]
    · rw [show (-((d : ℤ) + 1)) = Int.negSucc d by omega]
      split_ifs <;> simp_all
    · intro k hk hkd
      rw [Finset.mem_range] at hk
      refine if_neg fun hb => hout _ ?_ hb.symm
      exact mul_neg_of_neg_of_pos (by omega) (by omega)
    · simp

/-- The divided difference of a monomial. -/
theorem dividedDifference_mon (i : Fin n) (a : Exponent n) :
    dividedDifference i (mon a : Laurent K n) =
      mon a * geomQuotient (root i) (a i.succ - a i.castSucc) := by
  have h : (mon a : Laurent K n) = AddMonoidAlgebra.basis (Exponent n) K a := by
    simp [mon, AddMonoidAlgebra.basis_apply]
  conv_lhs => rw [dividedDifference, h, Module.Basis.constr_basis]

/-- The inverse of `T_(i+1)` on a monomial, at an exponent not below it. -/
theorem coeff_heckeInv_mon (w : Exponent n) {i : ℕ} (hi : i < n) (a b : Exponent n)
    (h : ¬ potential w b < potential w a) :
    ((b ≠ a ∧ b ≠ swapExponent ⟨i, hi⟩ a) →
      (((heckeUnit (n := n) v i)⁻¹).val (mon a : Laurent K n)).coeff b = 0) ∧
    (b (⟨i, hi⟩ : Fin n).castSucc ≤ b (⟨i, hi⟩ : Fin n).succ →
      (((heckeUnit (n := n) v i)⁻¹).val (mon a : Laurent K n)).coeff b =
        if a = swapExponent ⟨i, hi⟩ b then (↑v⁻¹ : K) else 0) := by
  classical
  set i' : Fin n := ⟨i, hi⟩
  have hss : ∀ c, swapExponent i' (swapExponent i' c) = c := (swapExponent i').left_inv
  have hcoef : (((heckeUnit (n := n) v i)⁻¹).val (mon a : Laurent K n)).coeff b =
      (v : K) * (if b = swapExponent i' a then 1 else 0) + ((v : K) - ↑v⁻¹) *
        ((if a i'.castSucc < a i'.succ then (if b = a then 1 else 0)
          else if a i'.succ < a i'.castSucc then (if b = swapExponent i' a then -1 else 0)
          else 0) - if b = a then 1 else 0) := by
    rw [heckeUnit_inv_apply v hi, ← coeff_mon_mul_geomQuotient w i' a b h]
    simp only [demazureLusztig, LinearMap.add_apply, LinearMap.smul_apply,
      AlgEquiv.toLinearMap_apply]
    rw [simpleSwap_mon, dividedDifference_mon]
    simp only [
      AddMonoidAlgebra.coeff_sub, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_smul,
      Finsupp.sub_apply, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, mon,
      AddMonoidAlgebra.coeff_single, Finsupp.single_apply, eq_comm (a := b)]
    simp only [i', eq_comm]
    ring
  refine ⟨fun hb => ?_, fun hb => ?_⟩
  · rw [hcoef]
    simp [hb.1, show b ≠ swapExponent i' a from hb.2]
  have hflip : a = swapExponent i' b ↔ b = swapExponent i' a :=
    ⟨fun e => by rw [e, hss], fun e => by rw [e, hss]⟩
  rw [hcoef]
  simp only [hflip]
  have h1 : swapExponent i' a i'.castSucc = a i'.succ :=
    congrArg a (Equiv.swap_apply_left _ _)
  have h2 : swapExponent i' a i'.succ = a i'.castSucc :=
    congrArg a (Equiv.swap_apply_right _ _)
  by_cases hsb : b = swapExponent i' a
  · subst hsb
    rw [h1, h2] at hb
    rcases hb.eq_or_lt with heq | hlt
    · have hsa : swapExponent i' a = a := by
        rw [swapExponent_eq_add, heq, sub_self, zero_smul, add_zero]
      simp [hsa, heq]
    · have hne : swapExponent i' a ≠ a := fun he => by
        have := congrFun he i'.castSucc
        rw [h1] at this
        omega
      simp [hne, hlt.not_gt, hlt]
  · by_cases hba : b = a
    · subst hba
      have hlt : b i'.castSucc < b i'.succ := by
        refine hb.lt_of_ne fun he => hsb ?_
        rw [swapExponent_eq_add, he, sub_self, zero_smul, add_zero]
      simp [hsb, hlt]
    · simp [hsb, hba]

/-- The inverse of `T_(i+1)` keeps the bound, and at an extreme exponent that increases at `i` it
is the exchange divided by `v`. -/
theorem coeff_heckeInv {w : Exponent n} {M : Lex (ℤ × ℤ)} {f : Laurent K n}
    (hf : PotentialLE w M f) {i : ℕ} (hi : i < n) :
    PotentialLE w M (((heckeUnit (n := n) v i)⁻¹).val f) ∧
      ∀ b, potential w b = M → b (⟨i, hi⟩ : Fin n).castSucc ≤ b (⟨i, hi⟩ : Fin n).succ →
        (((heckeUnit (n := n) v i)⁻¹).val f).coeff b =
          (↑v⁻¹ : K) * f.coeff (swapExponent ⟨i, hi⟩ b) := by
  classical
  refine ⟨fun b hb => ?_, fun b hM hb => ?_⟩
  · rw [coeff_linear_apply] at hb
    obtain ⟨a, ha, hab⟩ := Finset.exists_ne_zero_of_sum_ne_zero hb
    have haM := hf a (Finsupp.mem_support_iff.1 ha)
    by_contra hlt
    have hb' : potential w a < potential w b := lt_of_le_of_lt haM (not_le.1 hlt)
    refine right_ne_zero_of_mul hab ((coeff_heckeInv_mon w hi a b hb'.not_gt).1 ⟨?_, ?_⟩)
    · rintro rfl; exact lt_irrefl _ hb'
    · rintro rfl; rw [potential_swap] at hb'; exact lt_irrefl _ hb'
  · rw [coeff_linear_apply, Finset.sum_congr rfl fun a ha => congrArg (f.coeff a * ·)
      ((coeff_heckeInv_mon w hi a b (by
        rw [hM]; exact not_lt.2 (hf a (Finsupp.mem_support_iff.1 ha)))).2 hb)]
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq']
    split_ifs with hs
    · exact mul_comm _ _
    · rw [Finsupp.notMem_support_iff.1 hs, mul_zero]

/-- The inverse of `π` reads the rotated exponent. -/
theorem coeff_shiftInv (f : Laurent K n) (b : Exponent n) :
    ((shiftUnit q (1 : Kˣ))⁻¹.val f).coeff b =
      ((q ^ b (Fin.last n) : Kˣ) : K) * f.coeff (rotate n b) := by
  classical
  rw [coeff_linear_apply]
  have hmon : ∀ a : Exponent n, ((shiftUnit q (1 : Kˣ))⁻¹.val (mon a : Laurent K n)).coeff b =
      if a = rotate n b then ((q ^ b (Fin.last n) : Kˣ) : K) else 0 := fun a => by
    show ((scaledShift q 1).symm (mon a)).coeff b = _
    have hs : (scaledShift q (1 : Kˣ)).symm (mon a : Laurent K n) = AddMonoidAlgebra.single
        ((rotate n).symm a) (↑(shiftScalar q (1 : Kˣ) ((rotate n).symm a))⁻¹ : K) := by
      simp [scaledShift_symm_single, shiftInvHom, mon]
    rw [hs, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    simp only [AddEquiv.symm_apply_eq]
    split_ifs with h
    · subst h
      simp [shiftScalar, ← zpow_neg]
    · rfl
  simp only [hmon, mul_ite, mul_zero, Finset.sum_ite_eq']
  split_ifs with hs
  · exact mul_comm _ _
  · rw [Finsupp.notMem_support_iff.1 hs, mul_zero]

/-- Invariance under the exchanges gives invariance under all permutations. -/
theorem coeff_comp_perm {f : Laurent K n} (hf : ∀ i, simpleSwap i f = f) (a : Exponent n)
    (σ : Equiv.Perm (Fin (n + 1))) : f.coeff (a ∘ σ) = f.coeff a := by
  have hmem : σ ∈ Submonoid.closure
      (Set.range fun i : Fin n => Equiv.swap i.castSucc i.succ) := by
    rw [Equiv.Perm.mclosure_swap_castSucc_succ]; exact Submonoid.mem_top σ
  induction hmem using Submonoid.closure_induction generalizing a with
  | mem τ hτ =>
    obtain ⟨i, rfl⟩ := hτ
    conv_rhs => rw [← hf i]
    simp only [simpleSwap, AddMonoidAlgebra.coeff_domCongr]
    rfl
  | one => rfl
  | mul τ ρ _ _ hτ hρ =>
    rw [Equiv.Perm.coe_mul, ← Function.comp_assoc, hρ (a ∘ τ), hτ a]

/-- A symmetric polynomial is an eigenvector of every `T` with eigenvalue `v`. -/
theorem heckeUnit_of_symmetric {f : Laurent K n} (hf : ∀ i, simpleSwap i f = f) {i : ℕ}
    (hi : i < n) : (heckeUnit (n := n) v i).val f = (v : K) • f := by
  have h := demazureLusztig_mul v ⟨i, hi⟩ (hf ⟨i, hi⟩) (1 : Laurent K n)
  rw [mul_one, demazureLusztig_apply_one, mul_smul_comm, mul_one] at h
  rw [heckeUnit_apply v hi]
  exact h

/-- A vector on which `T_i` acts by `v` is fixed by `s_i`. -/
theorem simpleSwap_eq_of_heckeUnit {f : Laurent K n} {i : Fin n}
    (h : (heckeUnit (n := n) v i).val f = (v : K) • f) : simpleSwap i f = f := by
  rw [heckeUnit_apply v i.2] at h
  have hspec := demazureLusztig_spec v i f
  rw [h] at hspec
  set z : Laurent K n := mon (root i) with hz
  have key : ((v : K) • z - (↑v⁻¹ : K) • 1) * (simpleSwap i f - f) = 0 := by
    simp only [mul_smul_comm, sub_mul, smul_mul_assoc, mul_sub, one_mul] at hspec ⊢
    linear_combination (norm := module) -hspec
  rcases mul_eq_zero.1 key with h0 | h0
  · have := congrArg (fun g : Laurent K n => g.coeff (root i)) h0
    simp [hz, mon, AddMonoidAlgebra.one_def, root_ne_zero i] at this
  · exact sub_eq_zero.1 h0

/-- The inverse of `Y_(k+1)` on a symmetric polynomial. -/
theorem polynomialRep_yInv_symmetric {f : Laurent K n} (hf : ∀ i, simpleSwap i f = f) {k : ℕ}
    (hk : k ≤ n) :
    scaledRep n q 1 v (((y k)⁻¹ : (ScaledAlgebra n q 1 v)ˣ) : ScaledAlgebra n q 1 v) f =
      ((v ^ k : Kˣ) : K) • ((Words.down (heckeUnit (n := n) v) k *
        (Words.down (heckeUnit (n := n) v) n)⁻¹ * (shiftUnit q 1)⁻¹).val f) := by
  obtain ⟨-, hp, ht⟩ := polynomialRep_units n q 1 v
  show (Units.map (scaledRep n q 1 v : ScaledAlgebra n q 1 v →* Module.End K (Laurent K n))
    (y k)⁻¹).val f = _
  induction k with
  | zero =>
    rw [y, mul_inv_rev, map_mul, map_inv, map_inv, Words.map_down, hp,
      show (_ ∘ tUnit) = heckeUnit v from funext ht, Words.down, one_mul, pow_zero,
      Units.val_one, one_smul]
  | succ k ih =>
    rw [y, mul_inv_rev, mul_inv_rev, inv_inv, map_mul, map_mul, ht k, Units.val_mul,
      Units.val_mul, Module.End.mul_apply, Module.End.mul_apply,
      heckeUnit_of_symmetric hf (by omega), map_smul, ih (by omega), smul_smul, map_smul,
      ← Units.val_mul, ← pow_succ', Words.down]
    simp only [mul_assoc, Units.val_mul, Module.End.mul_apply]

/-- The chain of inverse operators at an extreme exponent. -/
theorem coeff_chain {f : Laurent K n} (hf : ∀ i, simpleSwap i f = f) {w : Exponent n}
    {M : Lex (ℤ × ℤ)} (hM : PotentialLE w M f) {k : ℕ} (hk : k ≤ n) :
    PotentialLE w M ((Words.down (heckeUnit (n := n) v) k *
        (Words.down (heckeUnit (n := n) v) n)⁻¹ * (shiftUnit q 1)⁻¹).val f) ∧
      ∀ b, potential w b = M → (∀ l : Fin (n + 1), k ≤ l → b ⟨k, by omega⟩ ≤ b l) →
        ((Words.down (heckeUnit (n := n) v) k *
          (Words.down (heckeUnit (n := n) v) n)⁻¹ * (shiftUnit q 1)⁻¹).val f).coeff b =
        ((q ^ b ⟨k, by omega⟩ * v ^ (-((n - k : ℕ) : ℤ)) : Kˣ) : K) * f.coeff b := by
  have hrot : ∀ b, f.coeff (rotate n b) = f.coeff b := fun b => coeff_comp_perm hf b _
  induction hd : n - k generalizing k with
  | zero =>
    obtain rfl : k = n := by omega
    rw [mul_inv_cancel, one_mul]
    refine ⟨fun b hb => ?_, fun b _ _ => ?_⟩
    · rw [coeff_shiftInv] at hb
      exact (potential_comp_perm w b (finRotate (k + 1)).symm).symm.trans_le
        (hM _ (right_ne_zero_of_mul hb))
    · rw [coeff_shiftInv, hrot]
      simp [Fin.last]
  | succ d ih =>
    have hk' : k < n := by omega
    obtain ⟨hG, hval⟩ := ih (k := k + 1) (by omega) (by omega)
    have hsplit : Words.down (heckeUnit (n := n) v) k *
        (Words.down (heckeUnit (n := n) v) n)⁻¹ * (shiftUnit q 1)⁻¹ =
        (heckeUnit v k)⁻¹ * (Words.down (heckeUnit (n := n) v) (k + 1) *
          (Words.down (heckeUnit (n := n) v) n)⁻¹ * (shiftUnit q 1)⁻¹) := by
      simp [Words.down, mul_assoc]
    rw [hsplit, Units.val_mul]
    obtain ⟨h1, h2⟩ := coeff_heckeInv (v := v) hG hk'
    refine ⟨h1, fun b hb hmin => ?_⟩
    set i : Fin n := ⟨k, hk'⟩
    have hsucc : swapExponent i b i.succ = b i.castSucc :=
      congrArg b (Equiv.swap_apply_right _ _)
    rw [Module.End.mul_apply, h2 b hb (hmin i.succ (by simp [i])),
      hval _ (by rw [potential_swap, hb]) fun l hl => ?_,
      show f.coeff (swapExponent i b) = f.coeff b from coeff_comp_perm hf b _]
    · rw [show (⟨k + 1, by omega⟩ : Fin (n + 1)) = i.succ from rfl, hsucc, ← mul_assoc,
        ← Units.val_mul, mul_left_comm, ← zpow_neg_one, ← zpow_add]
      congr 4
      push_cast
      ring
    · rw [show (⟨k + 1, by omega⟩ : Fin (n + 1)) = i.succ from rfl, hsucc]
      rcases eq_or_ne l i.succ with rfl | hne
      · exact hsucc.symm.le
      · have hl' : i.castSucc ≠ l := fun e => by
          rw [← e] at hl; simp [i] at hl
        exact (hmin l (by omega)).trans_eq
          (congrArg b (Equiv.swap_apply_of_ne_of_ne hl'.symm hne)).symm

/-- The sum `∑ q^(b_k) t^k`. -/
def exponentEigenvalue (q v : Kˣ) (b : Exponent n) : K :=
  ∑ k : Fin (n + 1), ((q ^ b k * v ^ (2 * (k : ℤ)) : Kˣ) : K)

/-- The Macdonald operator on a symmetric polynomial at an increasing extreme exponent. -/
theorem coeff_macdonaldOperator {f : Laurent K n} (hf : ∀ i, simpleSwap i f = f)
    {w : Exponent n} {b : Exponent n} (hM : PotentialLE w (potential w b) f) (hb : Monotone b) :
    (macdonaldOperator n q v f).coeff b = exponentEigenvalue q v b * f.coeff b := by
  rw [macdonaldOperator_eq, LinearMap.smul_apply, LinearMap.sum_apply,
    Finset.sum_range fun i => scaledRep n q 1 v _ f, AddMonoidAlgebra.coeff_smul,
    Finsupp.smul_apply, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, smul_eq_mul,
    exponentEigenvalue, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [polynomialRep_yInv_symmetric hf (Nat.le_of_lt_succ k.2), AddMonoidAlgebra.coeff_smul,
    Finsupp.smul_apply, smul_eq_mul,
    (coeff_chain hf hM (Nat.le_of_lt_succ k.2)).2 b rfl fun l hl => hb hl, ← mul_assoc,
    ← mul_assoc, ← Units.val_mul, ← Units.val_mul]
  congr 2
  rw [mul_comm (q ^ _), ← mul_assoc, ← zpow_natCast, ← zpow_natCast v k, ← zpow_add, ← zpow_add,
    mul_comm]
  congr 2
  have := k.2
  omega

end DAHA.TypeA
