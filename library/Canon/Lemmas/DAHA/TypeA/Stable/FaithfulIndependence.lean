/-
The independence of the operators `f(X) Y^b T_σ`.
-/
import Canon.Lemmas.DAHA.TypeA.Stable.Specialization
import Canon.Lemmas.DAHA.TypeA.Stable.Representation
import Canon.Lemmas.DAHA.TypeA.Stable.SymmetricWords
import Mathlib.LinearAlgebra.LinearIndependent.Basic

/-!
# Independence of normal forms

At `v = 1` the operator `Y_(i+1)` multiplies `X^a` by `e^(∑ a_j) q^(-a_i)`, and an operator that
becomes a permutation of the variables sends `X^a` to the permuted monomial, so by Dedekind's lemma
the operators `f(X) Y^b U_σ` are independent over the Laurent polynomials as soon as the characters
of their `Y^b` are different.

## Main results

* `DAHA.TypeA.eq_zero_of_sum_normalForm_eq_zero`: the independence.
-/

noncomputable section

open MvPolynomial

namespace DAHA.TypeA

variable {K : Type*} [Field K] {n : ℕ} {q e v : Kˣ}

/-- `T_(i+1)` at `v = 1` exchanges the variables. -/
theorem heckeUnit_one_mon {i : ℕ} (hi : i < n) (a : Exponent n) :
    (heckeUnit (n := n) (1 : Kˣ) i).val (mon a) = mon (swapExponent ⟨i, hi⟩ a) := by
  rw [heckeUnit_apply _ hi]
  simp [demazureLusztig, simpleSwap_mon]

/-- The inverse of `T_(i+1)` at `v = 1` exchanges the variables. -/
theorem heckeUnit_one_inv_mon {i : ℕ} (hi : i < n) (a : Exponent n) :
    ((heckeUnit (n := n) (1 : Kˣ) i)⁻¹).val (mon a) = mon (swapExponent ⟨i, hi⟩ a) := by
  rw [heckeUnit_inv_apply _ hi]
  simp [demazureLusztig, simpleSwap_mon]

/-- The exponent with the first entry moved to the place `k + 1`. -/
def moveFirst (k : ℕ) (a : Exponent n) : Exponent n := fun j =>
  if h : (j : ℕ) < k ∧ (j : ℕ) < n then a ⟨j + 1, by omega⟩
  else if (j : ℕ) = k then a 0 else a j

/-- `T_k ⋯ T_1` at `v = 1` moves the first exponent to the place `k + 1`. -/
theorem down_one_mon {k : ℕ} (hk : k ≤ n) (a : Exponent n) :
    (Words.down (heckeUnit (n := n) (1 : Kˣ)) k).val (mon a) = mon (moveFirst k a) := by
  induction k with
  | zero =>
    rw [Words.down, Units.val_one, Module.End.one_apply]
    congr 1
    funext j
    simp only [moveFirst, Nat.not_lt_zero, false_and, dite_false]
    split_ifs with h
    · rw [show j = 0 from Fin.ext h]
    · rfl
  | succ k ih =>
    rw [Words.down, Units.val_mul, Module.End.mul_apply, ih (by omega),
      heckeUnit_one_mon (by omega)]
    congr 1
    funext j
    show moveFirst k a (Equiv.swap (⟨k, by omega⟩ : Fin n).castSucc
      (⟨k, by omega⟩ : Fin n).succ j) = _
    rcases eq_or_ne j (⟨k, by omega⟩ : Fin n).castSucc with rfl | h1
    · rw [Equiv.swap_apply_left]
      simp only [moveFirst, Fin.val_succ, Fin.val_castSucc]
      rw [dif_neg (by omega), if_neg (by omega), dif_pos (by omega)]
      rfl
    rcases eq_or_ne j (⟨k, by omega⟩ : Fin n).succ with rfl | h2
    · rw [Equiv.swap_apply_right]
      simp only [moveFirst, Fin.val_succ, Fin.val_castSucc]
      rw [dif_neg (by omega), if_pos trivial, dif_neg (by omega), if_pos trivial]
    · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
      simp only [ne_eq, Fin.ext_iff, Fin.val_succ, Fin.val_castSucc] at h1 h2
      simp only [moveFirst]
      split_ifs <;> first | rfl | omega

/-- `Y_(i+1)` at `v = 1` is a translation. -/
theorem polynomialRep_y_one_mon {i : ℕ} (hi : i ≤ n) (a : Exponent n) :
    scaledRep n q e (1 : Kˣ) (y i : (ScaledAlgebra n q e (1 : Kˣ))ˣ) (mon a) =
      ((e ^ (∑ j, a j) * q ^ (-a ⟨i, by omega⟩) : Kˣ) : K) • mon a := by
  obtain ⟨-, hP, hT⟩ := polynomialRep_units n q e (1 : Kˣ)
  show (Units.map (scaledRep n q e (1 : Kˣ) :
    ScaledAlgebra n q e (1 : Kˣ) →* Module.End K (Laurent K n)) (y i)).val (mon a) = _
  induction i generalizing a with
  | zero =>
    rw [y, map_mul, Words.map_down, hP, show (_ ∘ tUnit) = heckeUnit 1 from funext hT,
      Units.val_mul, Module.End.mul_apply, down_one_mon le_rfl, shiftUnit_apply, shift_mon]
    have hlast : moveFirst n a (Fin.last n) = a 0 := by simp [moveFirst]
    suffices hrot : rotate n (moveFirst n a) = a by
      have hsum : ∑ j, moveFirst n a j = ∑ j, a j := by
        conv_rhs => rw [← hrot]
        exact (Equiv.sum_comp (finRotate (n + 1)).symm (moveFirst n a)).symm
      rw [hrot, shiftScalar, hsum, hlast]
      rfl
    · funext j
      show moveFirst n a ((finRotate (n + 1)).symm j) = a j
      obtain ⟨l, rfl⟩ := (finRotate (n + 1)).surjective j
      rw [Equiv.symm_apply_apply]
      rcases eq_or_ne l (Fin.last n) with rfl | hl
      · rw [hlast, finRotate_last]
      · have hl' : (l : ℕ) < n := Fin.val_lt_last hl
        simp only [moveFirst, hl', and_self, dite_true]
        congr 1
        ext
        rw [coe_finRotate_of_ne_last hl]
  | succ i ih =>
    rw [y, map_mul, map_mul, map_inv, show Units.map _ (tUnit i) = _ from hT i, Units.val_mul,
      Units.val_mul, Module.End.mul_apply, Module.End.mul_apply,
      heckeUnit_one_inv_mon (by omega), ih (by omega), map_smul,
      heckeUnit_one_inv_mon (by omega)]
    congr 2
    · congr 1
      · exact congrArg (e ^ ·)
          (Equiv.sum_comp (Equiv.swap (⟨i, by omega⟩ : Fin n).castSucc (⟨i, by omega⟩ : Fin n).succ)
            a)
      · congr 1
        show -a (Equiv.swap (⟨i, _⟩ : Fin n).castSucc (⟨i, _⟩ : Fin n).succ
          (⟨i, by omega⟩ : Fin n).castSucc) = _
        rw [Equiv.swap_apply_left]
        rfl
    · exact (swapExponent (⟨i, by omega⟩ : Fin n)).left_inv a

/-- The character `b ↦ e^((∑ a_j) (∑ b_j)) q^(-∑ a_j b_j)`. -/
def translationChar (q e : Kˣ) (a : Exponent n) : Laurent K n →ₐ[K] K :=
  AddMonoidAlgebra.lift K K (Exponent n)
    { toFun := fun b =>
        ((e ^ ((∑ j, a j) * ∑ j, b.toAdd j) * q ^ (-∑ j, a j * b.toAdd j) : Kˣ) : K)
      map_one' := by simp
      map_mul' := fun b c => by
        simp only [toAdd_mul, Pi.add_apply, mul_add, Finset.sum_add_distrib, neg_add, zpow_add,
          Units.val_mul]
        exact mul_mul_mul_comm _ _ _ _ }

/-- The value of the character on a monomial. -/
theorem translationChar_mon (q e : Kˣ) (a b : Exponent n) :
    translationChar q e a (mon b) =
      ((e ^ ((∑ j, a j) * ∑ j, b j) * q ^ (-∑ j, a j * b j) : Kˣ) : K) := by
  simp [translationChar, mon]

/-- `f(Y)` at `v = 1` on a monomial. -/
theorem polynomialRep_yLaurent_one_mon (f : Laurent K n) (a : Exponent n) :
    scaledRep n q e (1 : Kˣ) (yLaurent f) (mon a) = translationChar q e a f • mon a :=
  polynomialRep_yLaurent_of_eigen (z := fun j => e ^ (∑ k, a k) * q ^ (-a j))
    (fun j => polynomialRep_y_one_mon (Nat.le_of_lt_succ j.2) a) _
    (fun j => by simp [translationChar_mon, eps, Pi.single_apply]) f

variable [_root_.Algebra (MvPolynomial (Fin 2) ℚ) K]

/-- `Y^b` specialises to `Y^b`. -/
theorem specializesAtOne_yLaurent (hv : (v : K) = algebraMap (MvPolynomial (Fin 2) ℚ) K (X 1))
    (hq : ∀ m : ℤ, HasValueAtOne ((q ^ m : Kˣ) : K) (q ^ m : Kˣ))
    (he : ∀ m : ℤ, HasValueAtOne ((e ^ m : Kˣ) : K) (e ^ m : Kˣ)) (b : Exponent n) :
    SpecializesAtOne (scaledRep n q e v (yLaurent (mon b)))
      (scaledRep n q e (1 : Kˣ) (yLaurent (mon b))) := by
  let P : (Module.End K (Laurent K n))ˣ → (Module.End K (Laurent K n))ˣ → Prop :=
    fun W W' => SpecializesAtOne W.val W'.val ∧ SpecializesAtOne (W⁻¹).val (W'⁻¹).val
  have hmul : ∀ {W W' V V'}, P W W' → P V V' → P (W * V) (W' * V') := fun h h' =>
    ⟨h.1.mul h'.1, by rw [mul_inv_rev, mul_inv_rev]; exact h'.2.mul h.2⟩
  have hinv : ∀ {W W'}, P W W' → P W⁻¹ W'⁻¹ := fun h => ⟨h.2, by simpa using h.1⟩
  have hone : P 1 1 := ⟨fun _ _ h => h, by rw [inv_one]; exact fun _ _ h => h⟩
  have hdown : ∀ k, P (Words.down (heckeUnit v) k) (Words.down (heckeUnit 1) k) := fun k => by
    induction k with
    | zero => exact hone
    | succ k ih => exact hmul (specializesAtOne_heckeUnit hv k) ih
  have hy : ∀ k, P (Units.map (scaledRep n q e v :
      ScaledAlgebra n q e v →* Module.End K (Laurent K n)) (y k))
      (Units.map (scaledRep n q e (1 : Kˣ) :
        ScaledAlgebra n q e (1 : Kˣ) →* Module.End K (Laurent K n)) (y k)) := fun k => by
    obtain ⟨-, hP, hT⟩ := polynomialRep_units n q e v
    obtain ⟨-, hP', hT'⟩ := polynomialRep_units n q e (1 : Kˣ)
    induction k with
    | zero =>
      rw [y, y, map_mul, map_mul, Words.map_down, Words.map_down, hP, hP',
        show (_ ∘ tUnit) = heckeUnit v from funext hT,
        show (_ ∘ tUnit) = heckeUnit 1 from funext hT']
      exact hmul (specializesAtOne_shiftUnit hq he) (hdown n)
    | succ k ih =>
      rw [y, y, map_mul, map_mul, map_mul, map_mul, map_inv, map_inv, hT k, hT' k]
      exact hmul (hmul (hinv (specializesAtOne_heckeUnit hv k)) ih)
        (hinv (specializesAtOne_heckeUnit hv k))
  let H : AddSubgroup (Exponent n) :=
    { carrier := {b | SpecializesAtOne (scaledRep n q e v (yLaurent (mon b)))
          (scaledRep n q e (1 : Kˣ) (yLaurent (mon b))) ∧
        SpecializesAtOne (scaledRep n q e v (yLaurent (mon (-b))))
          (scaledRep n q e (1 : Kˣ) (yLaurent (mon (-b))))}
      zero_mem' := by
        simp only [Set.mem_ofPred_eq, neg_zero, mon_zero, map_one]
        exact ⟨fun _ _ h => h, fun _ _ h => h⟩
      add_mem' := fun {b c} hb hc => by
        simp only [Set.mem_ofPred_eq, neg_add, ← mon_mul, map_mul] at *
        exact ⟨hb.1.mul hc.1, hb.2.mul hc.2⟩
      neg_mem' := fun {b} hb => by
        simp only [Set.mem_ofPred_eq, neg_neg] at *
        exact hb.symm }
  have hgen : ∀ j : Fin (n + 1), eps j ∈ H := fun j => by
    obtain ⟨h1, h2⟩ := hy j
    refine ⟨?_, ?_⟩
    · rw [yLaurent_mon_eps, yLaurent_mon_eps]
      exact h1
    · rw [← invertVars_mon, algHom_invertVars_mon_eps _ (yLaurent_mon_eps j),
        algHom_invertVars_mon_eps _ (yLaurent_mon_eps j)]
      exact h2
  have hb : b ∈ H := by
    rw [show b = ∑ j, b j • eps j from funext fun k => by simp [eps, Pi.single_apply]]
    exact AddSubgroup.sum_mem _ fun j _ => AddSubgroup.zsmul_mem _ (hgen j) _
  exact hb.1

/-- **The operators `f(X) Y^b U_σ` are independent** when `U_σ` becomes the permutation `σ` at
`v = 1` and different pairs `(b, σ)` with the same `σ` have different characters. -/
theorem eq_zero_of_sum_normalForm_eq_zero [IsFractionRing (MvPolynomial (Fin 2) ℚ) K]
    (hv : (v : K) = algebraMap (MvPolynomial (Fin 2) ℚ) K (X 1))
    (hq : ∀ m : ℤ, HasValueAtOne ((q ^ m : Kˣ) : K) (q ^ m : Kˣ))
    (he : ∀ m : ℤ, HasValueAtOne ((e ^ m : Kˣ) : K) (e ^ m : Kˣ)) {ι : Type*} (s : Finset ι)
    (b : ι → Exponent n)
    (σ : ι → Equiv.Perm (Fin (n + 1))) (hinj : Set.InjOn (fun i => (b i, σ i)) s)
    (U U' : ι → Module.End K (Laurent K n)) (hU : ∀ i ∈ s, SpecializesAtOne (U i) (U' i))
    (hU' : ∀ i ∈ s, ∀ a, U' i (mon a) = mon (a ∘ σ i)) (f : ι → Laurent K n)
    (hsep : ∀ i ∈ s, ∀ i' ∈ s,
      (∀ a, translationChar q e a (mon (b i)) = translationChar q e a (mon (b i'))) → b i = b i')
    (h : ∀ g, ∑ i ∈ s, f i * scaledRep n q e v (yLaurent (mon (b i))) (U i g) = 0) :
    ∀ i ∈ s, f i = 0 := by
  classical
  by_contra hne
  push Not at hne
  obtain ⟨i₀, hi₀, hf₀⟩ := hne
  obtain ⟨a₀, ha₀⟩ : ∃ a, (f i₀).coeff a ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hf₀ (AddMonoidAlgebra.ext (Finsupp.ext fun a => by simp [hall a]))
  set S : Finset (ι × Exponent n) :=
    s.biUnion fun i => (f i).coeff.support.image fun a => (i, a)
  have hS : ∀ i a, (i, a) ∈ S ↔ i ∈ s ∧ (f i).coeff a ≠ 0 := fun i a => by
    simp [S]
  obtain ⟨c, y, hy, ⟨j, a₁⟩, hja, hyne⟩ := exists_scale_hasValueAtOne S
    (fun p => (f p.1).coeff p.2) ⟨(i₀, a₀), (hS _ _).2 ⟨hi₀, ha₀⟩, ha₀⟩
  set g : ι → Laurent K n := fun i => ∑ a ∈ (f i).coeff.support, y (i, a) • mon a with hg
  have hfg : ∀ i ∈ s, LaurentValueAtOne (c • f i) (g i) := fun i hi => by
    rw [← sum_coeff_smul_mon (f i) subset_rfl, Finset.smul_sum]
    refine LaurentValueAtOne.sum fun a ha => ?_
    rw [smul_smul]
    exact (laurentValueAtOne_mon a).smul (hy (i, a) ((hS _ _).2 ⟨hi, Finsupp.mem_support_iff.1 ha⟩))
  -- the characters
  let χ : ι → (Multiplicative (Exponent n) →* Laurent K n) := fun i =>
    { toFun := fun a => translationChar q e (a.toAdd ∘ σ i) (mon (b i)) • mon (a.toAdd ∘ σ i)
      map_one' := by
        simp [translationChar_mon, ← mon_zero, Pi.zero_comp]
      map_mul' := fun a a' => by
        simp only [toAdd_mul, smul_mul_smul_comm, mon_mul]
        congr 1
        simp only [translationChar_mon, Pi.add_apply, Function.comp_apply, add_mul,
          Finset.sum_add_distrib, neg_add, zpow_add, Units.val_mul]
        ring }
  have hsum : ∀ a, ∑ i ∈ s, g i * χ i a = 0 := fun a => by
    have h1 : LaurentValueAtOne
        (∑ i ∈ s, (c • f i) * scaledRep n q e v (yLaurent (mon (b i))) (U i (mon a.toAdd)))
        (∑ i ∈ s, g i * χ i a) := LaurentValueAtOne.sum fun i hi => by
      refine (hfg i hi).mul ?_
      have h2 := specializesAtOne_yLaurent (n := n) hv hq he (b i) _ _
        (hU i hi _ _ (laurentValueAtOne_mon a.toAdd))
      rw [hU' i hi, polynomialRep_yLaurent_one_mon] at h2
      exact h2
    simp only [smul_mul_assoc, ← Finset.smul_sum, h, smul_zero] at h1
    refine AddMonoidAlgebra.ext (Finsupp.ext fun e => ?_)
    exact (h1 e).unique (by simpa using hasValueAtOne_zero (K := K))
  have hχ : Set.InjOn χ s := fun i hi i' hi' heq => hinj hi hi' <| by
    have hpt : ∀ a, χ i (Multiplicative.ofAdd a) = χ i' (Multiplicative.ofAdd a) := fun a => by
      rw [heq]
    have hσ : σ i = σ i' := by
      refine Equiv.ext fun k => ?_
      by_contra hk
      have h' := congrArg (fun F : Laurent K n => F.coeff (eps (σ i k) ∘ σ i)) (hpt (eps (σ i k)))
      have hne : eps (σ i k) ∘ σ i' ≠ eps (σ i k) ∘ σ i := fun he => by
        simpa [eps, Ne.symm hk] using congrFun he k
      simp [χ, translationChar, mon, hne, zpow_ne_zero] at h'
    refine Prod.ext (hsep i hi i' hi' fun a => ?_) hσ
    have h' := congrArg (fun F : Laurent K n => F.coeff a) (hpt (a ∘ (σ i).symm))
    have he' : (a ∘ (σ i).symm) ∘ σ i = a := funext fun l => congrArg a ((σ i).symm_apply_apply l)
    simpa [χ, ← hσ, he', mon] using h'
  have hli := (linearIndependent_monoidHom (Multiplicative (Exponent n)) (Laurent K n)).comp
    (fun i : s => χ i.1) fun i i' h => Subtype.ext (hχ i.2 i'.2 h)
  have hzero := linearIndependent_iff'.1 hli Finset.univ (fun i => g i.1) (funext fun a => by
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    exact (Finset.sum_coe_sort s fun i => g i * χ i a).trans (hsum a))
  obtain ⟨hj, ha₁⟩ := (hS _ _).1 hja
  have := congrArg (fun F : Laurent K n => F.coeff a₁) (hzero ⟨j, hj⟩ (Finset.mem_univ _))
  simp only [hg, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, mon,
    AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one, AddMonoidAlgebra.coeff_single,
    Finsupp.single_apply, Finset.sum_ite_eq', AddMonoidAlgebra.coeff_zero,
    Finsupp.coe_zero, Pi.zero_apply, if_pos (Finsupp.mem_support_iff.2 ha₁)] at this
  exact hyne this

end DAHA.TypeA
