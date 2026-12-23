/-
Matrix coefficients separate the products of difference operators.
-/
import Canon.Lemmas.EllipticHall.Difference.Vacuum
import Canon.Lemmas.EllipticHall.PowerSums
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.List.Pairwise

/-!
# Separation

The vertical operators separate the orbits of exponents, so an alternating polynomial all whose
evaluations after vertical words vanish is zero.  A combination of at most `N` ordered products
of operators which kills every image of the vacuum under horizontal words is zero: the symmetrised
monomials of widely spaced exponents are reached, and the top coefficient of a product at distinct
variables is a count of matchings.

## Main results

* `EllipticHall.Difference.eq_zero_of_vertical_words`: separation by the evaluation.
* `EllipticHall.Difference.eq_zero_of_kills`: separation of ordered products.
-/

noncomputable section

namespace EllipticHall.Difference

open AddMonoidAlgebra Finset

variable {L : Type*} [Field L] (s : Lˣ) {N : ℕ}

/-- Powers of different units are independent: a combination whose values at all natural exponents
vanish has no coefficient. -/
theorem eq_zero_of_sum_pow {ι : Type*} (S : Finset ι) (u : ι → L) (hu : Set.InjOn u S) (c : ι → L)
    (h : ∀ n : ℕ, ∑ j ∈ S, c j * u j ^ n = 0) : ∀ j ∈ S, c j = 0 := by
  have hli : LinearIndependent L fun j : S => ((powersHom L (u j) : Multiplicative ℕ →* L) :
      Multiplicative ℕ → L) :=
    (linearIndependent_monoidHom (Multiplicative ℕ) L).comp
      (fun j : S => powersHom L (u j)) fun i j hij => Subtype.ext (hu i.2 j.2 (by
        simpa using DFunLike.congr_fun hij (Multiplicative.ofAdd 1)))
  intro j hj
  refine Fintype.linearIndependent_iff.1 hli (fun i => c i) (funext fun n => ?_) ⟨j, hj⟩
  simp only [Finset.sum_apply, Pi.smul_apply, powersHom_apply, smul_eq_mul, Pi.zero_apply]
  exact (Finset.sum_coe_sort S fun i => c i * u i ^ n.toAdd).trans (h n.toAdd)

/-- The vertical eigenvalues are symmetric. -/
theorem eigen_comp (n : ℤ) (σ : Equiv.Perm (Fin N)) (a : Fin N → ℤ) :
    eigen s n (a ∘ σ) = eigen s n a :=
  Equiv.sum_comp σ fun i => ((s ^ (-(n * (2 * a i - ((N : ℤ) - 1)))) : Lˣ) : L)

/-- Two injective exponent vectors that are no permutations of each other have different
eigenvalues. -/
theorem exists_eigen_ne (hs : ∀ n : ℤ, n ≠ 0 → (s ^ n : Lˣ) ≠ 1) {a A : Fin N → ℤ}
    (ha : Function.Injective a) (hA : Function.Injective A)
    (hne : ∀ σ : Equiv.Perm (Fin N), a ≠ A ∘ σ) :
    ∃ n : ℕ, 0 < n ∧ eigen s n a ≠ eigen s n A := by
  classical
  by_contra hall
  push Not at hall
  set u : ℤ → L := fun j => ((s ^ (-(2 * j - ((N : ℤ) - 1))) : Lˣ) : L)
  have hu : Function.Injective u := fun j k hjk => by
    by_contra hjk'
    refine hs (2 * k - 2 * j) (by omega) ?_
    have h : s ^ (-(2 * j - ((N : ℤ) - 1))) = s ^ (-(2 * k - ((N : ℤ) - 1))) := Units.ext hjk
    rw [show (2 * k - 2 * j : ℤ) =
      -(2 * j - ((N : ℤ) - 1)) - -(2 * k - ((N : ℤ) - 1)) by ring, sub_eq_add_neg, zpow_add, h,
      ← zpow_add, add_neg_cancel, zpow_zero]
  have hpow : ∀ (n : ℕ) (b : Fin N → ℤ), eigen s n b = ∑ i, u (b i) ^ n := fun n b =>
    Finset.sum_congr rfl fun i _ => by
      simp only [u, ← Units.val_pow_eq_pow_val]
      rw [← zpow_natCast (s ^ (_ : ℤ)), ← zpow_mul]
      congr 2
      ring
  have h := eq_zero_of_sum_pow (Finset.univ.image a ∪ Finset.univ.image A) u hu.injOn
    (fun j => (if j ∈ Finset.univ.image a then 1 else 0) -
      if j ∈ Finset.univ.image A then 1 else 0) fun n => by
    simp only [sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_mem,
      Finset.union_inter_cancel_left, Finset.union_inter_cancel_right,
      Finset.sum_image ha.injOn, Finset.sum_image hA.injOn]
    rcases n.eq_zero_or_pos with rfl | hn
    · simp
    · rw [← hpow, ← hpow, hall n hn, sub_self]
  have hex : ∀ i, ∃ k, A k = a i := fun i => by
    have h1 := h (a i) (Finset.mem_union_left _ (Finset.mem_image_of_mem a (Finset.mem_univ i)))
    simp only [Finset.mem_image_of_mem a (Finset.mem_univ i), if_true] at h1
    by_contra hk
    rw [if_neg (by simpa using hk)] at h1
    simp at h1
  choose σ hσ using hex
  have hbij : Function.Bijective σ := Finite.injective_iff_bijective.1
    fun i j hij => ha (by rw [← hσ i, ← hσ j, hij])
  exact hne (Equiv.ofBijective σ hbij) (funext fun i => (hσ i).symm)

/-- **The vertical words and the evaluation separate alternating polynomials.** -/
theorem eq_zero_of_vertical_words [CharZero L] (hs : ∀ n : ℤ, n ≠ 0 → (s ^ n : Lˣ) ≠ 1)
    {F : AddMonoidAlgebra L (Fin N → ℤ)} (hF : IsAlternating F)
    (h : ∀ w : List ℤ, (∀ n ∈ w, 0 < n) →
      evaluation s (((w.map fun n => op s (0, n)).prod : Module.End L _) F) = 0) :
    F = 0 := by
  classical
  refine hF.ext (fun σ => by simp) fun A hA => ?_
  rw [coeff_zero, Finsupp.zero_apply]
  by_contra hFA
  suffices H : ∀ S : Finset (Fin N → ℤ), S ⊆ F.coeff.support →
      ∃ (G : AddMonoidAlgebra L (Fin N → ℤ)) (f : (Fin N → ℤ) → L),
        (∀ w : List ℤ, (∀ n ∈ w, 0 < n) →
          evaluation s (((w.map fun n => op s (0, n)).prod : Module.End L _) G) = 0) ∧
        (∀ a, G.coeff a = f a * F.coeff a) ∧ (∀ σ : Equiv.Perm (Fin N), f (A ∘ σ) = f A) ∧
        f A ≠ 0 ∧ ∀ a ∈ S, (∀ σ : Equiv.Perm (Fin N), a ≠ A ∘ σ) → f a = 0 by
    obtain ⟨G, f, hG, hcoeff, hinv, hfA, hzero⟩ := H F.coeff.support subset_rfl
    have hG0 := hG [] (by simp)
    simp only [List.map_nil, List.prod_nil, Module.End.one_apply, evaluation, LinearMap.smul_apply,
      AlgHom.toLinearMap_apply, smul_eq_mul,
      mul_eq_zero, inv_eq_zero, pointEval_vacuum_ne_zero s hs, false_or] at hG0
    have hGsum : G = ∑ σ : Equiv.Perm (Fin N), single (A ∘ σ) (G.coeff (A ∘ σ)) := by
      refine AddMonoidAlgebra.ext (Finsupp.ext fun a => ?_)
      rw [coeff_sum, Finsupp.finsetSum_apply]
      by_cases hσ : ∃ σ : Equiv.Perm (Fin N), a = A ∘ σ
      · obtain ⟨σ, rfl⟩ := hσ
        rw [Finset.sum_eq_single σ]
        · simp
        · intro τ _ hτ
          rw [coeff_single, Finsupp.single_apply, if_neg]
          exact fun h => hτ (Equiv.ext fun i => hA.injective (congrFun h i))
        · simp
      · push Not at hσ
        have hzero' : G.coeff a = 0 := by
          rw [hcoeff]
          by_cases hs' : a ∈ F.coeff.support
          · rw [hzero a hs' hσ, zero_mul]
          · rw [Finsupp.notMem_support_iff.1 hs', mul_zero]
        rw [hzero', Finset.sum_eq_zero]
        exact fun τ _ => by rw [coeff_single, Finsupp.single_apply, if_neg (hσ τ).symm]
    rw [hGsum, map_sum] at hG0
    simp only [pointEval_single, hcoeff, hinv, hF.coeff_comp] at hG0
    rw [Finset.sum_congr rfl fun (σ : Equiv.Perm (Fin N)) _ => show
      f A * (((σ.sign : ℤ) : L) * F.coeff A) *
          ((s ^ (∑ i : Fin N, ((N : ℤ) - 1 - 2 * (i : ℕ)) * (A ∘ σ) i) : Lˣ) : L) =
        (f A * F.coeff A) * (((σ.sign : ℤ) : L) *
          ((s ^ (∑ i : Fin N, ((N : ℤ) - 1 - 2 * (i : ℕ)) * A (σ i)) : Lˣ) : L)) by
        simp only [Function.comp_apply]; ring, ← Finset.mul_sum] at hG0
    exact mul_ne_zero (mul_ne_zero hfA hFA) (alternant_ne_zero s hs hA.injective) hG0
  intro S hS
  induction S using Finset.induction_on with
  | empty => exact ⟨F, 1, h, fun a => by simp, fun σ => rfl, one_ne_zero, by simp⟩
  | insert a S haS ih =>
    obtain ⟨G, f, hG, hcoeff, hinv, hfA, hzero⟩ :=
      ih fun x hx => hS (Finset.mem_insert_of_mem hx)
    by_cases hperm : ∀ σ : Equiv.Perm (Fin N), a ≠ A ∘ σ
    · have hainj : Function.Injective a := by
        by_contra hn
        exact Finsupp.mem_support_iff.1 (hS (Finset.mem_insert_self a S)) (hF.coeff_eq_zero hn)
      obtain ⟨n, hn, hne⟩ := exists_eigen_ne s hs hainj hA.injective hperm
      refine ⟨op s (0, (n : ℤ)) G - eigen s n a • G,
        fun b => (eigen s n b - eigen s n a) * f b, fun w hw => ?_, fun b => ?_, fun σ => ?_,
        mul_ne_zero (sub_ne_zero.2 hne.symm) hfA, fun b hb hbσ => ?_⟩
      · have h1 := hG (w ++ [(n : ℤ)]) (by simpa [or_imp, forall_and] using ⟨hw, hn⟩)
        simp only [List.map_append, List.map_singleton, List.prod_append, List.prod_singleton,
          Module.End.mul_apply] at h1
        simp [h1, hG w hw]
      · simp [coeff_op_vertical, hcoeff, sub_mul, mul_assoc]
      · simp [eigen_comp, hinv]
      · rcases Finset.mem_insert.1 hb with rfl | hb
        · simp
        · simp [hzero b hb hbσ]
    · refine ⟨G, f, hG, hcoeff, hinv, hfA, fun b hb hbσ => ?_⟩
      rcases Finset.mem_insert.1 hb with rfl | hb
      · exact absurd hbσ hperm
      · exact hzero b hb hbσ

/-- The exponents of a placement of the entries of a list at the variables. -/
def placed {G : Type*} [AddCommMonoid G] {r : ℕ} (x : Fin r → G) (f : Fin r → Fin N) :
    Fin N → G :=
  ∑ j, Pi.single (f j) (x j)

/-- The placement of one more entry. -/
theorem placed_cons {G : Type*} [AddCommMonoid G] {r : ℕ} (a : G) (x : Fin r → G) (i : Fin N)
    (f : Fin r → Fin N) :
    placed (Fin.cons a x) (Fin.cons i f) = Pi.single i a + placed x f := by
  simp [placed, Fin.sum_univ_succ]

/-- The placement at a variable that is not used. -/
theorem placed_apply_of_notMem {G : Type*} [AddCommMonoid G] {r : ℕ} (x : Fin r → G)
    {f : Fin r → Fin N} {i : Fin N} (hi : ∀ j, f j ≠ i) : placed x f i = 0 := by
  simp [placed, Finset.sum_apply, Pi.single_eq_of_ne (Ne.symm (hi _))]

/-- **The expansion of a product of operators.** -/
theorem exists_prod_op_eq : ∀ (r : ℕ) (x : Fin r → ℤ × ℤ),
    ∃ E : (Fin r → Fin N) → ℤ, (∀ f, Function.Injective f → E f = 0) ∧
      (List.ofFn fun j => op s (x j)).prod =
        ∑ f : Fin r → Fin N, ((s ^ E f : Lˣ) : L) • shift s (placed x f)
  | 0, x => ⟨0, fun _ _ => rfl, by simp [placed, shift_zero]⟩
  | r + 1, x => by
    obtain ⟨E, hE, hprod⟩ := exists_prod_op_eq r (Fin.tail x)
    refine ⟨fun f => pairing (Pi.single (f 0) (x 0)) (placed (Fin.tail x) (Fin.tail f)) +
      E (Fin.tail f), fun f hf => ?_, ?_⟩
    · show pairing (Pi.single (f 0) (x 0)) (placed (Fin.tail x) (Fin.tail f)) + E (Fin.tail f) = 0
      rw [hE (Fin.tail f) (hf.comp (Fin.succ_injective r)), add_zero, pairing,
          Finset.sum_eq_single (f 0)]
      · rw [placed_apply_of_notMem (Fin.tail x) (f := Fin.tail f) fun j h =>
            Fin.succ_ne_zero j (hf h)]
        simp [det]
      · intro i _ hi
        simp [Pi.single_eq_of_ne hi, det]
      · simp
    · rw [List.ofFn_succ, List.prod_cons, show (fun i : Fin r => op s (x i.succ)) =
        fun i => op s (Fin.tail x i) from rfl, hprod, op, Finset.sum_mul,
        ← (Fin.consEquiv fun _ => Fin N).sum_comp, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [Algebra.mul_smul_comm, shift_mul, smul_smul, ← Units.val_mul, ← zpow_add]
      rw [show placed x ((Fin.consEquiv fun _ => Fin N) (i, f)) =
        placed (Fin.cons (x 0) (Fin.tail x)) (Fin.cons i f) by rw [Fin.cons_self_tail]; rfl,
        placed_cons, show (Fin.consEquiv fun _ => Fin N) (i, f) = Fin.cons i f from rfl,
        add_comm (E f)]
      simp only [Fin.cons_zero, Fin.tail_cons]

/-- The sum of the monomials of a list of exponents placed at distinct variables. -/
def injSum {r : ℕ} (μ : Fin r → ℤ) : AddMonoidAlgebra L (Fin N → ℤ) :=
  ∑ f : Fin r ↪ Fin N, single (placed μ f) 1

/-- A power sum times a sum over distinct placements. -/
theorem psum_mul_injSum {r : ℕ} (a : ℤ) (μ : Fin r → ℤ) :
    (psum a * injSum μ : AddMonoidAlgebra L (Fin N → ℤ)) =
      injSum (Fin.cons a μ) + ∑ j, injSum (Function.update μ j (μ j + a)) := by
  classical
  have hsplit : ∀ f : Fin r ↪ Fin N,
      ∑ i, single (Pi.single i a + placed μ f) (1 : L) =
        (∑ i ∈ (Finset.univ.map f)ᶜ, single (Pi.single i a + placed μ f) 1) +
          ∑ j, single (placed (Function.update μ j (μ j + a)) f) 1 := by
    intro f
    rw [← Finset.sum_compl_add_sum (Finset.univ.map f), Finset.sum_map]
    refine congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
    congr 1
    have hu : ∀ k, (Function.update μ j (μ j + a)) k = μ k + if k = j then a else 0 := fun k => by
      rcases eq_or_ne k j with rfl | h <;> simp [*]
    simp only [placed, hu, Pi.single_add, Finset.sum_add_distrib]
    rw [add_comm]
    refine congrArg _ ?_
    rw [Finset.sum_eq_single j (fun k _ hk => by simp [hk]) (by simp)]
    simp
  rw [psum, injSum, Finset.mul_sum]
  simp only [injSum, Finset.sum_mul, single_mul_single, mul_one]
  rw [Finset.sum_congr rfl fun f _ => hsplit f, Finset.sum_add_distrib,
    Finset.sum_comm (s := (Finset.univ : Finset (Fin r ↪ Fin N)))
      (t := (Finset.univ : Finset (Fin r)))]
  congr 1
  rw [Finset.sum_sigma']
  refine Finset.sum_bij'
    (fun (p : (_ : Fin r ↪ Fin N) × Fin N) hp => (⟨Fin.cons p.2 p.1,
      Fin.cons_injective_iff.2 ⟨by simpa using (Finset.mem_sigma.1 hp).2, p.1.injective⟩⟩ :
        Fin (r + 1) ↪ Fin N))
    (fun F _ => ⟨⟨fun j => F j.succ, F.injective.comp (Fin.succ_injective r)⟩, F 0⟩)
    ?_ ?_ ?_ ?_ ?_
  · exact fun _ _ => Finset.mem_univ _
  · intro F _
    simp
  · intro p _; exact Sigma.ext (by ext j; simp) (by simp)
  · intro F _; ext j; induction j using Fin.cases <;> simp
  · intro p _; rw [← placed_cons]; rfl

/-- Sums over distinct placements are reached by products of power sums. -/
theorem kills_injSum (T : Module.End L (AddMonoidAlgebra L (Fin N → ℤ)))
    (h : ∀ w : List ℤ, (∀ m ∈ w, 0 < m) → T ((w.map psum).prod * vacuum L N) = 0) :
    ∀ (r : ℕ) (μ : Fin r → ℤ), (∀ j, 0 < μ j) → ∀ w : List ℤ, (∀ m ∈ w, 0 < m) →
      T ((w.map psum).prod * (injSum μ * vacuum L N)) = 0
  | 0, μ, _, w, hw => by
    rw [show (injSum μ : AddMonoidAlgebra L (Fin N → ℤ)) = 1 by
      rw [injSum, Fintype.sum_unique]
      simp [placed, AddMonoidAlgebra.one_def], one_mul]
    exact h w hw
  | r + 1, μ, hμ, w, hw => by
    have e : (injSum μ : AddMonoidAlgebra L (Fin N → ℤ)) = psum (μ 0) * injSum (Fin.tail μ) -
        ∑ j, injSum (Function.update (Fin.tail μ) j (Fin.tail μ j + μ 0)) := by
      rw [psum_mul_injSum, Fin.cons_self_tail, add_sub_cancel_right]
    rw [e, sub_mul, mul_sub, map_sub, Finset.sum_mul, Finset.mul_sum, map_sum,
      Finset.sum_eq_zero fun j _ => kills_injSum T h r _ (fun k => ?_) w hw, sub_zero,
      show (w.map psum).prod * (psum (μ 0) * injSum (Fin.tail μ) * vacuum L N) =
        ((w ++ [μ 0]).map psum).prod * (injSum (Fin.tail μ) * vacuum L N) by simp [mul_assoc]]
    · refine kills_injSum T h r _ (fun k => hμ k.succ) _ ?_
      simpa [or_imp, forall_and] using ⟨hw, hμ 0⟩
    · rcases eq_or_ne k j with rfl | hk
      · simpa [Fin.tail] using add_pos (hμ k.succ) (hμ 0)
      · simpa [Fin.tail, hk] using hμ k.succ

/-- The Vandermonde exponents are the largest among their permutations in the lexicographic
order. -/
theorem toLex_rho_comp_le (σ : Equiv.Perm (Fin N)) (hσ : σ ≠ 1) :
    toLex (rho N ∘ σ) < toLex (rho N) := by
  classical
  have hex : (Finset.univ.filter fun i => σ i ≠ i).Nonempty := by
    by_contra h
    exact hσ (Equiv.ext fun i => by_contra fun hi => h ⟨i, by simpa using hi⟩)
  set i := (Finset.univ.filter fun i => σ i ≠ i).min' hex
  have hi : σ i ≠ i := (Finset.mem_filter.1 (Finset.min'_mem _ hex)).2
  have hlt : ∀ j, j < i → σ j = j := fun j hj => by
    by_contra hne
    exact absurd (Finset.min'_le _ j (by simpa using hne)) (not_le.2 hj)
  have hgt : i < σ i := by
    rcases lt_trichotomy i (σ i) with h | h | h
    · exact h
    · exact absurd h.symm hi
    · exact absurd (σ.injective (hlt _ h)) hi
  exact ⟨i, fun j hj => by simp [hlt j hj], strictAnti_rho hgt⟩

/-- An integer combination of distinct powers of a large base is zero only trivially. -/
theorem eq_zero_of_sum_mul_pow {B : ℤ} : ∀ {r : ℕ} (d : Fin r → ℤ),
    (∀ i, |d i| < B) → ∑ i, d i * B ^ (i : ℕ) = 0 → d = 0
  | 0, d, _, _ => funext fun i => i.elim0
  | r + 1, d, hd, h => by
    rw [Fin.sum_univ_succ] at h
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ, ← mul_assoc,
      ← Finset.sum_mul] at h
    have h0 : d 0 = 0 := Int.eq_zero_of_abs_lt_dvd
      (m := B) ⟨-∑ i : Fin r, d i.succ * B ^ (i : ℕ), by linear_combination h⟩ (hd 0)
    have hB : B ≠ 0 := fun hB => by simpa [hB] using (abs_nonneg (d 0)).trans_lt (hd 0)
    rw [h0, zero_add, mul_eq_zero] at h
    have := eq_zero_of_sum_mul_pow (fun i => d i.succ) (fun i => hd _) (h.resolve_right hB)
    funext i
    induction i using Fin.cases with
    | zero => exact h0
    | succ i => exact congrFun this i

/-- The weight of a vector at translated exponents. -/
theorem weight_add (b : Fin N → ℤ × ℤ) (μ a : Fin N → ℤ) :
    weight b (μ + a) = weight b a - 2 * ∑ i, (b i).2 * μ i := by
  simp only [weight, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by simp [Pi.add_apply]; ring

/-- **A combination of shifts which kills all symmetrised images of the vacuum is zero.** -/
theorem shift_coeff_eq_zero (hs : ∀ n : ℤ, n ≠ 0 → (s ^ n : Lˣ) ≠ 1)
    (κ : (Fin N → ℤ × ℤ) →₀ L)
    (h : ∀ w : List ℤ, (∀ m ∈ w, 0 < m) →
      Finsupp.linearCombination L (shift s) κ ((w.map psum).prod * vacuum L N) = 0) :
    κ = 0 := by
  classical
  by_contra hκ
  obtain ⟨b₀, hb₀, hmax⟩ := κ.support.exists_max_image
    (fun b => toLex fun i => (b i).1) (Finsupp.support_nonempty_iff.2 hκ)
  set m₀ : Fin N → ℤ := fun i => (b₀ i).1
  obtain ⟨R, hR⟩ : ∃ R : ℤ, 0 < R ∧ ∀ b ∈ κ.support, ∀ i, |(b i).1| < R ∧ |(b i).2| < R ∧
      (N : ℤ) < R := by
    have hpos : 0 ≤ ∑ b ∈ κ.support, ∑ i, (|(b i).1| + |(b i).2|) :=
      Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun i _ =>
        add_nonneg (abs_nonneg _) (abs_nonneg _)
    refine ⟨(∑ b ∈ κ.support, ∑ i, (|(b i).1| + |(b i).2|)) + N + 1, by omega,
      fun b hb i => ?_⟩
    have h1 : |(b i).1| + |(b i).2| ≤ ∑ i, (|(b i).1| + |(b i).2|) :=
      Finset.single_le_sum (f := fun i => |(b i).1| + |(b i).2|) (fun _ _ => by positivity)
        (Finset.mem_univ i)
    have h2 : ∑ i, (|(b i).1| + |(b i).2|) ≤ ∑ b ∈ κ.support, ∑ i, (|(b i).1| + |(b i).2|) :=
      Finset.single_le_sum (f := fun b : Fin N → ℤ × ℤ => ∑ i, (|(b i).1| + |(b i).2|))
        (fun _ _ => Finset.sum_nonneg fun i _ => by positivity) hb
    have := abs_nonneg (b i).1
    have := abs_nonneg (b i).2
    omega
  set B : ℤ := 8 * R with hBdef
  set μ : ℕ → Fin N → ℤ := fun t i => ((t : ℤ) + 1) * B ^ ((i : ℕ) + 1)
  have hB : 8 ≤ B := by omega
  have hgap : ∀ (t : ℕ) (i j : Fin N), i ≠ j → 6 * R < |μ t i - μ t j| := by
    intro t i j hij
    have key : ∀ p q : ℕ, p < q → 6 * R < ((t : ℤ) + 1) * (B ^ (q + 1) - B ^ (p + 1)) := by
      intro p q hpq
      have h1 : B ^ (p + 2) ≤ B ^ (q + 1) := pow_le_pow_right₀ (by omega) (by omega)
      have h2 : B ≤ B ^ (p + 1) := le_self_pow₀ (by omega) (by omega)
      have h3 : B * (B - 1) ≤ B ^ (p + 1) * (B - 1) := mul_le_mul_of_nonneg_right h2 (by omega)
      have h4 : B ^ (p + 2) = B ^ (p + 1) * B := pow_succ B (p + 1)
      have h5 : 7 * B ≤ B * (B - 1) := by nlinarith
      have h6 : B ^ (q + 1) - B ^ (p + 1) ≥ 6 * R + 1 := by nlinarith
      nlinarith
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · rw [abs_sub_comm]
      exact (key _ _ hlt).trans_le ((le_abs_self _).trans_eq' (by simp only [μ]; ring))
    · exact (key _ _ hlt).trans_le ((le_abs_self _).trans_eq' (by simp only [μ]; ring))
  have hzero : ∀ t : ℕ, ∑ b ∈ κ.support.filter (fun b => (fun i => (b i).1) = m₀),
      κ b * ((s ^ weight b (μ t + rho N) : Lˣ) : L) = 0 := by
    intro t
    have h1 := kills_injSum (Finsupp.linearCombination L (shift s) κ) h N (μ t)
      (fun i => mul_pos (by positivity) (pow_pos (by omega) _)) [] (by simp)
    rw [List.map_nil, List.prod_nil, one_mul] at h1
    have h2 := congrArg (fun F : AddMonoidAlgebra L (Fin N → ℤ) =>
      F.coeff (μ t + rho N + m₀)) h1
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, LinearMap.sum_apply,
      LinearMap.smul_apply, injSum, vacuum, Finset.sum_mul, Finset.mul_sum, single_mul_single,
      map_sum, shift_single, smul_single, smul_eq_mul, coeff_sum, coeff_single,
      Finsupp.finsetSum_apply, coeff_zero, Finsupp.zero_apply, Finsupp.single_apply, one_mul] at h2
    refine Eq.trans ?_ h2
    rw [Finset.sum_filter]
    rw [Finset.sum_congr rfl fun σ _ => Finset.sum_comm]
    rw [Finset.sum_comm (t := κ.support)]
    refine Finset.sum_congr rfl fun b hb => ?_
    rw [Finset.sum_comm]
    have hsolve : ∀ (f : Fin N ↪ Fin N) (σ : Equiv.Perm (Fin N)),
        placed (μ t) f + rho N ∘ σ + (fun i => (b i).1) = μ t + rho N + m₀ →
        f = Function.Embedding.refl _ ∧ σ = 1 ∧ (fun i => (b i).1) = m₀ := by
      intro f σ he
      have hf : f = Function.Embedding.refl _ := by
        refine Function.Embedding.ext fun i => ?_
        by_contra hne
        have hi := congrFun he (f i)
        have hp : placed (μ t) f (f i) = μ t i := by
          rw [placed, Finset.sum_apply, Finset.sum_eq_single i]
          · simp
          · intro j _ hj
            exact Pi.single_eq_of_ne (fun hh => hj (f.injective hh).symm) _
          · simp
        simp only [Pi.add_apply, Function.comp_apply, hp] at hi
        have g := hgap t i (f i) fun hh => hne hh.symm
        obtain ⟨a1, -, hN⟩ := hR.2 b hb (f i)
        obtain ⟨a2, -, -⟩ := hR.2 b₀ hb₀ (f i)
        simp only [rho, m₀] at hi
        have := (f i).isLt
        have := (σ (f i)).isLt
        rw [lt_abs] at g
        rw [abs_lt] at a1 a2
        omega
      subst hf
      have hp : placed (μ t) (Function.Embedding.refl (Fin N)) = μ t :=
        Finset.univ_sum_single (μ t)
      rw [hp, add_assoc, add_assoc, add_right_inj] at he
      have hle := hmax b hb
      by_cases hσ : σ = 1
      · subst hσ
        refine ⟨rfl, rfl, ?_⟩
        simpa using he
      · exfalso
        have hlt : toLex (rho N ∘ σ + fun i => (b i).1) < toLex (rho N + m₀) :=
          (add_lt_add_of_lt_of_le (toLex_rho_comp_le σ hσ) hle :)
        exact hlt.ne (congrArg toLex he)
    have hp : placed (μ t) (Function.Embedding.refl (Fin N)) = μ t := Finset.univ_sum_single (μ t)
    split_ifs with hm
    · rw [Finset.sum_eq_single (Function.Embedding.refl (Fin N)), Finset.sum_eq_single 1]
      · rw [if_pos (by rw [← hm, hp]; simp [add_assoc]), hp]
        simp
      · intro σ _ hσ
        exact if_neg fun he => hσ (hsolve _ _ he).2.1
      · simp
      · intro f _ hf
        exact Finset.sum_eq_zero fun σ _ => if_neg fun he => hf (hsolve _ _ he).1
      · simp
    · exact (Finset.sum_eq_zero fun f _ => Finset.sum_eq_zero fun σ _ =>
        if_neg fun he => hm (hsolve _ _ he).2.2).symm
  set S := κ.support.filter fun b => (fun i => (b i).1) = m₀
  have hu : Set.InjOn (fun b : Fin N → ℤ × ℤ =>
      ((s ^ (-2 * ∑ i, (b i).2 * B ^ ((i : ℕ) + 1)) : Lˣ) : L)) S := by
    intro b hb c hc hbc
    simp only [S, Finset.coe_filter, Set.mem_ofPred_eq] at hb hc
    have he : ∑ i, (b i).2 * B ^ ((i : ℕ) + 1) = ∑ i, (c i).2 * B ^ ((i : ℕ) + 1) := by
      by_contra hne
      refine hs (-2 * ∑ i, (b i).2 * B ^ ((i : ℕ) + 1) + 2 * ∑ i, (c i).2 * B ^ ((i : ℕ) + 1))
        (by omega) ?_
      have h' : s ^ (-2 * ∑ i, (b i).2 * B ^ ((i : ℕ) + 1)) =
          s ^ (-2 * ∑ i, (c i).2 * B ^ ((i : ℕ) + 1)) := Units.ext hbc
      rw [zpow_add, h', ← zpow_add, neg_mul, neg_add_cancel, zpow_zero]
    have hd : (fun i => (b i).2 - (c i).2) = 0 := by
      refine eq_zero_of_sum_mul_pow (B := B) _ (fun i => ?_) ?_
      · obtain ⟨-, a1, -⟩ := hR.2 b hb.1 i
        obtain ⟨-, a2, -⟩ := hR.2 c hc.1 i
        exact (abs_sub _ _).trans_lt (by omega)
      · have h0 : (∑ i, ((b i).2 - (c i).2) * B ^ (i : ℕ)) * B = 0 := by
          simp only [Finset.sum_mul, mul_assoc, ← pow_succ, sub_mul, Finset.sum_sub_distrib, he,
            sub_self]
        exact (mul_eq_zero.1 h0).resolve_right (by omega)
    exact funext fun i => Prod.ext ((congrFun hb.2 i).trans (congrFun hc.2 i).symm)
      (sub_eq_zero.1 (congrFun hd i))
  have hall := eq_zero_of_sum_pow S _ hu
    (fun b => κ b * ((s ^ weight b (μ 0 + rho N) : Lˣ) : L)) fun t => by
    refine Eq.trans (Finset.sum_congr rfl fun b _ => ?_) (hzero t)
    rw [mul_assoc, ← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul, ← Units.val_mul,
      ← zpow_add]
    congr 3
    rw [weight_add, weight_add]
    simp only [μ, Finset.mul_sum, Finset.sum_mul]
    rw [sub_add_eq_add_sub, add_sub_assoc, ← Finset.sum_sub_distrib, sub_eq_add_neg,
      ← Finset.sum_neg_distrib]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by push_cast; ring
  have := hall b₀ (Finset.mem_filter.2 ⟨hb₀, rfl⟩)
  simp only [mul_eq_zero, Units.ne_zero, or_false] at this
  exact Finsupp.mem_support_iff.1 hb₀ this

/-- **Ordered products of at most `N` operators are separated by the images of the vacuum.** -/
theorem eq_zero_of_kills [CharZero L] (hs : ∀ n : ℤ, n ≠ 0 → (s ^ n : Lˣ) ≠ 1)
    (r : ℤ × ℤ → ℤ × ℤ → Prop) [Std.Antisymm r]
    (S : Finset (List (ℤ × ℤ))) (hr : ∀ l ∈ S, l.Pairwise r) (h0 : ∀ l ∈ S, (0 : ℤ × ℤ) ∉ l)
    (hN : ∀ l ∈ S, l.length ≤ N) (γ : List (ℤ × ℤ) → L)
    (h : ∀ w : List ℤ, (∀ m ∈ w, 0 < m) →
      ∑ l ∈ S, γ l • ((l.map (op s)).prod : Module.End L _)
        ((w.map psum).prod * vacuum L N) = 0) :
    ∀ l ∈ S, γ l = 0 := by
  classical
  by_contra hne
  push Not at hne
  obtain ⟨l₁, hl₁, hne⟩ := hne
  obtain ⟨l₀, hl₀, hmax⟩ := (S.filter fun l => γ l ≠ 0).exists_max_image List.length
    ⟨l₁, Finset.mem_filter.2 ⟨hl₁, hne⟩⟩
  rw [Finset.mem_filter] at hl₀
  choose E hE hprod using fun l : List (ℤ × ℤ) =>
    exists_prod_op_eq s (N := N) l.length (fun j => l.get j)
  have hkey := shift_coeff_eq_zero s hs
    (∑ l ∈ S, ∑ f : Fin l.length → Fin N,
      Finsupp.single (placed (fun j => l.get j) f) (γ l * ((s ^ E l f : Lˣ) : L))) fun w hw => by
    refine Eq.trans ?_ (h w hw)
    simp only [map_sum, Finsupp.linearCombination_single, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [show l.map (op s) = List.ofFn fun j => (op s (l.get j) : Module.End L
      (AddMonoidAlgebra L (Fin N → ℤ))) by
      conv_lhs => rw [← List.ofFn_get l, List.map_ofFn]
      rfl, hprod, LinearMap.sum_apply, Finset.smul_sum]
    simp [mul_smul]
  obtain ⟨g⟩ : Nonempty (Fin l₀.length ↪ Fin N) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hN _ hl₀.1)
  have he := DFunLike.congr_fun hkey (placed (fun j => l₀.get j) g)
  have hne0 : ∀ l ∈ S, ∀ j : Fin l.length, l.get j ≠ 0 := fun l hl j hj =>
    h0 l hl (hj ▸ List.get_mem l j)
  have hbij : ∀ l ∈ S, γ l ≠ 0 → ∀ f : Fin l.length → Fin N,
      placed (fun j => l.get j) f = placed (fun j => l₀.get j) g →
      l = l₀ ∧ Function.Injective f := by
    intro l hl hγ f hf
    have hlen : l.length ≤ l₀.length := hmax l (Finset.mem_filter.2 ⟨hl, hγ⟩)
    obtain ⟨σ, hσ⟩ := AddMonoidAlgebra.exists_bijective_of_sum_single g (fun j => l.get j)
      (fun j => l₀.get j) (hne0 l₀ hl₀.1) (by simpa using hlen) f hf
    refine ⟨List.Perm.eq_of_pairwise (fun a b _ _ h₁ h₂ => antisymm h₁ h₂) (hr l hl)
      (hr l₀ hl₀.1) (Multiset.coe_eq_coe.1 ?_), fun j k hjk => σ.injective ?_⟩
    · have hget : ∀ m : List (ℤ × ℤ),
          (Finset.univ : Finset (Fin m.length)).val.map m.get = (m : Multiset (ℤ × ℤ)) :=
        fun m => by rw [Fin.univ_val_map, List.ofFn_get]
      rw [← hget l, ← hget l₀, ← Finset.map_univ_equiv σ, Finset.map_val, Multiset.map_map]
      exact Multiset.map_congr rfl fun j _ => hσ j
    · have hcard : ∀ i, ∃ j, f j = g i := fun i => by
        by_contra hi
        push Not at hi
        have := congrFun hf (g i)
        rw [placed_apply_of_notMem _ hi, placed, Finset.sum_apply, Finset.sum_eq_single i] at this
        · exact hne0 l₀ hl₀.1 i (by simpa using this.symm)
        · intro i' _ hi'
          exact Pi.single_eq_of_ne (fun hh => hi' (g.injective hh).symm) _
        · simp
      choose τ hτ using hcard
      have hτinj : Function.Injective τ := fun a b hab => g.injective (by
        rw [← hτ a, ← hτ b, hab])
      have hτbij : Function.Bijective τ := (Fintype.bijective_iff_injective_and_card τ).2
        ⟨hτinj, le_antisymm (Fintype.card_le_of_injective τ hτinj) (by simpa using hlen)⟩
      obtain ⟨a, rfl⟩ := hτbij.2 j
      obtain ⟨b, rfl⟩ := hτbij.2 k
      rw [hτ, hτ] at hjk
      rw [g.injective hjk]
  simp only [Finsupp.finsetSum_apply, Finsupp.single_apply, Finsupp.coe_zero, Pi.zero_apply] at he
  rw [Finset.sum_eq_single_of_mem l₀ hl₀.1 fun l hl hne' => ?_] at he
  · rw [← Finset.sum_filter, Finset.sum_congr rfl fun f hf => by
      rw [hE l₀ f (hbij l₀ hl₀.1 hl₀.2 f (Finset.mem_filter.1 hf).2).2, zpow_zero, Units.val_one,
        mul_one]] at he
    rw [Finset.sum_const, smul_eq_zero] at he
    exact he.elim (Finset.card_ne_zero.2 ⟨g, by simp⟩) hl₀.2
  · by_cases hγ : γ l = 0
    · simp [hγ]
    · exact Finset.sum_eq_zero fun f _ => if_neg fun hf => hne' (hbij l hl hγ f hf).1

end EllipticHall.Difference
