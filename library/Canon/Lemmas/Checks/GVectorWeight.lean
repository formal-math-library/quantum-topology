/-
The g-vector of a rational function is its weight under the action of a torus.
-/
import Canon.Cluster.GVector
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RingTheory.Localization.NumDen
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.RootsOfUnity.Basic
import Mathlib.Tactic.LinearCombination

/-!
# g-vectors as weights of a torus

The torus of the characters of `ℤ ^ κ` acts on the rational functions in the cluster variables `x i`
and the principal coefficients `t j`: it multiplies `x i` by the coordinate function `i` and `t j`
by the character `-ε j`. Over an infinite field a rational function has the g-vector `g` exactly
when it is an eigenfunction of this action with the weight `g`.

## Main results

* `Checks.GVectorWeight.isGVector_iff_act`
-/

namespace Checks.GVectorWeight

open MvPolynomial Cluster

variable {κ : Type*} [DecidableEq κ] [Fintype κ] {k : Type*} [Field k]

/-- The character of the torus with the exponents `a`. -/
def character (a : κ → ℤ) : (κ → kˣ) →* k :=
  (Units.coeHom k).comp
    { toFun := fun t => ∏ i, t i ^ a i
      map_one' := by simp
      map_mul' := fun s t => by simp [mul_zpow, Finset.prod_mul_distrib] }

omit [DecidableEq κ] in
/-- The character with the exponents `a` takes the value `∏ i, t i ^ a i` at `t`. -/
theorem character_apply (a : κ → ℤ) (t : κ → kˣ) : character a t = ((∏ i, t i ^ a i : kˣ) : k) :=
  rfl

omit [DecidableEq κ] in
/-- A character has no zeros. -/
theorem character_ne_zero (a : κ → ℤ) (t : κ → kˣ) : character a t ≠ 0 :=
  Units.ne_zero _

omit [DecidableEq κ] in
/-- The character of a sum of exponents is the product of the characters. -/
theorem character_add (a b : κ → ℤ) (t : κ → kˣ) :
    character (a + b) t = character a t * character b t := by
  simp [character_apply, zpow_add, Finset.prod_mul_distrib]

omit [DecidableEq κ] in
/-- The character with the exponents `0` is trivial. -/
theorem character_zero (t : κ → kˣ) : character 0 t = 1 := by
  simp [character_apply]

omit [DecidableEq κ] in
/-- The character of a sum of multiples is the product of the powers of the characters. -/
theorem character_sum {σ : Type*} (s : Finset σ) (m : σ → ℕ) (w : σ → κ → ℤ) (t : κ → kˣ) :
    character (∑ i ∈ s, m i • w i) t = ∏ i ∈ s, character (w i) t ^ m i := by
  have hn : ∀ (n : ℕ) (a : κ → ℤ), character (n • a) t = character a t ^ n := fun n a => by
    induction n with
    | zero => rw [zero_smul, character_zero, pow_zero]
    | succ n ih => rw [succ_nsmul, character_add, ih, pow_succ]
  classical
  induction s using Finset.induction_on with
  | empty => simp [character_zero]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, character_add, ih, hn]

/-- Over an infinite field different exponents give different characters. -/
theorem character_injective [Infinite k] :
    Function.Injective (character : (κ → ℤ) → (κ → kˣ) →* k) := by
  intro a b hab
  funext i
  by_contra hne
  have h1 : ∀ u : kˣ, u ^ (a i - b i) = 1 := fun u => by
    have h := DFunLike.congr_fun hab (Pi.mulSingle i u)
    rw [character_apply, character_apply, Units.val_inj, Finset.prod_eq_single i,
      Finset.prod_eq_single i, Pi.mulSingle_eq_same] at h
    · rw [zpow_sub, h, mul_inv_cancel]
    · intro j _ hj
      rw [Pi.mulSingle_eq_of_ne hj, one_zpow]
    · simp
    · intro j _ hj
      rw [Pi.mulSingle_eq_of_ne hj, one_zpow]
    · simp
  have hn : NeZero (a i - b i).natAbs := ⟨Int.natAbs_ne_zero.2 (sub_ne_zero.2 hne)⟩
  have h2 : ∀ u : kˣ, u ∈ rootsOfUnity (a i - b i).natAbs k := fun u => by
    rw [mem_rootsOfUnity, pow_natAbs_eq_one]
    exact h1 u
  have : Finite kˣ := Finite.of_injective (fun u => (⟨u, h2 u⟩ : rootsOfUnity _ k)) fun u v h =>
    congrArg Subtype.val h
  classical
  exact not_finite_iff_infinite.2 ‹_› (Finite.of_surjective (fun o : Option kˣ => o.elim 0 (↑))
    fun c => if h : c = 0 then ⟨none, h.symm⟩ else ⟨some (Units.mk0 c h), rfl⟩)

variable (ε : Matrix κ κ ℤ)

/-- The action of the torus on polynomials. -/
noncomputable def scale (t : κ → kˣ) : MvPolynomial (κ ⊕ κ) k →ₐ[k] MvPolynomial (κ ⊕ κ) k :=
  aeval fun s => C (character (principalWeight ε s) t) * X s

/-- The torus multiplies a monomial by the character of its degree. -/
theorem scale_monomial (t : κ → kˣ) (m : κ ⊕ κ →₀ ℕ) (c : k) :
    scale ε t (monomial m c) =
      C (character (Finsupp.weight (principalWeight ε) m) t) * monomial m c := by
  rw [scale, aeval_monomial, Finsupp.weight_apply, Finsupp.sum, character_sum, monomial_eq]
  simp only [Finsupp.prod, mul_pow, Finset.prod_mul_distrib, algebraMap_eq, map_prod, map_pow]
  ring

/-- The torus acts on a homogeneous polynomial by the character of its degree. -/
theorem scale_of_isWeightedHomogeneous {P : MvPolynomial (κ ⊕ κ) k} {a : κ → ℤ}
    (hP : P.IsWeightedHomogeneous (principalWeight ε) a) (t : κ → kˣ) :
    scale ε t P = C (character a t) * P := by
  conv_lhs => rw [P.as_sum]
  conv_rhs => rw [P.as_sum]
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [scale_monomial, hP (mem_support_iff.1 hm)]

/-- An element of the torus acts injectively on the polynomials. -/
theorem scale_injective (t : κ → kˣ) :
    Function.Injective (scale ε t : _ → MvPolynomial (κ ⊕ κ) k) := by
  have h : (scale ε t⁻¹).comp (scale ε t) = AlgHom.id k (MvPolynomial (κ ⊕ κ) k) := by
    refine MvPolynomial.algHom_ext fun s => ?_
    rw [AlgHom.comp_apply, scale, scale, aeval_X, map_mul, aeval_X, aeval_C, algebraMap_eq,
      ← mul_assoc, ← C_mul, ← map_mul, mul_inv_cancel, map_one, C_1, one_mul]
    rfl
  exact Function.LeftInverse.injective (g := scale ε t⁻¹) fun P => AlgHom.congr_fun h P

/-- The action of the torus on rational functions. -/
noncomputable def act (t : κ → kˣ) :
    FractionRing (MvPolynomial (κ ⊕ κ) k) →+* FractionRing (MvPolynomial (κ ⊕ κ) k) :=
  IsFractionRing.map (j := (scale ε t : MvPolynomial (κ ⊕ κ) k →+* MvPolynomial (κ ⊕ κ) k))
    (scale_injective ε t)

/-- On polynomials the action on rational functions is the action on polynomials. -/
theorem act_algebraMap (t : κ → kˣ) (P : MvPolynomial (κ ⊕ κ) k) :
    act ε t (algebraMap _ _ P) = algebraMap _ _ (scale ε t P) := by
  simp [act, IsFractionRing.map]

/-- The torus multiplies each coefficient of a polynomial by the character of the degree of its
monomial. -/
theorem coeff_scale (t : κ → kˣ) (P : MvPolynomial (κ ⊕ κ) k) (m : κ ⊕ κ →₀ ℕ) :
    coeff m (scale ε t P) = character (Finsupp.weight (principalWeight ε) m) t * coeff m P := by
  induction P using MvPolynomial.induction_on' with
  | monomial n c =>
    rw [scale_monomial, coeff_C_mul, coeff_monomial]
    split_ifs with h
    · rw [h]
    · rw [mul_zero, mul_zero]
  | add P Q hP hQ => rw [map_add, coeff_add, coeff_add, hP, hQ, mul_add]

/-- The torus does not change the monomials that occur in a polynomial. -/
theorem support_scale (t : κ → kˣ) (P : MvPolynomial (κ ⊕ κ) k) :
    (scale ε t P).support = P.support := by
  ext m
  rw [mem_support_iff, mem_support_iff, coeff_scale, mul_ne_zero_iff,
    and_iff_right (character_ne_zero _ t)]

/-- The torus does not change the total degree of a polynomial. -/
theorem totalDegree_scale (t : κ → kˣ) (P : MvPolynomial (κ ⊕ κ) k) :
    (scale ε t P).totalDegree = P.totalDegree := by
  rw [totalDegree, totalDegree, support_scale]

/-- A polynomial that divides its images under the torus is an eigenfunction. -/
theorem exists_scale_eq {t : κ → kˣ} {P : MvPolynomial (κ ⊕ κ) k} (hP : P ≠ 0)
    (h : P ∣ scale ε t P) : ∃ c : k, scale ε t P = C c * P := by
  obtain ⟨R, hR⟩ := h
  have hR0 : R ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hR
    exact hP (scale_injective ε t (by rw [hR, map_zero]))
  have hdeg := totalDegree_mul_of_isDomain hP hR0
  rw [← hR, totalDegree_scale, left_eq_add] at hdeg
  exact ⟨coeff 0 R, by rw [hR, mul_comm, ← totalDegree_eq_zero_iff_eq_C.1 hdeg]⟩

/-- An eigenfunction of the torus is homogeneous, and its eigenvalue is the character of its
degree. -/
theorem exists_isWeightedHomogeneous [Infinite k] {P : MvPolynomial (κ ⊕ κ) k} (hP : P ≠ 0)
    {c : (κ → kˣ) → k} (h : ∀ t, scale ε t P = C (c t) * P) :
    ∃ a : κ → ℤ, P.IsWeightedHomogeneous (principalWeight ε) a ∧ ∀ t, c t = character a t := by
  obtain ⟨m, hm⟩ := support_nonempty.2 hP
  have hc : ∀ n ∈ P.support, ∀ t,
      character (Finsupp.weight (principalWeight ε) n) t = c t := fun n hn t => by
    have := congrArg (coeff n) (h t)
    rw [coeff_scale, coeff_C_mul] at this
    exact mul_right_cancel₀ (mem_support_iff.1 hn) this
  refine ⟨Finsupp.weight (principalWeight ε) m, fun n hn => ?_, fun t => (hc m hm t).symm⟩
  refine character_injective (k := k) (MonoidHom.ext fun t => ?_)
  rw [hc n (mem_support_iff.2 hn), hc m hm]

/-- **The g-vector is a weight**: over an infinite field a rational function has the g-vector `g`
exactly when it is an eigenfunction of the torus with the weight `g`. -/
theorem isGVector_iff_act [Infinite k] (z : FractionRing (MvPolynomial (κ ⊕ κ) k)) (g : κ → ℤ) :
    IsGVector ε z g ↔
      z ≠ 0 ∧ ∀ t : κ → kˣ, act ε t z = algebraMap k _ (character g t) * z := by
  have hC : ∀ c : k, algebraMap (MvPolynomial (κ ⊕ κ) k) (FractionRing (MvPolynomial (κ ⊕ κ) k))
      (C c) = algebraMap k _ c := fun c =>
    (IsScalarTower.algebraMap_apply k (MvPolynomial (κ ⊕ κ) k) _ c).symm
  have hinj := IsFractionRing.injective (MvPolynomial (κ ⊕ κ) k)
    (FractionRing (MvPolynomial (κ ⊕ κ) k))
  constructor
  · rintro ⟨hz, P, Q, a, b, hQ, hP, hQb, hPQ, rfl⟩
    refine ⟨hz, fun t => ?_⟩
    have hQ' : algebraMap (MvPolynomial (κ ⊕ κ) k)
        (FractionRing (MvPolynomial (κ ⊕ κ) k)) Q ≠ 0 := by
      rwa [Ne, map_eq_zero_iff _ hinj]
    have h := congrArg (act ε t) hPQ
    rw [map_mul, act_algebraMap, act_algebraMap, scale_of_isWeightedHomogeneous ε hP,
      scale_of_isWeightedHomogeneous ε hQb, map_mul, map_mul, hC, hC, ← hPQ] at h
    have hb : algebraMap k (FractionRing (MvPolynomial (κ ⊕ κ) k)) (character b t) ≠ 0 := by
      rw [Ne, map_eq_zero]
      exact character_ne_zero b t
    have hab : character a t = character (a - b) t * character b t := by
      rw [← character_add, sub_add_cancel]
    refine mul_right_cancel₀ (mul_ne_zero hb hQ') ?_
    rw [h, hab, map_mul]
    ring
  · rintro ⟨hz, h⟩
    obtain ⟨P, Q, hrel, rfl⟩ :=
      IsFractionRing.exists_reduced_fraction (A := MvPolynomial (κ ⊕ κ) k) z
    have hQ : (Q : MvPolynomial (κ ⊕ κ) k) ≠ 0 := nonZeroDivisors.ne_zero Q.2
    have hP : P ≠ 0 := by
      rintro rfl
      exact hz (IsLocalization.mk'_zero Q)
    have key : ∀ t, scale ε t P * (Q : MvPolynomial (κ ⊕ κ) k) =
        C (character g t) * P * scale ε t Q := fun t => by
      have h1 := h t
      have h2 := congrArg (act ε t) (IsLocalization.mk'_spec
        (FractionRing (MvPolynomial (κ ⊕ κ) k)) P Q)
      rw [map_mul, h1, act_algebraMap, act_algebraMap] at h2
      refine hinj ?_
      rw [map_mul, map_mul, map_mul, ← h2, hC, ← IsLocalization.mk'_spec
        (FractionRing (MvPolynomial (κ ⊕ κ) k)) P Q]
      ring
    have hu : ∀ t, IsUnit (C (character g t) : MvPolynomial (κ ⊕ κ) k) := fun t =>
      (IsUnit.mk0 _ (character_ne_zero g t)).map C
    have hdP : ∀ t, P ∣ scale ε t P := fun t =>
      hrel.dvd_of_dvd_mul_right ⟨C (character g t) * scale ε t Q, by rw [key]; ring⟩
    have hdQ : ∀ t, (Q : MvPolynomial (κ ⊕ κ) k) ∣ scale ε t Q := fun t =>
      (hu t).dvd_mul_left.1 (hrel.symm.dvd_of_dvd_mul_left ⟨scale ε t P, by
        rw [mul_comm _ (scale ε t P), key]; ring⟩)
    choose cP hcP using fun t => exists_scale_eq ε hP (hdP t)
    choose cQ hcQ using fun t => exists_scale_eq ε hQ (hdQ t)
    obtain ⟨a, ha, hPa⟩ := exists_isWeightedHomogeneous ε hP hcP
    obtain ⟨b, hb, hQb⟩ := exists_isWeightedHomogeneous ε hQ hcQ
    refine ⟨hz, P, Q, a, b, hQ, ha, hb, IsLocalization.mk'_spec _ P Q, ?_⟩
    rw [eq_sub_iff_add_eq]
    refine character_injective (k := k) (MonoidHom.ext fun t => ?_)
    have h1 := key t
    rw [hcP, hcQ, hPa, hQb] at h1
    refine C_injective _ _ (mul_right_cancel₀ (mul_ne_zero hP hQ) ?_)
    rw [character_add, C_mul]
    linear_combination -h1

end Checks.GVectorWeight
