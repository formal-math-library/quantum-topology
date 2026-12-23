import Canon.Cluster.QuantumDouble
import Canon.Lemmas.QuantumTorus.FractionField
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Localization.Submodule
import Mathlib.RingTheory.Multiplicity
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Setting `q = 1` in the skew field of fractions of a quantum torus

Setting `q = 1` in a quantum torus over the Laurent polynomials in `q` gives the group algebra of
its lattice.  A fraction of the quantum torus has a value at `q = 1`, a fraction of the group
algebra, if it has a denominator that does not vanish there.  The quantum mutation formulas have the
classical ones as values.

## Main definitions and results

* `Skein.QuantumTorus.atOne ω`: the homomorphism to the group algebra.
* `Skein.QuantumTorus.exists_mul_eq_mul`: the Ore condition for the elements that do not vanish at
  `q = 1`.
* `Skein.QuantumTorus.HasValueAtOne x y`: the fraction `x` has the value `y`.  The value is unique
  (`HasValueAtOne.unique`).
* `Skein.QuantumTorus.hasValueAtOne_mutationImage`,
  `Skein.QuantumTorus.hasValueAtOne_mutationImageB`: the values of the quantum mutation formulas.
-/

open LaurentPolynomial

namespace LaurentPolynomial

/-- The value of a Laurent polynomial at `1`. -/
noncomputable def evalOne : ℚ[T;T⁻¹] →+* ℚ :=
  eval₂ (RingHom.id ℚ) 1

/-- The powers of the variable have the value `1`. -/
theorem evalOne_T (n : ℤ) : evalOne (T n) = 1 := by
  rw [evalOne, eval₂_T, one_zpow, Units.val_one]

/-- A Laurent polynomial that vanishes at `1` is divisible by `T - 1`. -/
theorem dvd_of_evalOne_eq_zero {r : ℚ[T;T⁻¹]} (hr : evalOne r = 0) : T 1 - 1 ∣ r := by
  obtain ⟨n, p, hp⟩ := exists_T_pow r
  have h1 : Polynomial.X - Polynomial.C 1 ∣ p := by
    rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval, ← Units.val_one,
      ← eval₂_toLaurent, hp]
    exact (map_mul evalOne _ _).trans (by rw [hr, zero_mul])
  have h2 := map_dvd Polynomial.toLaurent h1
  rw [hp, map_sub, Polynomial.toLaurent_X, Polynomial.toLaurent_C, map_one] at h2
  exact (isUnit_T n).dvd_mul_right.1 h2

/-- A nonzero Laurent polynomial vanishes at `1` to a finite order. -/
theorem finiteMultiplicity {r : ℚ[T;T⁻¹]} (hr : r ≠ 0) :
    FiniteMultiplicity (T 1 - 1 : ℚ[T;T⁻¹]) r := by
  have : IsNoetherianRing ℚ[T;T⁻¹] :=
    IsLocalization.isNoetherianRing (Submonoid.powers (Polynomial.X : Polynomial ℚ)) _ inferInstance
  refine FiniteMultiplicity.of_not_isUnit (fun h => ?_) hr
  have := h.map evalOne
  simp [evalOne_T] at this

end LaurentPolynomial

namespace Skein.QuantumTorus

variable {Λ : Type*} [AddCommGroup Λ] {ω : Λ →+ Λ →+ ℤ}

open Cluster.Feed (laurentRoot)

/-- The Laurent polynomials act on the group algebra by their values at `1`. -/
noncomputable abbrev algebraAtOne : Algebra ℚ[T;T⁻¹] (AddMonoidAlgebra ℚ Λ) :=
  ((algebraMap ℚ (AddMonoidAlgebra ℚ Λ)).comp evalOne).toAlgebra

attribute [local instance] algebraAtOne

/-- A Laurent polynomial acts by its value at `1`. -/
theorem smul_eq_evalOne_smul (r : ℚ[T;T⁻¹]) (y : AddMonoidAlgebra ℚ Λ) :
    r • y = evalOne r • y :=
  (Algebra.smul_def r y).trans (Algebra.smul_def (evalOne r) y).symm

/-- The powers of the variable, as units, have the value `1`. -/
theorem evalOne_laurentRoot_zpow (n : ℤ) :
    evalOne ((laurentRoot ^ n : ℚ[T;T⁻¹]ˣ) : ℚ[T;T⁻¹]) = 1 := by
  have h : Units.map (evalOne : ℚ[T;T⁻¹] →* ℚ) laurentRoot = 1 := Units.ext (evalOne_T 1)
  have h' := congrArg Units.val (map_zpow (Units.map (evalOne : ℚ[T;T⁻¹] →* ℚ)) laurentRoot n)
  rw [h, one_zpow] at h'
  exact h'

/-- Setting `q = 1` in the quantum torus gives the group algebra of the lattice. -/
noncomputable def atOne (ω : Λ →+ Λ →+ ℤ) :
    QuantumTorus ℚ[T;T⁻¹] laurentRoot ω →ₐ[ℚ[T;T⁻¹]] AddMonoidAlgebra ℚ Λ :=
  lift (fun a => .single a 1) (fun a b => by
    rw [smul_eq_evalOne_smul, evalOne_laurentRoot_zpow, one_smul,
      AddMonoidAlgebra.single_mul_single, one_mul]) rfl

/-- Monomials become monomials. -/
theorem atOne_e (a : Λ) : atOne ω (e laurentRoot ω a) = .single a 1 :=
  lift_e _ _ _ a

/-- The coefficients are set to their values at `q = 1`. -/
theorem coeff_atOne (x : QuantumTorus ℚ[T;T⁻¹] laurentRoot ω) (a : Λ) :
    (atOne ω x).coeff a = evalOne ((basis laurentRoot ω).repr x a) := by
  have key : ∀ f : Λ →₀ ℚ[T;T⁻¹],
      (atOne ω (Finsupp.linearCombination _ (basis laurentRoot ω) f)).coeff a = evalOne (f a) := by
    intro f
    induction f using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg => rw [map_add, map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hf, hg,
        Finsupp.add_apply, map_add]
    | single b r =>
      rw [Finsupp.linearCombination_single, map_smul, basis_apply, atOne_e, smul_eq_evalOne_smul]
      classical
      rw [Finsupp.single_apply]
      split_ifs with h <;> simp [h]
  rw [← key, Module.Basis.linearCombination_repr]

/-- The variable is not `1`. -/
theorem T_sub_one_ne_zero : (T 1 - 1 : ℚ[T;T⁻¹]) ≠ 0 := fun h => by
  have h1 := congrArg (·.coeff 1) (sub_eq_zero.1 h)
  simp [← T_zero] at h1

/-- An element that vanishes at `q = 1` is a multiple of `q - 1`. -/
theorem exists_smul_of_atOne_eq_zero {x : QuantumTorus ℚ[T;T⁻¹] laurentRoot ω}
    (hx : atOne ω x = 0) : ∃ y, x = (T 1 - 1 : ℚ[T;T⁻¹]) • y := by
  have h : ∀ a, (T 1 - 1 : ℚ[T;T⁻¹]) ∣ (basis laurentRoot ω).repr x a := fun a =>
    dvd_of_evalOne_eq_zero (by rw [← coeff_atOne, hx]; rfl)
  choose s hs using h
  refine ⟨(basis laurentRoot ω).repr.symm (.onFinset ((basis laurentRoot ω).repr x).support s
    fun a ha => Finsupp.mem_support_iff.2 ?_), (basis laurentRoot ω).repr.injective ?_⟩
  · rw [hs]
    exact mul_ne_zero T_sub_one_ne_zero ha
  · ext1 a
    rw [hs, map_smul, LinearEquiv.apply_symm_apply, Finsupp.smul_apply, smul_eq_mul]
    rfl

/-- A nonzero element is a power of `q - 1` times one that does not vanish at `q = 1`. -/
theorem exists_pow_smul {x : QuantumTorus ℚ[T;T⁻¹] laurentRoot ω} (hx : x ≠ 0) :
    ∃ (n : ℕ) (y : QuantumTorus ℚ[T;T⁻¹] laurentRoot ω),
      x = (T 1 - 1 : ℚ[T;T⁻¹]) ^ n • y ∧ atOne ω y ≠ 0 := by
  obtain ⟨a, ha⟩ : ∃ a, (basis laurentRoot ω).repr x a ≠ 0 := by
    by_contra! h
    exact hx ((basis laurentRoot ω).repr.map_eq_zero_iff.1 (Finsupp.ext h))
  obtain ⟨m, hm⟩ := finiteMultiplicity ha
  clear hx ha
  induction m generalizing x with
  | zero =>
    refine ⟨0, x, (by rw [pow_zero, one_smul]), fun h => hm ?_⟩
    rw [zero_add, pow_one]
    exact dvd_of_evalOne_eq_zero (by rw [← coeff_atOne, h]; rfl)
  | succ m ih =>
    by_cases h : atOne ω x = 0
    · obtain ⟨y, rfl⟩ := exists_smul_of_atOne_eq_zero h
      obtain ⟨n, z, rfl, hz⟩ := ih (x := y) fun hd => hm <| by
        rw [map_smul, Finsupp.smul_apply, smul_eq_mul, pow_succ']
        exact mul_dvd_mul_left _ hd
      exact ⟨n + 1, z, by rw [smul_smul, pow_succ'], hz⟩
    · exact ⟨0, x, (by rw [pow_zero, one_smul]), h⟩

variable [UniqueSums Λ]

/-- A left divisor that does not vanish at `q = 1` leaves the powers of `q - 1`. -/
theorem exists_smul_of_mul_eq {c : QuantumTorus ℚ[T;T⁻¹] laurentRoot ω} (hc : atOne ω c ≠ 0)
    (n : ℕ) {v w : QuantumTorus ℚ[T;T⁻¹] laurentRoot ω}
    (h : c * v = (T 1 - 1 : ℚ[T;T⁻¹]) ^ n • w) : ∃ v₀, c * v₀ = w := by
  have := (basis laurentRoot ω).isTorsionFree
  induction n generalizing v with
  | zero => exact ⟨v, by rw [h, pow_zero, one_smul]⟩
  | succ n ih =>
    have hv : atOne ω v = 0 := by
      have h1 := congrArg (atOne ω) h
      rw [map_mul, map_smul, smul_eq_evalOne_smul, map_pow, map_sub, evalOne_T, map_one, sub_self,
        zero_pow n.succ_ne_zero, zero_smul] at h1
      exact (mul_eq_zero.1 h1).resolve_left hc
    obtain ⟨v', rfl⟩ := exists_smul_of_atOne_eq_zero hv
    refine ih (v := v') (smul_right_injective _ T_sub_one_ne_zero ?_)
    change (T 1 - 1 : ℚ[T;T⁻¹]) • (c * v') = (T 1 - 1 : ℚ[T;T⁻¹]) • _
    rw [← mul_smul_comm, h, smul_smul, pow_succ']

/-- The Ore condition with denominators that do not vanish at `q = 1`. -/
theorem exists_mul_eq_mul (b : QuantumTorus ℚ[T;T⁻¹] laurentRoot ω)
    {c : QuantumTorus ℚ[T;T⁻¹] laurentRoot ω} (hc : atOne ω c ≠ 0) :
    ∃ b₁ c₁, atOne ω c₁ ≠ 0 ∧ b * c₁ = c * b₁ := by
  by_cases hb : b = 0
  · exact ⟨0, 1, by rw [map_one]; exact one_ne_zero, by rw [hb, zero_mul, mul_zero]⟩
  · obtain ⟨u, v, hu, -, huv⟩ := exists_right_common_multiple hb
      (show c ≠ 0 from fun h => hc (by rw [h, map_zero]))
    obtain ⟨n, u₀, rfl, hu₀⟩ := exists_pow_smul hu
    obtain ⟨v₀, hv₀⟩ := exists_smul_of_mul_eq hc n (huv.symm.trans (mul_smul_comm _ b u₀))
    exact ⟨v₀, u₀, hu₀, hv₀.symm⟩

/-- The fraction `x` of elements of the quantum torus has the **value `y` at `q = 1`**: it has a
denominator that does not vanish there, and `y` is the quotient of the values. -/
def HasValueAtOne (x : FractionField ℚ[T;T⁻¹] laurentRoot ω)
    (y : FractionRing (AddMonoidAlgebra ℚ Λ)) : Prop :=
  ∃ a c, atOne ω c ≠ 0 ∧ x * toFractionField laurentRoot ω c = toFractionField laurentRoot ω a ∧
    y * algebraMap _ _ (atOne ω c) = algebraMap _ _ (atOne ω a)

namespace HasValueAtOne

variable {x x' : FractionField ℚ[T;T⁻¹] laurentRoot ω} {y y' : FractionRing (AddMonoidAlgebra ℚ Λ)}

omit [UniqueSums Λ] in
/-- The group algebra embeds in its field of fractions. -/
theorem algebraMap_ne_zero {c : AddMonoidAlgebra ℚ Λ} (hc : c ≠ 0) :
    algebraMap _ (FractionRing (AddMonoidAlgebra ℚ Λ)) c ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 hc

/-- The value is unique. -/
theorem unique (h : HasValueAtOne x y) (h' : HasValueAtOne x y') : y = y' := by
  obtain ⟨a, c, hc, hx, hy⟩ := h
  obtain ⟨a', c', hc', hx', hy'⟩ := h'
  obtain ⟨b, d, hd, hcd⟩ := exists_mul_eq_mul c' hc
  have h1 : a' * d = a * b := toFractionField_injective <| by
    rw [map_mul, map_mul, ← hx, ← hx', mul_assoc, mul_assoc, ← map_mul, ← map_mul, hcd]
  have h2 := congrArg (fun z => algebraMap _ (FractionRing (AddMonoidAlgebra ℚ Λ)) (atOne ω z)) h1
  have h3 := congrArg (fun z => algebraMap _ (FractionRing (AddMonoidAlgebra ℚ Λ)) (atOne ω z)) hcd
  simp only [map_mul] at h2 h3
  rw [← hy, ← hy', mul_assoc, mul_assoc, h3] at h2
  refine (mul_right_cancel₀ ?_ h2).symm
  rw [← h3]
  exact mul_ne_zero (algebraMap_ne_zero hc') (algebraMap_ne_zero hd)

/-- An element of the quantum torus has the value that it has at `q = 1`. -/
theorem of (a : QuantumTorus ℚ[T;T⁻¹] laurentRoot ω) :
    HasValueAtOne (toFractionField laurentRoot ω a) (algebraMap _ _ (atOne ω a)) :=
  ⟨a, 1, by rw [map_one]; exact one_ne_zero, by rw [map_one, mul_one], by
    rw [map_one, map_one, mul_one]⟩

/-- Values add up. -/
theorem add (h : HasValueAtOne x y) (h' : HasValueAtOne x' y') :
    HasValueAtOne (x + x') (y + y') := by
  obtain ⟨a, c, hc, hx, hy⟩ := h
  obtain ⟨a', c', hc', hx', hy'⟩ := h'
  obtain ⟨b, d, hd, hcd⟩ := exists_mul_eq_mul c' hc
  refine ⟨a * b + a' * d, c' * d, by rw [map_mul]; exact mul_ne_zero hc' hd, ?_, ?_⟩
  · rw [add_mul, map_add, map_mul _ a' d, ← hx', mul_assoc, ← map_mul, map_mul _ a b, ← hx,
      mul_assoc, ← map_mul, hcd]
  · rw [add_mul, map_add, map_add, map_mul _ a' d, map_mul _ (atOne ω a'), ← hy', mul_assoc,
      ← map_mul, ← map_mul, map_mul _ a b, map_mul _ (atOne ω a), ← hy, mul_assoc, ← map_mul,
      ← map_mul, hcd]

/-- Values multiply. -/
theorem mul (h : HasValueAtOne x y) (h' : HasValueAtOne x' y') :
    HasValueAtOne (x * x') (y * y') := by
  obtain ⟨a, c, hc, hx, hy⟩ := h
  obtain ⟨a', c', hc', hx', hy'⟩ := h'
  obtain ⟨b, d, hd, hcd⟩ := exists_mul_eq_mul a' hc
  refine ⟨a * b, c' * d, by rw [map_mul]; exact mul_ne_zero hc' hd, ?_, ?_⟩
  · rw [map_mul, mul_assoc, ← mul_assoc x', hx', ← map_mul, hcd, map_mul, ← mul_assoc, hx, map_mul]
  · rw [map_mul, map_mul, mul_assoc, ← mul_assoc y', hy', ← map_mul, ← map_mul, hcd, map_mul,
      map_mul, ← mul_assoc, hy, map_mul, map_mul]

/-- The inverse has the inverse value, if this is not zero. -/
theorem inv (h : HasValueAtOne x y) (hy0 : y ≠ 0) : HasValueAtOne x⁻¹ y⁻¹ := by
  obtain ⟨a, c, hc, hx, hy⟩ := h
  have ha : atOne ω a ≠ 0 := fun h0 => by
    rw [h0, map_zero] at hy
    exact mul_ne_zero hy0 (algebraMap_ne_zero hc) hy
  have hx0 : x ≠ 0 := fun h0 => by
    rw [h0, zero_mul, eq_comm, map_eq_zero_iff _ toFractionField_injective] at hx
    exact ha (by rw [hx, map_zero])
  exact ⟨c, a, ha, by rw [← hx, inv_mul_cancel_left₀ hx0], by rw [← hy, inv_mul_cancel_left₀ hy0]⟩

/-- The element `1` has the value `1`. -/
theorem one : HasValueAtOne (1 : FractionField ℚ[T;T⁻¹] laurentRoot ω) 1 := by
  have h := of (1 : QuantumTorus ℚ[T;T⁻¹] laurentRoot ω)
  rwa [map_one, map_one, map_one] at h

/-- Powers have the powers of the value. -/
theorem pow (h : HasValueAtOne x y) (n : ℕ) : HasValueAtOne (x ^ n) (y ^ n) := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact one
  | succ n ih => rw [pow_succ, pow_succ]; exact ih.mul h

/-- Powers with integral exponents have the powers of the value, if this is not zero. -/
theorem zpow (h : HasValueAtOne x y) (hy : y ≠ 0) : ∀ n : ℤ, HasValueAtOne (x ^ n) (y ^ n)
  | .ofNat n => by simpa only [Int.ofNat_eq_natCast, zpow_natCast] using h.pow n
  | .negSucc n => by
    simpa only [zpow_negSucc] using (h.pow (n + 1)).inv (pow_ne_zero _ hy)

/-- Products have the products of the values. -/
theorem list_prod {ι : Type*} {u : ι → FractionField ℚ[T;T⁻¹] laurentRoot ω}
    {v : ι → FractionRing (AddMonoidAlgebra ℚ Λ)} (h : ∀ i, HasValueAtOne (u i) (v i)) :
    ∀ l : List ι, HasValueAtOne (l.map u).prod (l.map v).prod
  | [] => one
  | i :: l => by simpa only [List.map_cons, List.prod_cons] using (h i).mul (list_prod h l)

end HasValueAtOne

section Mutation

open Cluster Cluster.IsQuantumXVariety Cluster.IsQuantumDouble

variable {I : Type*} [Finite I] (f : Feed I) {t : FractionField ℚ[T;T⁻¹] laurentRoot ω}
  {X : I → FractionField ℚ[T;T⁻¹] laurentRoot ω} {x : I → FractionRing (AddMonoidAlgebra ℚ Λ)}

/-- The right-hand sides of the quantum mutation formula have the value that the formula has for
`q = 1`. -/
theorem hasValueAtOne_mutationImage (ht : HasValueAtOne t 1) (hX : ∀ i, HasValueAtOne (X i) (x i))
    {k : I} (hk : x k ≠ 0) (hk1 : ∀ n : ℤ, 1 + x k ^ n ≠ 0) (j : I) :
    HasValueAtOne (mutationImage f t X k j) (mutationImage f 1 x k j) := by
  unfold mutationImage mutationFactor
  split_ifs
  · exact (hX k).inv hk
  · have hq := ht.pow (Feed.QuantumTorus.lcmD f / f.d k)
    refine (hX j).mul (.list_prod (fun a => ?_) _)
    refine (HasValueAtOne.one.add ((hq.pow _).mul ((hX k).zpow hk _))).zpow ?_ _
    rw [one_pow, one_pow, one_mul]
    exact hk1 _

/-- The right-hand sides of the quantum mutation formula of the double have the value that the
formula has for `q = 1`. -/
theorem hasValueAtOne_mutationImageB (ht : HasValueAtOne t 1)
    {B : (I → ℤ) → FractionField ℚ[T;T⁻¹] laurentRoot ω}
    {b : (I → ℤ) → FractionRing (AddMonoidAlgebra ℚ Λ)} (hB : ∀ a, HasValueAtOne (B a) (b a))
    (hX : ∀ i, HasValueAtOne (X i) (x i)) {k : I} (hk : ∀ n : ℤ, 1 + x k ^ n ≠ 0) (j : I) :
    HasValueAtOne (mutationImageB f t B X k j) (mutationImageB f 1 b x k j) := by
  unfold mutationImageB mutationFactorB
  split_ifs
  · have hq := ht.pow (Feed.QuantumTorus.lcmD f / f.d k)
    refine ((HasValueAtOne.one.add (hq.mul ((hX k).mul (hB _)))).mul
      ((HasValueAtOne.one.add (hq.mul (hX k))).inv ?_)).mul (hB _)
    rw [one_pow, one_mul, ← zpow_one (x k)]
    exact hk 1
  · exact hB _

end Mutation

/-- The monomials of the group algebra, in its field of fractions. -/
noncomputable def monomialAtOne (Λ : Type*) [AddCommGroup Λ] [UniqueSums Λ] :
    Multiplicative Λ →* FractionRing (AddMonoidAlgebra ℚ Λ) :=
  (algebraMap (AddMonoidAlgebra ℚ Λ) (FractionRing (AddMonoidAlgebra ℚ Λ)) : _ →* _).comp
    (AddMonoidAlgebra.of ℚ Λ)

/-- The monomials of the quantum torus have the monomials of the group algebra as values. -/
theorem hasValueAtOne_e (a : Λ) :
    HasValueAtOne (toFractionField laurentRoot ω (e laurentRoot ω a))
      (monomialAtOne Λ (.ofAdd a)) := by
  have h := HasValueAtOne.of (e laurentRoot ω a)
  rw [atOne_e] at h
  exact h

open Cluster in
/-- The generators of a feed have the generators of the group algebra as values. -/
theorem hasValueAtOne_X {I : Type*} [Finite I] [DecidableEq I] (f : Feed I) (i : I) :
    HasValueAtOne (Feed.SkewField.X f i) (monomialAtOne (I → ℤ) (.ofAdd (Pi.single i 1))) := by
  unfold Feed.SkewField.X
  convert hasValueAtOne_e _

/-- The powers of the quantum parameter have the value `1`. -/
theorem hasValueAtOne_T (n : ℤ) :
    HasValueAtOne (algebraMap ℚ[T;T⁻¹] (FractionField ℚ[T;T⁻¹] laurentRoot ω) (T n)) 1 := by
  have h := HasValueAtOne.of (algebraMap ℚ[T;T⁻¹] (QuantumTorus ℚ[T;T⁻¹] laurentRoot ω) (T n))
  rw [AlgHom.commutes, (atOne ω).commutes,
    Algebra.algebraMap_eq_smul_one (A := AddMonoidAlgebra _ _), smul_eq_evalOne_smul, evalOne_T,
    one_smul, map_one] at h
  exact h

/-- One plus a monomial is not zero. -/
theorem one_add_monomialAtOne_zpow_ne_zero (a : Multiplicative Λ) (n : ℤ) :
    1 + monomialAtOne Λ a ^ n ≠ 0 := by
  rw [← map_zpow]
  have h : (1 + AddMonoidAlgebra.of ℚ Λ (a ^ n) : AddMonoidAlgebra ℚ Λ) ≠ 0 := fun h => by
    have h1 := congrArg (AddMonoidAlgebra.lift ℚ ℚ Λ 1) h
    rw [map_add, map_one, map_zero, AddMonoidAlgebra.lift_of] at h1
    norm_num at h1
  have h2 := HasValueAtOne.algebraMap_ne_zero h
  rw [map_add, map_one] at h2
  exact h2

end Skein.QuantumTorus
