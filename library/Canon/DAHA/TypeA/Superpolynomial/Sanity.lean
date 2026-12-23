import Canon.DAHA.TypeA.JonesPolynomial.Sanity
import Canon.DAHA.TypeA.Superpolynomial
import Canon.Lemmas.DAHA.TypeA.RankZeroJones
import Canon.Lemmas.DAHA.TypeA.RationalParameters
import Canon.Lemmas.DAHA.TypeA.SuperpolynomialHomflypt
import Canon.Lemmas.FurtherTheory.DAHA.WeightSuperpolynomial
import Canon.Lemmas.Supplements.DAHA.SuperpolynomialValues
import Canon.LinkPoly.Homfly.Sanity
import Canon.FurtherTheorems.RefinedTorusKnots.Sanity
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Tactic.NormNum

/-!
# Tests for the tilde-normalisation and the superpolynomial

The normalisation is unique over any field, and keeps the coefficient of the lowest monomial.

Every torus knot has in every colour and rank exactly one tilde-normalised DAHA-Jones polynomial,
and these have exactly one superpolynomial, the DAHA superpolynomial of the source.  At `t = q` and
`-a` it is the quotient of the coloured HOMFLY-PT invariants of the knot and of the unknot, and at
`a = -t^N` that of Gorsky and Neguț's superpolynomials for `N`, each up to a monomial.  The
superpolynomial of the unknot is `1` and that of the trefoil for one box is `1 + q t + a q`; in the
colour `ω_2` it has a negative power of `t`.  A family of polynomials that belongs to no torus knot
has none, even if a polynomial in `a` gives it in every rank.
-/

noncomputable section

open MvPolynomial LaurentPolynomial

namespace DAHA.TypeA.SuperpolynomialSanity

/-- Rational functions in two variables over `ℚ`. -/
abbrev Fld : Type := FractionRing (MvPolynomial (Fin 2) ℚ)

/-- The variable `i` as an invertible rational function. -/
def var (i : Fin 2) : Fldˣ :=
  Units.mk0 (algebraMap (MvPolynomial (Fin 2) ℚ) Fld (MvPolynomial.X i))
    ((map_ne_zero_iff (algebraMap (MvPolynomial (Fin 2) ℚ) Fld)
      (IsFractionRing.injective (MvPolynomial (Fin 2) ℚ) Fld)).2 (MvPolynomial.X_ne_zero i))

/-- No nonzero integer polynomial vanishes at the variables. -/
theorem var_injective : Function.Injective
    (eval₂Hom (Int.castRingHom Fld) ![(var 0 : Fld), (var 1 : Fld)]) :=
  eval₂Hom_variables_injective (u := var 0) (v := var 1) rfl rfl

/-- Example. The trefoil value `q^(-3) t^(-2) (1 + q t - q t²)` in rank one. -/
theorem trefoil_isTildeNormalization {K : Type*} [Field K] (r v : Kˣ)
    (h : AlgebraicIndependent ℤ ![(r : K), (v : K)]) :
    IsTildeNormalization r v 2
      (((r⁻¹ ^ 6 * v⁻¹ ^ 4 : Kˣ) : K) *
        (1 + (r : K) ^ 2 * (v : K) ^ 2 - (r : K) ^ 2 * (v : K) ^ 4))
      (1 + X 0 * X 1 - X 0 * X 1 ^ 2) := by
  refine ⟨two_pos, h, by simp [← constantCoeff_eq], -6, -4, ?_⟩
  simp [eval₂_add, eval₂_sub, eval₂_mul, eval₂_pow, zpow_neg, ← pow_mul]

/-- Value. Where `q = u^d`, `t = v²`: the normalisation of `u^3 v^(-1) (1 + t)` is `1 + t`. -/
theorem shifted_isTildeNormalization :
    IsTildeNormalization (var 0) (var 1) 1
      (((var 0 ^ (3 : ℤ) * var 1 ^ (-1 : ℤ) : Fldˣ) : Fld) * (1 + (var 1 : Fld) ^ 2))
      (1 + X 1) :=
  ⟨one_pos, algebraicIndependent_of_injective var_injective, by simp, 3, -1, by simp [eval₂_add]⟩

/-- Value. The lowest monomial is divided out: `t + t²` has the normalisation `1 + t`, and
`t + t²` is no normalisation of itself. -/
theorem lowest_monomial :
    IsTildeNormalization (var 0) (var 1) 1 ((var 1 : Fld) ^ 2 + (var 1 : Fld) ^ 4) (1 + X 1) ∧
      ¬ IsTildeNormalization (var 0) (var 1) 1 ((var 1 : Fld) ^ 2 + (var 1 : Fld) ^ 4)
        (X 1 + X 1 ^ 2) := by
  refine ⟨⟨one_pos, algebraicIndependent_of_injective var_injective, by simp, 0, 2, ?_⟩,
    fun h => ?_⟩
  · simp [eval₂_add]
    ring
  · have h0 := h.2.2.1
    rw [← constantCoeff_eq] at h0
    simp at h0

/-- The exponent of a monomial and its natural number. -/
theorem zpow_natCast_pair {G : Type*} [CommGroup G] (x y : G) (a b c d : ℤ) :
    x ^ a * y ^ b * (x ^ c * y ^ d) = x ^ (a + c) * y ^ (b + d) := by
  rw [mul_mul_mul_comm, zpow_add, zpow_add]

/-- Property. Over any field the normalisation is unique. -/
theorem isTildeNormalization_unique {K : Type*} [Field K] (u v : Kˣ) {d : ℕ} {F : K}
    {p p' : MvPolynomial (Fin 2) ℤ} (hp : IsTildeNormalization u v d F p)
    (hp' : IsTildeNormalization u v d F p') : p = p' := by
  obtain ⟨hd, hind, h0, a, b, rfl⟩ := hp
  obtain ⟨-, -, h0', a', b', h⟩ := hp'
  obtain ⟨i, hi⟩ : ∃ i : ℕ, (i : ℤ) = (a - a') ⊔ 0 := ⟨_, Int.toNat_of_nonneg le_sup_right⟩
  obtain ⟨j, hj⟩ : ∃ i : ℕ, (i : ℤ) = (b - b') ⊔ 0 := ⟨_, Int.toNat_of_nonneg le_sup_right⟩
  obtain ⟨i', hi'⟩ : ∃ i : ℕ, (i : ℤ) = (a' - a) ⊔ 0 := ⟨_, Int.toNat_of_nonneg le_sup_right⟩
  obtain ⟨j', hj'⟩ : ∃ i : ℕ, (i : ℤ) = (b' - b) ⊔ 0 := ⟨_, Int.toNat_of_nonneg le_sup_right⟩
  let S : MvPolynomial (Fin 2) ℤ →ₐ[ℤ] MvPolynomial (Fin 2) ℤ := aeval ![X 0 ^ d, X 1 ^ 2]
  have hS : ∀ (w : Fin 2 → K) (p : MvPolynomial (Fin 2) ℤ), eval₂ (Int.castRingHom K) w (S p) =
      eval₂ (Int.castRingHom K) ![w 0 ^ d, w 1 ^ 2] p := fun w p =>
    RingHom.congr_fun (f := (eval₂Hom (Int.castRingHom K) w).comp S.toRingHom)
      (g := eval₂Hom (Int.castRingHom K) ![w 0 ^ d, w 1 ^ 2])
      (MvPolynomial.ringHom_ext (fun r => by simp [S]) fun k => by fin_cases k <;> simp [S]) p
  have hkey : X 0 ^ i * X 1 ^ j * S p = X 0 ^ i' * X 1 ^ j' * S p' := by
    rw [algebraicIndependent_iff_injective_aeval] at hind
    refine hind ?_
    have h1 : (((u ^ i * v ^ j : Kˣ) : K) *
        eval₂ (Int.castRingHom K) ![((u ^ d : Kˣ) : K), (v : K) ^ 2] p) =
        ((u ^ i' * v ^ j' : Kˣ) : K) *
          eval₂ (Int.castRingHom K) ![((u ^ d : Kˣ) : K), (v : K) ^ 2] p' := by
      have e1 : u ^ i * v ^ j = u ^ ((i : ℤ) - a) * v ^ ((j : ℤ) - b) * (u ^ a * v ^ b) := by
        rw [zpow_natCast_pair, sub_add_cancel, sub_add_cancel, zpow_natCast, zpow_natCast]
      have e2 : u ^ i' * v ^ j' = u ^ ((i : ℤ) - a) * v ^ ((j : ℤ) - b) * (u ^ a' * v ^ b') := by
        rw [zpow_natCast_pair, ← zpow_natCast u i', ← zpow_natCast v j']
        congr 2 <;> omega
      rw [e1, e2, Units.val_mul (_ * _), Units.val_mul (_ * _), mul_assoc, mul_assoc, h]
    simpa [aeval_def, algebraMap_int_eq, hS] using h1
  have hmap : ∀ q : MvPolynomial (Fin 2) ℤ,
      eval₂ (Int.castRingHom Fld) ![((var 0 ^ d : Fldˣ) : Fld), (var 1 : Fld) ^ 2] q =
        eval₂ (Int.castRingHom Fld) ![(var 0 : Fld), (var 1 : Fld)]
          (S q) := fun q =>
    RingHom.congr_fun (f := eval₂Hom (Int.castRingHom Fld) _)
      (g := (eval₂Hom (Int.castRingHom Fld) ![(var 0 : Fld), (var 1 : Fld)]).comp S.toRingHom)
      (MvPolynomial.ringHom_ext (fun r => by simp [S]) fun k => by fin_cases k <;> simp [S]) q
  refine (monomial_factor_unique_of_ne_zero (u := var 0) (v := var 1) rfl rfl hd (a := (i : ℤ))
    (b := (j : ℤ)) (a' := (i' : ℤ)) (b' := (j' : ℤ)) h0 h0' ?_).2.2
  have h2 := congrArg (eval₂ (Int.castRingHom Fld) ![(var 0 : Fld), (var 1 : Fld)]) hkey
  simp only [eval₂_mul, ← hmap] at h2
  simpa [eval₂_mul, eval₂_pow] using h2

/-- Value. The coefficient of the lowest monomial is not divided out: `2` is the normalisation of
`2 q`, and `1` is none. -/
theorem two_isTildeNormalization :
    IsTildeNormalization (var 0) (var 1) 1 (2 * (var 0 : Fld)) (2 : MvPolynomial (Fin 2) ℤ) ∧
      ¬ IsTildeNormalization (var 0) (var 1) 1 (2 * (var 0 : Fld)) 1 := by
  have h2 : coeff 0 (2 : MvPolynomial (Fin 2) ℤ) ≠ 0 := by
    rw [← constantCoeff_eq, map_ofNat]
    norm_num
  have hq : IsTildeNormalization (var 0) (var 1) 1 (2 * (var 0 : Fld))
      (2 : MvPolynomial (Fin 2) ℤ) :=
    ⟨one_pos, algebraicIndependent_of_injective var_injective, h2, 1, 0, by simp [mul_comm]⟩
  refine ⟨hq, fun h => ?_⟩
  have h' := congrArg constantCoeff (isTildeNormalization_unique _ _ hq h)
  simp [map_ofNat] at h'

/-- Non-example. `0` has no lowest monomial, so it has no normalisation. -/
theorem zero_value_not_isTildeNormalization (p : MvPolynomial (Fin 2) ℤ) :
    ¬ IsTildeNormalization (var 0) (var 1) 1 (0 : Fld) p := by
  rintro ⟨-, hind, hp, a, b, h⟩
  rw [eq_comm, mul_eq_zero, or_iff_right (Units.ne_zero _),
    eval₂_eq_algebraMap_powerSubst (u := var 0) (v := var 1) rfl rfl, map_eq_zero_iff _
      (IsFractionRing.injective (MvPolynomial (Fin 2) ℚ) Fld)] at h
  exact hp (by rw [powerSubst_injective one_pos (h.trans (map_zero _).symm), coeff_zero])

/-- Non-example. `q + t` has no lowest monomial: neither of its monomials divides the other, so it
has no normalisation. -/
theorem sum_not_isTildeNormalization (p : MvPolynomial (Fin 2) ℤ) :
    ¬ IsTildeNormalization (var 0) (var 1) 1 ((var 0 : Fld) + (var 1 : Fld) ^ 2) p := by
  rintro ⟨-, -, hp, a, b, h⟩
  rw [eval₂_eq_algebraMap_powerSubst (u := var 0) (v := var 1) rfl rfl] at h
  have hA : coeff 0 (powerSubst 1 p) ≠ 0 := by simpa [coeff_zero_powerSubst one_pos] using hp
  generalize powerSubst 1 p = A at h hA
  obtain ⟨i, hi⟩ : ∃ i : ℕ, (i : ℤ) = -a ⊔ 0 := ⟨_, Int.toNat_of_nonneg le_sup_right⟩
  obtain ⟨j, hj⟩ : ∃ j : ℕ, (j : ℤ) = -b ⊔ 0 := ⟨_, Int.toNat_of_nonneg le_sup_right⟩
  obtain ⟨i', hi'⟩ : ∃ i' : ℕ, (i' : ℤ) = i + a := ⟨(i + a).toNat, Int.toNat_of_nonneg (by omega)⟩
  obtain ⟨j', hj'⟩ : ∃ j' : ℕ, (j' : ℤ) = j + b := ⟨(j + b).toNat, Int.toNat_of_nonneg (by omega)⟩
  let e : ℕ → ℕ → Fin 2 →₀ ℕ := fun i j => Finsupp.single 0 i + Finsupp.single 1 j
  have hmon : ∀ i j : ℕ, algebraMap (MvPolynomial (Fin 2) ℚ) Fld (monomial (e i j) 1) =
      ((var 0 ^ (i : ℤ) * var 1 ^ (j : ℤ) : Fldˣ) : Fld) := fun i j => by
    simp [e, var, ← map_pow, ← map_mul, X_pow_eq_monomial, monomial_mul]
  have hkey : monomial (e (i + 1) j) 1 + monomial (e i (j + 2)) 1 = monomial (e i' j') 1 * A := by
    refine IsFractionRing.injective (MvPolynomial (Fin 2) ℚ) Fld ?_
    have e1 : (var 0 ^ (i' : ℤ) * var 1 ^ (j' : ℤ) : Fldˣ) =
        var 0 ^ (i : ℤ) * var 1 ^ (j : ℤ) * (var 0 ^ a * var 1 ^ b) := by
      rw [hi', hj', zpow_add, zpow_add, mul_mul_mul_comm]
    rw [map_add, map_mul, hmon, hmon, hmon, e1, Units.val_mul (_ * _), mul_assoc, ← h]
    push_cast
    simp only [zpow_natCast]
    norm_cast
    push_cast
    ring
  have hle : ∀ i j k l : ℕ, e i j ≤ e k l ↔ i ≤ k ∧ j ≤ l := fun i j k l => by
    simp [e, Finsupp.le_def, Fin.forall_fin_two]
  have hinj : ∀ i j k l : ℕ, e i j = e k l ↔ i = k ∧ j = l := fun i j k l => by
    simp [e, Finsupp.ext_iff, Fin.forall_fin_two]
  have hc := fun k l => congrArg (coeff (e k l)) hkey
  simp only [coeff_add, coeff_monomial, coeff_monomial_mul', one_mul, hle, hinj] at hc
  have h1 : i' ≤ i + 1 ∧ j' ≤ j := by
    by_contra hn
    simpa [hn] using hc (i + 1) j
  have h2 : i' ≤ i ∧ j' ≤ j + 2 := by
    by_contra hn
    simpa [hn] using hc i (j + 2)
  have h3 := hc i' j'
  rw [if_neg (by omega), if_neg (by omega), if_pos ⟨le_rfl, le_rfl⟩, tsub_self, add_zero] at h3
  exact hA h3.symm

/-- Non-example. Dependent parameters are not admitted: over `ℚ` nothing is a normalisation. -/
theorem rational_not_isTildeNormalization (u v : ℚˣ) (d : ℕ) (F : ℚ)
    (p : MvPolynomial (Fin 2) ℤ) : ¬ IsTildeNormalization u v d F p := by
  rintro ⟨-, hind, -⟩
  rw [algebraicIndependent_iff_injective_aeval] at hind
  have h := @hind (MvPolynomial.C (u : ℚ).num) (MvPolynomial.C ((u : ℚ).den : ℤ) * X 0) (by
    simp [mul_comm, Rat.mul_den_eq_num])
  have h1 := congrArg (MvPolynomial.eval fun _ => (0 : ℤ)) h
  simp at h1

/-- Non-example. No exponent in place of `d`: at `d = 0`, where `q` would be `1`, there is no
normalisation. -/
theorem zero_not_isTildeNormalization {K : Type*} [Field K] (u v : Kˣ) (F : K)
    (p : MvPolynomial (Fin 2) ℤ) : ¬ IsTildeNormalization u v 0 F p :=
  fun h => lt_irrefl 0 h.1

/-- The polynomials of the trefoil for one box in rank `n`, in `N = n + 1` variables. -/
def trefoilFamily (n : ℕ) : MvPolynomial (Fin 2) ℤ :=
  1 + X 0 * X 1 - X 0 * X 1 ^ (n + 1)

end DAHA.TypeA.SuperpolynomialSanity

namespace Supplements.SuperpolynomialSanity

open DAHA.TypeA DAHA.TypeA.SuperpolynomialSanity

/-! ### The tilde-normalised DAHA-Jones polynomials of torus knots -/

/-- Example. Every torus knot `(r, s)` has in every colour `b` and in every rank with room for `b`
exactly one tilde-normalised DAHA-Jones polynomial, which is that of `(s, r)`, too.  Its constant
term is `1`. -/
theorem existsUnique_isTildeJonesPolynomial {n r s : ℕ} (hr : 0 < r) (hs : 0 < s)
    (hrs : r.Coprime s) {b : YoungDiagram} (hb : b.colLen 0 ≤ n + 1) :
    ∃ p, coeff 0 p = 1 ∧ (∀ p', IsTildeJonesPolynomial n r s b p' ↔ p' = p) ∧
      ∀ p', IsTildeJonesPolynomial n s r b p' ↔ p' = p := by
  obtain ⟨_, J, -, h⟩ := FurtherTheory.exists_weight_superpolynomial (u := var 0) (v := var 1)
    rfl rfl hr hs hrs b
  obtain ⟨h1, -, -, F, hF, hT⟩ := h n hb
  have hJ : IsTildeJonesPolynomial n r s b (J n) := ⟨var 0, var 1, F, rfl, rfl, hF, hT⟩
  have hJ' : IsTildeJonesPolynomial n s r b (J n) :=
    ⟨var 0, var 1, F, rfl, rfl, FurtherTheory.isWeightJonesPolynomial_swap hF, hT⟩
  exact ⟨J n, h1, fun p' => ⟨fun h' => isTildeJonesPolynomial_unique h' (Or.inl hJ),
    fun h' => h' ▸ hJ⟩, fun p' => ⟨fun h' => isTildeJonesPolynomial_unique h' (Or.inl hJ'),
      fun h' => h' ▸ hJ'⟩⟩

/-- Value. In rank `0`, that of `GL_1`, the polynomials of all knots and colours are `1`. -/
theorem isTildeJonesPolynomial_rank_zero {r s : ℤ} {b : YoungDiagram} {p : MvPolynomial (Fin 2) ℤ}
    (h : IsTildeJonesPolynomial 0 r s b p) : p = 1 := by
  obtain ⟨u, v, F, hu, hv, hF, hp⟩ := h
  exact eq_one_of_isTildeNormalization_zero hu hv hF hp

/-- Value. The unknot has in every colour and every rank the polynomial `1`. -/
theorem unknot_isTildeJonesPolynomial {n : ℕ} {b : YoungDiagram} (hb : b.colLen 0 ≤ n + 1) :
    IsTildeJonesPolynomial n 1 0 b 1 := by
  obtain ⟨_, P, _, hP, hne, -⟩ := (JonesPolynomialSanity.existsUnique_isJonesPolynomial
    (independentParameters_sq_variables (r := var 0) (v := var 1) rfl rfl)
    isCoprime_one_left (b := 0) hb).exists
  exact isTildeJonesPolynomial_of_isJonesPolynomial (u := var 0) (v := var 1) rfl rfl
    (JonesPolynomialSanity.isJonesPolynomial_unknot hP hne)
    ⟨two_pos, algebraicIndependent_of_injective var_injective, by simp, 0, 0, by simp⟩

/-- Value. For one box the trefoil has in every rank the polynomial `1 + q t - q t^(n+1)` and no
other. -/
theorem trefoil_isTildeJonesPolynomial_iff {b : YoungDiagram} (hb : b.card = 1) (n : ℕ)
    (p : MvPolynomial (Fin 2) ℤ) : IsTildeJonesPolynomial n 3 2 b p ↔ p = trefoilFamily n := by
  have hv : ((var 1 : Fld) ^ 2) ^ (n + 1) ≠ 1 := fun h => by
    have h' := (independentParameters_variables (r := var 0) (v := var 1) rfl rfl).eq_zero
      (a := 0) (b := 2 * (n + 1)) (Units.ext (by
        rw [zpow_zero, one_mul, Units.val_one, ← h, ← pow_mul]
        norm_cast))
    omega
  have h := isTildeJonesPolynomial_of_isJonesPolynomial (u := var 0) (v := var 1) rfl rfl
    (p := trefoilFamily n) ((JonesPolynomialSanity.isJonesPolynomial_trefoil_iff hv hb).2 rfl)
    ⟨two_pos, algebraicIndependent_of_injective var_injective,
      by simp [trefoilFamily, ← constantCoeff_eq], -6, -(4 * n), by simp [trefoilFamily]⟩
  exact ⟨fun h' => isTildeJonesPolynomial_unique h' (Or.inl h), fun h' => h' ▸ h⟩

/-- Value. In the colour `ω_2` the trefoil has the polynomial `1` in rank one and
`1 + q t - q t³` in rank two. -/
theorem column_isTildeJonesPolynomial :
    IsTildeJonesPolynomial 1 3 2 twoBoxColumn 1 ∧
      IsTildeJonesPolynomial 2 3 2 twoBoxColumn (trefoilFamily 2) := by
  have hind := algebraicIndependent_of_injective var_injective
  have hg : (modularImage trefoilWord).1 0 0 = 3 ∧ (modularImage trefoilWord).1 1 0 = 2 := by
    rw [modularImage_trefoilWord]
    exact ⟨rfl, rfl⟩
  have hex : ∀ {n : ℕ}, 1 ≤ n → ∃ P : Laurent Fld n,
      IsMacdonaldPolynomial (var 0 ^ 2) (var 1) twoBoxColumn P ∧ evalRho (var 1) P ≠ 0 :=
    fun {n} hn => by
      obtain ⟨_, P, _, hP, hne, -⟩ := (JonesPolynomialSanity.existsUnique_isJonesPolynomial
        (independentParameters_sq_variables (r := var 0) (v := var 1) rfl rfl)
        isCoprime_one_left (n := n) (b := 0) (μ := twoBoxColumn)
        (twoBoxColumn_lens.2.2.2.trans_le (by omega))).exists
      exact ⟨P, hP, hne⟩
  constructor
  · obtain ⟨P, hP, hne⟩ := hex le_rfl
    refine isTildeJonesPolynomial_of_isJonesPolynomial (u := var 0) (v := var 1) rfl rfl
      ⟨P, trefoilWord, hP, hne, hg, rfl⟩ ?_
    obtain rfl := eq_of_isMacdonaldPolynomial_column_two hP
    rw [jonesValue_column_two_variables]
    exact ⟨two_pos, hind, by simp, -12, 0, by simp⟩
  · obtain ⟨P, hP, hne⟩ := hex one_le_two
    refine isTildeJonesPolynomial_of_isJonesPolynomial (u := var 0) (v := var 1) rfl rfl
      ⟨P, trefoilWord, hP, hne, hg, rfl⟩ ?_
    obtain rfl := eq_of_isMacdonaldPolynomial_column_three hP
    have hs : evalRho (var 1) (variableSum Fld 2) ≠ 0 := by
      rw [FurtherTheory.OneBoxMacdonald.evalRho_variableSum]
      exact mul_ne_zero (Units.ne_zero _) (sum_sq_pow_ne_zero (v := var 1) rfl 2)
    rw [jonesValue_column_three_variables (sq_ne_one (v := var 1) rfl) hs]
    exact ⟨two_pos, hind, by simp [trefoilFamily, ← constantCoeff_eq], -12, -8,
      by simp [trefoilFamily]⟩

/-- Non-example. A type with a common factor belongs to no knot and has no polynomial. -/
theorem two_two_not_isTildeJonesPolynomial (n : ℕ) (b : YoungDiagram)
    (p : MvPolynomial (Fin 2) ℤ) : ¬ IsTildeJonesPolynomial n 2 2 b p :=
  fun ⟨_, _, _, _, _, h, _⟩ => JonesPolynomialSanity.not_isWeightJonesPolynomial_two_two h

/-! ### The DAHA superpolynomials of torus knots -/

/-- Property. For the tilde-normalised DAHA-Jones polynomials of a torus knot in a colour, the
superpolynomials are the polynomials that satisfy the equation of the source in every rank. -/
theorem isSuperpolynomial_iff_forall_eval {n₀ : ℕ} {r s : ℤ} {b : YoungDiagram}
    {J : ℕ → MvPolynomial (Fin 2) ℤ} (hJ : ∀ n, n₀ ≤ n → IsTildeJonesPolynomial n r s b (J n))
    (HD : Polynomial (LaurentPolynomial (Polynomial ℤ))) :
    IsSuperpolynomial n₀ J HD ↔
      ∀ n : ℕ, n₀ ≤ n → HD.eval (-T ((n : ℤ) + 1)) = qtToLaurent (J n) :=
  ⟨fun ⟨_, _, _, h⟩ n hn => (h n hn).1, fun h => ⟨r, s, b, fun n hn => ⟨h n hn, hJ n hn⟩⟩⟩

/-- Example. The unknot has the superpolynomial `1`.  A family that has its values `1` from rank two
on only has it from there on, and not from rank one on. -/
theorem unknot_isSuperpolynomial :
    IsSuperpolynomial 2 (fun n => if n < 2 then 0 else 1)
        (1 : Polynomial (LaurentPolynomial (Polynomial ℤ))) ∧
      ¬ IsSuperpolynomial 1 (fun n => if n < 2 then 0 else 1)
        (1 : Polynomial (LaurentPolynomial (Polynomial ℤ))) := by
  refine ⟨⟨1, 0, ⊥, fun n hn => ?_⟩, fun ⟨_, _, _, h⟩ => ?_⟩
  · simp only [if_neg hn.not_gt]
    exact ⟨by simp, unknot_isTildeJonesPolynomial (not_lt.1 fun h =>
      YoungDiagram.notMem_bot (0, 0) (YoungDiagram.mem_iff_lt_colLen.2 (by omega)))⟩
  · simpa using (h 1 le_rfl).1

/-- Non-example. `1 + a + t²` gives the value `1` of the unknot in rank one and in no other rank, so
it is no superpolynomial of the unknot. -/
theorem rank_one_not_isSuperpolynomial :
    ¬ IsSuperpolynomial 1 (fun _ => 1) (1 + (Polynomial.X + Polynomial.C (T 2))) :=
  fun ⟨_, _, _, h⟩ => by
    have h' := congrArg (fun f => f.coeff (2 : ℤ)) (h 2 one_le_two).1
    simp at h'

/-- Non-example. `2` gives the constant family `2` in every rank, but this is the family of no torus
knot, so `2` is no superpolynomial. -/
theorem two_not_isSuperpolynomial : ¬ IsSuperpolynomial 0 (fun _ => 2) 2 := fun ⟨_, _, _, h⟩ => by
  have h' := congrArg constantCoeff (isTildeJonesPolynomial_rank_zero (h 0 le_rfl).2)
  simp [map_ofNat] at h'

end Supplements.SuperpolynomialSanity

namespace DAHA.TypeA.SuperpolynomialSanity

open Supplements Supplements.SuperpolynomialSanity

/-- Property. A family has at most one superpolynomial, from whatever rank it is read. -/
theorem isSuperpolynomial_unique {n₀ n₁ : ℕ} {J : ℕ → MvPolynomial (Fin 2) ℤ}
    {F G : Polynomial (LaurentPolynomial (Polynomial ℤ))} (hF : IsSuperpolynomial n₀ J F)
    (hG : IsSuperpolynomial n₁ J G) : F = G := by
  obtain ⟨_, _, _, hF⟩ := hF
  obtain ⟨_, _, _, hG⟩ := hG
  exact eq_of_eval_rank_ge (n₀ ⊔ n₁) fun n hn =>
    (hF n (le_sup_left.trans hn)).1.trans (hG n (le_sup_right.trans hn)).1.symm

/-- Property. The ranks below the first one carry no condition. -/
theorem isSuperpolynomial_congr {n₀ n₁ : ℕ} (hn : n₀ ≤ n₁) {J J' : ℕ → MvPolynomial (Fin 2) ℤ}
    {F : Polynomial (LaurentPolynomial (Polynomial ℤ))}
    (h : ∀ n, n₁ ≤ n → J n = J' n) (hF : IsSuperpolynomial n₀ J F) : IsSuperpolynomial n₁ J' F := by
  obtain ⟨r, s, b, hF⟩ := hF
  exact ⟨r, s, b, fun n hn' => h n hn' ▸ hF n (hn.trans hn')⟩

/-- Example. The superpolynomial `1 + q t + a q` of the trefoil for one box gives rank `0` too,
where the trefoil has the value `1`. -/
theorem trefoil_isSuperpolynomial_zero :
    IsSuperpolynomial 0 trefoilFamily
      (Polynomial.C (1 + LaurentPolynomial.C Polynomial.X * T 1) +
        Polynomial.X * Polynomial.C (LaurentPolynomial.C Polynomial.X)) := by
  refine (isSuperpolynomial_iff_forall_eval (b := MacdonaldSanity.box)
    (fun n _ => (trefoil_isTildeJonesPolynomial_iff (by decide) n _).2 rfl) _).2 fun n _ => ?_
  simp [trefoilFamily, qtToLaurent, T_pow]
  ring

/-- Example. The superpolynomial `1 + q t + a q` of the trefoil for the colour `ω_1`, which is given
from rank one on. -/
theorem trefoil_isSuperpolynomial :
    IsSuperpolynomial 1 trefoilFamily
      (Polynomial.C (1 + LaurentPolynomial.C Polynomial.X * T 1) +
        Polynomial.X * Polynomial.C (LaurentPolynomial.C Polynomial.X)) :=
  isSuperpolynomial_congr zero_le_one (fun _ _ => rfl) trefoil_isSuperpolynomial_zero

/-- Non-example. With `a` of the other sign it is no superpolynomial of the trefoil. -/
theorem trefoil_not_isSuperpolynomial :
    ¬ IsSuperpolynomial 1 trefoilFamily
      (Polynomial.C (1 + LaurentPolynomial.C Polynomial.X * T 1) -
        Polynomial.X * Polynomial.C (LaurentPolynomial.C Polynomial.X)) := fun h => by
  have h1 := (isSuperpolynomial_unique trefoil_isSuperpolynomial h)
  have h2 := congrArg (fun f => Polynomial.coeff f 1) h1
  simp [Polynomial.coeff_one] at h2
  rw [← Polynomial.toLaurent_C, ← map_neg] at h2
  have h3 := congrArg (fun f => Polynomial.coeff f 1)
    (Polynomial.C_injective ((Polynomial.toLaurent_injective h2).trans (Polynomial.C_neg).symm))
  simp at h3

/-- Example. Every torus knot `(r, s)` has in every colour `b` exactly one DAHA superpolynomial,
which gives its tilde-normalised DAHA-Jones polynomials in all types `A_n` that have the weight `b`.
Its part free of `a` has no negative power of `t` and the constant term `1`. -/
theorem exists_torusKnot_isSuperpolynomial {r s : ℕ} (hr : 0 < r) (hs : 0 < s) (hrs : r.Coprime s)
    (b : YoungDiagram) :
    ∃ J, (∀ n, b.colLen 0 ≤ n + 1 → IsTildeJonesPolynomial n r s b (J n)) ∧ ∃ HD,
      (∀ HD', IsSuperpolynomial (b.colLen 0 - 1) J HD' ↔ HD' = HD) ∧
        ((HD.coeff 0).coeff 0).coeff 0 = 1 ∧ ∀ j : ℤ, j < 0 → (HD.coeff 0).coeff j = 0 := by
  obtain ⟨HD, J, hHD, h⟩ := FurtherTheory.exists_weight_superpolynomial (u := var 0) (v := var 1)
    rfl rfl hr hs hrs b
  have hJ : ∀ n, b.colLen 0 ≤ n + 1 → IsTildeJonesPolynomial n r s b (J n) := fun n hn =>
    have ⟨F, hF, hT⟩ := (h n hn).2.2.2
    ⟨var 0, var 1, F, rfl, rfl, hF, hT⟩
  exact ⟨J, hJ, HD, isSuperpolynomial_iff_eq (fun n hn => hJ n (by omega))
    fun n hn => (h n (by omega)).2.1, hHD⟩

/-- Property. The torus knot, with its type in either order, and the colour determine the DAHA
superpolynomial, from whatever rank it is read. -/
theorem torusKnot_isSuperpolynomial_unique {n₀ n₁ : ℕ} {r s : ℤ} {b : YoungDiagram}
    {J J' : ℕ → MvPolynomial (Fin 2) ℤ} {F G : Polynomial (LaurentPolynomial (Polynomial ℤ))}
    (hJ : ∀ n, n₀ ≤ n → IsTildeJonesPolynomial n r s b (J n))
    (hJ' : ∀ n, n₁ ≤ n →
      IsTildeJonesPolynomial n r s b (J' n) ∨ IsTildeJonesPolynomial n s r b (J' n))
    (hF : IsSuperpolynomial n₀ J F) (hG : IsSuperpolynomial n₁ J' G) : F = G := by
  refine isSuperpolynomial_unique (n₀ := n₀ ⊔ n₁) (n₁ := n₁) (isSuperpolynomial_congr le_sup_left
    (fun n hn => ?_) hF) hG
  exact isTildeJonesPolynomial_unique (hJ n (le_sup_left.trans hn)) (hJ' n (le_sup_right.trans hn))

/-- Value. The DAHA superpolynomial of the trefoil for one box is `1 + q t + a q` and no other. -/
theorem trefoil_isSuperpolynomial_iff {n₀ : ℕ} {b : YoungDiagram} (hb : b.card = 1)
    {J : ℕ → MvPolynomial (Fin 2) ℤ} (hJ : ∀ n, n₀ ≤ n → IsTildeJonesPolynomial n 3 2 b (J n))
    (HD : Polynomial (LaurentPolynomial (Polynomial ℤ))) :
    IsSuperpolynomial n₀ J HD ↔
      HD = Polynomial.C (1 + LaurentPolynomial.C Polynomial.X * T 1) +
        Polynomial.X * Polynomial.C (LaurentPolynomial.C Polynomial.X) := by
  have h : IsSuperpolynomial n₀ J _ := isSuperpolynomial_congr n₀.zero_le
    (fun n hn => ((trefoil_isTildeJonesPolynomial_iff hb n _).1 (hJ n hn)).symm)
    trefoil_isSuperpolynomial_zero
  exact ⟨fun h' => isSuperpolynomial_unique h' h, fun h' => h' ▸ h⟩

/-- Example. A negative power of `t`: in the colour `ω_2` the values `1` in rank one and
`1 + q t - q t³` in rank two force one in the superpolynomial of the trefoil, which exists. -/
theorem column_isSuperpolynomial :
    ∃ J HD, (∀ n, 1 ≤ n → IsTildeJonesPolynomial n 3 2 twoBoxColumn (J n)) ∧
      IsSuperpolynomial 1 J HD ∧ ∃ i, ∃ j : ℤ, j < 0 ∧ (HD.coeff i).coeff j ≠ 0 := by
  obtain ⟨J, hJ, HD, h, -⟩ := exists_torusKnot_isSuperpolynomial (r := 3) (s := 2) three_pos two_pos
    (by decide) twoBoxColumn
  rw [twoBoxColumn_lens.2.2.2] at hJ h
  refine ⟨J, HD, fun n hn => hJ n (by omega), (h HD).2 rfl, ?_⟩
  by_contra! hneg
  have hc : ∀ n : ℕ, 1 ≤ n → (qtToLaurent (J n)).coeff 1 = (HD.coeff 0).coeff 1 := fun n hn => by
    rw [← (isSuperpolynomial_iff_forall_eval (fun n hn => hJ n (by omega)) _).1 ((h HD).2 rfl) n hn,
      Polynomial.eval_eq_sum_range, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
      Finset.sum_eq_single 0 (fun i _ hi => ?_) (by simp), pow_zero, mul_one]
    have e : (-T ((n : ℤ) + 1) : LaurentPolynomial (Polynomial ℤ)) ^ i =
        .single (i • ((n : ℤ) + 1)) ((-1) ^ i) := by
      rw [← AddMonoidAlgebra.single_pow, AddMonoidAlgebra.single_neg]
      rfl
    have hi' : (1 : ℤ) - i • ((n : ℤ) + 1) < 0 := by
      rw [nsmul_eq_mul]
      nlinarith [Nat.pos_of_ne_zero hi]
    rw [e, AddMonoidAlgebra.coeff_mul_single_eq_coeff_mul _ fun k _ => eq_sub_iff_add_eq.symm,
      hneg i _ hi', zero_mul]
  have h12 := (hc 1 le_rfl).trans (hc 2 one_le_two).symm
  rw [isTildeJonesPolynomial_unique (hJ 1 (by omega)) (Or.inl column_isTildeJonesPolynomial.1),
    isTildeJonesPolynomial_unique (hJ 2 (by omega)) (Or.inl column_isTildeJonesPolynomial.2)] at h12
  simp [trefoilFamily, qtToLaurent, ← single_eq_C_mul_T] at h12

/-- The substitution `t ↦ q` in `ℤ[q][t, t⁻¹]`. -/
def diagonal : LaurentPolynomial (Polynomial ℤ) →+* LaurentPolynomial ℤ :=
  LaurentPolynomial.eval₂ (Polynomial.toLaurent (R := ℤ)) (isUnit_T 1).unit

/-- It carries the powers of `t` to those of `q`. -/
theorem diagonal_T (k : ℤ) : diagonal (T k) = T k := by
  have h : ∀ n : ℕ, diagonal (T n) = T n := fun n => by simp [diagonal, eval₂_T, T_pow]
  obtain ⟨n, rfl | rfl⟩ := k.eq_nat_or_neg
  · exact h n
  · refine (isUnit_T n).mul_left_cancel ?_
    rw [← T_add, add_neg_cancel, ← h, ← map_mul, ← T_add, add_neg_cancel, T_zero, map_one,
      T_zero]

/-- Property. At `t = q` and with `-a` in the place of `a` the superpolynomial is a given polynomial
`P(q, a)`, such as the HOMFLY-PT polynomial of the knot, exactly if the DAHA-Jones polynomials are
`P(q, q^(n+1))` at `t = q`.  So the second equation of the source is a claim on these, and no
further condition on the superpolynomial. -/
theorem isSuperpolynomial_diagonal_iff {n₀ : ℕ} {J : ℕ → MvPolynomial (Fin 2) ℤ}
    {HD : Polynomial (LaurentPolynomial (Polynomial ℤ))} (h : IsSuperpolynomial n₀ J HD)
    (P : Polynomial (LaurentPolynomial ℤ)) :
    (HD.map diagonal).comp (-Polynomial.X) = P ↔ ∀ n : ℕ, n₀ ≤ n →
      aeval (fun _ => (T 1 : LaurentPolynomial ℤ)) (J n) = P.eval (T (n + 1)) := by
  obtain ⟨_, _, _, h⟩ := h
  have hJ : ∀ n : ℕ, n₀ ≤ n → aeval (fun _ => (T 1 : LaurentPolynomial ℤ)) (J n) =
      ((HD.map diagonal).comp (-Polynomial.X)).eval (T (n + 1)) := fun n hn => by
    rw [Polynomial.eval_comp, Polynomial.eval_neg, Polynomial.eval_X, ← diagonal_T (n + 1),
      ← map_neg, Polynomial.eval_map_apply, (h n hn).1]
    exact RingHom.congr_fun (f := (aeval fun _ => (T 1 : LaurentPolynomial ℤ)).toRingHom)
      (g := diagonal.comp qtToLaurent) (MvPolynomial.ringHom_ext (fun r => by simp) fun k => by
        fin_cases k <;> simp [qtToLaurent, diagonal]) (J n)
  refine ⟨fun hP n hn => hP ▸ hJ n hn, fun hP => Polynomial.eq_of_infinite_eval_eq _ _
    (((Set.Ici_infinite n₀).image (f := fun n : ℕ => (T (n + 1) : LaurentPolynomial ℤ))
      fun k _ l _ hkl => ?_).mono ?_)⟩
  · have h' := AddMonoidAlgebra.single_left_injective (R := ℤ) one_ne_zero hkl
    omega
  · rintro _ ⟨n, hn, rfl⟩
    exact (hJ n hn).symm.trans (hP n hn)

/-- Property. At `t = q` and with `-a` in the place of `a` the DAHA superpolynomial of the trefoil
for one box is its HOMFLY-PT polynomial, up to a monomial: here `q = s²` and `a = l²`, and
`l⁻¹ P(L₊) - l P(L₋) = (s - s⁻¹) P(L₀)`. -/
theorem trefoil_isSuperpolynomial_homfly {n₀ : ℕ} {b : YoungDiagram} (hb : b.card = 1)
    {J : ℕ → MvPolynomial (Fin 2) ℤ} (hJ : ∀ n, n₀ ≤ n → IsTildeJonesPolynomial n 3 2 b (J n))
    {HD : Polynomial (LaurentPolynomial (Polynomial ℤ))} (hHD : IsSuperpolynomial n₀ J HD)
    {R : Type*} [CommRing R] {l s : Rˣ} {P : (Σ D : Diagram.PD, D.Orientation) → R}
    (hP : LinkPoly.IsHomflyPT l⁻¹ ((s : R) - ((s⁻¹ : Rˣ) : R)) P) :
    HD.eval₂ (LaurentPolynomial.eval₂ (Polynomial.eval₂RingHom (Int.castRingHom R) ((s : R) ^ 2))
        (s ^ 2)) (-(l : R) ^ 2) =
      ((s ^ 2 * (l⁻¹) ^ 2 : Rˣ) : R) *
        P ⟨Diagram.Example.trefoilRight, Diagram.Example.trefoilRightOrientation⟩ := by
  rw [(trefoil_isSuperpolynomial_iff hb hJ HD).1 hHD, LinkPoly.HomflySanity.trefoilRight_value hP]
  have hl : ((l⁻¹ : Rˣ) : R) ^ 2 * (l : R) ^ 2 = 1 := by rw [← mul_pow, l.inv_mul, one_pow]
  have hs : (s : R) * ((s⁻¹ : Rˣ) : R) = 1 := s.mul_inv
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X,
    Polynomial.eval₂_one, map_add, map_mul, map_one, LaurentPolynomial.eval₂_C, eval₂_T, zpow_one,
    Polynomial.coe_eval₂RingHom, Units.val_mul, Units.val_pow_eq_pow_val, inv_inv]
  linear_combination (-(s : R) ^ 2 * (2 - (l : R) ^ 2 + ((s : R) - ((s⁻¹ : Rˣ) : R)) ^ 2)) * hl +
    (2 * ((s : R) ^ 2 - 1) - ((s : R) * ((s⁻¹ : Rˣ) : R) - 1)) * hs

open FurtherTheorems.MortonSamuelson in
/-- Property. At `t = q` and with `-a` in the place of `a` the DAHA superpolynomial of every torus
knot in every colour is its coloured HOMFLY-PT invariant divided by that of the unknot, up to a
monomial: here `q = s²` and `a = v⁻²`. -/
theorem torusKnot_isSuperpolynomial_homfly {n₀ m k : ℕ} (hm : 0 < m) (hk : 0 < k)
    (hmk : m.Coprime k) {b : YoungDiagram} {J : ℕ → MvPolynomial (Fin 2) ℤ}
    (hJ : ∀ n, n₀ ≤ n → IsTildeJonesPolynomial n m k b (J n))
    {HD : Polynomial (LaurentPolynomial (Polynomial ℤ))}
    (hHD : IsSuperpolynomial n₀ J HD) {R : Type} [Field R]
    [_root_.Algebra (MvPolynomial (Fin 2) ℚ) R] [IsFractionRing (MvPolynomial (Fin 2) ℚ) R]
    {s v : Rˣ} (hs : (s : R) = algebraMap (MvPolynomial (Fin 2) ℚ) R (X 0))
    (hv : (v : R) = algebraMap (MvPolynomial (Fin 2) ℚ) R (X 1)) :
    ∃ H H₀ : R, (∀ P, IsHomflyptInvariant v s [((m : ℤ), (k : ℤ))] b P ↔ P = H) ∧
      (∀ P, IsHomflyptInvariant v s [] b P ↔ P = H₀) ∧ H₀ ≠ 0 ∧ ∃ i j : ℤ,
        HD.eval₂ (LaurentPolynomial.eval₂
            (Polynomial.eval₂RingHom (Int.castRingHom R) ((s : R) ^ 2)) (s ^ 2))
          (-((v : R) ^ 2)⁻¹) * H₀ = ((s ^ i * v ^ j : Rˣ) : R) * H := by
  obtain ⟨HD', J', hJ', h⟩ := exists_superpolynomial_homflypt (r₀ := var 0) (v₀ := var 1) rfl rfl
    hm hk hmk b
  have hT : ∀ n, b.colLen 0 - 1 ≤ n → IsTildeJonesPolynomial n m k b (J' n) := fun n hn =>
    have ⟨F, hF, hT⟩ := (hJ' n (by omega)).2
    ⟨var 0, var 1, F, rfl, rfl, hF, hT⟩
  rw [torusKnot_isSuperpolynomial_unique (n₁ := b.colLen 0 - 1) hJ (fun n hn => Or.inl (hT n hn))
    hHD ((isSuperpolynomial_iff_forall_eval hT _).2 fun n hn => (hJ' n (by omega)).1)]
  exact h s v hs hv

open FurtherTheorems.RefinedTorusKnots FurtherTheorems.RefinedTorusKnotsSanity in
/-- Property. The DAHA-superpolynomials of Gorsky and Neguț, one for each `N`, are those of the
unknot times the superpolynomial at `a = -t^N`, up to a monomial. -/
theorem torusKnot_isDAHASuperpolynomial {n₀ m l : ℕ} (hm : 0 < m) (hl : 0 < l)
    (hml : m.Coprime l) {b : YoungDiagram} {J : ℕ → MvPolynomial (Fin 2) ℤ}
    (hJ : ∀ n, n₀ ≤ n → IsTildeJonesPolynomial n m l b (J n))
    {HD : Polynomial (LaurentPolynomial (Polynomial ℤ))}
    (hHD : IsSuperpolynomial n₀ J HD) {n : ℕ} (hn : n₀ ≤ n) {x y : Fld}
    (hx : IsDAHASuperpolynomial n b m l x) (hy : IsDAHASuperpolynomial n b 1 0 y) :
    ∃ i j : ℤ, x = ((var 0 ^ i * var 1 ^ j : Fldˣ) : Fld) *
      HD.eval₂ (LaurentPolynomial.eval₂
          (Polynomial.eval₂RingHom (Int.castRingHom Fld) ((var 0 : Fld) ^ 2)) (var 1 ^ 2))
        (-((var 1 : Fld) ^ 2) ^ (n + 1)) * y := by
  obtain ⟨HD', J', -, h⟩ := FurtherTheory.exists_weight_superpolynomial (u := var 0) (v := var 1)
    rfl rfl hm hl hml b
  obtain ⟨-, -, ⟨F, hF, hT⟩, -⟩ := h n (isDAHASuperpolynomial_imp hx).1
  have hJn : J n = J' n := isTildeJonesPolynomial_unique (hJ n hn)
    (Or.inl (isTildeJonesPolynomial_of_isJonesPolynomial rfl rfl hF hT))
  obtain ⟨-, -, -, c, d, hcd⟩ := hT
  obtain ⟨G, g, hG, hne, -⟩ := id hF
  have hval : HD.eval₂ (LaurentPolynomial.eval₂
          (Polynomial.eval₂RingHom (Int.castRingHom Fld) ((var 0 : Fld) ^ 2)) (var 1 ^ 2))
        (-((var 1 : Fld) ^ 2) ^ (n + 1)) =
      eval₂ (Int.castRingHom Fld) ![((var 0 ^ 2 : Fldˣ) : Fld), (var 1 : Fld) ^ 2] (J' n) := by
    obtain ⟨r', s', b', hr⟩ := hHD
    have h1 := congrArg (LaurentPolynomial.eval₂
          (Polynomial.eval₂RingHom (Int.castRingHom Fld) ((var 0 : Fld) ^ 2)) (var 1 ^ 2))
            (hr n hn).1
    rw [← Polynomial.eval₂_at_apply, hJn] at h1
    simp only [map_neg, eval₂_T] at h1
    convert h1 using 1
    · norm_cast
    · refine (RingHom.congr_fun (f := (LaurentPolynomial.eval₂ (Polynomial.eval₂RingHom
        (Int.castRingHom Fld) ((var 0 : Fld) ^ 2)) (var 1 ^ 2)).comp qtToLaurent)
        (g := eval₂Hom (Int.castRingHom Fld) ![((var 0 ^ 2 : Fldˣ) : Fld), (var 1 : Fld) ^ 2])
        (MvPolynomial.ringHom_ext (fun r => by simp) fun i => ?_) (J' n)).symm
      fin_cases i <;> simp [qtToLaurent]
  rw [isDAHASuperpolynomial_iff rfl rfl hF hG] at hx
  rw [isDAHASuperpolynomial_iff rfl rfl (JonesPolynomialSanity.isJonesPolynomial_unknot hG hne) hG]
    at hy
  refine ⟨c, d + n * (m + l - 1) * b.card, ?_⟩
  have hpow : (var 1 ^ ((n : ℤ) * (m + l) * b.card)).val =
      (var 1 ^ ((n : ℤ) * (m + l - 1) * b.card)).val *
        (var 1 ^ ((n : ℤ) * (1 + 0) * b.card)).val := by
    rw [← Units.val_mul, ← zpow_add]
    ring_nf
  rw [hx, hy, hval, hcd, hpow, zpow_add]
  simp only [Units.val_mul]
  ring

end DAHA.TypeA.SuperpolynomialSanity

end
