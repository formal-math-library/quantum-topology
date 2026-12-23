import Canon.DAHA.TypeA.EvaluationPairing.Sanity
import Canon.DAHA.TypeA.JonesPolynomial.Sanity
import Canon.DAHA.TypeA.KnotOperator
import Canon.DAHA.TypeA.KnotOperator.Witnesses.LevelOne
import Canon.DAHA.TypeA.Macdonald.Sanity
import Canon.FieldTheory.RationalFunctionValue.Sanity
import Canon.Lemmas.DAHA.TypeA.RootOfUnity.Clauses
import Canon.Lemmas.DAHA.TypeA.Stable.Parameters
import Canon.Lemmas.DAHA.TypeA.Stable.Triangular
import Canon.Lemmas.FurtherTheory.FiveClasses
import Canon.Lemmas.FurtherTheory.OneBoxMacdonald
import Canon.Lemmas.FurtherTheory.RefinedSMatrix
import Canon.Lemmas.FurtherTheorems.RefinedTorusKnots.Representation
import Canon.Lemmas.FurtherNotions.RefinedTorusKnots.CompatibleRoot
import Canon.Lemmas.FurtherNotions.RefinedTorusKnots.KnotOperator
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Tests for refined Chern–Simons theory on the torus

*Levels.*  Every `(N, k, β)` has roots; `(2, 1, 1)` and `(2, 1, 2)` have compatible ones and
`(2, 2, 1)` has none.

*Specialisations.*  At a level every partition with `μ_1 - μ_N ≤ k` has exactly one specialised
Macdonald polynomial.  `P_(2)` is a Schur polynomial at `t = q` and a monomial one at `t = 1`.

*Bases.*  Every level has exactly one basis.  For `β = 1` its labels are the diagrams in the `k × N`
rectangle; for `β ≥ 2` the space has no basis indexed by these.  For `(2, 1, 2)` it has `5` labels.
For every `β` the labels without their full columns are those of `SU(N)` at level `k`.

*The matrices.*  `S` is the evaluation pairing, its square is a multiple of the inversion of the
variables, it carries `W` to `σ(W)`, which fails without the norms, and `S T⁻¹ S` is a multiple of
`T S T`.  For `(2, 1, 2)` they are the Fourier matrix and the Gaussian of `ℤ/5`; for `(2, 1, 1)` all
entries are computed.  At a compatible root `T` has the printed eigenvalue at the polynomials of all
partitions of the level, not only at the labels.  On the weights of `SU(N)`, `T` has the eigenvalues
that Aganagic and Shakirov print; read literally with the exponents that Gorsky and Neguț print, it does not act by
`τ₋`.

*Knot operators.*  `SL(2, ℤ)` acts by multiples of `S` and `T` exactly at the compatible roots.
There each torus knot and colour has exactly one knot operator: that of `T(1, 0)` is the
multiplication by `P_μ`, that of the meridian is diagonal, and conjugation by `S` and `T` permutes
them.  At other roots there is none, as `K⁻¹ A K` is not determined by the matrix of `K`.  Read literally, the exponents that Gorsky and Neguț print for `T` give no action.

*Expectations.*  The expectation of a torus knot is the evaluation of the double affine Hecke
algebra at the parameters of the level.  It is `P_μ(t^ρ)` for `T(1, 0)`, and for `T(1, 1)` this
divided by the eigenvalue of `T`; that of the trefoil at one box is the polynomial of Aganagic and
Shakirov times that of `T(1, 0)`.
-/

noncomputable section

namespace DAHA.TypeA.KnotOperatorSanity

open MacdonaldSanity EvaluationPairingSanity FurtherNotions.RefinedTorusKnots

variable {n : ℕ}

/-- A primitive root of odd order `M` gives the parameters of every level with `k + β N = M`. -/
theorem isRefinedLevel_of_odd {k β : ℕ} (hk : 0 < k) (hβ : 0 < β) {r : ℂˣ}
    (hr : IsPrimitiveRoot (r : ℂ) (k + β * (n + 1))) (hodd : Odd (k + β * (n + 1))) :
    IsRefinedLevel n k β r (r ^ β) :=
  ⟨hk, hβ, hr.pow_of_coprime 2 (Nat.coprime_two_left.2 hodd), rfl⟩

/-- All positive `k` and `β` are levels, in every rank. -/
theorem exists_isRefinedLevel_all (n : ℕ) {k β : ℕ} (hk : 0 < k) (hβ : 0 < β) :
    ∃ r v : ℂˣ, IsRefinedLevel n k β r v := by
  have hM : k + β * (n + 1) ≠ 0 := by omega
  have hζ := Complex.isPrimitiveRoot_exp (2 * (k + β * (n + 1))) (by omega)
  exact ⟨Units.mk0 _ (hζ.ne_zero (by omega)), _, hk, hβ, hζ.pow (by omega) rfl, rfl⟩

/-- The numbers of the source are a level: `q = exp(2πi/(k + βN))`, `t = exp(2πiβ/(k + βN))`. -/
theorem isRefinedLevel_exp (n : ℕ) {k β : ℕ} (hk : 0 < k) (hβ : 0 < β) {r : ℂˣ}
    (hr : (r : ℂ) = Complex.exp (Real.pi * Complex.I / (k + β * (n + 1) : ℕ))) :
    IsRefinedLevel n k β r (r ^ β) ∧
      (r : ℂ) ^ 2 = Complex.exp (2 * Real.pi * Complex.I / (k + β * (n + 1) : ℕ)) ∧
        ((r ^ β : ℂˣ) : ℂ) ^ 2 =
          Complex.exp (2 * Real.pi * Complex.I * β / (k + β * (n + 1) : ℕ)) := by
  have h2 : (r : ℂ) ^ 2 = Complex.exp (2 * Real.pi * Complex.I / (k + β * (n + 1) : ℕ)) := by
    rw [hr, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  refine ⟨⟨hk, hβ, h2 ▸ Complex.isPrimitiveRoot_exp _ (by omega), rfl⟩, h2, ?_⟩
  rw [Units.val_pow_eq_pow_val, ← pow_mul, mul_comm, pow_mul, h2, ← Complex.exp_nat_mul]
  congr 1
  ring

/-- The levels `(2, 1, 1)` and `(2, 1, 2)` have compatible roots. -/
theorem exists_isRefinedLevel :
    (∃ r v : ℂˣ, IsRefinedLevel 1 1 1 r v ∧ r ^ 6 = 1) ∧
      ∃ r v : ℂˣ, IsRefinedLevel 1 1 2 r v ∧ r ^ 15 = 1 := by
  have key : ∀ β, 0 < β → ∃ r v : ℂˣ, IsRefinedLevel 1 1 β r v ∧
      r ^ ((1 + β * (1 + 1)) * (1 + β)) = 1 := fun β hβ => by
    have hζ := Complex.isPrimitiveRoot_exp (1 + β * (1 + 1)) (by omega)
    refine ⟨Units.mk0 _ (hζ.ne_zero (by omega)), _,
      isRefinedLevel_of_odd Nat.one_pos hβ hζ ⟨β, by ring⟩, Units.ext ?_⟩
    rw [Units.val_pow_eq_pow_val, pow_mul, Units.val_mk0, hζ.pow_eq_one, one_pow, Units.val_one]
  exact ⟨key 1 Nat.one_pos, key 2 Nat.two_pos⟩

/-- At `k + β N = 4`, `k + β = 3` neither root of `q` is compatible. -/
theorem not_compatible {r v : ℂˣ} (h : IsRefinedLevel 1 2 1 r v) :
    r ^ ((2 + 1 * (1 + 1)) * (2 + 1)) ≠ 1 := fun hr => by
  have h4 : ((r : ℂ) ^ 2) ^ 4 = 1 := h.primitive.pow_eq_one
  have h2 : ((r : ℂ) ^ 2) ^ 2 ≠ 1 := h.primitive.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num)
  have h12 : (r : ℂ) ^ 12 = 1 := by simpa using congrArg Units.val hr
  apply h2
  calc ((r : ℂ) ^ 2) ^ 2 = ((r : ℂ) ^ 2) ^ 2 * ((r : ℂ) ^ 2) ^ 4 := by rw [h4, mul_one]
    _ = (r : ℂ) ^ 12 := by ring
    _ = 1 := h12

/-- `q = 1` is no level. -/
theorem not_isRefinedLevel_one (k β : ℕ) (v : ℂˣ) : ¬ IsRefinedLevel n k β 1 v := fun h =>
  h.primitive.ne_one (by
    have := h.level_pos; have := Nat.mul_pos h.beta_pos (Nat.add_one_pos n); omega) (by simp)

/-- The orders must match: a level fixes the order of `q`. -/
theorem isRefinedLevel_order {k β : ℕ} {r v : ℂˣ} (h : IsRefinedLevel n k β r v) :
    ((r : ℂ) ^ 2) ^ (k + β * (n + 1)) = 1 ∧ (r : ℂ) ^ 2 ≠ 1 ∧ (v : ℂ) ^ 2 = ((r : ℂ) ^ 2) ^ β :=
  ⟨h.primitive.pow_eq_one, h.primitive.ne_one (by
    have := h.level_pos; have := Nat.mul_pos h.beta_pos (Nat.add_one_pos n); omega),
    by rw [h.root_eq, Units.val_pow_eq_pow_val, ← pow_mul, ← pow_mul, mul_comm]⟩

/-- Neither the level nor `β` may vanish. -/
theorem not_isRefinedLevel_zero (m : ℕ) (r v : ℂˣ) :
    ¬ IsRefinedLevel n 0 m r v ∧ ¬ IsRefinedLevel n m 0 r v :=
  ⟨fun h => h.level_pos.false, fun h => h.beta_pos.false⟩

/-- At `t = q` the norm is `1` for every partition. -/
theorem macdonaldNormRatio_schur {K : Type*} [Field K] (q : Kˣ) (μ : YoungDiagram)
    (h : ∀ i j : Fin (n + 1), i < j →
      q ^ ((μ.rowLen i : ℤ) - μ.rowLen j + ((j : ℤ) - i)) ≠ 1 ∧ q ^ ((j : ℤ) - i) ≠ 1) :
    macdonaldNormRatio n 1 q μ = 1 := by
  refine Finset.prod_eq_one fun i _ => Finset.prod_eq_one fun j hj => ?_
  obtain ⟨h1, h2⟩ := h i j (Finset.mem_Ioi.1 hj)
  simp only [Finset.prod_range_one, Nat.cast_one, one_mul, Nat.cast_zero, add_zero, sub_zero]
  refine div_self (mul_ne_zero (sub_ne_zero.2 fun e => h1 ?_) (sub_ne_zero.2 fun e => h2 ?_)) <;>
    exact Units.ext (by simpa using e.symm)

/-- The norm does not change when `q` and `t` are inverted, so it is real for `|q| = 1`. -/
theorem macdonaldNormRatio_inv {K : Type*} [Field K] (n β : ℕ) (q : Kˣ) (μ : YoungDiagram) :
    macdonaldNormRatio n β q⁻¹ μ = macdonaldNormRatio n β q μ := by
  have key : ∀ a b c d : ℤ, a + b = c + d →
      ((1 - ((q⁻¹ ^ a : Kˣ) : K)) * (1 - ((q⁻¹ ^ b : Kˣ) : K))) /
          ((1 - ((q⁻¹ ^ c : Kˣ) : K)) * (1 - ((q⁻¹ ^ d : Kˣ) : K))) =
        ((1 - ((q ^ a : Kˣ) : K)) * (1 - ((q ^ b : Kˣ) : K))) /
          ((1 - ((q ^ c : Kˣ) : K)) * (1 - ((q ^ d : Kˣ) : K))) := fun a b c d h => by
    have e : ∀ a b : ℤ, (1 - ((q⁻¹ ^ a : Kˣ) : K)) * (1 - ((q⁻¹ ^ b : Kˣ) : K)) =
        ((q ^ (a + b))⁻¹ : Kˣ) * ((1 - ((q ^ a : Kˣ) : K)) * (1 - ((q ^ b : Kˣ) : K))) := by
      intro a b
      simp only [inv_zpow, zpow_add, mul_inv, Units.val_mul, Units.val_inv_eq_inv_val]
      field_simp
      ring
    rw [e, e, h, mul_div_mul_left _ _ (Units.ne_zero _)]
  refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ =>
    Finset.prod_congr rfl fun m _ => key _ _ _ _ ?_
  ring

/-- One box for `N = 2`, `t = q²`: `(1 - q) (1 + q²) / (1 - q³)`, here at `q = 2`. -/
theorem macdonaldNormRatio_box :
    macdonaldNormRatio 1 2 (Units.mk0 (2 : ℚ) two_ne_zero) box = 5 / 7 := by
  simp [macdonaldNormRatio, Fin.prod_univ_two, Finset.prod_range_succ,
    box_rowLen, show Finset.Ioi (0 : Fin 2) = {1} by decide,
    show Finset.Ioi (1 : Fin 2) = ∅ by decide]
  norm_num [zpow_ofNat, zpow_neg]

/-- One box for `N = 2`, `t = q³`, at `q = 2`: the factors `m = 0, 1, 2`. -/
theorem macdonaldNormRatio_box_three :
    macdonaldNormRatio 1 3 (Units.mk0 (2 : ℚ) two_ne_zero) box = 3 / 5 := by
  simp [macdonaldNormRatio, Fin.prod_univ_two, Finset.prod_range_succ,
    box_rowLen, show Finset.Ioi (0 : Fin 2) = {1} by decide,
    show Finset.Ioi (1 : Fin 2) = ∅ by decide]
  norm_num [zpow_ofNat, zpow_neg]

/-- One box in every rank: the norm is `(1 - q) (1 - t^N) / ((1 - t) (1 - q t^(N-1)))`. -/
theorem macdonaldNormRatio_box_rank {K : Type*} [Field K] {β : ℕ} (hβ : 0 < β) (q : Kˣ)
    (hq : ∀ a : ℕ, 0 < a → a ≤ β * (n + 1) → (q : K) ^ a ≠ 1) :
    macdonaldNormRatio n β q box = (1 - (q : K)) * (1 - (q : K) ^ (β * (n + 1))) /
      ((1 - (q : K) ^ β) * (1 - (q : K) ^ (β * n + 1))) := by
  obtain ⟨f, hf⟩ : ∃ f : ℤ → K, ∀ a, 1 - ((q ^ a : Kˣ) : K) = f a := ⟨_, fun _ => rfl⟩
  have hnat : ∀ a : ℕ, 1 - (q : K) ^ a = f a := fun a => by simp [← hf]
  have hne : ∀ a : ℤ, 0 < a → a ≤ β * (n + 1) → f a ≠ 0 := fun a h0 h1 => by
    lift a to ℕ using h0.le
    exact hnat a ▸ sub_ne_zero.2 (hq a (by exact_mod_cast h0) (by exact_mod_cast h1)).symm
  have hβ' : (0 : ℤ) < β := by exact_mod_cast hβ
  have h2 : (β : ℤ) * (n + 1) = β * n + β := by ring
  have inner : ∀ e : ℤ, β ≤ e → e ≤ β * n → ∀ b ≤ β,
      ∏ m ∈ Finset.range b, f (1 + e + m) * f (e - m) / (f (1 + e - m) * f (e + m)) =
        f (e + b) * f (e - b + 1) / (f e * f (e + 1)) := fun e h0 h1 b => by
    induction b with
    | zero =>
      intro _
      have := hne e (by omega) (by omega)
      have := hne (e + 1) (by omega) (by omega)
      simp [*]
    | succ b ih =>
      intro hb
      have := hne (e + b) (by omega) (by omega)
      have h3 := hne (e - b + 1) (by omega) (by omega)
      rw [Finset.prod_range_succ, ih (by omega), show 1 + e - b = e - b + 1 by ring,
        show e + (b + 1 : ℕ) = 1 + e + b by push_cast; ring,
        show e - (b + 1 : ℕ) + 1 = e - b by push_cast; ring]
      field_simp
  have outer : ∀ c ≤ n, ∏ j ∈ Finset.range c,
      f (β * (j + 1) + β) * f (β * (j + 1) - β + 1) / (f (β * (j + 1)) * f (β * (j + 1) + 1)) =
        f 1 * f (β * (c + 1)) / (f β * f (β * c + 1)) := fun c => by
    induction c with
    | zero =>
      intro _
      have := hne 1 one_pos (by nlinarith)
      have := hne β hβ' (by nlinarith)
      simp
      field_simp
    | succ c ih =>
      intro hc
      have hc' : (c : ℤ) + 1 ≤ n := by exact_mod_cast hc
      have := hne (β * (c + 1)) (by positivity) (by nlinarith)
      have := hne (β * c + 1) (by positivity) (by nlinarith)
      rw [Finset.prod_range_succ, ih (by omega), show (β : ℤ) * (c + 1) - β + 1 = β * c + 1 by ring,
        show (β : ℤ) * ((c + 1 : ℕ) + 1) = β * (c + 1) + β by push_cast; ring,
        show (β : ℤ) * (c + 1 : ℕ) + 1 = β * (c + 1) + 1 by push_cast; ring]
      field_simp
  have e1 : 1 - (q : K) = f 1 := by simpa using hnat 1
  rw [hnat, hnat, hnat, e1, macdonaldNormRatio]
  simp only [hf]
  rw [Fintype.prod_eq_single 0 fun i hi => Finset.prod_eq_one fun j hj => Finset.prod_eq_one
    fun m hm => ?_, Fin.prod_Ioi_zero]
  · push_cast
    rw [← outer n le_rfl, ← Fin.prod_univ_eq_prod_range fun j => f (β * (j + 1) + β) *
      f (β * (j + 1) - β + 1) / (f (β * (j + 1)) * f (β * (j + 1) + 1))]
    refine Finset.prod_congr rfl fun j _ => ?_
    have hj : (j : ℤ) + 1 ≤ n := by exact_mod_cast j.2
    rw [← inner (β * (j + 1)) (by nlinarith) (by nlinarith) β le_rfl]
    simp [box_rowLen]
  · have hij : (i : ℤ) + 1 ≤ j := by exact_mod_cast Finset.mem_Ioi.1 hj
    have hjn : (j : ℤ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ j.2
    have hm' : (m : ℤ) + 1 ≤ β := by exact_mod_cast Finset.mem_range.1 hm
    have h0 : (i : ℕ) ≠ 0 := Fin.val_ne_zero_iff.2 hi
    have h1 : (j : ℕ) ≠ 0 := by omega
    have := hne (β * (j - i) - m) (by nlinarith) (by nlinarith)
    have := hne (β * (j - i) + m) (by nlinarith) (by nlinarith)
    simp only [box_rowLen, h0, h1, if_false, Nat.cast_zero, sub_self, zero_add]
    field_simp

/-- The ratio is one of norms: for one box, `N = 2` and `t = q²` it is that of `X_1 + X_2` and `1`
in Macdonald's product, the constant term of `f(X) g(X⁻¹) (1 - x) (1 - q x) (1 - x⁻¹) (1 - q x⁻¹)`
with `x = X_1 / X_2`. -/
theorem macdonaldNormRatio_box_constantTerm {K : Type*} [Field K] (q : Kˣ)
    (h2 : (q : K) ^ 2 ≠ 1) (h3 : (q : K) ^ 3 ≠ 1) :
    let x : Laurent K 1 := mon ![1, -1]
    let y : Laurent K 1 := mon ![-1, 1]
    let w : Laurent K 1 := (1 - x) * (1 - (q : K) • x) * ((1 - y) * (1 - (q : K) • y))
    ((mon ![1, 0] + mon ![0, 1]) * (mon ![-1, 0] + mon ![0, -1]) * w).coeff 0 =
      macdonaldNormRatio 1 2 q box * w.coeff 0 := by
  intro x y w
  have hn : macdonaldNormRatio 1 2 q box * (1 + (q : K) + (q : K) ^ 2) = 1 + (q : K) ^ 2 := by
    have e2 : 1 - (q : K) ^ 2 ≠ 0 := sub_ne_zero.2 h2.symm
    have e3 : 1 - (q : K) ^ 3 ≠ 0 := sub_ne_zero.2 h3.symm
    simp [macdonaldNormRatio, Fin.prod_univ_two, Finset.prod_range_succ,
      box_rowLen, show Finset.Ioi (0 : Fin 2) = {1} by decide,
      show Finset.Ioi (1 : Fin 2) = ∅ by decide, zpow_ofNat]
    field_simp
    ring
  have hm : ∀ a b c d : ℤ, (mon ![a, b] * mon ![c, d] : Laurent K 1) = mon ![a + c, b + d] :=
    fun a b c d => by simp [mon_mul]
  have h0 : ∀ a b : ℤ, (mon ![a, b] : Laurent K 1).coeff 0 = if a = 0 ∧ b = 0 then 1 else 0 :=
    fun a b => by
      simp [mon, AddMonoidAlgebra.coeff_single, Finsupp.single_apply, funext_iff,
        Fin.forall_fin_two]
  have h1 : mon ![0, 0] = (1 : Laurent K 1) :=
    (congrArg mon (funext fun i => by fin_cases i <;> rfl)).trans mon_zero
  have hxy : x * y = 1 := by simp [x, y, hm, h1]
  have hv : (mon ![1, 0] + mon ![0, 1] : Laurent K 1) * (mon ![-1, 0] + mon ![0, -1]) =
      2 + x + y := by
    simp only [mul_add, add_mul, hm, x, y, ← one_add_one_eq_two, ← h1]
    norm_num
    abel
  have hw : w = (2 * (1 + (q : K) + (q : K) ^ 2)) • 1 - (1 + (q : K)) ^ 2 • (x + y) +
      (q : K) • (x * x + y * y) := by
    simp only [w, Algebra.smul_def, map_mul, map_add, map_pow, map_one, map_ofNat]
    generalize algebraMap K (Laurent K 1) q = c
    linear_combination ((1 + c) ^ 2 + c ^ 2 * (x * y + 1) - c * (1 + c) * (x + y)) * hxy
  have hvw : (2 + x + y) * w = (2 * (1 + (q : K) ^ 2)) • 1 +
      (2 * (1 + (q : K) + (q : K) ^ 2) - 2 * (1 + (q : K)) ^ 2 + (q : K)) • (x + y) +
      (2 * (q : K) - (1 + (q : K)) ^ 2) • (x * x + y * y) +
      (q : K) • (x * x * x + y * y * y) := by
    rw [hw]
    simp only [Algebra.smul_def, map_mul, map_add, map_sub, map_pow, map_one, map_ofNat]
    generalize algebraMap K (Laurent K 1) q = c
    linear_combination (c * (x + y) - 2 * (1 + c) ^ 2) * hxy
  rw [hv, hvw, hw, ← h1]
  simp [x, y, hm, h0]
  linear_combination -2 * hn

/-- At a level the norm vanishes when the diagram without its full columns is wider than `k`, by
less than `β`. -/
theorem macdonaldNormRatio_eq_zero {k β : ℕ} {r v : ℂˣ} (h : IsRefinedLevel n k β r v)
    {μ : YoungDiagram} (h1 : μ.rowLen n + k < μ.rowLen 0) (h2 : μ.rowLen 0 < μ.rowLen n + k + β) :
    macdonaldNormRatio n β (r ^ 2) μ = 0 := by
  have hn : (0 : Fin (n + 1)) < Fin.last n :=
    Fin.lt_def.2 (Nat.pos_of_ne_zero fun hn => by simp at hn; subst hn; omega)
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_lt h2
  refine Finset.prod_eq_zero (Finset.mem_univ 0) (Finset.prod_eq_zero (Finset.mem_Ioi.2 hn)
    (Finset.prod_eq_zero (i := m + 1) (Finset.mem_range.2 (by omega)) ?_))
  have e : ((μ.rowLen 0 : ℤ) - μ.rowLen n) + β * (n - (0 : ℕ)) + (m + 1 : ℕ) =
      (k + β * (n + 1) : ℕ) := by
    push_cast
    have hm' : (μ.rowLen n : ℤ) + k + β = μ.rowLen 0 + m + 1 := by exact_mod_cast hm
    linear_combination -hm'
  have e0 : ((r ^ 2) ^ (((μ.rowLen 0 : ℤ) - μ.rowLen n) + β * (n - (0 : ℕ)) + (m + 1 : ℕ)) : ℂˣ) =
      1 := Units.ext (by rw [e, zpow_natCast]; simpa using h.primitive.pow_eq_one)
  simp only [Fin.val_last, Fin.val_zero]
  rw [e0]
  simp

/-- The variables of the field of rational functions. -/
theorem exists_variables :
    ∃ R V : (FractionRing (MvPolynomial (Fin 2) ℚ))ˣ,
      (R : FractionRing (MvPolynomial (Fin 2) ℚ)) =
          algebraMap (MvPolynomial (Fin 2) ℚ) _ (MvPolynomial.X 0) ∧
        (V : FractionRing (MvPolynomial (Fin 2) ℚ)) =
          algebraMap (MvPolynomial (Fin 2) ℚ) _ (MvPolynomial.X 1) :=
  exists_variable_units

/-- The specialisation of `P_∅` is `1`, at any parameters. -/
theorem isMacdonaldSpecialization_bot (r v : ℂˣ) :
    IsMacdonaldSpecialization (n := n) r v ⊥ (1 : Laurent ℂ n) := by
  classical
  obtain ⟨R, V, hR, hV⟩ := exists_variables
  refine ⟨R, V, 1, hR, hV, isMacdonald_empty _ _, fun a => ?_⟩
  simp only [AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  split_ifs
  · exact ⟨1, 1, by simp, by simp, by simp⟩
  · exact ⟨0, 1, by simp, by simp, by simp⟩

/-- The Macdonald polynomial of one box is the sum of the variables. -/
theorem isMacdonald_box_iff {K : Type*} [Field K] (q v : Kˣ) (P : Laurent K n) :
    IsMacdonaldPolynomial q v box P ↔ P = variableSum K n :=
  FurtherTheory.OneBoxMacdonald.isMacdonaldPolynomial_iff q v (by decide) P

/-- The specialisation of `P_(1)` is the sum of the variables, at any parameters. -/
theorem isMacdonaldSpecialization_box (r v : ℂˣ) :
    IsMacdonaldSpecialization (n := n) r v box (variableSum ℂ n) := by
  obtain ⟨R, V, hR, hV⟩ := exists_variables
  have hP := (isMacdonald_box_iff (n := n) (R ^ 2) V _).2 rfl
  refine ⟨R, V, _, hR, hV, hP, fun a => ?_⟩
  rw [coeff_variableSum, coeff_variableSum]
  split_ifs
  · exact ⟨1, 1, by simp, by simp, by simp⟩
  · exact ⟨0, 1, by simp, by simp, by simp⟩

/-- The specialisation of `P_(1,1)` for `N = 2` is `X_1 X_2`. -/
theorem isMacdonaldSpecialization_twoRows (r v : ℂˣ) :
    IsMacdonaldSpecialization r v twoRows (mon ![1, 1] : Laurent ℂ 1) := by
  classical
  obtain ⟨R, V, hR, hV⟩ := exists_variables
  refine ⟨R, V, mon ![1, 1], hR, hV,
    LevelOne.isMacdonald_twoRows _ _ (independentParameters_sq_variables hR hV), fun a => ?_⟩
  simp only [mon, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  split_ifs
  · exact ⟨1, 1, by simp, by simp, by simp⟩
  · exact ⟨0, 1, by simp, by simp, by simp⟩

/-- The generic polynomial of `(2)` for `N = 2`. -/
theorem isMacdonald_twoBox_generic {R V : (FractionRing (MvPolynomial (Fin 2) ℚ))ˣ}
    (hR : (R : FractionRing (MvPolynomial (Fin 2) ℚ)) =
      algebraMap (MvPolynomial (Fin 2) ℚ) _ (MvPolynomial.X 0))
    (hV : (V : FractionRing (MvPolynomial (Fin 2) ℚ)) =
      algebraMap (MvPolynomial (Fin 2) ℚ) _ (MvPolynomial.X 1)) :
    1 - ((R ^ 2 : _ˣ) : FractionRing (MvPolynomial (Fin 2) ℚ)) *
        (V : FractionRing (MvPolynomial (Fin 2) ℚ)) ^ 2 ≠ 0 ∧
      IsMacdonaldPolynomial (R ^ 2) V twoBox (mon ![2, 0] + mon ![0, 2] +
        ((1 + ((R ^ 2 : _ˣ) : FractionRing (MvPolynomial (Fin 2) ℚ))) *
          (1 - (V : FractionRing (MvPolynomial (Fin 2) ℚ)) ^ 2) /
          (1 - ((R ^ 2 : _ˣ) : FractionRing (MvPolynomial (Fin 2) ℚ)) *
            (V : FractionRing (MvPolynomial (Fin 2) ℚ)) ^ 2)) • mon ![1, 1] :
          Laurent (FractionRing (MvPolynomial (Fin 2) ℚ)) 1) := by
  have hd : 1 - ((R ^ 2 : _ˣ) : FractionRing (MvPolynomial (Fin 2) ℚ)) *
      (V : FractionRing (MvPolynomial (Fin 2) ℚ)) ^ 2 ≠ 0 := by
    rw [Units.val_pow_eq_pow_val, hR, hV, ← map_pow, ← map_pow, ← map_mul,
      ← map_one (algebraMap (MvPolynomial (Fin 2) ℚ) (FractionRing (MvPolynomial (Fin 2) ℚ))),
      ← map_sub]
    refine (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 fun e => ?_
    have := congrArg (MvPolynomial.eval ![(2 : ℚ), 3]) e
    simp at this
    norm_num at this
  refine ⟨hd, isMacdonald_two_two_variables _ _ hd fun e => ?_⟩
  rw [Units.val_pow_eq_pow_val, hR, ← map_pow,
    ← map_one (algebraMap (MvPolynomial (Fin 2) ℚ) (FractionRing (MvPolynomial (Fin 2) ℚ)))] at e
  have := congrArg (MvPolynomial.eval ![(2 : ℚ), 3]) (IsFractionRing.injective _ _ e)
  simp at this
  norm_num at this

/-- For `q t ≠ 1` the middle coefficient of `P_(2)` for `N = 2` is `(1 + q) (1 - t) / (1 - q t)`. -/
theorem isMacdonaldSpecialization_twoBox_of_ne {r v : ℂˣ} (h : (r : ℂ) ^ 2 * (v : ℂ) ^ 2 ≠ 1)
    {c : ℂ} (hc : c * (1 - (r : ℂ) ^ 2 * (v : ℂ) ^ 2) = (1 + (r : ℂ) ^ 2) * (1 - (v : ℂ) ^ 2)) :
    IsMacdonaldSpecialization r v twoBox
      (mon ![2, 0] + mon ![0, 2] + c • mon ![1, 1] : Laurent ℂ 1) := by
  classical
  obtain ⟨R, V, hR, hV⟩ := exists_variables
  obtain ⟨hd, hG⟩ := isMacdonald_twoBox_generic hR hV
  refine ⟨R, V, _, hR, hV, hG, fun a => ?_⟩
  by_cases ha : a = ![1, 1]
  · subst ha
    refine ⟨(1 + MvPolynomial.X 0 ^ 2) * (1 - MvPolynomial.X 1 ^ 2),
      1 - MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 2, ?_, ?_, ?_⟩
    · simpa [sub_eq_zero] using h.symm
    · simp [mon, ← hR, ← hV] at hd ⊢
      field_simp
    · simpa [mon] using hc
  · by_cases hb : a = ![2, 0] ∨ a = ![0, 2]
    · refine ⟨1, 1, by simp, ?_, ?_⟩ <;> rcases hb with rfl | rfl <;> simp [mon]
    · obtain ⟨h1, h2⟩ := not_or.1 hb
      exact ⟨0, 1, by simp, by simp [mon, Ne.symm ha, Ne.symm h1, Ne.symm h2],
        by simp [mon, Ne.symm ha, Ne.symm h1, Ne.symm h2]⟩

/-- At `q = 4`, `t = 9` the middle coefficient of `P_(2)` for `N = 2` is `8 / 7`: here `q` is the
square of the first parameter. -/
theorem isMacdonaldSpecialization_twoBox :
    IsMacdonaldSpecialization (Units.mk0 (2 : ℂ) two_ne_zero) (Units.mk0 (3 : ℂ) three_ne_zero)
      twoBox (mon ![2, 0] + mon ![0, 2] + (8 / 7 : ℂ) • mon ![1, 1] : Laurent ℂ 1) :=
  isMacdonaldSpecialization_twoBox_of_ne (by norm_num) (by norm_num)

/-- The special cases of Aganagic and Shakirov, for `P_(2)` and `N = 2`: at `t = q` it is the Schur
polynomial `X_1² + X_1 X_2 + X_2²`, at `t = 1` the monomial one `X_1² + X_2²`. -/
theorem isMacdonaldSpecialization_special (r : ℂˣ) :
    ((r : ℂ) ^ 4 ≠ 1 → IsMacdonaldSpecialization r r twoBox
      (mon ![2, 0] + mon ![1, 1] + mon ![0, 2] : Laurent ℂ 1)) ∧
    ((r : ℂ) ^ 2 ≠ 1 → IsMacdonaldSpecialization r 1 twoBox
      (mon ![2, 0] + mon ![0, 2] : Laurent ℂ 1)) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [add_right_comm]
    simpa using isMacdonaldSpecialization_twoBox_of_ne (r := r) (v := r) (c := 1)
      (by rwa [← pow_add]) (by ring)
  · simpa using isMacdonaldSpecialization_twoBox_of_ne (r := r) (v := 1) (c := 0)
      (by simpa using h) (by simp)

/-- At `q = 4`, `t = 1 / 4` this coefficient has a pole, so there is no specialisation. -/
theorem not_isMacdonaldSpecialization_pole (P : Laurent ℂ 1) :
    ¬ IsMacdonaldSpecialization (Units.mk0 (2 : ℂ) two_ne_zero)
      (Units.mk0 (2 : ℂ) two_ne_zero)⁻¹ twoBox P := by
  rintro ⟨R, V, G, hR, hV, hG, hP⟩
  obtain ⟨hd, hG'⟩ := isMacdonald_twoBox_generic hR hV
  obtain rfl := hG.unique (independentParameters_sq_variables hR hV) hG'
  obtain ⟨A, B, hB, hAB, -⟩ := hP ![1, 1]
  have h : (1 + MvPolynomial.X 0 ^ 2) * (1 - MvPolynomial.X 1 ^ 2) * B =
      A * (1 - MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 2) := by
    apply IsFractionRing.injective (MvPolynomial (Fin 2) ℚ)
      (FractionRing (MvPolynomial (Fin 2) ℚ))
    simp [mon, ← hR, ← hV] at hd hAB ⊢
    rw [← hAB]
    field_simp
  have := congrArg (MvPolynomial.aeval ![(2 : ℂ), 2⁻¹]) h
  simp at this hB
  norm_num at this hB
  exact hB this

/-- There is at most one specialisation. -/
theorem isMacdonaldSpecialization_unique {r v : ℂˣ} {μ : YoungDiagram} {P P' : Laurent ℂ n}
    (h : IsMacdonaldSpecialization r v μ P) (h' : IsMacdonaldSpecialization r v μ P') : P = P' := by
  obtain ⟨R, V, G, hR, hV, hG, hv⟩ := h
  obtain ⟨R', V', G', hR', hV', hG', hv'⟩ := h'
  obtain rfl : R' = R := Units.ext (hR'.trans hR.symm)
  obtain rfl : V' = V := Units.ext (hV'.trans hV.symm)
  obtain rfl := hG.unique (independentParameters_sq_variables hR hV) hG'
  ext a
  exact MvPolynomial.RationalValueSanity.value_unique (hv a) (hv' a)

/-- `0` is no specialisation, nor is `1` that of one box. -/
theorem not_isMacdonaldSpecialization (r v : ℂˣ) :
    ¬ IsMacdonaldSpecialization (n := n) r v ⊥ (0 : Laurent ℂ n) ∧
      ¬ IsMacdonaldSpecialization (n := n) r v box (1 : Laurent ℂ n) := by
  refine ⟨fun h => one_ne_zero
    (isMacdonaldSpecialization_unique (isMacdonaldSpecialization_bot r v) h), fun h => ?_⟩
  have h' := congrArg (fun p : Laurent ℂ n => p.coeff 0)
    (isMacdonaldSpecialization_unique (isMacdonaldSpecialization_box r v) h)
  simp only [coeff_variableSum, AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single,
    Finsupp.single_eq_same] at h'
  split_ifs at h' with he
  · obtain ⟨j, hj⟩ := he
    have := congrFun hj j
    simp [eps] at this
  · exact zero_ne_one h'

section Matrices

variable {k β : ℕ} {r v : ℂˣ} {B : Finset YoungDiagram} {P : B → Laurent ℂ n}
  {b : Module.Basis B ℂ (TorusSpace n r v)}

/-- The entries of `S`. -/
theorem refinedS_repr (hL : IsRefinedLevel n k β r v) (hb : IsTorusBasis k r v B P b) (μ ν : B) :
    b.repr (refinedS hL hb (b μ)) ν =
      evalSpectrum n (r ^ 2) (v ^ 2) ν (degreeScale (v ^ n)⁻¹ (P μ)) * evalRho v (P ν) /
        macdonaldNormRatio n β (r ^ 2) ν := by
  rw [refinedS, Module.Basis.constr_basis, Module.Basis.repr_sum_self, refinedEntry]

/-- `T` is diagonal with the printed eigenvalues. -/
theorem refinedT_apply (hL : IsRefinedLevel n k β r v)
    (hb : IsTorusBasis k r v B P b) (μ : B) :
    (refinedT hL hb) (b μ) =
      ((r ^ (∑ j : Fin (n + 1), ((μ : YoungDiagram).rowLen j : ℤ) ^ 2) *
        v ^ (∑ j : Fin (n + 1), ((n : ℤ) - 2 * (j : ℤ)) * ((μ : YoungDiagram).rowLen j : ℤ)) :
          ℂˣ) : ℂ) • b μ := by
  rw [refinedT, Module.Basis.constr_basis, refinedEigenvalue, one_pow, div_one]

/-- `T` fixes the vacuum and multiplies one box by `q^(1/2) t^((N-1)/2)`. -/
theorem refinedT_values (hL : IsRefinedLevel n k β r v)
    (hb : IsTorusBasis k r v B P b) (μ : B) :
    ((μ : YoungDiagram) = ⊥ → (refinedT hL hb) (b μ) = b μ) ∧
      ((μ : YoungDiagram) = box → (refinedT hL hb) (b μ) = ((r : ℂ) * (v : ℂ) ^ n) • b μ) := by
  refine ⟨fun h => ?_, fun h => ?_⟩ <;> rw [refinedT_apply, h]
  · simp [rowLen_bot]
  · simp only [box_rowLen]
    rw [Fintype.sum_eq_single 0 fun j hj => by simp [Fin.val_ne_zero_iff.2 hj],
      Fintype.sum_eq_single 0 fun j hj => by simp [Fin.val_ne_zero_iff.2 hj]]
    simp

/-- **The matrix `T` of `SU(N)`.**  With a root `z = q^(1/(2N))` the eigenvalue on `P_μ` is
`q^((λ, λ)/2) t^((λ, ρ))` for the highest weight `λ_i = μ_i - |μ|/N`; here `c` is a logarithm
of `q`. -/
theorem refinedT_specialUnitary (hL : IsRefinedLevel n k β r v) (hb : IsTorusBasis k r v B P b)
    {z : ℂˣ} {c : ℂ} (hr : (r : ℂ) = Complex.exp (c / 2))
    (hz : (z : ℂ) = Complex.exp (c / (2 * (n + 1)))) (μ : B) :
    let weight : Fin (n + 1) → ℂ := fun j =>
      (μ : YoungDiagram).rowLen j - (∑ i : Fin (n + 1), (μ : YoungDiagram).rowLen i) / (n + 1)
    refinedT hL hb z (b μ) = Complex.exp
      (c * ((∑ j, weight j ^ 2) / 2 + β * ∑ j : Fin (n + 1), weight j * (n / 2 - j))) • b μ := by
  intro weight
  have hn : (n + 1 : ℂ) ≠ 0 := Nat.cast_add_one_ne_zero n
  have hsum : ∑ j : Fin (n + 1), ((n : ℂ) / 2 - j) = 0 := by
    have h := congrArg (Nat.cast (R := ℂ)) (Finset.sum_range_id_mul_two (n + 1))
    rw [← Fin.sum_univ_eq_sum_range fun j => j] at h
    push_cast at h
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    linear_combination -h / 2
  set m : ℂ := ∑ i : Fin (n + 1), ((μ : YoungDiagram).rowLen i : ℂ) with hm
  have h1 : ∑ j, weight j ^ 2 =
      ∑ j : Fin (n + 1), ((μ : YoungDiagram).rowLen j : ℂ) ^ 2 - m ^ 2 / (n + 1) := by
    simp only [weight, sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
      ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← hm]
    push_cast
    field_simp
    ring
  have h2 : ∑ j : Fin (n + 1), weight j * (n / 2 - j) =
      ∑ j : Fin (n + 1), (((μ : YoungDiagram).rowLen j : ℂ)) * (n / 2 - j) := by
    simp only [weight, sub_mul _ _ ((n : ℂ) / 2 - _), Finset.sum_sub_distrib (f := fun _ => _ * _),
      ← Finset.mul_sum, hsum, mul_zero, sub_zero]
  have h3 : ∑ j : Fin (n + 1), ((n : ℂ) - 2 * (j : ℕ)) * (μ : YoungDiagram).rowLen j =
      2 * ∑ j : Fin (n + 1), (((μ : YoungDiagram).rowLen j : ℂ)) * (n / 2 - j) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [refinedT, Module.Basis.constr_basis, refinedEigenvalue]
  refine congrArg (· • b μ) ?_
  rw [hL.root_eq, Units.val_div_eq_div_val, Units.val_mul, Units.val_zpow_eq_zpow_val,
    Units.val_zpow_eq_zpow_val, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, hr, hz,
    ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_int_mul, ← Complex.exp_int_mul,
    ← Complex.exp_add, ← Complex.exp_sub, h1, h2]
  congr 1
  push_cast
  rw [h3, ← hm]
  field_simp
  ring

/-- **At `β = 1` the eigenvalue of `T` for `SU(N)` is `q` to half the Casimir value**: with
`z = q^(1/(2N))` and `n = N - 1` it is `z^(n j (j + N))` at a row of `j` boxes. -/
theorem refinedT_casimir (hL : IsRefinedLevel n k 1 r v) (hb : IsTorusBasis k r v B P b) {z : ℂˣ}
    (hz : z ^ (n + 1) = r) {μ : B} (hμ : (μ : YoungDiagram).rowLen 1 = 0) :
    refinedT hL hb z (b μ) = (z : ℂ) ^
      (n * (μ : YoungDiagram).rowLen 0 * ((μ : YoungDiagram).rowLen 0 + (n + 1))) • b μ := by
  have h0 : ∀ j : Fin (n + 1), j ≠ 0 → (μ : YoungDiagram).rowLen j = 0 := fun j hj =>
    Nat.eq_zero_of_le_zero (hμ ▸ (μ : YoungDiagram).rowLen_anti 1 j
      (Nat.one_le_iff_ne_zero.2 (Fin.val_ne_zero_iff.2 hj)))
  have hv : v = r := by rw [hL.root_eq, pow_one]
  rw [refinedT, Module.Basis.constr_basis]
  congr 1
  rw [← Units.val_pow_eq_pow_val]
  congr 1
  rw [refinedEigenvalue, Fintype.sum_eq_single 0 fun j hj => by simp [h0 j hj],
    Fintype.sum_eq_single 0 fun j hj => by simp [h0 j hj],
    Fintype.sum_eq_single 0 fun j hj => by simp [h0 j hj], div_eq_iff_eq_mul, hv, ← hz]
  simp only [Fin.val_zero]
  generalize (μ : YoungDiagram).rowLen 0 = j
  have e : ∀ a : ℕ, (z ^ (n + 1)) ^ (a : ℤ) = z ^ ((n + 1) * a) := fun a => by
    rw [zpow_natCast, pow_mul]
  rw [show (j : ℤ) ^ 2 = (j ^ 2 : ℕ) by push_cast; rfl,
    show ((n : ℤ) - 2 * (0 : ℕ)) * j = (n * j : ℕ) by push_cast; ring, e, e, ← pow_add, ← pow_add]
  ring_nf

end Matrices

/-- The eigenvalue of `T` at one box is `q^(1/2) t^((N-1)/2)`. -/
theorem refinedEigenvalue_box (r v : ℂˣ) : refinedEigenvalue n r v box = r * v ^ n := by
  simp only [refinedEigenvalue, box_rowLen]
  rw [Fintype.sum_eq_single 0 fun j hj => by simp [Fin.val_ne_zero_iff.2 hj],
    Fintype.sum_eq_single 0 fun j hj => by simp [Fin.val_ne_zero_iff.2 hj]]
  simp

/-- The eigenvalue of `T` at `P_(2)` for `N = 2` is `q² t`. -/
theorem refinedEigenvalue_twoBox (r v : ℂˣ) : refinedEigenvalue 1 r v twoBox = r ^ 4 * v ^ 2 := by
  simp [refinedEigenvalue, twoBox_rowLen, zpow_ofNat]

/-- A full column changes nothing for `SU(N)`, and multiplies the eigenvalue for `GL_N` by
`q^(|μ| + N/2)`. -/
theorem refinedEigenvalue_column (r v : ℂˣ) {μ μ' : YoungDiagram}
    (h : ∀ j : Fin (n + 1), μ'.rowLen j = μ.rowLen j + 1) :
    (∀ z : ℂˣ, z ^ (n + 1) = r → refinedEigenvalue n r v μ' z = refinedEigenvalue n r v μ z) ∧
      refinedEigenvalue n r v μ' =
        r ^ (2 * ∑ j : Fin (n + 1), μ.rowLen j + (n + 1)) * refinedEigenvalue n r v μ := by
  have hρ : ∑ j : Fin (n + 1), ((n : ℤ) - 2 * (j : ℤ)) = 0 := by
    have h := congrArg (Nat.cast (R := ℤ)) (Finset.sum_range_id_mul_two (n + 1))
    rw [← Fin.sum_univ_eq_sum_range fun j => j] at h
    push_cast at h
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← Finset.mul_sum]
    push_cast
    linear_combination -h
  have h1 : ∑ j : Fin (n + 1), (μ'.rowLen j : ℤ) ^ 2 = ∑ j : Fin (n + 1), (μ.rowLen j : ℤ) ^ 2 +
      (2 * ∑ j : Fin (n + 1), μ.rowLen j + (n + 1) : ℕ) := by
    simp only [h, Nat.cast_add, Nat.cast_one, add_sq, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, ← Finset.sum_mul, ← Finset.mul_sum]
    push_cast
    ring
  have h2 : ∑ j : Fin (n + 1), ((n : ℤ) - 2 * (j : ℤ)) * (μ'.rowLen j : ℤ) =
      ∑ j : Fin (n + 1), ((n : ℤ) - 2 * (j : ℤ)) * (μ.rowLen j : ℤ) := by
    simp only [h, Nat.cast_add, Nat.cast_one, mul_add, mul_one, Finset.sum_add_distrib, hρ,
      add_zero]
  have h3 : ∑ j : Fin (n + 1), μ'.rowLen j = ∑ j : Fin (n + 1), μ.rowLen j + (n + 1) := by
    simp [h, Finset.sum_add_distrib]
  refine ⟨fun z hz => ?_, ?_⟩
  · have h4 : z ^ (∑ j : Fin (n + 1), μ.rowLen j + (n + 1)) ^ 2 =
        r ^ (2 * ∑ j : Fin (n + 1), μ.rowLen j + (n + 1)) *
          z ^ (∑ j : Fin (n + 1), μ.rowLen j) ^ 2 := by
      rw [← hz, ← pow_mul, ← pow_add]
      congr 1
      ring
    rw [refinedEigenvalue, refinedEigenvalue, h1, h2, h3, h4, zpow_add, zpow_natCast,
      mul_right_comm, mul_comm _ (r ^ (_ : ℕ)), mul_div_mul_left_eq_div]
  · rw [refinedEigenvalue, refinedEigenvalue, h1, h2, zpow_add, zpow_natCast, one_pow, one_pow,
      div_one, div_one, mul_right_comm, mul_comm]

/-- **A full column changes nothing for `SU(N)`**: `T` has the same eigenvalue at `μ` and at `μ`
with one more full column. -/
theorem refinedT_column {k β : ℕ} {r v : ℂˣ} {B : Finset YoungDiagram} {P : B → Laurent ℂ n}
    {b : Module.Basis B ℂ (TorusSpace n r v)} (hL : IsRefinedLevel n k β r v)
    (hb : IsTorusBasis k r v B P b) {z : ℂˣ} (hz : z ^ (n + 1) = r) {μ μ' : B}
    (h : ∀ j : Fin (n + 1), (μ' : YoungDiagram).rowLen j = (μ : YoungDiagram).rowLen j + 1)
    {c : ℂ} (hμ : refinedT hL hb z (b μ) = c • b μ) : refinedT hL hb z (b μ') = c • b μ' := by
  rw [refinedT, Module.Basis.constr_basis] at hμ ⊢
  rw [(refinedEigenvalue_column r v h).1 z hz]
  have := congrArg (fun x => b.repr x μ) hμ
  simp only [map_smul, Module.Basis.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one,
    Finsupp.single_eq_same] at this
  rw [this]

/-- Without a compatible root `T` would depend on the diagrams: at `(N, k, β) = (2, 2, 1)` the
diagrams `∅` and `(3, 1)` have one spectral point and eigenvalues of `T` of opposite sign. -/
theorem refinedT_incompatible {r v : ℂˣ} (h : IsRefinedLevel 1 2 1 r v) :
    ∃ μ : YoungDiagram, μ.colLen 0 ≤ 2 ∧ μ.rowLen 0 ≤ μ.rowLen 1 + 2 ∧
      (∀ f : symmetricLaurent ℂ 1, evalSpectrum 1 (r ^ 2) (v ^ 2) μ (f : Laurent ℂ 1) =
        evalSpectrum 1 (r ^ 2) (v ^ 2) ⊥ (f : Laurent ℂ 1)) ∧
      (refinedEigenvalue 1 r v μ : ℂ) = -(refinedEigenvalue 1 r v ⊥ : ℂ) := by
  have hs : ([3, 1] : List ℕ).SortedGE := by decide
  refine ⟨YoungDiagram.ofRowLens [3, 1] hs, ?_⟩
  set μ := YoungDiagram.ofRowLens [3, 1] hs
  have h0 : μ.rowLen 0 = 3 := YoungDiagram.rowLen_ofRowLens ⟨0, by simp⟩
  have h1 : μ.rowLen 1 = 1 := YoungDiagram.rowLen_ofRowLens ⟨1, by simp⟩
  have hv : v = r := by rw [h.root_eq, pow_one]
  have h8 : (r : ℂ) ^ 8 = 1 := by
    have := h.primitive.pow_eq_one
    rw [← pow_mul] at this
    exact this
  have h4 : (r : ℂ) ^ 4 = -1 := by
    have h2 : ((r : ℂ) ^ 2) ^ 2 ≠ 1 :=
      h.primitive.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num)
    have e : ((r : ℂ) ^ 4 - 1) * ((r : ℂ) ^ 4 + 1) = 0 := by linear_combination h8
    rw [← pow_mul] at h2
    exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.1 e).resolve_left (sub_ne_zero.2 h2))
  refine ⟨?_, by omega, fun f => ?_, ?_⟩
  · by_contra hc
    have := YoungDiagram.mem_iff_lt_colLen.2 (show (2 : ℕ) < μ.colLen 0 by omega)
    simpa using (YoungDiagram.mem_ofRowLens.1 this).1
  · refine algHom_apply_eq_of_symmetric ((mem_symmetricLaurent.1 f.2)) (Equiv.swap 0 1) fun j => ?_
    rw [evalSpectrum_var, evalSpectrum_var]
    fin_cases j
    · simp [h0, rowLen_bot, hv]
      grind
    · simp [h1, rowLen_bot, hv]
  · simp [refinedEigenvalue, Fin.sum_univ_two, h0, h1, rowLen_bot, hv, zpow_ofNat]
    grind

section Vacuum

variable {k β : ℕ} {r v : ℂˣ} {B : Finset YoungDiagram} {P : B → Laurent ℂ n}
  {b : Module.Basis B ℂ (TorusSpace n r v)}

/-- A power of `q` is `1` exactly at the multiples of `k + β N`. -/
theorem zpow_q_eq_one_iff (h : IsRefinedLevel n k β r v) (z : ℤ) :
    (r ^ 2) ^ z = (1 : ℂˣ) ↔ ((k + β * (n + 1) : ℕ) : ℤ) ∣ z := by
  refine IsPrimitiveRoot.zpow_eq_one_iff_dvd (IsPrimitiveRoot.coe_units_iff.1 ?_) z
  rw [Units.val_pow_eq_pow_val]
  exact h.primitive

/-- **At a refined level every partition with at most `N` rows and `μ_1 - μ_N ≤ k` has exactly one
specialised Macdonald polynomial.** -/
theorem existsUnique_isMacdonaldSpecialization (h : IsRefinedLevel n k β r v) {μ : YoungDiagram}
    (hn : μ.colLen 0 ≤ n + 1) (hgap : μ.rowLen 0 ≤ μ.rowLen n + k) :
    ∃! P : Laurent ℂ n, IsMacdonaldSpecialization r v μ P := by
  have : NeZero (k + β * (n + 1)) := ⟨by have := h.level_pos; omega⟩
  obtain ⟨Q, hQ, -⟩ := exists_isMacdonaldSpecialization h hn hgap
  exact ⟨Q, hQ, fun _ h' => isMacdonaldSpecialization_unique h' hQ⟩

/-- At a refined level the norm of `P_∅` over that of `1` is `1`. -/
theorem macdonaldNormRatio_bot (h : IsRefinedLevel n k β r v) :
    macdonaldNormRatio n β (r ^ 2) ⊥ = (1 : ℂ) := by
  refine Finset.prod_eq_one fun i _ => Finset.prod_eq_one fun j hj => Finset.prod_eq_one
    fun m hm => ?_
  have hij : (i : ℕ) + 1 ≤ j := Finset.mem_Ioi.1 hj
  have hjn : (j : ℕ) ≤ n := Nat.le_of_lt_succ j.2
  have hm' : (m : ℤ) < β := by exact_mod_cast Finset.mem_range.1 hm
  have hk : (0 : ℤ) < k := by exact_mod_cast h.level_pos
  have hne : ∀ z : ℤ, 0 < z → z < k + β * (n + 1) → ((r ^ 2) ^ z : ℂˣ) ≠ 1 := fun z h1 h2 e => by
    obtain ⟨c, rfl⟩ := (zpow_q_eq_one_iff h z).1 e
    push_cast at h1 h2
    rcases lt_or_ge 0 c with hc | hc
    · exact absurd h2 (not_lt.2 (le_mul_of_one_le_right (by positivity) hc))
    · exact absurd h1 (not_lt.2 (mul_nonpos_of_nonneg_of_nonpos (by positivity) hc))
  have lo : (β : ℤ) ≤ β * ((j : ℤ) - i) := le_mul_of_one_le_right (by positivity) (by omega)
  have hi : (β : ℤ) * ((j : ℤ) - i) ≤ β * n :=
    mul_le_mul_of_nonneg_left (by omega) (by positivity)
  simp only [rowLen_bot, Nat.cast_zero, sub_self, zero_add]
  rw [mul_comm (1 - ((((r ^ 2) ^ ((β : ℤ) * ((j : ℤ) - i) - m) : ℂˣ)) : ℂ))]
  refine div_self (mul_ne_zero (sub_ne_zero.2 fun e => ?_) (sub_ne_zero.2 fun e => ?_))
  · exact hne ((β : ℤ) * ((j : ℤ) - i) + m) (by omega) (by linarith)
      (Units.ext (by simpa using e.symm))
  · exact hne ((β : ℤ) * ((j : ℤ) - i) - m) (by omega) (by linarith)
      (Units.ext (by simpa using e.symm))

/-- The vacuum is the class of `1`, and `⟨1| S |1⟩ = 1`. -/
theorem vacuum_values (h : IsRefinedLevel n k β r v) (hb : IsTorusBasis k r v B P b) :
    P ⟨⊥, hb.bot_mem⟩ = 1 ∧ b ⟨⊥, hb.bot_mem⟩ = Submodule.Quotient.mk 1 ∧
      b.coord ⟨⊥, hb.bot_mem⟩ (refinedS h hb (Submodule.Quotient.mk 1)) = 1 := by
  have hP := isMacdonaldSpecialization_unique (hb.specialization ⟨⊥, hb.bot_mem⟩)
    (isMacdonaldSpecialization_bot r v)
  obtain ⟨g, hg, hbg⟩ := hb.class_eq ⟨⊥, hb.bot_mem⟩
  obtain rfl : g = 1 := Subtype.ext (hg.trans hP)
  refine ⟨hP, hbg, ?_⟩
  rw [← hbg, Module.Basis.coord_apply, refinedS_repr, hP, map_one, map_one,
    map_one, macdonaldNormRatio_bot h, mul_one, div_one]

/-- The column of the vacuum in `S` is `S |1⟩ = ∑ P_ν(t^ρ) P_ν / g_ν`. -/
theorem refinedS_vacuum (h : IsRefinedLevel n k β r v) (hb : IsTorusBasis k r v B P b) (ν : B) :
    b.repr (refinedS h hb (Submodule.Quotient.mk 1)) ν =
      evalRho v (P ν) / macdonaldNormRatio n β (r ^ 2) ν := by
  obtain ⟨hP, hbot, -⟩ := vacuum_values h hb
  rw [← hbot, refinedS_repr, hP, map_one, map_one, one_mul]

/-- For a constant `c` the entry of the vacuum is `c²`. -/
theorem refinedEntry_const (h : IsRefinedLevel n k β r v) (c : ℂ) :
    refinedEntry β r v ⊥ (algebraMap ℂ (Laurent ℂ n) c) (algebraMap ℂ (Laurent ℂ n) c) =
      c * c := by
  rw [refinedEntry, AlgEquiv.commutes, AlgHom.commutes, AlgHom.commutes, macdonaldNormRatio_bot h]
  simp

/-- The knot operators of the empty colour are the identity. -/
theorem isKnotOperator_bot (h : IsRefinedLevel n k β r v) (hb : IsTorusBasis k r v B P b) {m l : ℤ}
    {W : Module.End ℂ (TorusSpace n r v)} (hW : IsKnotOperator h hb ⊥ m l W) : W = 1 := by
  obtain ⟨ρ, c, d, K, Q, A, -, -, -, hQ, hA, rfl⟩ := hW
  obtain rfl := isMacdonaldSpecialization_unique hQ (isMacdonaldSpecialization_bot r v)
  obtain rfl : A = 1 := actsOnTorusSpace_unique hA fun f => ⟨f, by simp, rfl⟩
  rw [mul_one, ← map_mul, inv_mul_cancel, map_one]

/-- In the empty colour every torus knot has the expectation `1`. -/
theorem vacuumExpectation_bot {h : IsRefinedLevel n k β r v} {hb : IsTorusBasis k r v B P b}
    {m l : ℤ} {W : Module.End ℂ (TorusSpace n r v)} (hW : IsKnotOperator h hb ⊥ m l W) :
    vacuumExpectation hW = 1 := by
  rw [vacuumExpectation, isKnotOperator_bot h hb hW, Module.End.one_apply,
    (vacuum_values h hb).2.2, div_one]

/-- **There is only one basis of Macdonald polynomials**, and so one `S` and one `T`. -/
theorem refinedS_refinedT_basis (h : IsRefinedLevel n k β r v) (hb : IsTorusBasis k r v B P b)
    {B' : Finset YoungDiagram} {P' : B' → Laurent ℂ n}
    {b' : Module.Basis B' ℂ (TorusSpace n r v)} (hb' : IsTorusBasis k r v B' P' b') :
    B = B' ∧ refinedS h hb = refinedS h hb' ∧ refinedT h hb = refinedT h hb' := by
  obtain rfl : B = B' := Finset.ext fun μ => (hb.mem_iff h μ).trans (hb'.mem_iff h μ).symm
  obtain rfl : P = P' := funext fun μ =>
    isMacdonaldSpecialization_unique (hb.specialization μ) (hb'.specialization μ)
  obtain rfl : b = b' := Module.Basis.eq_of_apply_eq fun μ => by
    obtain ⟨g, hg, e⟩ := hb.class_eq μ
    obtain ⟨g', hg', e'⟩ := hb'.class_eq μ
    rw [e, e', Subtype.ext (hg.trans hg'.symm)]
  exact ⟨rfl, rfl, rfl⟩

/-- The covector `⟨1| S` is the evaluation at `t^ρ`, and the expectation of a knot operator is the
value at `t^ρ` of the image of `1`. -/
theorem vacuum_covector (h : IsRefinedLevel n k β r v) (hb : IsTorusBasis k r v B P b) :
    (∀ f : symmetricLaurent ℂ n,
      b.coord ⟨⊥, hb.bot_mem⟩ (refinedS h hb (Submodule.Quotient.mk f)) =
        evalRho v (f : Laurent ℂ n)) ∧
      ∀ {μ : YoungDiagram} {m l : ℤ} {W : Module.End ℂ (TorusSpace n r v)}
        (hW : IsKnotOperator h hb μ m l W) (f : symmetricLaurent ℂ n),
        W (Submodule.Quotient.mk 1) = Submodule.Quotient.mk f →
          vacuumExpectation hW = evalRho v (f : Laurent ℂ n) := by
  have : NeZero (k + β * (n + 1)) := ⟨by have := h.level_pos; omega⟩
  obtain ⟨E, hE⟩ := h.exists_pointEigenvectors
  obtain ⟨S, a, F, hS, -, -, hrow⟩ := exists_refinedS_unit hb h hE
  refine ⟨fun f => hS ▸ hrow f, fun hW f hf => ?_⟩
  rw [vacuumExpectation, hf, (vacuum_values h hb).2.2, div_one, ← hS, hrow]

/-- The two numbers of a knot operator are coprime. -/
theorem isCoprime_of_isKnotOperator {h : IsRefinedLevel n k β r v}
    {hb : IsTorusBasis k r v B P b} {μ : YoungDiagram} {m l : ℤ}
    {W : Module.End ℂ (TorusSpace n r v)} (hW : IsKnotOperator h hb μ m l W) : IsCoprime m l := by
  obtain ⟨ρ, c, d, K, Q, A, -, -, hK, -⟩ := hW
  have hdet := K.2
  rw [Matrix.det_fin_two, hK] at hdet
  exact ⟨K.1 1 1, -K.1 1 0, by simp at hdet; linear_combination hdet⟩

/-- **Conjugation by `S` and by `T`** carries the knot operator of `(m, l)` to those of the rows
`(-l, m)` and `(m, l + m)`, the products of `(m, l)` with the two matrices. -/
theorem isKnotOperator_conj {h : IsRefinedLevel n k β r v} {hb : IsTorusBasis k r v B P b}
    {S T : (Module.End ℂ (TorusSpace n r v))ˣ} (hS : S.val = refinedS h hb)
    (hT : T.val = refinedT h hb) {μ : YoungDiagram} {m l : ℤ}
    {W : Module.End ℂ (TorusSpace n r v)} (hW : IsKnotOperator h hb μ m l W) :
    IsKnotOperator h hb μ (-l) m ((S⁻¹).val * W * S.val) ∧
      IsKnotOperator h hb μ m (l + m) ((T⁻¹).val * W * T.val) := by
  obtain ⟨ρ, c, d, K, Q, A, hρS, hρT, hK, hQ, hA, rfl⟩ := hW
  have key : ∀ (g : Matrix.SpecialLinearGroup (Fin 2) ℤ) (e : ℂˣ)
      (U : (Module.End ℂ (TorusSpace n r v))ˣ), ρ g = e.val • U.val →
      (U⁻¹).val * (ρ K⁻¹ * A * ρ K) * U.val = ρ (K * g)⁻¹ * A * ρ (K * g) := fun g e U hU => by
    have hU' : (U⁻¹).val = e.val • ρ g⁻¹ := by
      refine Units.inv_eq_of_mul_eq_one_right ?_
      rw [mul_smul_comm, ← smul_mul_assoc, ← hU, ← map_mul, mul_inv_cancel, map_one]
    rw [hU', mul_inv_rev, map_mul, map_mul, hU]
    simp only [smul_mul_assoc, mul_smul_comm, mul_assoc]
  have h0 := congrFun hK 0
  have h1 := congrFun hK 1
  constructor
  · refine ⟨ρ, c, d, K * ModularGroup.S⁻¹, Q, A, hρS, hρT, ?_, hQ, hA, key _ c S (hS ▸ hρS)⟩
    ext j
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, h0, h1]
    fin_cases j <;> simp [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
  · refine ⟨ρ, c, d, K * ModularGroup.T, Q, A, hρS, hρT, ?_, hQ, hA, key _ d T (hT ▸ hρT)⟩
    ext j
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, h0, h1]
    fin_cases j <;> simp [ModularGroup.coe_T, add_comm]

/-- Multiplication by the specialised Macdonald polynomial is the knot operator of the unknot
`T(1, 0)`. -/
theorem isKnotOperator_unknot (h : IsRefinedLevel n k β r v)
    (hroot : r ^ ((k + β * (n + 1)) * (k + β)) = 1) (hb : IsTorusBasis k r v B P b)
    {μ : YoungDiagram} {Q : Laurent ℂ n} {A : Module.End ℂ (TorusSpace n r v)}
    (hQ : IsMacdonaldSpecialization r v μ Q) (hA : ActsOnTorusSpace (ofLaurent Q) A) :
    IsKnotOperator h hb μ 1 0 A := by
  obtain ⟨ρ, c, d, hS, hT⟩ :=
    FurtherTheorems.RefinedTorusKnots.exists_torus_representation h hroot hb
  refine ⟨ρ, c, d, 1, Q, A, hS, hT, ?_, hQ, hA, by simp⟩
  ext j
  fin_cases j <;> simp

/-- **The unknot `T(1, 0)` has the expectation `P_μ(t^ρ)`.** -/
theorem vacuumExpectation_unknot (h : IsRefinedLevel n k β r v)
    (hroot : r ^ ((k + β * (n + 1)) * (k + β)) = 1) (hb : IsTorusBasis k r v B P b)
    {μ : YoungDiagram} {Q : Laurent ℂ n} {A : Module.End ℂ (TorusSpace n r v)}
    (hQ : IsMacdonaldSpecialization r v μ Q) (hA : ActsOnTorusSpace (ofLaurent Q) A) :
    ∃ hW : IsKnotOperator h hb μ 1 0 A, vacuumExpectation hW = evalRho v Q := by
  obtain ⟨g, hg, hAg⟩ := hA 1
  refine ⟨isKnotOperator_unknot h hroot hb hQ hA, ?_⟩
  rw [(vacuum_covector h hb).2 _ g hAg, hg, polynomialRep_ofLaurent]
  simp

/-- **At a compatible root there is exactly one knot operator** of each torus knot and colour. -/
theorem existsUnique_isKnotOperator (h : IsRefinedLevel n k β r v)
    (hroot : r ^ ((k + β * (n + 1)) * (k + β)) = 1) (hb : IsTorusBasis k r v B P b)
    {μ : YoungDiagram} (hn : μ.colLen 0 ≤ n + 1) (hgap : μ.rowLen 0 ≤ μ.rowLen n + k) {m l : ℤ}
    (hml : IsCoprime m l) : ∃! W, IsKnotOperator h hb μ m l W := by
  have : NeZero (k + β * (n + 1)) := ⟨by have := h.level_pos; omega⟩
  obtain ⟨S, T, hS, hT, hact, -⟩ := exists_refined_operators hb h hroot
  obtain ⟨Q, hQ, hpe, -⟩ := exists_isMacdonaldSpecialization h hn hgap
  obtain ⟨E, hE⟩ := h.exists_pointEigenvectors
  have hmem := ofLaurent_mem_finiteHeckeCentralizer (r := r) (v := v) (mem_symmetricLaurent.2 hpe.1)
  obtain ⟨A, hA⟩ :=
    exists_actsOnTorusSpace h.beta_pos h.lt_order h.isPrimitiveRoot_sq h.sq_root hE hmem
  have hword : ∀ w, ActsOnTorusSpace
      (tauWord n r v (FreeGroup.lift ![sigmaWord, FreeGroup.of 1] w) (ofLaurent Q))
      ((FreeGroup.lift ![S, T⁻¹] w).val * A * ((FreeGroup.lift ![S, T⁻¹] w)⁻¹).val) := fun w =>
    actsOnTorusSpace_lift h.beta_pos h.lt_order h.isPrimitiveRoot_sq h.sq_root hE
      (w := ![sigmaWord, FreeGroup.of 1]) (X := ![S, T⁻¹]) (fun i H hH A' hA' => by
        fin_cases i
        · exact (hact H hH A' hA').1
        · simpa using (hact H hH A' hA').2) w _ hmem A hA
  obtain ⟨w, hm, hl⟩ := exists_sigma_minus_word_column hml
  refine ⟨_, (isKnotOperator_iff h hroot hb).2 ⟨S, T, w, Q, A, hS, hT, hm, hl, hQ, hA, rfl⟩,
    fun W' hW' => ?_⟩
  obtain ⟨S', T', w', Q', A', hS', hT', hm', hl', hQ', hA', rfl⟩ :=
    (isKnotOperator_iff h hroot hb).1 hW'
  obtain rfl : S' = S := Units.ext (hS'.trans hS.symm)
  obtain rfl : T' = T := Units.ext (hT'.trans hT.symm)
  obtain rfl := isMacdonaldSpecialization_unique hQ hQ'
  obtain rfl := actsOnTorusSpace_unique hA hA'
  have e := scalarTauWord_ofLaurent_eq (e := 1) (v := v) (by rw [mul_one, sq] : r * r * 1 = r ^ 2)
    hpe.1 (hm'.trans hm.symm) (hl'.trans hl.symm)
  exact actsOnTorusSpace_unique (hword w') (e ▸ hword w)

/-- **There is at most one knot operator**, at every root. -/
theorem isKnotOperator_unique {h : IsRefinedLevel n k β r v} {hb : IsTorusBasis k r v B P b}
    {μ : YoungDiagram} (hn : μ.colLen 0 ≤ n + 1) (hgap : μ.rowLen 0 ≤ μ.rowLen n + k) {m l : ℤ}
    {W W' : Module.End ℂ (TorusSpace n r v)} (hW : IsKnotOperator h hb μ m l W)
    (hW' : IsKnotOperator h hb μ m l W') : W = W' :=
  (existsUnique_isKnotOperator h (root_compatible_of_isKnotOperator hW) hb hn hgap
    (isCoprime_of_isKnotOperator hW)).unique hW hW'

/-- **The expectation depends only on the level, the torus knot and the colour**, not on the basis
of Macdonald polynomials and the knot operator. -/
theorem vacuumExpectation_basis {h : IsRefinedLevel n k β r v} {hb : IsTorusBasis k r v B P b}
    {B' : Finset YoungDiagram} {P' : B' → Laurent ℂ n}
    {b' : Module.Basis B' ℂ (TorusSpace n r v)} {hb' : IsTorusBasis k r v B' P' b'}
    {μ : YoungDiagram} (hn : μ.colLen 0 ≤ n + 1) (hgap : μ.rowLen 0 ≤ μ.rowLen n + k) {m l : ℤ}
    {W W' : Module.End ℂ (TorusSpace n r v)} (hW : IsKnotOperator h hb μ m l W)
    (hW' : IsKnotOperator h hb' μ m l W') : vacuumExpectation hW = vacuumExpectation hW' := by
  obtain rfl : W = W' := isKnotOperator_unique hn hgap hW
    (by rwa [IsKnotOperator, (refinedS_refinedT_basis h hb hb').2.1,
      (refinedS_refinedT_basis h hb hb').2.2])
  obtain ⟨f, hf⟩ := Submodule.Quotient.mk_surjective _ (W (Submodule.Quotient.mk 1))
  rw [(vacuum_covector h hb).2 hW f hf.symm, (vacuum_covector h hb').2 hW' f hf.symm]

/-- **`SL(2, ℤ)` acts by multiples of `S` and `T` exactly at the compatible roots.** -/
theorem exists_representation_iff (h : IsRefinedLevel n k β r v) (hb : IsTorusBasis k r v B P b) :
    (∃ (ρ : Representation ℂ (Matrix.SpecialLinearGroup (Fin 2) ℤ) (TorusSpace n r v)) (c d : ℂˣ),
      ρ ModularGroup.S⁻¹ = c.val • refinedS h hb ∧ ρ ModularGroup.T = d.val • refinedT h hb) ↔
        r ^ ((k + β * (n + 1)) * (k + β)) = 1 := by
  refine ⟨fun ⟨ρ, c, d, hS, hT⟩ => ?_, fun hroot =>
    FurtherTheorems.RefinedTorusKnots.exists_torus_representation h hroot hb⟩
  exact root_compatible_of_isKnotOperator (hL := h) (hb := hb) (μ := ⊥) (m := 1) (l := 0) (W := 1)
    ⟨ρ, c, d, 1, 1, 1, hS, hT, by ext j; fin_cases j <;> simp, isMacdonaldSpecialization_bot r v,
      fun f => ⟨f, by simp, rfl⟩, by simp⟩

/-- **At a root that is not compatible `K⁻¹ A K` depends on more than the matrix of `K`**: a product
of `S`, `T` and their inverses that has the identity as its matrix does not commute with the
multiplication by some Macdonald polynomial of the basis.  So there the formula gives no single
operator for a torus knot. -/
theorem exists_word_not_commute (h : IsRefinedLevel n k β r v) (hb : IsTorusBasis k r v B P b)
    (hroot : r ^ ((k + β * (n + 1)) * (k + β)) ≠ 1) {S T : (Module.End ℂ (TorusSpace n r v))ˣ}
    (hS : S.val = refinedS h hb) (hT : T.val = refinedT h hb) :
    ∃ (K : FreeGroup (Fin 2)) (μ : B) (A : Module.End ℂ (TorusSpace n r v)),
      FreeGroup.lift ![ModularGroup.S⁻¹, ModularGroup.T] K = 1 ∧
        ActsOnTorusSpace (ofLaurent (P μ)) A ∧
        ((FreeGroup.lift ![S, T] K)⁻¹).val * A * (FreeGroup.lift ![S, T] K).val ≠ A := by
  have : NeZero (k + β * (n + 1)) := ⟨by have := h.level_pos; omega⟩
  obtain ⟨E, hE⟩ := h.exists_pointEigenvectors
  refine by_contra fun hne => hroot (root_compatible_of_commute h hb ?_)
  simp only [not_exists, not_and, not_not] at hne
  set K : FreeGroup (Fin 2) := .of 0 * .of 0 * .of 1 * (.of 0 * .of 0)⁻¹ * (.of 1)⁻¹ with hK
  have hmat : FreeGroup.lift ![ModularGroup.S⁻¹, ModularGroup.T] K = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [hK, ModularGroup.coe_S, ModularGroup.coe_T, Matrix.adjugate_fin_two]
  replace hne := fun μ A => hne K μ A hmat
  rw [show FreeGroup.lift ![S, T] K = S * S * T * (S * S)⁻¹ * T⁻¹ by simp [hK]] at hne
  set U := S * S * T * (S * S)⁻¹ * T⁻¹ with hU
  obtain ⟨-, he, -⟩ := vacuum_values h hb
  set o : B := ⟨⊥, hb.bot_mem⟩
  -- the word fixes the vacuum
  have hTe : T.val (b o) = b o := hT ▸ (refinedT_values h hb _).1 rfl
  obtain ⟨c, hc, hsq⟩ := FurtherTheory.RefinedSMatrix.exists_sq_eq_smul h hb
  have hSe : (S * S).val (b o) = c • b o := by
    rw [Units.val_mul, Module.End.mul_apply, hS, he]
    exact hsq 1 1 (by simp)
  have hUe : U.val (b o) = b o := by
    have h1 : U.val (T.val ((S * S).val (b o))) = (S * S).val (T.val (b o)) :=
      LinearMap.congr_fun (congrArg Units.val (by rw [hU]; group : U * (T * (S * S)) = S * S * T)) _
    rw [hSe, map_smul, hTe, map_smul, hSe] at h1
    exact smul_right_injective _ hc h1
  have h1 : U = 1 := Units.ext (b.ext fun μ => by
    obtain ⟨f, hf, hbf⟩ := hb.class_eq μ
    obtain ⟨A, hA⟩ := exists_actsOnTorusSpace h.beta_pos h.lt_order h.isPrimitiveRoot_sq h.sq_root
      hE (ofLaurent_mem_finiteHeckeCentralizer (r := r) (v := v) (f := P μ) (hf ▸ f.2))
    have hAe : A (b o) = b μ := by
      obtain ⟨g, hg, hAg⟩ := hA 1
      rw [he, hAg, hbf]
      congr 1
      exact Subtype.ext (by rw [hg, hf, polynomialRep_ofLaurent]; simp)
    have h2 := LinearMap.congr_fun (congrArg (U.val * ·) (hne μ A hA)) (b o)
    simp only [← mul_assoc, Units.mul_inv, one_mul, Module.End.mul_apply, hUe, hAe] at h2
    exact h2.symm)
  rw [hU, mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at h1
  rw [← hS, ← hT]
  exact congrArg Units.val h1

/-- At `(N, k, β) = (2, 2, 1)` no root is compatible: `S` and `T` give no action of `SL(2, ℤ)`, so
no `K` is an endomorphism of the space and there are no knot operators. -/
theorem not_isKnotOperator {r v : ℂˣ} {B : Finset YoungDiagram} {P : B → Laurent ℂ 1}
    {b : Module.Basis B ℂ (TorusSpace 1 r v)} {h : IsRefinedLevel 1 2 1 r v}
    {hb : IsTorusBasis 2 r v B P b} (μ : YoungDiagram) (m l : ℤ)
    (W : Module.End ℂ (TorusSpace 1 r v)) : ¬ IsKnotOperator h hb μ m l W :=
  fun hW => not_compatible h (root_compatible_of_isKnotOperator hW)

/-- Every level with a compatible root has the data of the invariant: a basis, the knot operators of
the torus knot and the unknot, and the latter has the expectation `P_μ(t^ρ)`, which is not `0`. -/
theorem refinedInvariant_data (h : IsRefinedLevel n k β r v)
    (hroot : r ^ ((k + β * (n + 1)) * (k + β)) = 1) {μ : YoungDiagram}
    (hn : μ.colLen 0 ≤ n + 1) (hgap : μ.rowLen 0 ≤ μ.rowLen n + k) {m l : ℤ}
    (hml : IsCoprime m l) :
    ∃ (B : Finset YoungDiagram) (P : B → Laurent ℂ n)
      (b : Module.Basis B ℂ (TorusSpace n r v)) (hb : IsTorusBasis k r v B P b)
      (W W₀ : Module.End ℂ (TorusSpace n r v)) (_ : IsKnotOperator h hb μ m l W)
      (hW₀ : IsKnotOperator h hb μ 1 0 W₀) (Q : Laurent ℂ n),
      IsMacdonaldSpecialization r v μ Q ∧ vacuumExpectation hW₀ = evalRho v Q ∧
        evalRho v Q ≠ 0 := by
  have : NeZero (k + β * (n + 1)) := ⟨by have := h.level_pos; omega⟩
  obtain ⟨B, P, b, hb⟩ := exists_isTorusBasis h
  obtain ⟨W, hW, -⟩ := existsUnique_isKnotOperator h hroot hb hn hgap hml
  obtain ⟨Q, hQ, hpe, -⟩ := exists_isMacdonaldSpecialization h hn hgap
  obtain ⟨E, hE⟩ := h.exists_pointEigenvectors
  obtain ⟨A, hA⟩ := exists_actsOnTorusSpace h.beta_pos h.lt_order h.isPrimitiveRoot_sq h.sq_root hE
    (ofLaurent_mem_finiteHeckeCentralizer (mem_symmetricLaurent.2 hpe.1))
  obtain ⟨hA₀, e⟩ := vacuumExpectation_unknot h hroot hb hQ hA
  exact ⟨B, P, b, hb, W, A, hW, hA₀, Q, hQ, e, hpe.2.1⟩

/-- **`T⁻¹` conjugates multiplication by a symmetric `f` to its image under `τ₋`.** -/
theorem refinedT_intertwines (h : IsRefinedLevel n k β r v)
    (hr : r ^ ((k + β * (n + 1)) * (k + β)) = 1)
    (hb : IsTorusBasis k r v B P b) {f : Laurent ℂ n} (hf : f ∈ symmetricLaurent ℂ n)
    {A A' : Module.End ℂ (TorusSpace n r v)} (hA : ActsOnTorusSpace (scaledOfLaurent f) A)
    (hA' : ActsOnTorusSpace (tauWord n r v (FreeGroup.of 1) (scaledOfLaurent f)) A') :
    A * refinedT h hb = refinedT h hb * A' := by
  have : NeZero (k + β * (n + 1)) := ⟨by have := h.level_pos; omega⟩
  obtain ⟨S, T, -, hT, hact, -⟩ := exists_refined_operators hb h hr
  obtain rfl := actsOnTorusSpace_unique hA'
    (hact _ (ofLaurent_mem_finiteHeckeCentralizer hf) A hA).2
  rw [← hT, ← mul_assoc, ← mul_assoc, Units.mul_inv, one_mul]

/-- **`S W S⁻¹ = σ(W)`** for every element `W` that commutes with the `T_i`. -/
theorem refinedS_conj (hL : IsRefinedLevel n k β r v) (hb : IsTorusBasis k r v B P b) :
    ∃ S : (Module.End ℂ (TorusSpace n r v))ˣ, S.val = refinedS hL hb ∧
      ∀ H ∈ finiteHeckeCentralizer n r v, ∀ A, ActsOnTorusSpace H A →
        ActsOnTorusSpace (tauWord n r v sigmaWord H) (S.val * A * (S⁻¹).val) :=
  FurtherTheory.RefinedSMatrix.exists_unit_conj hL hb

/-- **Without the norms `S` is another operator**: the matrix `P_μ(q^ν t^ρ) P_ν(t^ρ)` itself, as
Gorsky and Neguț print it, is invertible and does not satisfy `S W S⁻¹ = σ(W)` for `N, β ≥ 2`. -/
theorem not_printed_S (h : IsRefinedLevel n k β r v) (hb : IsTorusBasis k r v B P b) (hn : 0 < n)
    (hβ : 2 ≤ β) :
    ∃ S : (Module.End ℂ (TorusSpace n r v))ˣ,
      (∀ μ ν : B, b.repr (S.val (b μ)) ν =
        evalSpectrum n (r ^ 2) (v ^ 2) ν (degreeScale (v ^ n)⁻¹ (P μ)) * evalRho v (P ν)) ∧
      ∃ H ∈ finiteHeckeCentralizer n r v, ∃ A, ActsOnTorusSpace H A ∧
        ¬ ActsOnTorusSpace (tauWord n r v sigmaWord H) (S.val * A * (S⁻¹).val) := by
  obtain ⟨S₀, hS₀, hconj₀⟩ := refinedS_conj h hb
  set g : B → ℂ := fun ν => macdonaldNormRatio n β (r ^ 2) ν
  have hg : ∀ ν, g ν ≠ 0 := fun ν =>
    macdonaldNormRatio_ne_zero h.isPrimitiveRoot_sq h.lt_order (by have := hb.gap_le ν; omega)
  have hdiag : ∀ c d : B → ℂ, (∀ ν, d ν * c ν = 1) →
      (b.constr ℂ fun ν => c ν • b ν) * (b.constr ℂ fun ν => d ν • b ν) = 1 := fun c d hcd =>
    b.ext fun ν => by
      rw [Module.End.mul_apply, b.constr_basis, map_smul, b.constr_basis, smul_smul, hcd, one_smul,
        Module.End.one_apply]
  let G : (Module.End ℂ (TorusSpace n r v))ˣ :=
    ⟨b.constr ℂ fun ν => g ν • b ν, b.constr ℂ fun ν => (g ν)⁻¹ • b ν,
      hdiag _ _ fun ν => inv_mul_cancel₀ (hg ν), hdiag _ _ fun ν => mul_inv_cancel₀ (hg ν)⟩
  have hG : ∀ ν, G.val (b ν) = g ν • b ν := fun ν => b.constr_basis ℂ _ ν
  refine ⟨G * S₀, fun μ ν => ?_, ?_⟩
  · rw [Units.val_mul, Module.End.mul_apply, hS₀, refinedS, Module.Basis.constr_basis, map_sum]
    simp only [map_smul G.val, hG, smul_smul]
    rw [Module.Basis.repr_sum_self, refinedEntry, div_mul_cancel₀ _ (hg ν)]
  · by_contra! hcon
    obtain ⟨c, hc⟩ := FurtherTheory.RefinedSMatrix.eq_smul_one_of_commute h hb
      (A := (S₀⁻¹ * (G * S₀)).val) fun H hH A hA => by
        rw [Units.val_mul S₀⁻¹, mul_assoc, Units.inv_mul_eq_iff_eq_mul, ← mul_assoc, ← mul_assoc]
        exact (Units.mul_inv_eq_iff_eq_mul _).1
          (actsOnTorusSpace_unique (hcon H hH A hA) (hconj₀ H hH A hA))
    have hcoef : ∀ ν, g ν = c := fun ν => by
      have e : G.val = c • 1 := calc
        _ = S₀.val * (S₀⁻¹ * (G * S₀)).val * (S₀⁻¹).val := by simp [mul_assoc]
        _ = _ := by simp [hc]
      have := hG ν
      rw [e, LinearMap.smul_apply, Module.End.one_apply] at this
      exact (smul_left_injective ℂ (b.ne_zero ν) this).symm
    have hk := h.level_pos
    have hbox : box ∈ B := (hb.mem_iff h box).2
      ⟨colLen_le_of_rowLen_eq_zero (by simp [box_rowLen]), by simp [box_rowLen]; omega,
        by simp [box_rowLen]; omega⟩
    have h1 : g ⟨box, hbox⟩ = 1 := by
      rw [hcoef, ← hcoef ⟨⊥, hb.bot_mem⟩]
      exact macdonaldNormRatio_bot h
    have hq : ∀ a : ℕ, 0 < a → a ≤ β * (n + 1) → ((r ^ 2 : ℂˣ) : ℂ) ^ a ≠ 1 := fun a h0 h1 => by
      rw [Units.val_pow_eq_pow_val]
      exact h.primitive.pow_ne_one_of_pos_of_lt h0.ne' (by omega)
    have hq0 := (r ^ 2 : ℂˣ).ne_zero
    rw [show g ⟨box, hbox⟩ = _ from macdonaldNormRatio_box_rank (by omega) _ hq] at h1
    generalize ((r ^ 2 : ℂˣ) : ℂ) = q at hq hq0 h1
    have hβn : β ≤ β * n := Nat.le_mul_of_pos_right β hn
    have hβn' : β * (n + 1) = β * n + β := by ring
    rw [div_eq_one_iff_eq (mul_ne_zero (sub_ne_zero.2 (hq β (by omega) (by omega)).symm)
      (sub_ne_zero.2 (hq _ (by omega) (by omega)).symm)), hβn', pow_add, pow_succ] at h1
    have h2 : (q ^ β - q) * (1 - q ^ (β * n)) = 0 := by linear_combination h1
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hβ
    rcases mul_eq_zero.1 h2 with h3 | h3
    · exact hq (m + 1) (by omega) (by omega) (mul_right_cancel₀ hq0 (by linear_combination h3))
    · exact hq _ (by omega) (by omega) (sub_eq_zero.1 h3).symm

/-- The evaluation at the spectral point of a partition of a basis only sees the class. -/
theorem evalSpectrum_eq_of_mk_eq (h : IsRefinedLevel n k β r v) (hb : IsTorusBasis k r v B P b)
    (ν : B) {f g : symmetricLaurent ℂ n}
    (hfg : (Submodule.Quotient.mk f : TorusSpace n r v) = Submodule.Quotient.mk g) :
    evalSpectrum n (r ^ 2) (v ^ 2) ν (degreeScale (v ^ n)⁻¹ (f : Laurent ℂ n)) =
      evalSpectrum n (r ^ 2) (v ^ 2) ν (degreeScale (v ^ n)⁻¹ (g : Laurent ℂ n)) := by
  have : NeZero (k + β * (n + 1)) := ⟨by have := h.level_pos; omega⟩
  obtain ⟨E, hE⟩ := h.exists_pointEigenvectors
  obtain ⟨σ, -, hσ, -⟩ := hb.exists_points h
  have hs := mem_symmetricLaurent.1 (f - g).2
  have h0 := (invertVars_mem_vanishingSubmodule h.isPrimitiveRoot_sq.pow_eq_one h.sq_root hs).2
    ((mem_evaluationKernel_iff h.beta_pos h.lt_order h.isPrimitiveRoot_sq h.sq_root hE _).1
      ((Submodule.Quotient.eq _).1 hfg)) _ (hσ ν)
  rw [evalPoint_comp_perm _ _ (simpleSwap_invertVars hs), ← evalSpectrum_eq h] at h0
  exact sub_eq_zero.1 (by rw [← map_sub, ← map_sub]; exact h0)

/-- `S` carries the class of `f` to `∑ f(q^ν t^ρ) P_ν(t^ρ) P_ν / g_ν`, for every symmetric `f`. -/
theorem refinedS_mk (h : IsRefinedLevel n k β r v) (hb : IsTorusBasis k r v B P b)
    (f : symmetricLaurent ℂ n) :
    refinedS h hb (Submodule.Quotient.mk f) =
      ∑ ν : B, (evalSpectrum n (r ^ 2) (v ^ 2) ν (degreeScale (v ^ n)⁻¹ (f : Laurent ℂ n)) *
        evalRho v (P ν) / macdonaldNormRatio n β (r ^ 2) ν) • b ν := by
  choose Q hQ hbQ using hb.class_eq
  set c := b.repr (Submodule.Quotient.mk f)
  have hf : (Submodule.Quotient.mk f : TorusSpace n r v) =
      Submodule.Quotient.mk (∑ μ, c μ • Q μ) := by
    refine (b.sum_repr _).symm.trans (Eq.trans ?_ (map_sum (Submodule.mkQ _) _ _).symm)
    exact Finset.sum_congr rfl fun μ _ => by rw [map_smul, Submodule.mkQ_apply, hbQ]
  conv_lhs => rw [← b.sum_repr (Submodule.Quotient.mk f), map_sum]
  simp only [map_smul, refinedS, Module.Basis.constr_basis, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [← Finset.sum_smul, evalSpectrum_eq_of_mk_eq h hb ν hf]
  congr 1
  simp only [refinedEntry, AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, map_sum, map_smul,
    hQ, smul_eq_mul, div_eq_mul_inv, Finset.sum_mul, mul_assoc]
  rfl

/-- **At a compatible root `T` has the printed eigenvalue at the Macdonald polynomials of all
partitions of the level**, whether or not they are labels. -/
theorem refinedT_mk (h : IsRefinedLevel n k β r v) (hb : IsTorusBasis k r v B P b)
    (hroot : r ^ ((k + β * (n + 1)) * (k + β)) = 1) {μ : YoungDiagram} (hμ : μ.colLen 0 ≤ n + 1)
    (hgap : μ.rowLen 0 ≤ μ.rowLen n + k) {Q : symmetricLaurent ℂ n}
    (hQ : IsMacdonaldSpecialization r v μ (Q : Laurent ℂ n)) :
    (refinedT h hb) (Submodule.Quotient.mk Q) =
      (refinedEigenvalue n r v μ : ℂ) • Submodule.Quotient.mk Q := by
  have : NeZero (k + β * (n + 1)) := ⟨by have := h.level_pos; omega⟩
  obtain ⟨E, hE⟩ := h.exists_pointEigenvectors
  obtain ⟨T, a, W, hT, hW, hTW⟩ := exists_refinedT_unit hb h hroot hE
  have hWQ := fun {ν} => IsMacdonaldSpecialization.twist_apply (μ := ν) h hroot hE hW
  set ν : B := ⟨⊥, hb.bot_mem⟩
  obtain ⟨F, hF, hbF⟩ := hb.class_eq ν
  have e : (refinedT h hb) (b ν) = (refinedEigenvalue n r v ν : ℂ) • b ν := b.constr_basis ℂ _ ν
  rw [← hT, hTW, LinearMap.smul_apply, hbF, hWQ (hb.length_le ν) (hb.gap_le ν)
    (hF ▸ hb.specialization ν), Units.val_mul, smul_smul, ← mul_assoc, ← hbF] at e
  have ha := mul_right_cancel₀ (Units.ne_zero _)
    ((smul_left_injective ℂ (b.ne_zero ν) e).trans (one_mul _).symm)
  rw [← hT, hTW, LinearMap.smul_apply, hWQ hμ hgap hQ, Units.val_mul, smul_smul, ← mul_assoc, ha,
    one_mul]

/-- **The framed unknot `T(1, 1)`** has the expectation `P_μ(t^ρ)` divided by the eigenvalue of
`T`: its knot operator is `T⁻¹ A T`, with `A` the multiplication by `P_μ`. -/
theorem vacuumExpectation_framing (h : IsRefinedLevel n k β r v)
    (hroot : r ^ ((k + β * (n + 1)) * (k + β)) = 1) (hb : IsTorusBasis k r v B P b)
    {μ : YoungDiagram} (hμ : μ.colLen 0 ≤ n + 1) (hgap : μ.rowLen 0 ≤ μ.rowLen n + k)
    {Q : Laurent ℂ n} {A : Module.End ℂ (TorusSpace n r v)}
    (hQ : IsMacdonaldSpecialization r v μ Q) (hA : ActsOnTorusSpace (ofLaurent Q) A)
    {T : (Module.End ℂ (TorusSpace n r v))ˣ} (hT : T.val = refinedT h hb) :
    ∃ hW : IsKnotOperator h hb μ 1 1 ((T⁻¹).val * A * T.val),
      vacuumExpectation hW = evalRho v Q / refinedEigenvalue n r v μ := by
  obtain ⟨S, hS, -⟩ := refinedS_conj h hb
  have hW := (isKnotOperator_conj hS hT (isKnotOperator_unknot h hroot hb hQ hA)).2
  rw [zero_add] at hW
  obtain ⟨g, hg, hAg⟩ := hA 1
  have hgQ : (g : Laurent ℂ n) = Q := by rw [hg, polynomialRep_ofLaurent]; simp
  have hT0 : T.val (Submodule.Quotient.mk 1) = Submodule.Quotient.mk 1 := by
    rw [hT, ← (vacuum_values h hb).2.1]
    exact (refinedT_values h hb _).1 rfl
  have hTg : (T⁻¹).val (Submodule.Quotient.mk g) =
      Submodule.Quotient.mk (((refinedEigenvalue n r v μ)⁻¹ : ℂˣ).val • g) := by
    have e := congrArg (T⁻¹).val (refinedT_mk h hb hroot hμ hgap (Q := g) (by rwa [hgQ]))
    rw [← hT, ← Module.End.mul_apply, Units.inv_mul, Module.End.one_apply, map_smul] at e
    rw [Submodule.Quotient.mk_smul]
    nth_rw 2 [e]
    rw [smul_smul, Units.inv_mul, one_smul]
  refine ⟨hW, ?_⟩
  rw [(vacuum_covector h hb).2 hW (((refinedEigenvalue n r v μ)⁻¹ : ℂˣ).val • g) (by
    rw [Module.End.mul_apply, Module.End.mul_apply, hT0, hAg, hTg]), SetLike.val_smul, hgQ,
    map_smul, smul_eq_mul, Units.val_inv_eq_inv_val, mul_comm, div_eq_mul_inv]

/-- **The knot operator of the meridian** `T(0, -1)` is diagonal: it multiplies `P_ν` by
`P_μ(q^ν t^ρ)`. -/
theorem isKnotOperator_meridian (h : IsRefinedLevel n k β r v)
    (hroot : r ^ ((k + β * (n + 1)) * (k + β)) = 1) (hb : IsTorusBasis k r v B P b)
    {μ : YoungDiagram} (hn : μ.colLen 0 ≤ n + 1) (hgap : μ.rowLen 0 ≤ μ.rowLen n + k)
    {Q : Laurent ℂ n} (hQ : IsMacdonaldSpecialization r v μ Q)
    {W : Module.End ℂ (TorusSpace n r v)} (hW : IsKnotOperator h hb μ 0 (-1) W) (ν : B) :
    W (b ν) = evalSpectrum n (r ^ 2) (v ^ 2) ν (degreeScale (v ^ n)⁻¹ Q) • b ν := by
  have : NeZero (k + β * (n + 1)) := ⟨by have := h.level_pos; omega⟩
  obtain ⟨S, T, hS, hT, -, -⟩ := exists_refined_operators hb h hroot
  obtain ⟨Q', hQ', hpe, -⟩ := exists_isMacdonaldSpecialization h hn hgap
  obtain rfl := isMacdonaldSpecialization_unique hQ' hQ
  obtain ⟨E, hE⟩ := h.exists_pointEigenvectors
  obtain ⟨A, hA⟩ := exists_actsOnTorusSpace h.beta_pos h.lt_order h.isPrimitiveRoot_sq h.sq_root hE
    (ofLaurent_mem_finiteHeckeCentralizer (mem_symmetricLaurent.2 hpe.1))
  have hWA : (S⁻¹).val * W * S.val = A :=
    (existsUnique_isKnotOperator h hroot hb hn hgap isCoprime_one_left).unique
      (by simpa using (isKnotOperator_conj hS hT hW).1) (isKnotOperator_unknot h hroot hb hQ hA)
  have hWS : W * S.val = S.val * A := by
    rw [← hWA, ← mul_assoc, ← mul_assoc, Units.mul_inv, one_mul]
  have key : W = b.constr ℂ fun ν =>
      evalSpectrum n (r ^ 2) (v ^ 2) ν (degreeScale (v ^ n)⁻¹ Q') • b ν := by
    refine S.isUnit.mul_left_injective (hWS.trans (LinearMap.ext fun x => ?_))
    obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨g, hg, hAg⟩ := hA f
    rw [polynomialRep_ofLaurent] at hg
    rw [Module.End.mul_apply, Module.End.mul_apply, hAg, hS, refinedS_mk, refinedS_mk, map_sum, hg]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [map_smul, Module.Basis.constr_basis, smul_smul, map_mul, map_mul]
    congr 1
    ring
  rw [key, Module.Basis.constr_basis]

/-- Symmetric polynomials with the same values at the spectral points of a basis have one class. -/
theorem mk_eq_of_evalSpectrum_eq (h : IsRefinedLevel n k β r v) (hb : IsTorusBasis k r v B P b)
    {f g : symmetricLaurent ℂ n}
    (hfg : ∀ ν : B, evalSpectrum n (r ^ 2) (v ^ 2) ν (degreeScale (v ^ n)⁻¹ (f : Laurent ℂ n)) =
      evalSpectrum n (r ^ 2) (v ^ 2) ν (degreeScale (v ^ n)⁻¹ (g : Laurent ℂ n))) :
    (Submodule.Quotient.mk f : TorusSpace n r v) = Submodule.Quotient.mk g := by
  obtain ⟨S, hS, -⟩ := refinedS_conj h hb
  have e : S.val (Submodule.Quotient.mk f) = S.val (Submodule.Quotient.mk g) := by
    rw [hS, refinedS_mk, refinedS_mk]
    simp only [hfg]
  simpa [← Module.End.mul_apply] using congrArg (S⁻¹).val e

/-- **`⟨P_ν| S |f⟩` is the evaluation pairing of `f` and `P_ν`**, the norm of `P_ν` being `g_ν`. -/
theorem refinedS_pairing (h : IsRefinedLevel n k β r v) (hb : IsTorusBasis k r v B P b)
    (f : symmetricLaurent ℂ n) (ν : B) :
    macdonaldNormRatio n β (r ^ 2) ν * b.repr (refinedS h hb (Submodule.Quotient.mk f)) ν =
      evaluationPairing n r v f (P ν) := by
  have : NeZero (k + β * (n + 1)) := ⟨by have := h.level_pos; omega⟩
  obtain ⟨σ, Q, -, hQ, hQb⟩ := hb.exists_points h
  have hs := simpleSwap_invertVars (mem_symmetricLaurent.1 f.2)
  rw [refinedS_mk, Module.Basis.repr_sum_self, mul_div_cancel₀ _ (macdonaldNormRatio_ne_zero
    h.isPrimitiveRoot_sq h.lt_order (by have := hb.gap_le ν; omega)), evalSpectrum_eq h,
    evaluationPairing_eq, ← (hQb ν).1]
  refine Eq.symm (((hQ ν).pairing hs).trans ?_)
  rw [evalPoint_comp_perm _ _ hs]

/-- With the index lowered by the norms `S` is symmetric. -/
theorem refinedS_symm (h : IsRefinedLevel n k β r v) (hb : IsTorusBasis k r v B P b) (μ ν : B) :
    macdonaldNormRatio n β (r ^ 2) ν * b.repr (refinedS h hb (b μ)) ν =
      macdonaldNormRatio n β (r ^ 2) μ * b.repr (refinedS h hb (b ν)) μ := by
  obtain ⟨f, hf, hbf⟩ := hb.class_eq μ
  obtain ⟨g, hg, hbg⟩ := hb.class_eq ν
  rw [hbf, hbg, refinedS_pairing, refinedS_pairing, hf, hg]
  exact evaluationPairing_comm _ _

/-- **The square of `S` is a multiple of the inversion of the variables.** -/
theorem refinedS_sq_inversion (hL : IsRefinedLevel n k β r v) (hb : IsTorusBasis k r v B P b) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ f g : symmetricLaurent ℂ n,
      (g : Laurent ℂ n) = invertVars (f : Laurent ℂ n) →
        refinedS hL hb (refinedS hL hb (Submodule.Quotient.mk f)) = c • Submodule.Quotient.mk g :=
  FurtherTheory.RefinedSMatrix.exists_sq_eq_smul hL hb

/-- **`S T⁻¹ S` is a multiple of `T S T`**, the relation of `SL(2, ℤ)`. -/
theorem refinedS_braid (hL : IsRefinedLevel n k β r v) (hb : IsTorusBasis k r v B P b)
    (hr : r ^ ((k + β * (n + 1)) * (k + β)) = 1) {S T : (Module.End ℂ (TorusSpace n r v))ˣ}
    (hS : S.val = refinedS hL hb) (hT : T.val = refinedT hL hb) :
    ∃ c : ℂ, c ≠ 0 ∧ (S * T⁻¹ * S).val = c • (T * S * T).val :=
  FurtherTheory.RefinedSMatrix.exists_braid_eq_smul hL hb hr hS hT

/-- Every level has a basis of Macdonald polynomials. -/
theorem exists_isTorusBasis_all (h : IsRefinedLevel n k β r v) :
    ∃ (B : Finset YoungDiagram) (P : B → Laurent ℂ n)
      (b : Module.Basis B ℂ (TorusSpace n r v)), IsTorusBasis k r v B P b :=
  exists_isTorusBasis h

/-- **For `β = 1` the labels are the diagrams inscribed in the `k × N` rectangle.** -/
theorem mem_torusBasis_iff (h : IsRefinedLevel n k 1 r v) (hb : IsTorusBasis k r v B P b)
    (μ : YoungDiagram) : μ ∈ B ↔ μ.colLen 0 ≤ n + 1 ∧ μ.rowLen 0 ≤ k :=
  (hb.mem_iff h μ).trans (by omega)

/-- **Without their full columns the labels are those of `SU(N)` at level `k`**, for every `β`: the
diagrams `ν` with less than `N` rows and at most `k` columns.  Each of them comes with the numbers
`c < k + β - ν_1` of full columns. -/
theorem mem_torusBasis_iff_columns (h : IsRefinedLevel n k β r v) (hb : IsTorusBasis k r v B P b)
    {μ ν : YoungDiagram} {c : ℕ} (hμ : μ.colLen 0 ≤ n + 1) (hν : ν.colLen 0 ≤ n)
    (hc : ∀ i ≤ n, μ.rowLen i = ν.rowLen i + c) :
    μ ∈ B ↔ ν.rowLen 0 ≤ k ∧ ν.rowLen 0 + c < k + β := by
  have h0 : ν.rowLen n = 0 := by
    by_contra h0
    exact hν.not_gt (ν.mem_iff_lt_colLen.1 (ν.mem_iff_lt_rowLen.2 (Nat.pos_of_ne_zero h0)))
  rw [hb.mem_iff h, hc 0 (Nat.zero_le n), hc n le_rfl, h0]
  omega

/-- For `β = 1` the partitions in the `k × N` rectangle index a basis. -/
theorem isTorusBasis_rectangle (h : IsRefinedLevel n k 1 r v) :
    ∃ (B : Finset YoungDiagram) (P : B → Laurent ℂ n)
      (b : Module.Basis B ℂ (TorusSpace n r v)), IsTorusBasis k r v B P b ∧
        ∀ μ, μ ∈ B ↔ μ.colLen 0 ≤ n + 1 ∧ μ.rowLen 0 ≤ k := by
  obtain ⟨B, P, b, hb⟩ := exists_isTorusBasis h
  exact ⟨B, P, b, hb, mem_torusBasis_iff h hb⟩

/-- A set of labels that indexes some basis of the space is all of them. -/
theorem mem_iff_of_basis (h : IsRefinedLevel n k β r v) {B : Finset YoungDiagram}
    (b : Module.Basis B ℂ (TorusSpace n r v))
    (hB : ∀ μ ∈ B, μ.colLen 0 ≤ n + 1 ∧ μ.rowLen 0 ≤ μ.rowLen n + k ∧ μ.rowLen 0 < k + β)
    (μ : YoungDiagram) :
    μ ∈ B ↔ μ.colLen 0 ≤ n + 1 ∧ μ.rowLen 0 ≤ μ.rowLen n + k ∧ μ.rowLen 0 < k + β := by
  obtain ⟨B', P', b', hb'⟩ := exists_isTorusBasis h
  have hcard : B'.card = B.card := by
    rw [← Fintype.card_coe B', ← Module.finrank_eq_card_basis b', Module.finrank_eq_card_basis b,
      Fintype.card_coe]
  rw [← hb'.mem_iff h, Finset.eq_of_subset_of_card_le
    (fun ν hν => (hb'.mem_iff h ν).2 (hB ν hν)) hcard.le]

/-- **For `β ≥ 2` the `k × N` rectangle has too few diagrams**: no basis of the space is indexed by
them. -/
theorem isEmpty_basis_rectangle (h : IsRefinedLevel n k β r v) (hβ : 2 ≤ β)
    {B : Finset YoungDiagram} (hB : ∀ μ, μ ∈ B ↔ μ.colLen 0 ≤ n + 1 ∧ μ.rowLen 0 ≤ k) :
    IsEmpty (Module.Basis B ℂ (TorusSpace n r v)) := by
  refine ⟨fun b => ?_⟩
  have hanti : Antitone fun j : ℕ => if j = 0 then k + 1 else 1 := fun a b hab => by
    dsimp only
    split_ifs <;> omega
  obtain ⟨μ, hμ⟩ : ∃ μ : YoungDiagram, ∀ j, μ.rowLen j =
      if j < n + 1 then if j = 0 then k + 1 else 1 else 0 :=
    ⟨_, YoungDiagram.rowLen_ofRows (n + 1) _ hanti⟩
  have h0 : μ.rowLen 0 = k + 1 := by simp [hμ]
  have hn : μ.rowLen 0 ≤ μ.rowLen n + k := by
    rw [h0, hμ, if_pos (Nat.lt_succ_self n)]
    split_ifs <;> omega
  have := ((hB μ).1 ((mem_iff_of_basis h b (fun ν hν => ⟨((hB ν).1 hν).1, by
    have := ((hB ν).1 hν).2
    omega⟩) μ).2 ⟨colLen_le_of_rowLen_eq_zero (by rw [hμ, if_neg (lt_irrefl _)]), hn, by omega⟩)).2
  omega

/-- **The expectation is that of the double affine Hecke algebra**: for every word of the torus
knot it is the evaluation of the image of `P_μ(X)`. -/
theorem vacuumExpectation_eq_evaluation {h : IsRefinedLevel n k β r v}
    {hb : IsTorusBasis k r v B P b} {μ : YoungDiagram} (hgap : μ.rowLen 0 ≤ μ.rowLen n + k)
    {m l : ℤ} {W : Module.End ℂ (TorusSpace n r v)} (hW : IsKnotOperator h hb μ m l W)
    {Q : Laurent ℂ n} (hQ : IsMacdonaldSpecialization r v μ Q) {g : FreeGroup (Fin 2)}
    (hg : IsTorusKnotWord m l g) :
    vacuumExpectation hW = evaluation n (r ^ 2) v (tauWord n r v g (ofLaurent Q)) := by
  have : NeZero (k + β * (n + 1)) := ⟨by have := h.level_pos; omega⟩
  have hroot := root_compatible_of_isKnotOperator hW
  obtain ⟨S, T, w, Q', A, hS, hT, hm, hl, hQ', hA, rfl⟩ := (isKnotOperator_iff h hroot hb).1 hW
  obtain rfl := isMacdonaldSpecialization_unique hQ hQ'
  obtain ⟨R, V, G, hR, hV, hG, hQG⟩ := id hQ
  obtain ⟨S', T', hS', hT', hact, hrow⟩ := exists_refined_operators hb h hroot
  obtain rfl : S' = S := Units.ext (hS'.trans hS.symm)
  obtain rfl : T' = T := Units.ext (hT'.trans hT.symm)
  obtain ⟨-, A', hA', hval⟩ := refined_word_value h hb hS hact hrow hR hV hG hQ hG.length_le hgap
  obtain rfl := actsOnTorusSpace_unique hA hA'
  rw [vacuumExpectation, (hval w).2.unique (isRationalValue_evaluation_tauWord
    (hR ▸ MvPolynomial.isRationalValue_X ![(r : ℂ), (v : ℂ)] 0)
    (hV ▸ MvPolynomial.isRationalValue_X ![(r : ℂ), (v : ℂ)] 1) hQG _)]
  exact FurtherTheory.TorusWordValue.evaluation_word_eq (c := r) (by rw [mul_one, sq])
    (hQ.isPointEigenvector h hG.length_le hgap).1 (Or.inl ⟨hm, hl⟩) hg

/-- In the colour of one box the expectation is the DAHA-Jones polynomial at the parameters of the
level, times `P_(1)(t^ρ)`. -/
theorem isJonesPolynomial_vacuumExpectation {h : IsRefinedLevel n k β r v}
    {hb : IsTorusBasis k r v B P b} {m l : ℤ} {W : Module.End ℂ (TorusSpace n r v)}
    (hW : IsKnotOperator h hb box m l W) :
    evalRho v (variableSum ℂ n) ≠ 0 ∧
      IsJonesPolynomial n r v m l box (vacuumExpectation hW / evalRho v (variableSum ℂ n)) := by
  have : NeZero (k + β * (n + 1)) := ⟨by have := h.level_pos; omega⟩
  have hQ := isMacdonaldSpecialization_box (n := n) r v
  have hgap : box.rowLen 0 ≤ box.rowLen n + k := by
    rw [box_rowLen, if_pos rfl]
    exact h.level_pos.trans_le (Nat.le_add_left k _)
  have hn : box.colLen 0 ≤ n + 1 := colLen_le_of_rowLen_eq_zero (by simp [box_rowLen])
  have hne := (hQ.isPointEigenvector h hn hgap).2.1
  exact ⟨hne, JonesPolynomialSanity.isJonesPolynomial_iff_forall_word.2
    ⟨isCoprime_of_isKnotOperator hW, _, (isMacdonald_box_iff _ _ _).2 rfl, hne, fun g hg => by
      rw [vacuumExpectation_eq_evaluation hgap hW hQ hg]⟩⟩

/-- **The trefoil of one box has at every level the expectation of Aganagic and Shakirov**, their
polynomial times `P_(1)(t^ρ)`. -/
theorem vacuumExpectation_trefoil {h : IsRefinedLevel n k β r v} {hb : IsTorusBasis k r v B P b}
    {W : Module.End ℂ (TorusSpace n r v)} (hW : IsKnotOperator h hb box 2 3 W) :
    let q := (r : ℂ) ^ 2
    let t := (v : ℂ) ^ 2
    let N : ℤ := n + 1
    vacuumExpectation hW = (q ^ (-3 : ℤ) * t ^ (2 - 2 * N) + q ^ (-2 : ℤ) * t ^ (3 - 2 * N) -
      q ^ (-2 : ℤ) * t ^ (2 - N)) * evalRho v (variableSum ℂ n) := by
  intro q t N
  have hq0 : q ≠ 0 := pow_ne_zero 2 r.ne_zero
  have ht0 : t ≠ 0 := pow_ne_zero 2 v.ne_zero
  have hv : t ^ (n + 1) ≠ 1 := by
    have ht : t = q ^ β := by
      simp only [t, q, h.root_eq, Units.val_pow_eq_pow_val, ← pow_mul, mul_comm β]
    rw [ht, ← pow_mul]
    exact h.primitive.pow_ne_one_of_pos_of_lt (mul_ne_zero h.beta_pos.ne' n.succ_ne_zero)
      (Nat.lt_add_of_pos_left h.level_pos)
  obtain ⟨hne, hJ⟩ := isJonesPolynomial_vacuumExpectation hW
  have e := (JonesPolynomialSanity.isJonesPolynomial_trefoil_iff hv (by decide)).1
    (JonesPolynomialSanity.isJonesPolynomial_symmetries.2.2 hJ)
  have e1 : ((r ^ (-6 : ℤ) * v ^ (-(4 * n : ℤ)) : ℂˣ) : ℂ) = q ^ (-3 : ℤ) * t ^ (-(2 * n : ℤ)) := by
    have h2 : ∀ (u : ℂ) (a : ℤ), (u ^ 2) ^ a = u ^ (2 * a) := fun u a => by
      rw [zpow_mul, zpow_ofNat]
    rw [Units.val_mul, Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val, h2, h2]
    congr 2
    ring
  rw [div_eq_iff hne, e1] at e
  rw [e, show (-2 : ℤ) = -3 + 1 by norm_num, zpow_add_one₀ hq0,
    show 2 - 2 * N = -(2 * n : ℤ) by ring, show 3 - 2 * N = -(2 * n : ℤ) + 1 by ring,
    show 2 - N = -(2 * n : ℤ) + (n + 1 : ℕ) by push_cast; ring, zpow_add_one₀ ht0,
    zpow_add₀ ht0, zpow_natCast]
  ring

end Vacuum

section FiveClasses

open FurtherTheory.FiveClasses

variable {r v : ℂˣ} {B : Finset YoungDiagram} {P : B → Laurent ℂ 1}
  {b : Module.Basis B ℂ (TorusSpace 1 r v)}

/-- For `(N, k, β) = (2, 1, 2)` the partitions `∅`, `(1)`, `(1, 1)`, `(2, 1)`, `(2, 2)` index a
basis; its polynomials are `1`, `X_1 + X_2` and their products with powers of `X_1 X_2`. -/
theorem exists_isTorusBasis_five (h : IsRefinedLevel 1 1 2 r v) :
    ∃ b : Module.Basis (Finset.univ.map labels : Finset YoungDiagram) ℂ (TorusSpace 1 r v),
      IsTorusBasis 1 r v _ torusPoly b := by
  obtain rfl : v = r ^ 2 := h.root_eq
  obtain ⟨b, -, h4, h5⟩ := exists_torusBasis (IsPrimitiveRoot.coe_units_iff.1
    (by simpa using h.primitive))
  exact ⟨b, ⟨2, h, mem_labels_iff⟩, h4, h5⟩

/-- For `(N, k, β) = (2, 1, 2)` a basis has `5` elements; the rectangle has only `3` partitions. -/
theorem card_torusBasis (h : IsRefinedLevel 1 1 2 r v) (hb : IsTorusBasis 1 r v B P b) :
    B.card = 5 := by
  obtain ⟨b', hb'⟩ := exists_isTorusBasis_five h
  rw [(refinedS_refinedT_basis h hb hb').1, Finset.card_map]
  rfl

/-- For `(N, k, β) = (2, 1, 2)` the norms of the five polynomials are the squares of their
values. -/
theorem macdonaldNormRatio_label {r : ℂˣ} (hr : IsPrimitiveRoot (r ^ 2) 5) (i : Fin 5) :
    macdonaldNormRatio 1 2 (r ^ 2) (label i) = weight r i ^ 2 :=
  norm_product hr i

/-- **`S` and `T` for `(N, k, β) = (2, 1, 2)`**: on the powers of `x = X_1 X_2` they are the Fourier
matrix `S x^i = ∑ q^(2 i j) x^j` and the Gaussian `T x^i = q^(i²) x^i` of `ℤ/5`. -/
theorem refinedST_beta_two (h : IsRefinedLevel 1 1 2 r v) (hb : IsTorusBasis 1 r v B P b)
    {x : symmetricLaurent ℂ 1} (hx : (x : Laurent ℂ 1) = mon ![1, 1]) (i : ℕ) :
    refinedS h hb (Submodule.Quotient.mk (x ^ i)) =
        ∑ j ∈ Finset.range 5, ((r : ℂ) ^ 2) ^ (2 * i * j) • Submodule.Quotient.mk (x ^ j) ∧
      (r ^ 15 = 1 → (refinedT h hb) (Submodule.Quotient.mk (x ^ i)) =
        ((r : ℂ) ^ 2) ^ i ^ 2 • Submodule.Quotient.mk (x ^ i)) := by
  obtain rfl : v = r ^ 2 := h.root_eq
  have hr : IsPrimitiveRoot (r ^ 2) 5 :=
    IsPrimitiveRoot.coe_units_iff.1 (by simpa using h.primitive)
  obtain ⟨b', h0, h4, h5⟩ := exists_torusBasis hr
  have hb' : IsTorusBasis 1 r (r ^ 2) _ torusPoly b' := ⟨⟨2, h, mem_labels_iff⟩, h4, h5⟩
  have hxv : ∀ l m, evalSpectrum 1 (r ^ 2) ((r ^ 2) ^ 2) (label l)
      (degreeScale ((r ^ 2) ^ 1)⁻¹ ((x ^ m : symmetricLaurent ℂ 1) : Laurent ℂ 1)) =
        ((r : ℂ) ^ 2) ^ (2 * m * index l) := fun l m => by
    have := evalSpectrum_poly hr l 2
    rw [poly_eq] at this
    rw [SubmonoidClass.coe_pow, hx, map_pow, map_pow]
    exact (congrArg (· ^ m) this).trans (by
      rw [show weight r 2 = 1 from rfl, show index 2 = 1 from rfl, one_mul, mul_one, ← pow_mul,
        mul_right_comm])
  have hcls : ∀ l, (Submodule.Quotient.mk (sym l) : TorusSpace 1 r (r ^ 2)) =
      weight r l • Submodule.Quotient.mk (x ^ index l) := fun l => by
    rw [← Submodule.Quotient.mk_smul]
    refine mk_eq_of_evalSpectrum_eq h hb' fun μ => ?_
    obtain ⟨i, rfl⟩ := numbering.surjective μ
    rw [(numbering_apply i).1, SetLike.val_smul, map_smul, map_smul, hxv]
    rw [mul_right_comm]
    exact evalSpectrum_poly hr i l
  have hw := weight_ne_zero hr
  constructor
  · rw [(refinedS_refinedT_basis h hb hb').2.1, refinedS_mk, ← numbering.sum_comp]
    simp only [(numbering_apply _).1, (numbering_apply _).2, h0, hxv, hcls,
      macdonaldNormRatio_label hr, evalRho_poly hr]
    have key : ∀ l (c : ℂ) (z : TorusSpace 1 r (r ^ 2)),
        (c * weight r l / weight r l ^ 2) • weight r l • z = c • z := fun l c z => by
      have := hw l
      rw [smul_smul]
      congr 1
      field_simp
    simp only [key, Fin.sum_univ_five, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    simp only [index, Matrix.cons_val]
    abel
  · intro hroot
    have hq : ((r : ℂ) ^ 2) ^ 5 = 1 := by rw [← pow_mul, root_pow_ten hr]
    have h5 : (r : ℂ) ^ 5 = 1 := by
      have h10 := root_pow_ten hr
      have h15 := congrArg Units.val hroot
      rw [Units.val_pow_eq_pow_val, Units.val_one] at h15
      linear_combination h15 - (r : ℂ) ^ 5 * h10
    obtain ⟨l, hl⟩ : ∃ l, i % 5 = index l :=
      (by decide : ∀ m < 5, ∃ l, m = index l) _ (Nat.mod_lt i (by norm_num))
    have hxi : (Submodule.Quotient.mk (x ^ i) : TorusSpace 1 r (r ^ 2)) =
        Submodule.Quotient.mk (x ^ index l) := by
      refine mk_eq_of_evalSpectrum_eq h hb' fun μ => ?_
      obtain ⟨j, rfl⟩ := numbering.surjective μ
      rw [(numbering_apply j).1, hxv, hxv, ← hl, mul_right_comm, pow_mul _ _ i, mul_right_comm,
        pow_mul _ _ (i % 5)]
      exact pow_eq_pow_mod i (by rw [← pow_mul, mul_comm, pow_mul, hq, one_pow])
    have hqi : ((r : ℂ) ^ 2) ^ i ^ 2 = refinedEigenvalue 1 r (r ^ 2) (label l) := by
      rw [pow_eq_pow_mod _ hq, Nat.pow_mod, hl, ← pow_eq_pow_mod _ hq]
      obtain ⟨e0, e1⟩ := label_rowLen l
      simp [refinedEigenvalue, Fin.sum_univ_two, e0, e1]
      clear hl hxi e0 e1 hcls hw hxv h0
      fin_cases l <;> simp [index, zpow_ofNat] <;> grind
    have e : (refinedT h hb') (b' (numbering l)) =
        (refinedEigenvalue 1 r (r ^ 2) (label l) : ℂ) • b' (numbering l) := by
      rw [refinedT, Module.Basis.constr_basis]
      rfl
    rw [h0, hcls, map_smul, smul_comm] at e
    rw [(refinedS_refinedT_basis h hb hb').2.2, hxi, hqi]
    exact smul_right_injective _ (hw l) e

end FiveClasses

section LevelOne

open LevelOne

/-- `N = 2`, `k = β = 1` at a primitive cube root of unity. -/
theorem root₃_level : IsRefinedLevel 1 1 1 root₃ root₃ := by
  have h := isRefinedLevel_of_odd (n := 1) Nat.one_pos Nat.one_pos (k := 1) (β := 1)
    (r := root₃) root₃_spec.2.2 ⟨1, rfl⟩
  rwa [pow_one] at h

/-- The cube root of unity is compatible. -/
theorem root₃_root : root₃ ^ ((1 + 1 * (1 + 1)) * (1 + 1)) = 1 := by
  refine Units.ext ?_
  obtain ⟨h3, -, -⟩ := root₃_spec
  rw [Units.val_pow_eq_pow_val, pow_mul, Units.val_one]
  norm_num [h3]

/-- The space of the torus for `N = 2`, `k = β = 1` has dimension `3`. -/
theorem torusSpace_level_one : Module.finrank ℂ (TorusSpace 1 root₃ root₃) = 3 := by
  simpa using Module.finrank_eq_card_basis classBasis

/-- The classes of `1`, `X_1 + X_2`, `X_1 X_2` are a basis of Macdonald polynomials. -/
theorem isTorusBasis_level_one :
    IsTorusBasis 1 root₃ root₃ _ (indexedPoly levelPartition) (indexedBasis levelPartition) := by
  refine ⟨⟨1, root₃_level,
    mem_iff_of_basis root₃_level (indexedBasis levelPartition) fun μ hμ => ?_⟩,
    fun μ => ?_, fun μ => ?_⟩
  · obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hμ
    refine ⟨(levelPartition_spec i).1, (levelPartition_spec i).2.1, ?_⟩
    rw [levelPartition_apply]
    fin_cases i <;> simp [rowLen_bot, box_rowLen, twoRows_rowLen]
  all_goals obtain ⟨i, rfl⟩ := (numbering levelPartition).surjective μ
  · rw [(indexedBasis_apply levelPartition i).2]
    exact (levelPartition_spec i).2.2
  · exact ⟨poly i, (indexedBasis_apply levelPartition i).2.symm,
      (indexedBasis_apply levelPartition i).1⟩

/-- A level with a basis of Macdonald polynomials exists. -/
theorem exists_isTorusBasis_level_one :
    ∃ (r v : ℂˣ) (B : Finset YoungDiagram) (P : B → Laurent ℂ 1)
      (b : Module.Basis B ℂ (TorusSpace 1 r v)),
      IsRefinedLevel 1 1 1 r v ∧ IsTorusBasis 1 r v B P b :=
  ⟨_, _, _, _, _, root₃_level, isTorusBasis_level_one⟩

/-- The same partitions are no basis at another level. -/
theorem not_isTorusBasis_level {k : ℕ} (hk : k ≠ 1) :
    ¬ IsTorusBasis k root₃ root₃ _ (indexedPoly levelPartition) (indexedBasis levelPartition) := by
  intro h
  obtain ⟨β, hL, -⟩ := h.exists_mem_iff
  have := hL.primitive.unique root₃_level.primitive
  have := hL.level_pos
  have := hL.beta_pos
  omega

/-- The operator `S` at level one, in the basis. -/
def levelS : Module.End ℂ (TorusSpace 1 root₃ root₃) :=
  refinedS root₃_level isTorusBasis_level_one

/-- `S` is the matrix `(1, -1, 1; -1, r, -r²; 1, -r², r)`. -/
theorem refinedS_level_one (i : Fin 3) :
    levelS (cls i) = ∑ j, (![![(1 : ℂ), -1, 1], ![-1, (root₃ : ℂ), -((root₃ : ℂ) ^ 2)],
        ![1, -((root₃ : ℂ) ^ 2), (root₃ : ℂ)]] i j) • cls j := by
  obtain ⟨h3, hs, -⟩ := root₃_spec
  have hnorm : ∀ j, macdonaldNormRatio 1 1 (root₃ ^ 2) (levelPartition j) = (1 : ℂ) := fun j => by
    refine macdonaldNormRatio_schur _ _ fun i i' hii => ?_
    obtain ⟨rfl, rfl⟩ : i = 0 ∧ i' = 1 := by
      fin_cases i <;> fin_cases i' <;> simp_all
    simp only [Ne, zpow_q_eq_one_iff root₃_level]
    rw [levelPartition_apply]
    fin_cases j <;> simp [rowLen_bot, box_rowLen, twoRows_rowLen]
  have hr : (root₃ : ℂ) ≠ 0 := root₃.ne_zero
  rw [← (indexedBasis_apply levelPartition i).1, levelS, refinedS, Module.Basis.constr_basis,
    ← (numbering levelPartition).sum_comp]
  simp only [refinedEntry]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [(indexedBasis_apply levelPartition i).2, (indexedBasis_apply levelPartition j).2,
    (indexedBasis_apply levelPartition j).1,
    numbering_apply, hnorm, div_one, levelPartition_apply]
  congr 1
  fin_cases i <;> fin_cases j <;>
    simp [poly, boxPoly, colPoly, evalSpectrum_centred_two, evalRho_values, rowLen_bot, box_rowLen,
      twoRows_rowLen, zpow_ofNat] <;>
    field_simp <;> grind

/-- The square of `S` is `3` on the vacuum and exchanges the other two up to `-3`. -/
theorem refinedS_sq :
    levelS (levelS (cls 0)) = (3 : ℂ) • cls 0 ∧ levelS (levelS (cls 1)) = (-3 : ℂ) • cls 2 ∧
      levelS (levelS (cls 2)) = (-3 : ℂ) • cls 1 := by
  obtain ⟨h3, hs, -⟩ := root₃_spec
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [refinedS_level_one, Fin.sum_univ_three, map_add, map_smul, smul_add, smul_smul] <;>
    match_scalars <;> grind

/-- The multiplication by `X_1 + X_2` on the classes. -/
theorem box_mul_cls {E : Module.End ℂ (TorusSpace 1 root₃ root₃)}
    (hE : ActsOnTorusSpace (scaledOfLaurent (mon ![1, 0] + mon ![0, 1])) E) :
    E (cls 0) = cls 1 ∧ E (cls 1) = cls 2 ∧ E (cls 2) = -cls 0 := by
  have key : ∀ i, E (cls i) = Submodule.Quotient.mk (boxPoly * poly i) := fun i => by
    obtain ⟨g, hg, hA⟩ := hE (poly i)
    rw [polynomialRep_ofLaurent] at hg
    rw [cls, hA, show g = boxPoly * poly i from Subtype.ext hg]
  obtain ⟨hsq, hrel⟩ := relations_mem_kernel
  refine ⟨(key 0).trans (congrArg _ (mul_one boxPoly)), (key 1).trans ?_, (key 2).trans ?_⟩
  · refine (Submodule.Quotient.eq _).2 ?_
    convert hsq using 1
    refine Subtype.ext ?_
    show (mon ![1, 0] + mon ![0, 1] : Laurent ℂ 1) * (mon ![1, 0] + mon ![0, 1]) - mon ![1, 1] =
      mon ![2, 0] + mon ![0, 2] + (1 : ℂ) • mon ![1, 1]
    rw [mul_add, (sum_mul 1 0).1, (sum_mul 0 1).1]
    norm_num
    abel
  · rw [cls, ← Submodule.Quotient.mk_neg]
    refine (Submodule.Quotient.eq _).2 ?_
    convert hrel using 1
    simp [poly, mul_comm]

/-- `S` carries the multiplication by `X_1 + X_2` to the action of its image under `σ`. -/
theorem refinedS_intertwines {E D : Module.End ℂ (TorusSpace 1 root₃ root₃)}
    (hE : ActsOnTorusSpace (scaledOfLaurent (mon ![1, 0] + mon ![0, 1])) E)
    (hD : ActsOnTorusSpace (tauWord 1 root₃ root₃
      (FreeGroup.of 0 * (FreeGroup.of 1)⁻¹ * FreeGroup.of 0)
        (scaledOfLaurent (mon ![1, 0] + mon ![0, 1]))) D) :
    levelS * E = D * levelS := by
  obtain ⟨h3, hs, -⟩ := root₃_spec
  obtain ⟨e0, e1, e2⟩ := box_mul_cls hE
  obtain ⟨⟨a0, -⟩, ⟨a1, -⟩, a2, -⟩ := yOperator_values
  have key : ∀ i (c : ℂ), yOperator (mon ![1, 0] + mon ![0, 1]) (poly i) =
      c • (poly i : Laurent ℂ 1) → D (cls i) = c • cls i := fun i c hc => by
    obtain ⟨g, hg, hA⟩ := hD (poly i)
    rw [cls, hA, ← Submodule.Quotient.mk_smul]
    congr 1
    refine Subtype.ext (hg.trans (Eq.trans ?_ hc))
    exact LinearMap.congr_fun (congrArg (polynomialRep 1 (root₃ ^ 2) root₃)
      (scalarTauWord_sigma_ofLaurent (c := root₃) (q := root₃ ^ 2) (e := (1 : ℂˣ)) (v := root₃)
        (show root₃ * root₃ * 1 = root₃ ^ 2 by rw [mul_one, pow_two]) _)) _
  have d0 := key 0 _ a0
  have d1 := key 1 _ a1
  have d2 := key 2 _ a2
  refine classBasis.ext fun i => ?_
  rw [show classBasis i = cls i from Module.Basis.mk_apply _ _ i]
  fin_cases i <;>
    simp [Module.End.mul_apply, e0, e1, e2, refinedS_level_one, Fin.sum_univ_three, map_add,
      map_smul, d0, d1, d2, smul_smul] <;>
    match_scalars <;> grind

/-- At level one and for one box the unknot has the expectation `P_(1)(t^ρ) = -1`, and `T(1, 1)` has
`-r`. -/
theorem exists_vacuumExpectation_level_one :
    ∃ (W W' : Module.End ℂ (TorusSpace 1 root₃ root₃))
      (hW : IsKnotOperator root₃_level isTorusBasis_level_one box 1 0 W)
      (hW' : IsKnotOperator root₃_level isTorusBasis_level_one box 1 1 W'),
      vacuumExpectation hW = -1 ∧ vacuumExpectation hW' = -root₃ := by
  have hμ : box.colLen 0 ≤ 2 := colLen_le_of_rowLen_eq_zero (by simp [box_rowLen])
  have hgap : box.rowLen 0 ≤ box.rowLen 1 + 1 := by simp [box_rowLen]
  obtain ⟨E, hE⟩ := root₃_level.exists_pointEigenvectors
  obtain ⟨A, hA⟩ := exists_actsOnTorusSpace root₃_level.beta_pos root₃_level.lt_order
    root₃_level.isPrimitiveRoot_sq root₃_level.sq_root hE
    (ofLaurent_mem_finiteHeckeCentralizer (mem_symmetricLaurent.2 simpleSwap_variableSum))
  obtain ⟨-, T, -, hT, -, -⟩ :=
    exists_refined_operators isTorusBasis_level_one root₃_level root₃_root
  obtain ⟨hW, e⟩ := vacuumExpectation_unknot root₃_level root₃_root isTorusBasis_level_one
    (isMacdonaldSpecialization_box _ _) hA
  obtain ⟨hW', e'⟩ := vacuumExpectation_framing root₃_level root₃_root isTorusBasis_level_one hμ
    hgap (isMacdonaldSpecialization_box _ _) hA hT
  obtain ⟨h3, hs, -⟩ := root₃_spec
  have hs : evalRho root₃ (variableSum ℂ 1) = -1 := by
    rw [FurtherTheory.OneBoxMacdonald.evalRho_variableSum]
    simp [Finset.sum_range_succ]
    field_simp
    grind
  refine ⟨_, _, hW, hW', e.trans hs, e'.trans ?_⟩
  rw [hs, refinedEigenvalue_box]
  simp
  field_simp
  grind

/-- The operator `T` at level one. -/
def levelT : Module.End ℂ (TorusSpace 1 root₃ root₃) :=
  refinedT root₃_level isTorusBasis_level_one

/-- `T` is `1`, `r²`, `r²` on the three classes. -/
theorem refinedT_level_one :
    levelT (cls 0) = cls 0 ∧
      levelT (cls 1) = ((root₃ : ℂ) ^ 2) • cls 1 ∧
      levelT (cls 2) = ((root₃ : ℂ) ^ 2) • cls 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [levelT]
  · rw [← (indexedBasis_apply levelPartition 0).1]
    exact (refinedT_values _ _ _).1 rfl
  · rw [← (indexedBasis_apply levelPartition 1).1, (refinedT_values _ _ _).2 rfl, pow_one,
      pow_two]
  · rw [← (indexedBasis_apply levelPartition 2).1, refinedT_apply]
    congr 1
    simp [numbering_apply, levelPartition_apply, Fin.sum_univ_two, twoRows_rowLen, zpow_ofNat]

/-- `S` and `T` at level one are invertible. -/
theorem refinedST_isUnit :
    IsUnit levelS ∧ IsUnit (levelT) := by
  obtain ⟨h3, -, -⟩ := root₃_spec
  obtain ⟨s0, s1, s2⟩ := refinedS_sq
  obtain ⟨t0, t1, t2⟩ := refinedT_level_one
  have hmk : ∀ i, classBasis i = cls i := fun i => Module.Basis.mk_apply _ _ i
  have hS : levelS ^ 4 = (9 : ℂ) • 1 := classBasis.ext fun i => by
    rw [hmk]
    fin_cases i <;> simp [pow_succ, Module.End.mul_apply, s0, s1, s2, smul_smul] <;> norm_num
  have hT : levelT ^ 3 = 1 := classBasis.ext fun i => by
    rw [hmk]
    fin_cases i <;> simp [pow_succ, Module.End.mul_apply, t0, t1, t2, smul_smul] <;>
      (match_scalars; grind)
  refine ⟨⟨⟨levelS, (9 : ℂ)⁻¹ • levelS ^ 3, ?_, ?_⟩, rfl⟩,
    IsUnit.of_pow_eq_one hT (by norm_num)⟩
  · rw [mul_smul_comm, ← pow_succ', hS, smul_smul, inv_mul_cancel₀ (by norm_num), one_smul]
  · rw [smul_mul_assoc, ← pow_succ, hS, smul_smul, inv_mul_cancel₀ (by norm_num), one_smul]

/-- The images of the classes under `S T⁻¹ = S T²` at level one. -/
theorem levelS_levelT_sq_cls :
    (levelS * levelT ^ 2) (cls 0) = cls 0 - cls 1 + cls 2 ∧
      (levelS * levelT ^ 2) (cls 1) =
        -(root₃ : ℂ) • cls 0 + (root₃ : ℂ) ^ 2 • cls 1 - cls 2 ∧
      (levelS * levelT ^ 2) (cls 2) =
        (root₃ : ℂ) • cls 0 - cls 1 + (root₃ : ℂ) ^ 2 • cls 2 := by
  obtain ⟨h3, hs, -⟩ := root₃_spec
  obtain ⟨t0, t1, t2⟩ := refinedT_level_one
  have hr4 : (root₃ : ℂ) ^ 2 * (root₃ : ℂ) ^ 2 = root₃ := by grind
  simp only [pow_two levelT, Module.End.mul_apply, t0, t1, t2, map_smul, smul_smul, hr4]
  refine ⟨?_, ?_, ?_⟩ <;> rw [refinedS_level_one, Fin.sum_univ_three] <;> simp <;>
    match_scalars <;> grind

/-- At level one `S` and `T⁻¹ = T²` satisfy the relations of `SL(2, ℤ)` up to scalars: `S⁴ = 9` and
`(S T⁻¹)³ = (r - r²) S²`. -/
theorem refinedST_relations :
    levelS ^ 4 = (9 : ℂ) • 1 ∧
      (levelS * levelT ^ 2) ^ 3 = ((root₃ : ℂ) - (root₃ : ℂ) ^ 2) • levelS ^ 2 := by
  obtain ⟨h3, hs, -⟩ := root₃_spec
  obtain ⟨s0, s1, s2⟩ := refinedS_sq
  obtain ⟨a0, a1, a2⟩ := levelS_levelT_sq_cls
  generalize levelS * levelT ^ 2 = A at a0 a1 a2 ⊢
  refine ⟨classBasis.ext fun i => ?_, classBasis.ext fun i => ?_⟩ <;>
    rw [show classBasis i = cls i from Module.Basis.mk_apply _ _ i]
  · fin_cases i <;> simp [pow_succ, Module.End.mul_apply, s0, s1, s2, smul_smul] <;> norm_num
  · rw [pow_three, pow_two levelS]
    fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, LinearMap.smul_apply,
        Module.End.mul_apply, s0, s1, s2, a0, a1, a2, map_add, map_sub, map_smul] <;>
      match_scalars <;> grind

/-- Read literally, with this library's conventions, the exponents of Gorsky and Neguț, `∑ μ_i (μ_i - 1) / 2` of `q` and `∑ (i - 1) μ_i` of
`t`, do not give the action of `τ₋` or its inverse, nor does `T⁻¹`: at level one this fails for the
multiplication by `X_1 + X_2`. -/
theorem not_printed_T {T : (Module.End ℂ (TorusSpace 1 root₃ root₃))ˣ}
    (hT : ∀ i, T.val (cls i) =
      ((root₃ ^ (∑ j : Fin 2,
          ((levelPartition i).rowLen j : ℤ) * ((levelPartition i).rowLen j - 1)) *
        root₃ ^ (2 * ∑ j : Fin 2, (j : ℤ) * (levelPartition i).rowLen j) : ℂˣ) : ℂ) • cls i)
    {E D : Module.End ℂ (TorusSpace 1 root₃ root₃)}
    (hE : ActsOnTorusSpace (scaledOfLaurent (mon ![1, 0] + mon ![0, 1])) E)
    {w : FreeGroup (Fin 2)} (hw : w = FreeGroup.of 1 ∨ w = (FreeGroup.of 1)⁻¹)
    (hD : ActsOnTorusSpace
      (tauWord 1 root₃ root₃ w (scaledOfLaurent (mon ![1, 0] + mon ![0, 1]))) D) :
    T.val * E * (T⁻¹).val ≠ D ∧ (T⁻¹).val * E * T.val ≠ D := by
  obtain ⟨h3, -, hp⟩ := root₃_spec
  obtain ⟨S, T₀, -, hT₀, hact, -⟩ :=
    exists_refined_operators isTorusBasis_level_one root₃_level root₃_root
  have hmem : scaledOfLaurent (mon ![1, 0] + mon ![0, 1]) ∈ finiteHeckeCentralizer 1 root₃ root₃ :=
    ofLaurent_mem_finiteHeckeCentralizer boxPoly.2
  obtain ⟨t0, t1, -⟩ := refinedT_level_one
  rw [show levelT = T₀.val from hT₀.symm] at t0 t1
  have hE0 := (box_mul_cls hE).1
  have hinv : ∀ (U : (Module.End ℂ (TorusSpace 1 root₃ root₃))ˣ) x y, U.val x = y →
      (U⁻¹).val y = x := fun U x y h => by
    rw [← h, ← Module.End.mul_apply, Units.inv_mul, Module.End.one_apply]
  have h0 : ∀ j, (⊥ : YoungDiagram).rowLen j = 0 := fun j => by
    by_contra h
    exact YoungDiagram.notMem_bot (j, 0) (YoungDiagram.mem_iff_lt_rowLen.2 (Nat.pos_of_ne_zero h))
  have hT0 : T.val (cls 0) = cls 0 := by simp [hT, levelPartition_apply, h0]
  have hT1 : T.val (cls 1) = cls 1 := by
    simp [hT, levelPartition_apply, box_rowLen]
  have hne : T₀.val (cls 1) ≠ cls 1 := fun h => by
    have h' := congrArg (fun x => classBasis.repr x 1) (t1.symm.trans h)
    rw [← show classBasis 1 = cls 1 from Module.Basis.mk_apply _ _ 1] at h'
    simp at h'
    exact hp.pow_ne_one_of_pos_of_lt two_ne_zero (by norm_num)
      (by rcases h' with h' | h' <;> simp [h'])
  have hD0 : D (cls 0) ≠ cls 1 := by
    rcases hw with rfl | rfl
    · obtain rfl := actsOnTorusSpace_unique hD (hact _ hmem E hE).2
      intro h
      simp only [Module.End.mul_apply, t0, hE0] at h
      refine hne ?_
      conv_lhs => rw [← h, ← Module.End.mul_apply, Units.mul_inv, Module.End.one_apply]
    · have h := (hact _ (tauWord_mem_finiteHeckeCentralizer _ hmem) D hD).2
      rw [← AlgEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one, AlgEquiv.one_apply] at h
      obtain rfl := actsOnTorusSpace_unique hE h
      intro h
      simp only [Module.End.mul_apply, t0, h] at hE0
      refine hne ?_
      conv_lhs => rw [← hE0, ← Module.End.mul_apply, Units.mul_inv, Module.End.one_apply]
  refine ⟨fun h => hD0 ?_, fun h => hD0 ?_⟩ <;>
    simp only [← h, Module.End.mul_apply, hT0, hinv _ _ _ hT0, hE0, hT1, hinv _ _ _ hT1]

/-- **With those exponents `SL(2, ℤ)` does not act** by multiples of `S` and `T`: at level one `S²`
exchanges the classes of `X_1 + X_2` and `X_1 X_2` up to a scalar, and the eigenvalues are `1` and
`r²`. -/
theorem not_printed_action {T : Module.End ℂ (TorusSpace 1 root₃ root₃)}
    (hT : ∀ i, T (cls i) =
      ((root₃ ^ (∑ j : Fin 2,
          ((levelPartition i).rowLen j : ℤ) * ((levelPartition i).rowLen j - 1)) *
        root₃ ^ (2 * ∑ j : Fin 2, (j : ℤ) * (levelPartition i).rowLen j) : ℂˣ) : ℂ) • cls i)
    {ρ : Representation ℂ (Matrix.SpecialLinearGroup (Fin 2) ℤ) (TorusSpace 1 root₃ root₃)}
    {c d : ℂˣ} (hS : ρ ModularGroup.S⁻¹ = c.val • levelS) : ρ ModularGroup.T ≠ d.val • T := by
  intro h
  have hcomm : ModularGroup.S⁻¹ * ModularGroup.S⁻¹ * ModularGroup.T =
      ModularGroup.T * (ModularGroup.S⁻¹ * ModularGroup.S⁻¹) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [ModularGroup.coe_S, ModularGroup.coe_T, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.adjugate_fin_two]
  have h1 : T (cls 1) = cls 1 := by simp [hT, levelPartition_apply, box_rowLen]
  have h2 : T (cls 2) = ((root₃ : ℂ) ^ 2) • cls 2 := by
    simp [hT, levelPartition_apply, twoRows_rowLen, Fin.sum_univ_two, zpow_ofNat]
  have e := LinearMap.congr_fun (congrArg ρ hcomm) (cls 1)
  simp only [map_mul, hS, h, Module.End.mul_apply, LinearMap.smul_apply, map_smul, h1,
    refinedS_sq.2.1, h2] at e
  have e' := congrArg (fun x => classBasis.repr x 2) e
  simp [← show classBasis 2 = cls 2 from Module.Basis.mk_apply _ _ 2] at e'
  refine root₃_spec.2.2.pow_ne_one_of_pos_of_lt two_ne_zero (by norm_num)
    (mul_left_cancel₀ (mul_ne_zero (mul_ne_zero d.ne_zero c.ne_zero)
      (mul_ne_zero c.ne_zero three_ne_zero)) ?_)
  linear_combination -e'

end LevelOne

end DAHA.TypeA.KnotOperatorSanity

end
