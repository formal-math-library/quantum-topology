/-
The character of the Gaussian representation of the braid group on the functions on `(ℤ/p)ⁿ`.
-/
import Canon.Lemmas.BraidRep.GaussTower
import Canon.Lemmas.BraidRep.WeylTwirl
import Canon.Lemmas.Burau.NumFixed
import Canon.Lemmas.Burau.Rep

/-!
# The character of the Gaussian representation

For an odd prime `p` and a primitive character `χ` of `ℤ/p`, the Gaussian operators
`BraidRep.gaussOp χ (± 1 / 2) i` on the functions on `(ℤ/p)ⁿ` normalise the Weyl operators: in
the symmetric normalisation `BraidRep.weylSym χ x`, for a point `x` of the phase space
`(ℤ/p)ⁿ × (ℤ/p)ⁿ`, the operator of the generator `i` carries `weylSym χ x` to
`weylSym χ (x ∓ ω(d i, x) d i)`, where `ω` is the symplectic form and `d i` is the direction of
the generator.  Hence the operator of a braid word `w` conjugates the Weyl operators by a map
`BraidRep.wordTransv w` of the phase space, a product of transvections, and averaging over the Weyl
operators gives the square modulus of its trace: it is `p ^ L`, for the length `L` of the word,
times the number of fixed points of `wordTransv w`.  A linear bijection of the phase space with
`(ℤ/p)ⁿ × (ℤ/p)ⁿ` carries `wordTransv w` to the Burau matrix of the braid at `t = -1` on the
first factor and to the identity on the second, so the fixed points are `pⁿ` times as many as
the vectors fixed by the Burau matrix.

## Main definitions

* `BraidRep.symp`: the symplectic form on the phase space.
* `BraidRep.weylSym χ x`: the Weyl operator of a point of the phase space, in the symmetric
  normalisation.
* `BraidRep.genDir i`: the direction of the generator `i` in the phase space.
* `BraidRep.wordTransv w`: the map of the phase space of a braid word.
* `BraidRep.burauProj`, `BraidRep.keptForms`: the projection that carries the transvections to
  the Burau matrices, and the linear forms that the transvections keep.

## Main results

* `BraidRep.gaussOp_mul_weylSym`, `BraidRep.gaussWord_mul_weylSym`: the Gaussian operators
  normalise the Weyl operators.
* `BraidRep.trace_gaussWord_mul_conj`: the square modulus of the trace of the operator of a
  word counts the fixed points of the map of the word.
* `BraidRep.card_fixed_wordTransv`: the fixed points of the map of a word and the vectors fixed by
  the Burau matrix.
* `BraidRep.normSq_trace_gaussWord`: the square modulus of the character.
-/

namespace BraidRep

open Finset

variable {p : ℕ} {n : ℕ}

/-! ### The symmetric Weyl operators -/

/-- In `ℤ/p` for an odd prime `p`, the element `2` is invertible. -/
theorem two_mul_inv_two_zmod [Fact p.Prime] (hp : p ≠ 2) : (2 : ZMod p) * 2⁻¹ = 1 := by
  refine mul_inv_cancel₀ fun h => hp ?_
  have h2 : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at h2
  exact (Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp h2

/-- The symplectic form on the phase space `(ℤ/p)ⁿ × (ℤ/p)ⁿ`. -/
def symp (x y : (Fin n → ZMod p) × (Fin n → ZMod p)) : ZMod p :=
  x.2 ⬝ᵥ y.1 - y.2 ⬝ᵥ x.1

/-- The symplectic form is alternating. -/
theorem symp_self (x : (Fin n → ZMod p) × (Fin n → ZMod p)) : symp x x = 0 :=
  sub_self _

/-- The symplectic form is antisymmetric. -/
theorem symp_swap (x y : (Fin n → ZMod p) × (Fin n → ZMod p)) : symp x y = -symp y x := by
  rw [symp, symp, neg_sub]

/-- The symplectic form is additive in its second argument. -/
theorem symp_add_right (x y z : (Fin n → ZMod p) × (Fin n → ZMod p)) :
    symp x (y + z) = symp x y + symp x z := by
  simp only [symp, Prod.fst_add, Prod.snd_add, add_dotProduct, dotProduct_add]
  ring

/-- The symplectic form is homogeneous in its second argument. -/
theorem symp_smul_right (c : ZMod p) (x y : (Fin n → ZMod p) × (Fin n → ZMod p)) :
    symp x (c • y) = c * symp x y := by
  simp only [symp, Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  ring

/-- The symplectic form is homogeneous in its first argument. -/
theorem symp_smul_left (c : ZMod p) (x y : (Fin n → ZMod p) × (Fin n → ZMod p)) :
    symp (c • x) y = c * symp x y := by
  rw [symp_swap, symp_smul_right, symp_swap y x]
  ring

/-- The Weyl operator of a point of the phase space, in the symmetric normalisation. -/
noncomputable def weylSym (χ : AddChar (ZMod p) ℂ) (x : (Fin n → ZMod p) × (Fin n → ZMod p)) :
    Module.End ℂ ((Fin n → ZMod p) → ℂ) :=
  χ (-(2⁻¹ * (x.2 ⬝ᵥ x.1))) • weyl χ x.1 x.2

/-- The product of two symmetric Weyl operators. -/
theorem weylSym_mul (h2 : (2 : ZMod p) * 2⁻¹ = 1) (χ : AddChar (ZMod p) ℂ)
    (x y : (Fin n → ZMod p) × (Fin n → ZMod p)) :
    weylSym χ x * weylSym χ y = χ (2⁻¹ * symp x y) • weylSym χ (x + y) := by
  rw [weylSym, weylSym, weylSym, smul_mul_assoc, mul_smul_comm, weyl_mul, smul_smul, smul_smul,
    smul_smul, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
  congr 2
  simp only [symp, Prod.fst_add, Prod.snd_add, add_dotProduct, dotProduct_add]
  linear_combination (y.2 ⬝ᵥ x.1) * h2

/-- Two symmetric Weyl operators commute up to the value of the character on the symplectic
form. -/
theorem weylSym_mul_comm (h2 : (2 : ZMod p) * 2⁻¹ = 1) (χ : AddChar (ZMod p) ℂ)
    (x y : (Fin n → ZMod p) × (Fin n → ZMod p)) :
    weylSym χ x * weylSym χ y = χ (symp x y) • (weylSym χ y * weylSym χ x) := by
  rw [weylSym_mul h2, weylSym_mul h2, smul_smul, ← AddChar.map_add_eq_mul, add_comm y x]
  congr 2
  rw [symp_swap y x]
  linear_combination (symp x y) * h2

/-- The trace of a symmetric Weyl operator: `pⁿ` for the identity and `0` otherwise. -/
theorem trace_weylSym [Fact p.Prime] {χ : AddChar (ZMod p) ℂ} (hχ : χ.IsPrimitive)
    (x : (Fin n → ZMod p) × (Fin n → ZMod p)) :
    LinearMap.trace ℂ _ (weylSym χ x) = if x = 0 then (p : ℂ) ^ n else 0 := by
  rw [weylSym, map_smul, trace_weyl χ hχ, smul_eq_mul]
  by_cases hx : x = 0
  · subst hx
    simp
  · rw [if_neg hx, if_neg, mul_zero]
    rintro ⟨h1, h2⟩
    exact hx (Prod.ext h1 h2)

/-- The direction in the phase space of the generator `i`: the basis vector `i` of the first
factor and the basis vector `i + 1` of the second. -/
def genDir (i : Fin (n - 1)) : (Fin n → ZMod p) × (Fin n → ZMod p) :=
  (Pi.single (Burau.lo i) 1, Pi.single (Burau.hi i) 1)

/-- The direction of a generator is isotropic. -/
theorem symp_genDir_self (i : Fin (n - 1)) :
    symp (genDir i : (Fin n → ZMod p) × (Fin n → ZMod p)) (genDir i) = 0 :=
  symp_self _

/-- The symplectic form of the direction of the generator `i` with a point `(a, b)` is
`a (i + 1) - b i`. -/
theorem symp_genDir (i : Fin (n - 1)) (x : (Fin n → ZMod p) × (Fin n → ZMod p)) :
    symp (genDir i) x = x.1 (Burau.hi i) - x.2 (Burau.lo i) := by
  simp [symp, genDir, single_dotProduct, dotProduct_single]

/-- The powers of the operator of a generator are the symmetric Weyl operators of the multiples
of its direction. -/
theorem shiftClock_eq_weylSym (χ : AddChar (ZMod p) ℂ) (i : Fin (n - 1)) (k : ZMod p) :
    shiftClock χ i k = weylSym χ (k • genDir i) := by
  have h : (k • (Pi.single (Burau.hi i) 1 : Fin n → ZMod p)) ⬝ᵥ
      (k • (Pi.single (Burau.lo i) 1 : Fin n → ZMod p)) = 0 := by
    simp [Burau.hi_ne_lo]
  rw [weylSym, shiftClock]
  simp only [genDir, Prod.smul_fst, Prod.smul_snd]
  rw [h, mul_zero, neg_zero, AddChar.map_zero_eq_one, one_smul]

/-- The Gaussian operator of a generator as a sum of symmetric Weyl operators. -/
theorem gaussOp_eq_sum_weylSym [NeZero p] (χ : AddChar (ZMod p) ℂ) (q : ZMod p) (i : Fin (n - 1)) :
    gaussOp χ q i = ∑ k : ZMod p, χ (q * k ^ 2) • weylSym χ (k • genDir i) := by
  simp_rw [gaussOp, shiftClock_eq_weylSym]

/-- A Gaussian operator conjugates the symmetric Weyl operators by a transvection of the phase
space. -/
theorem gaussOp_mul_weylSym [NeZero p] (h2 : (2 : ZMod p) * 2⁻¹ = 1) (χ : AddChar (ZMod p) ℂ)
    {q r : ZMod p} (hqr : 2 * q * r = 1) (i : Fin (n - 1))
    (x : (Fin n → ZMod p) × (Fin n → ZMod p)) :
    gaussOp χ q i * weylSym χ x =
      weylSym χ (x - (r * symp (genDir i) x) • genDir i) * gaussOp χ q i := by
  set c := symp (genDir i : (Fin n → ZMod p) × _) x with hc
  have hL : ∀ k : ZMod p, χ (q * k ^ 2) • weylSym χ (k • genDir i) * weylSym χ x =
      χ (q * k ^ 2 + 2⁻¹ * (k * c)) • weylSym χ (x + k • genDir i) := by
    intro k
    rw [smul_mul_assoc, weylSym_mul_comm h2, weylSym_mul h2, smul_smul, smul_smul,
      ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
    congr 2
    rw [symp_smul_left, symp_smul_right, symp_swap x (genDir i), ← hc]
    linear_combination (-(k * c)) * h2
  have hR : ∀ k : ZMod p,
      weylSym χ (x - (r * c) • genDir i) * χ (q * k ^ 2) • weylSym χ (k • genDir i) =
      χ (q * k ^ 2 - 2⁻¹ * (k * c)) • weylSym χ (x + (k - r * c) • genDir i) := by
    intro k
    rw [mul_smul_comm, weylSym_mul h2, smul_smul, ← AddChar.map_add_eq_mul]
    have e : symp (x - (r * c) • genDir i) (genDir i) = -c := by
      rw [symp_swap, sub_eq_add_neg, ← neg_smul, symp_add_right, symp_smul_right, symp_genDir_self,
        mul_zero, add_zero, ← hc]
    congr 2
    · rw [symp_smul_right, e]
      ring
    · rw [sub_smul]
      abel
  rw [gaussOp_eq_sum_weylSym, Finset.sum_mul, Finset.mul_sum]
  simp_rw [hL, hR]
  rw [← Equiv.sum_comp (Equiv.addRight (r * c)) fun k =>
    χ (q * k ^ 2 - 2⁻¹ * (k * c)) • weylSym χ (x + (k - r * c) • genDir i)]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Equiv.coe_addRight, add_sub_cancel_right]
  congr 2
  linear_combination (-(c * k + 2⁻¹ * r * c ^ 2)) * hqr +
    (k * c + 2⁻¹ * r * c ^ 2 + r * c ^ 2 * (q * r - 2⁻¹)) * h2


/-! ### The word map -/

/-- The sign of a letter in `ℤ/p`: `1` for a generator and `-1` for the inverse of a generator. -/
def letterSign (p : ℕ) (a : Fin (n - 1) × Bool) : ZMod p :=
  bif a.2 then 1 else -1

/-- The transvection of the phase space of a letter: `x ↦ x ∓ ω(d, x) d` along the direction `d`
of its generator. -/
def letterTransv (a : Fin (n - 1) × Bool) (x : (Fin n → ZMod p) × (Fin n → ZMod p)) :
    (Fin n → ZMod p) × (Fin n → ZMod p) :=
  x - (letterSign p a * symp (genDir a.1) x) • genDir a.1

/-- The map of the phase space of a braid word: the composition of the transvections of its
letters, the last letter first. -/
def wordTransv : List (Fin (n - 1) × Bool) → (Fin n → ZMod p) × (Fin n → ZMod p) →
    (Fin n → ZMod p) × (Fin n → ZMod p)
  | [], x => x
  | a :: w, x => letterTransv a (wordTransv w x)

/-- The operator of a braid word conjugates the symmetric Weyl operators by the map of the
word. -/
theorem gaussWord_mul_weylSym [Fact p.Prime] (hp : p ≠ 2) (χ : AddChar (ZMod p) ℂ)
    (w : List (Fin (n - 1) × Bool)) (x : (Fin n → ZMod p) × (Fin n → ZMod p)) :
    gaussWord χ w * weylSym χ x = weylSym χ (wordTransv w x) * gaussWord χ w := by
  have h2 := two_mul_inv_two_zmod hp
  induction w generalizing x with
  | nil => simp [gaussWord, wordTransv]
  | cons a w ih =>
    have hqr : 2 * (bif a.2 then (2⁻¹ : ZMod p) else -2⁻¹) * letterSign p a = 1 := by
      rcases a with ⟨i, _ | _⟩
      · simp only [letterSign, cond_false]
        linear_combination h2
      · simp only [letterSign, cond_true]
        linear_combination h2
    rw [gaussWord, mul_assoc, ih, ← mul_assoc, gaussOp_mul_weylSym h2 χ hqr, mul_assoc]
    rfl

/-- A symmetric Weyl operator, an operator and the inverse Weyl operator. -/
theorem weylSym_mul_mul_weylSym_neg (h2 : (2 : ZMod p) * 2⁻¹ = 1) (χ : AddChar (ZMod p) ℂ)
    (x : (Fin n → ZMod p) × (Fin n → ZMod p)) (B : Module.End ℂ ((Fin n → ZMod p) → ℂ)) :
    weylSym χ x * B * weylSym χ (-x) =
      χ (-(x.2 ⬝ᵥ x.1)) • (weyl χ x.1 x.2 * B * weyl χ (-x.1) (-x.2)) := by
  rw [weylSym, weylSym, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul,
    ← AddChar.map_add_eq_mul]
  simp only [Prod.fst_neg, Prod.snd_neg, neg_dotProduct, dotProduct_neg, neg_neg]
  congr 2
  linear_combination (-(x.2 ⬝ᵥ x.1)) * h2

/-- The square modulus of the trace of the operator of a braid word counts the fixed points of
the map of the word on the phase space. -/
theorem trace_gaussWord_mul_conj [Fact p.Prime] (hp : p ≠ 2) (χ : AddChar (ZMod p) ℂ)
    (hχ : χ.IsPrimitive) (w : List (Fin (n - 1) × Bool)) :
    LinearMap.trace ℂ _ (gaussWord χ w) * (starRingEnd ℂ) (LinearMap.trace ℂ _ (gaussWord χ w)) =
      (p : ℂ) ^ w.length *
        (Nat.card {x : (Fin n → ZMod p) × (Fin n → ZMod p) // wordTransv w x = x} : ℂ) := by
  have h2 := two_mul_inv_two_zmod hp
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hterm : ∀ x : (Fin n → ZMod p) × (Fin n → ZMod p),
      LinearMap.trace ℂ _ (gaussWord χ w * (χ (-(x.2 ⬝ᵥ x.1)) •
        (weyl χ x.1 x.2 * gaussWord χ (invWord w) * weyl χ (-x.1) (-x.2)))) =
        if wordTransv w x = x then (p : ℂ) ^ w.length * (p : ℂ) ^ n else 0 := by
    intro x
    rw [← weylSym_mul_mul_weylSym_neg h2, ← mul_assoc, ← mul_assoc, gaussWord_mul_weylSym hp,
      mul_assoc (weylSym χ (wordTransv w x)), gaussWord_mul_gaussWord_invWord hp χ hχ,
      mul_smul_comm, mul_one, smul_mul_assoc, weylSym_mul h2, smul_smul, map_smul,
      trace_weylSym hχ, smul_eq_mul]
    by_cases hx : wordTransv w x = x
    · rw [if_pos hx, hx, add_neg_cancel, if_pos rfl]
      have : symp x (-x) = 0 := by
        rw [← neg_one_smul (ZMod p) x, symp_smul_right, symp_self, mul_zero]
      rw [this, mul_zero, AddChar.map_zero_eq_one, mul_one]
    · rw [if_neg hx, if_neg, mul_zero]
      intro h
      exact hx (add_neg_eq_zero.mp h)
  have h1 := congrArg (fun Y => LinearMap.trace ℂ _ (gaussWord χ w * Y))
    (sum_weyl_mul_mul_weyl hχ (gaussWord χ (invWord w)))
  simp only [Finset.mul_sum, map_sum] at h1
  have h3 : ∑ a : Fin n → ZMod p, ∑ b : Fin n → ZMod p,
      (if wordTransv w (a, b) = (a, b) then (p : ℂ) ^ w.length * (p : ℂ) ^ n else 0) =
      (p : ℂ) ^ n * LinearMap.trace ℂ _ (gaussWord χ (invWord w)) *
        LinearMap.trace ℂ _ (gaussWord χ w) := by
    have e : LinearMap.trace ℂ _ (gaussWord χ w *
        ((p : ℂ) ^ n * LinearMap.trace ℂ _ (gaussWord χ (invWord w))) • 1) =
        (p : ℂ) ^ n * LinearMap.trace ℂ _ (gaussWord χ (invWord w)) *
          LinearMap.trace ℂ _ (gaussWord χ w) := by
      rw [mul_smul_comm, mul_one, map_smul, smul_eq_mul]
    rw [← e, ← h1]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    exact (hterm (a, b)).symm
  rw [← Fintype.sum_prod_type', Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
    nsmul_eq_mul, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card,
    trace_gaussWord_invWord] at h3
  have hpn : (p : ℂ) ^ n ≠ 0 := pow_ne_zero n hp0
  apply mul_left_cancel₀ hpn
  linear_combination -h3

/-! ### The Burau matrices at `t = -1` -/

/-- The action of a letter on `(ℤ/p)ⁿ` through the Burau matrix at `t = -1`: for a generator the
coordinates `(c, c')` at its two places become `(2 c - c', c)`. -/
def burauLetter (a : Fin (n - 1) × Bool) (y : Fin n → ZMod p) : Fin n → ZMod p :=
  y + (letterSign p a * (y (Burau.lo a.1) - y (Burau.hi a.1))) •
    (Pi.single (Burau.lo a.1) 1 + Pi.single (Burau.hi a.1) 1)

/-- The matrix of a letter, the Burau matrix at `t = -1` of a generator or its inverse, acts on
`(ℤ/p)ⁿ` as `BraidRep.burauLetter`. -/
theorem mulVec_eq_burauLetter (a : Fin (n - 1) × Bool) (y : Fin n → ZMod p) :
    ((cond a.2 (Burau.gen (-1 : (ZMod p)ˣ) 1 a.1) (Burau.gen (-1 : (ZMod p)ˣ) 1 a.1)⁻¹ :
      (Matrix (Fin n) (Fin n) (ZMod p))ˣ) : Matrix (Fin n) (Fin n) (ZMod p)).mulVec y =
      burauLetter a y := by
  rcases a with ⟨i, _ | _⟩
  · simp only [cond_false, Burau.gen_inv_val, Burau.blockMat_mulVec]
    funext k
    by_cases h1 : k = Burau.lo i
    · subst h1
      simp [Burau.blockFun_lo, Burau.blockInv, burauLetter, letterSign, Burau.lo_ne_hi]
    · by_cases h2 : k = Burau.hi i
      · subst h2
        simp [Burau.blockFun_hi, Burau.blockInv, burauLetter, letterSign, Burau.hi_ne_lo]
        ring
      · simp [Burau.blockFun_of_ne _ _ _ h1 h2, burauLetter, h1, h2]
  · simp only [cond_true, Burau.gen_val, Burau.blockMat_mulVec]
    funext k
    by_cases h1 : k = Burau.lo i
    · subst h1
      simp [Burau.blockFun_lo, Burau.block, burauLetter, letterSign, Burau.lo_ne_hi]
      ring
    · by_cases h2 : k = Burau.hi i
      · subst h2
        simp [Burau.blockFun_hi, Burau.block, burauLetter, letterSign, Burau.hi_ne_lo]
      · simp [Burau.blockFun_of_ne _ _ _ h1 h2, burauLetter, h1, h2]

/-! ### Two linear maps on the phase space -/

/-- The projection of the phase space onto `(ℤ/p)ⁿ` that carries the transvection of a letter to
its Burau matrix at `t = -1`: `(a, b) ↦ (∑_{l ≤ j} a_l - ∑_{l < j} b_l)_j`. -/
def burauProj (x : (Fin n → ZMod p) × (Fin n → ZMod p)) (j : Fin n) : ZMod p :=
  ∑ l ∈ Finset.Iic j, x.1 l - ∑ l ∈ Finset.Iio j, x.2 l

/-- Linear forms on the phase space that the transvections of all letters keep:
`(a, b) ↦ (b_j - a_{j-1})_j`, with `b_0` for `j = 0`. -/
def keptForms (x : (Fin n → ZMod p) × (Fin n → ZMod p)) (j : Fin n) : ZMod p :=
  x.2 j - ∑ i : Fin (n - 1), if Burau.hi i = j then x.1 (Burau.lo i) else 0

/-- The projection is linear. -/
theorem burauProj_sub_smul (x d : (Fin n → ZMod p) × (Fin n → ZMod p)) (c : ZMod p) :
    burauProj (x - c • d) = burauProj x - c • burauProj d := by
  funext j
  simp only [burauProj, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

/-- The kept forms are linear. -/
theorem keptForms_sub_smul (x d : (Fin n → ZMod p) × (Fin n → ZMod p)) (c : ZMod p) :
    keptForms (x - c • d) = keptForms x - c • keptForms d := by
  funext j
  have h : ∀ i : Fin (n - 1), (if Burau.hi i = j then x.1 (Burau.lo i) - c * d.1 (Burau.lo i)
      else 0) = (if Burau.hi i = j then x.1 (Burau.lo i) else 0) -
        c * (if Burau.hi i = j then d.1 (Burau.lo i) else 0) := fun i => by
    split_ifs <;> simp
  simp only [keptForms, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, h, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

/-- The projection carries the direction of the generator `i` to the sum of the basis vectors
`i` and `i + 1`. -/
theorem burauProj_genDir (i : Fin (n - 1)) :
    burauProj (genDir i : (Fin n → ZMod p) × (Fin n → ZMod p)) =
      Pi.single (Burau.lo i) 1 + Pi.single (Burau.hi i) 1 := by
  funext j
  simp only [burauProj, genDir, Finset.sum_pi_single']
  simp only [Finset.mem_Iic, Finset.mem_Iio, Pi.add_apply, Pi.single_apply, Fin.le_def,
    Fin.lt_def, Fin.ext_iff, Burau.lo_val, Burau.hi_val]
  split_ifs <;> first | omega | simp

/-- The difference of the coordinates `i` and `i + 1` of the projection of a point is minus its
symplectic form with the direction of the generator `i`. -/
theorem burauProj_lo_sub_burauProj_hi (i : Fin (n - 1))
    (x : (Fin n → ZMod p) × (Fin n → ZMod p)) :
    burauProj x (Burau.lo i) - burauProj x (Burau.hi i) = -symp (genDir i) x := by
  have h1 : Finset.Iic (Burau.hi i : Fin n) = insert (Burau.hi i) (Finset.Iic (Burau.lo i)) := by
    ext l
    simp only [Finset.mem_Iic, Finset.mem_insert, Fin.le_def, Fin.ext_iff, Burau.lo_val,
      Burau.hi_val]
    omega
  have h2 : Finset.Iio (Burau.hi i : Fin n) = insert (Burau.lo i) (Finset.Iio (Burau.lo i)) := by
    ext l
    simp only [Finset.mem_Iio, Finset.mem_insert, Fin.lt_def, Fin.ext_iff, Burau.lo_val,
      Burau.hi_val]
    omega
  have h3 : Burau.hi i ∉ Finset.Iic (Burau.lo i : Fin n) := by
    simp [Fin.le_def, Burau.lo_val, Burau.hi_val]
  have h4 : Burau.lo i ∉ Finset.Iio (Burau.lo i : Fin n) := by simp
  rw [burauProj, burauProj, h1, h2, Finset.sum_insert h3, Finset.sum_insert h4, symp_genDir]
  ring

/-- The kept forms vanish on the directions of the generators. -/
theorem keptForms_genDir (i : Fin (n - 1)) :
    keptForms (genDir i : (Fin n → ZMod p) × (Fin n → ZMod p)) = 0 := by
  funext j
  have h : ∀ i' : Fin (n - 1), (if Burau.hi i' = j then
      (Pi.single (Burau.lo i) (1 : ZMod p) : Fin n → ZMod p) (Burau.lo i') else 0) =
      if i' = i then (if Burau.hi i = j then 1 else 0) else 0 := fun i' => by
    by_cases hii : i' = i
    · subst hii
      simp
    · have : Burau.lo i' ≠ (Burau.lo i : Fin n) := fun e => hii (Fin.ext (by
        have := congrArg Fin.val e
        simpa [Burau.lo_val] using this))
      simp [hii, this]
  simp only [keptForms, genDir]
  simp only [h, Finset.sum_ite_eq', Finset.mem_univ, if_true, Pi.zero_apply]
  by_cases hj : Burau.hi i = j
  · subst hj
    simp
  · simp [hj]

/-- The projection carries the transvection of a letter to the Burau matrix of the letter at
`t = -1`. -/
theorem burauProj_letterTransv (a : Fin (n - 1) × Bool)
    (x : (Fin n → ZMod p) × (Fin n → ZMod p)) :
    burauProj (letterTransv a x) = burauLetter a (burauProj x) := by
  rw [letterTransv, burauProj_sub_smul, burauProj_genDir, burauLetter,
    burauProj_lo_sub_burauProj_hi, sub_eq_add_neg, ← neg_smul]
  congr 2
  ring

/-- The transvection of a letter keeps the kept forms. -/
theorem keptForms_letterTransv (a : Fin (n - 1) × Bool) (x : (Fin n → ZMod p) × (Fin n → ZMod p)) :
    keptForms (letterTransv a x) = keptForms x := by
  rw [letterTransv, keptForms_sub_smul, keptForms_genDir, smul_zero, sub_zero]


/-- A point of the phase space on which the projection and the invariant forms vanish is
zero. -/
theorem eq_zero_of_burauProj_eq_zero_of_keptForms_eq_zero {z : (Fin n → ZMod p) × (Fin n → ZMod p)}
    (h1 : burauProj z = 0) (h2 : keptForms z = 0) : z = 0 := by
  have key : ∀ (m : ℕ) (j : Fin n), j.val = m → z.1 j = 0 ∧ z.2 j = 0 := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro j hj
      have hb : z.2 j = 0 := by
        have h := congrFun h2 j
        simp only [keptForms, Pi.zero_apply] at h
        rw [sub_eq_zero] at h
        rw [h]
        refine Finset.sum_eq_zero fun i _ => ?_
        split_ifs with hi
        · refine (ih (Burau.lo i).val ?_ _ rfl).1
          rw [← hj, ← hi, Burau.lo_val, Burau.hi_val]
          omega
        · rfl
      have hs1 : ∑ l ∈ Finset.Iio j, z.1 l = 0 :=
        Finset.sum_eq_zero fun l hl =>
          (ih l.val (hj ▸ Fin.lt_def.mp (Finset.mem_Iio.mp hl)) l rfl).1
      have hs2 : ∑ l ∈ Finset.Iio j, z.2 l = 0 :=
        Finset.sum_eq_zero fun l hl =>
          (ih l.val (hj ▸ Fin.lt_def.mp (Finset.mem_Iio.mp hl)) l rfl).2
      have h := congrFun h1 j
      simp only [burauProj, Pi.zero_apply] at h
      rw [← Finset.Iio_insert, Finset.sum_insert (by simp), hs1, hs2, add_zero, sub_zero] at h
      exact ⟨h, hb⟩
  exact Prod.ext (funext fun j => (key j.val j rfl).1) (funext fun j => (key j.val j rfl).2)

/-- The projection and the invariant forms together are injective on the phase space. -/
theorem burauProj_keptForms_injective :
    Function.Injective fun x : (Fin n → ZMod p) × (Fin n → ZMod p) =>
      (burauProj x, keptForms x) := by
  intro x x' h
  have hp : burauProj x = burauProj x' := congrArg Prod.fst h
  have hl : keptForms x = keptForms x' := congrArg Prod.snd h
  have h1 : burauProj (x - x') = 0 := by
    have e := burauProj_sub_smul x x' 1
    rw [one_smul, one_smul] at e
    rw [e, hp, sub_self]
  have h2 : keptForms (x - x') = 0 := by
    have e := keptForms_sub_smul x x' 1
    rw [one_smul, one_smul] at e
    rw [e, hl, sub_self]
  exact sub_eq_zero.mp (eq_zero_of_burauProj_eq_zero_of_keptForms_eq_zero h1 h2)

/-- The projection carries the map of a braid word to the Burau matrix of the braid at
`t = -1`. -/
theorem burauProj_wordTransv (w : List (Fin (n - 1) × Bool))
    (x : (Fin n → ZMod p) × (Fin n → ZMod p)) :
    burauProj (wordTransv w x) =
      (Burau.rep (-1 : (ZMod p)ˣ) 1 n (Braid.BraidGroup.mk n (FreeGroup.mk w))).val.mulVec
        (burauProj x) := by
  rw [Burau.rep_mk]
  induction w with
  | nil => simp [wordTransv]
  | cons a w ih =>
    rw [wordTransv, burauProj_letterTransv, ih, ← mulVec_eq_burauLetter, List.map_cons,
      List.prod_cons, Units.val_mul, Matrix.mulVec_mulVec]

/-- The map of a braid word keeps the invariant forms. -/
theorem keptForms_wordTransv (w : List (Fin (n - 1) × Bool))
    (x : (Fin n → ZMod p) × (Fin n → ZMod p)) : keptForms (wordTransv w x) = keptForms x := by
  induction w with
  | nil => rfl
  | cons a w ih => rw [wordTransv, keptForms_letterTransv, ih]

/-- The map of a braid word on the phase space fixes `pⁿ` times as many points as the Burau
matrix of the braid at `t = -1` fixes vectors. -/
theorem card_fixed_wordTransv [NeZero p] (w : List (Fin (n - 1) × Bool)) :
    Nat.card {x : (Fin n → ZMod p) × (Fin n → ZMod p) // wordTransv w x = x} =
      p ^ n * Burau.numFixed p (Braid.BraidGroup.mk n (FreeGroup.mk w)) := by
  have hinj := burauProj_keptForms_injective (p := p) (n := n)
  have hbij : Function.Bijective fun x : (Fin n → ZMod p) × (Fin n → ZMod p) =>
      (burauProj x, keptForms x) := ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩
  have hfix : ∀ x : (Fin n → ZMod p) × (Fin n → ZMod p), wordTransv w x = x ↔
      (Burau.rep (-1 : (ZMod p)ˣ) 1 n (Braid.BraidGroup.mk n (FreeGroup.mk w))).val.mulVec
        (Equiv.ofBijective _ hbij x).1 = (Equiv.ofBijective _ hbij x).1 := by
    intro x
    constructor
    · intro hx
      change (Burau.rep (-1 : (ZMod p)ˣ) 1 n (Braid.BraidGroup.mk n (FreeGroup.mk w))).val.mulVec
        (burauProj x) = burauProj x
      rw [← burauProj_wordTransv, hx]
    · intro hx
      apply hinj
      change (burauProj (wordTransv w x), keptForms (wordTransv w x)) = (burauProj x, keptForms x)
      rw [keptForms_wordTransv, burauProj_wordTransv]
      exact Prod.ext hx rfl
  rw [Burau.numFixed, Nat.card_congr ((Equiv.subtypeEquiv (Equiv.ofBijective _ hbij) hfix).trans
    (Equiv.prodSubtypeFstEquivSubtypeProd (p := fun v : Fin n → ZMod p =>
      (Burau.rep (-1 : (ZMod p)ˣ) 1 n (Braid.BraidGroup.mk n (FreeGroup.mk w))).val.mulVec v =
        v))), Nat.card_prod, Nat.card_fun, Nat.card_zmod, Nat.card_fin, mul_comm]


/-! ### The character of the Gaussian representation -/

/-- **The character of the Gaussian representation.**  For an odd prime `p` and a primitive
character `χ` of `ℤ/p`, the trace of the operator of a braid word `w` on `n` strands, of length
`L`, has square modulus `p ^ L * p ^ n` times the number of vectors fixed by the Burau matrix of
the braid at `t = -1`. -/
theorem normSq_trace_gaussWord [Fact p.Prime] (hp : p ≠ 2) (χ : AddChar (ZMod p) ℂ)
    (hχ : χ.IsPrimitive) (w : List (Fin (n - 1) × Bool)) :
    Complex.normSq (LinearMap.trace ℂ _ (gaussWord χ w)) =
      (p : ℝ) ^ w.length * (p : ℝ) ^ n *
        (Burau.numFixed p (Braid.BraidGroup.mk n (FreeGroup.mk w)) : ℝ) := by
  have h := trace_gaussWord_mul_conj hp χ hχ w
  rw [Complex.mul_conj, card_fixed_wordTransv] at h
  have h' : ((Complex.normSq (LinearMap.trace ℂ _ (gaussWord χ w)) : ℝ) : ℂ) =
      (((p : ℝ) ^ w.length * (p : ℝ) ^ n *
        (Burau.numFixed p (Braid.BraidGroup.mk n (FreeGroup.mk w)) : ℝ) : ℝ) : ℂ) := by
    rw [h]
    push_cast
    ring
  exact_mod_cast h'

end BraidRep
