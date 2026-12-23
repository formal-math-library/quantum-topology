import Canon.AlgebraicGeometry.Group.Multiplicative
import Mathlib.Data.Complex.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.SetTheory.Cardinal.Finite

universe u

open CategoryTheory

namespace AlgebraicGeometry

/-- `Ga(𝔽_p)` is the additive group of `𝔽_p`; in particular it has `p` elements.
Catalogue: ht-def-additive-group-scheme. -/
theorem natCard_additiveGroupFunctor_zmod (p : ℕ) [Fact p.Prime] :
    Nat.card (additiveGroupFunctor.obj (CommRingCat.of (ZMod p))) = p :=
  Nat.card_zmod p

/-- `Ga(ℤ) = ℤ` is infinite (it is not the formal completion, which is trivial on `ℤ`).
Catalogue: ht-def-additive-group-scheme. -/
theorem infinite_additiveGroupFunctor_int :
    Infinite (additiveGroupFunctor.obj (CommRingCat.of ℤ)) :=
  inferInstanceAs (Infinite ℤ)

/-- `Gm(𝔽_p) = 𝔽_pˣ` has `p − 1` elements.
Catalogue: ht-def-multiplicative-group-scheme-units-functor. -/
theorem natCard_multiplicativeGroupFunctor_zmod (p : ℕ) [Fact p.Prime] :
    Nat.card (multiplicativeGroupFunctor.obj (CommRingCat.of (ZMod p))) = p - 1 := by
  change Nat.card (ZMod p)ˣ = p - 1
  rw [Nat.card_eq_fintype_card, ZMod.card_units]

/-- `Gm(ℤ) = ℤˣ = {±1}` has two elements.
Catalogue: ht-def-multiplicative-group-scheme-units-functor. -/
theorem natCard_multiplicativeGroupFunctor_int :
    Nat.card (multiplicativeGroupFunctor.obj (CommRingCat.of ℤ)) = 2 := by
  change Nat.card ℤˣ = 2
  rw [Nat.card_eq_fintype_card, Fintype.card_units_int]

/-- `Ĝa(k) = 0` for a field `k` (the only nilpotent element is `0`).
Catalogue: ht-def-formal-additive-group. -/
theorem subsingleton_formalAdditiveGroup_field (k : Type u) [Field k] :
    Subsingleton (formalAdditiveGroup.obj (CommRingCat.of k)) := by
  change Subsingleton (nilradical k)
  refine ⟨fun x y => Subtype.ext ?_⟩
  rw [(mem_nilradical.1 x.2).eq_zero, (mem_nilradical.1 y.2).eq_zero]

/-- `Ĝa(ℤ/4)` is not trivial: `2` is a nonzero nilpotent.
Catalogue: ht-def-formal-additive-group. -/
theorem exists_ne_zero_formalAdditiveGroup_zmod_four :
    ∃ x : formalAdditiveGroup.obj (CommRingCat.of (ZMod 4)), x ≠ 0 := by
  refine ⟨(⟨2, mem_nilradical.2 ⟨2, by decide⟩⟩ : nilradical (ZMod 4)), fun h => ?_⟩
  have h2 : (2 : ZMod 4) = 0 := congrArg (Subtype.val : nilradical (ZMod 4) → ZMod 4) h
  exact absurd h2 (by decide)

/-- Degenerate case: `Ĝm(𝔽_p)` is trivial (`𝔽_p` is reduced), although `Gm(𝔽_p)` is not.
Catalogue: ht-def-formal-multiplicative-group. -/
theorem subsingleton_formalMultiplicativeGroup_zmod (p : ℕ) [Fact p.Prime] :
    Subsingleton (formalMultiplicativeGroup.obj (CommRingCat.of (ZMod p))) := by
  change Subsingleton (formalMultiplicativeUnits (ZMod p))
  refine ⟨fun x y => Subtype.ext (Units.ext ?_)⟩
  have hx : ((x : (ZMod p)ˣ) : ZMod p) - 1 = 0 := IsNilpotent.eq_zero x.2
  have hy : ((y : (ZMod p)ˣ) : ZMod p) - 1 = 0 := IsNilpotent.eq_zero y.2
  rw [sub_eq_zero] at hx hy
  rw [hx, hy]

/-- `Ĝm(ℤ/4)` contains `−1 ≠ 1`, since `−1 − 1 = 2` is nilpotent.
Catalogue: ht-def-formal-multiplicative-group. -/
theorem exists_ne_one_formalMultiplicativeGroup_zmod_four :
    ∃ x : formalMultiplicativeGroup.obj (CommRingCat.of (ZMod 4)), x ≠ 1 := by
  refine ⟨(⟨-1, show IsNilpotent (((-1 : (ZMod 4)ˣ) : ZMod 4) - 1) from
    ⟨2, by rw [Units.val_neg, Units.val_one]; decide⟩⟩ : formalMultiplicativeUnits (ZMod 4)),
    fun h => ?_⟩
  have h1 : ((-1 : (ZMod 4)ˣ) : ZMod 4) = 1 :=
    congrArg (fun v : formalMultiplicativeUnits (ZMod 4) => ((v : (ZMod 4)ˣ) : ZMod 4)) h
  rw [Units.val_neg, Units.val_one] at h1
  exact absurd h1 (by decide)

/-- Test instance: `Ĝm(R) = µ_{p^∞}(R)` when `p` is nilpotent in `R`, for `R = ℤ/16`, `p = 2`
(both are all of `(ℤ/16)ˣ`, which is not killed by `2`).
Catalogue: ht-def-formal-multiplicative-group. -/
theorem formalMultiplicativeUnits_eq_primaryComponent_zmod_sixteen :
    formalMultiplicativeUnits (ZMod 16) = CommGroup.primaryComponent (ZMod 16)ˣ 2 := by
  have key : ∀ x y : ZMod 16, x * y = 1 → x ^ 2 ^ 2 = 1 ∧ (x - 1) ^ 4 = 0 := by decide
  ext u
  obtain ⟨h4, hn⟩ := key u (u⁻¹ : (ZMod 16)ˣ) u.mul_inv
  constructor
  · intro _
    show ∃ m : ℕ, u ^ 2 ^ m = 1
    exact ⟨2, Units.ext (by rw [Units.val_pow_eq_pow_val, h4, Units.val_one])⟩
  · intro _
    show IsNilpotent ((u : ZMod 16) - 1)
    exact ⟨4, hn⟩

/-- `µ_{2^∞}(ℂ)` contains `i`, a `4`-th root of unity that is not a square root of `1`.
Catalogue: ht-def-p-the-p-divisible-multiplicative-group. -/
theorem exists_sq_ne_one_multiplicativePDivisibleGroup_two_complex :
    ∃ x : (multiplicativePDivisibleGroup 2).obj (CommRingCat.of ℂ), x ^ 2 ≠ 1 := by
  refine ⟨(⟨Units.mk0 Complex.I Complex.I_ne_zero,
    show ∃ m : ℕ, Units.mk0 Complex.I Complex.I_ne_zero ^ 2 ^ m = 1 from ⟨2, Units.ext (by
      rw [Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one,
        show (2 : ℕ) ^ 2 = 2 * 2 from rfl, pow_mul, Complex.I_sq, neg_one_sq])⟩⟩ :
      CommGroup.primaryComponent ℂˣ 2), fun h => ?_⟩
  have h' : ((Units.mk0 Complex.I Complex.I_ne_zero ^ 2 : ℂˣ) : ℂ) = 1 :=
    congrArg (fun v : CommGroup.primaryComponent ℂˣ 2 => ((v : ℂˣ) : ℂ)) h
  rw [Units.val_pow_eq_pow_val, Units.val_mk0, Complex.I_sq] at h'
  norm_num at h'

/-- Non-instance: for an odd prime `p`, `µ_{p^∞}(ℂ)` has no element of order `2` (so `−1`, a
root of unity, is not in it).
Catalogue: ht-def-p-the-p-divisible-multiplicative-group. -/
theorem not_exists_order_two_multiplicativePDivisibleGroup_complex (p : ℕ) [Fact p.Prime]
    (hp : p ≠ 2) :
    ¬ ∃ x : (multiplicativePDivisibleGroup p).obj (CommRingCat.of ℂ), x ^ 2 = 1 ∧ x ≠ 1 := by
  rintro ⟨⟨u, m, hm⟩, hx2, hx1⟩
  have h2 : u ^ 2 = 1 := congrArg (fun v : CommGroup.primaryComponent ℂˣ p => (v : ℂˣ)) hx2
  obtain ⟨k, hk⟩ := ((Fact.out : p.Prime).odd_of_ne_two hp).pow (n := m)
  rw [hk, pow_succ, pow_mul, h2, one_pow, one_mul] at hm
  exact hx1 (Subtype.ext hm)

end AlgebraicGeometry
