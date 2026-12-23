/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumTorus.DilogRatioProduct
import Canon.Lemmas.Skein.HiattFlip
import Canon.Lemmas.Surface.IdealRealization.Basic
import Canon.Skein.ChekhovFock.HiattFlip

/-!
# Hiatt's coordinate change when sides of the square are the same edge

Let `i` be the diagonal of a square of an ideal triangulation and let `j, k, l, m` be the sides of
the square in clockwise order, so that its two faces have the sides `i, j, m` and `i, l, k`
counterclockwise.  Two of the four sides may be the same edge of the surface.  Bonahon and Liu
(pages 19 and 20) list the possible coincidences and give, for each of them, the values of the
coordinate change of Chekhov and Fock on the generators of the edges.

`Skein.ChekhovFock.IsHiattFlip` prescribes the values on all balanced monomials of the square root
algebra by a single formula, also when sides of the square coincide.  This file computes them on
the squares `X e` of the generators, which are the generators of Chekhov and Fock with the
parameter `q = ω ^ 4`, and finds the values of the list in every case.

## Main statements

* `Checks.isHiattFlip_cases`: the values on the squares of the generators, case by case.
-/

namespace Checks

open Skein Skein.QuantumTorus Skein.ChekhovFock

/-- In a division ring, `((1 + u) (1 + v))⁻¹ u v` is `(1 + u⁻¹)⁻¹ (1 + v⁻¹)⁻¹` for two non-zero
elements that commute. -/
theorem inv_one_add_mul_inv_one_add_mul {D : Type*} [DivisionRing D] {u v : D} (hu : u ≠ 0)
    (hv : v ≠ 0) (h : Commute u v) :
    ((1 + u) * (1 + v))⁻¹ * (u * v) = (1 + u⁻¹)⁻¹ * (1 + v⁻¹)⁻¹ := by
  have h1 : Commute (1 + v)⁻¹ (1 + u⁻¹)⁻¹ :=
    (((Commute.one_left _).add_left
      ((Commute.one_right _).add_right (h.symm.inv_right₀))).inv_left₀).inv_right₀
  rw [mul_inv_rev, mul_assoc, ← mul_assoc (1 + u)⁻¹, inv_one_add_mul_self hu, ← mul_assoc, h1.eq,
    mul_assoc, inv_one_add_mul_self hv]

variable {F E : Type*} [Fintype F] [DecidableEq F] [DecidableEq E] {R : Type*} [CommRing R]
  [IsDomain R]

/-- The value on the square of the generator of an edge `e` other than the diagonal: with `n` the
number of places among `m`, `k` and `p` the number of places among `j`, `l` where `e` is a side of
the square, it is the factor of index `p - n` in `X i` times the monomial with exponents `2 n` at
the diagonal and `2` at `e`. -/
theorem isHiattFlip_sq {ω : Rˣ} {side side' : F → Fin 3 → E} {f₁ f₂ : F} {k₁ k₂ : Fin 3}
    {θ : balancedFraction ω side' ≃ₐ[R] balancedFraction ω side}
    (h : IsHiattFlip ω side side' f₁ k₁ f₂ k₂ θ) {i j k l m : E}
    (h₁ : (fun n => side f₁ (k₁ + n)) = ![i, j, m]) (h₂ : (fun n => side f₂ (k₂ + n)) = ![i, l, k])
    {X' : E → balancedFraction ω side'}
    (hX' : ∀ e, (X' e : FractionField R ω (Surface.edgeForm side')) =
      toFractionField ω (Surface.edgeForm side') (monomial ω side' (2 • Pi.single e 1)))
    {e : E} (he : e ≠ i) {n p : ℤ} (hn : (if m = e then 1 else 0) + (if k = e then 1 else 0) = n)
    (hp : (if j = e then 1 else 0) + (if l = e then 1 else 0) = p) :
    (θ (X' e) : FractionField R ω (Surface.edgeForm side)) =
      dilogRatio (ω ^ 4)
          (toFractionField ω (Surface.edgeForm side) (monomial ω side (2 • Pi.single i 1)))
          (p - n) *
        toFractionField ω (Surface.edgeForm side)
          (monomial ω side (n • 2 • Pi.single i 1 + 2 • Pi.single e 1)) := by
  have h10 : side f₁ k₁ = i := by simpa using congrFun h₁ 0
  have h11 : side f₁ (k₁ + 1) = j := congrFun h₁ 1
  have h12 : side f₁ (k₁ + 2) = m := congrFun h₁ 2
  have h21 : side f₂ (k₂ + 1) = l := congrFun h₂ 1
  have h22 : side f₂ (k₂ + 2) = k := congrFun h₂ 2
  rw [h.2.2.2 _ (Surface.two_nsmul_mem_balancedExponents side' _) (X' e) (hX' e), h10, h11, h12,
    h21, h22]
  have hv : ∀ x : E, (2 • Pi.single e 1 : E → ℤ) x = 2 * if x = e then 1 else 0 := fun x => by
    simp [Pi.single_apply]
  have hfac : ∀ s : ℤ, flipFactor (ω ^ 4)
      (toFractionField ω (Surface.edgeForm side) (monomial ω side (2 • Pi.single i 1))) s =
      dilogRatio (ω ^ 4)
        (toFractionField ω (Surface.edgeForm side) (monomial ω side (2 • Pi.single i 1))) s :=
    fun s => (dilogRatio_eq_prod _ _ s).symm
  rw [hfac, hv, hv, hv, hv, hv, if_neg he.symm]
  congr 2
  · omega
  · congr 1
    ext x
    rcases eq_or_ne x i with rfl | hx
    · rw [Function.update_self]
      subst hn
      split_ifs <;> simp [he.symm, *]
    · rw [Function.update_of_ne hx]
      simp [hx]

omit [DecidableEq F] in
/-- The Weyl ordered monomials with the exponents `2 n` at `i` and `2` at `e`, for `n = 1, 2`, as
products of the squares of the generators. -/
theorem toFractionField_monomial_add_sq (ω : Rˣ) (side : F → Fin 3 → E) {i e : E} {s : ℤ}
    (hs : Surface.edgeForm side (Pi.single e 1) (Pi.single i 1) = s)
    {X : E → FractionField R ω (Surface.edgeForm side)}
    (hX : ∀ e, X e =
      toFractionField ω (Surface.edgeForm side) (monomial ω side (2 • Pi.single e 1))) :
    toFractionField ω (Surface.edgeForm side)
        (monomial ω side ((1 : ℤ) • 2 • Pi.single i 1 + 2 • Pi.single e 1)) =
      (((ω ^ 4) ^ s : Rˣ) : R) • (X i * X e) ∧
    toFractionField ω (Surface.edgeForm side)
        (monomial ω side ((2 : ℤ) • 2 • Pi.single i 1 + 2 • Pi.single e 1)) =
      (((ω ^ 4) ^ (2 * s) : Rˣ) : R) • (X i * X i * X e) := by
  have h1 : Surface.edgeForm side (2 • Pi.single i 1) (2 • Pi.single e 1) = -(4 * s) := by
    rw [Surface.edgeForm_antisymm, map_nsmul, map_nsmul, AddMonoidHom.nsmul_apply, hs]
    simp
    ring
  have h2 : Surface.edgeForm side (2 • Pi.single i 1)
      ((1 : ℤ) • 2 • Pi.single i 1 + 2 • Pi.single e 1) = -(4 * s) := by
    rw [map_add, h1, one_smul, Surface.edgeForm_self, zero_add]
  have m1 := toFractionField_monomial_mul (R := R) ω side (2 • Pi.single i 1) (2 • Pi.single e 1)
  have m2 := toFractionField_monomial_mul (R := R) ω side (2 • Pi.single i 1)
    ((1 : ℤ) • 2 • Pi.single i 1 + 2 • Pi.single e 1)
  rw [h1, ← hX, ← hX] at m1
  rw [h2, ← hX] at m2
  have e1 : toFractionField ω (Surface.edgeForm side)
      (monomial ω side ((1 : ℤ) • 2 • Pi.single i 1 + 2 • Pi.single e 1)) =
      (((ω ^ 4) ^ s : Rˣ) : R) • (X i * X e) := by
    rw [m1, smul_smul, ← Units.val_mul, ← zpow_natCast ω 4, ← zpow_mul, ← zpow_add]
    simp
  refine ⟨e1, ?_⟩
  have e2 : (2 : ℤ) • 2 • (Pi.single i 1 : E → ℤ) + 2 • Pi.single e 1 =
      2 • Pi.single i 1 + ((1 : ℤ) • 2 • Pi.single i 1 + 2 • Pi.single e 1) := by
    module
  have e3 := congrArg (fun x => (((ω ^ 4) ^ s : Rˣ) : R) • x) m2
  beta_reduce at e3
  rw [e1, smul_smul, ← Units.val_mul, ← zpow_natCast ω 4, ← zpow_mul, ← zpow_add,
    mul_smul_comm, smul_smul, ← Units.val_mul, ← zpow_add] at e3
  rw [e2, mul_assoc, ← zpow_natCast ω 4, ← zpow_mul,
    show ((4 : ℕ) : ℤ) * (2 * s) = ((4 : ℕ) : ℤ) * s + ((4 : ℕ) : ℤ) * s by ring, e3]
  simp

/-- **The coordinate change for the diagonal exchanges of all types.**  Let `θ` be Hiatt's
coordinate change for the exchange of the diagonal `i` of a square with the sides `j, k, l, m` in
clockwise order, in a labelling where no edge is a side at more than two places.  Write `X' e` and
`X e` for the squares of the generators of the edge `e` after and before the exchange, and `q` for
`ω ^ 4`.  Then `X' i` goes to the inverse of `X i`, and `X' e` to `X e` when `e` is not an edge of
the square.  The sides of the square go to the following elements.

* If they are four different edges: `X' j`, `X' l` to `(1 + q X i) X j`, `(1 + q X i) X l` and
  `X' k`, `X' m` to `(1 + q (X i)⁻¹)⁻¹ X k`, `(1 + q (X i)⁻¹)⁻¹ X m`.
* If only `j = l`: `X' j` goes to `(1 + q X i) (1 + q³ X i) X j`, the other two as before.
* If only `j = k`: `X' j` goes to `X i X j`, the other two as before.
* If `j = l` and `k = m`, in a torus with one puncture: `X' j` goes to
  `(1 + q X i) (1 + q³ X i) X j` and `X' k` to `(1 + q (X i)⁻¹)⁻¹ (1 + q³ (X i)⁻¹)⁻¹ X k`.
* If `j = k` and `l = m`, in a sphere with three punctures: `X' j` goes to `X i X j` and `X' l` to
  `X i X l`. -/
theorem isHiattFlip_cases {ω : Rˣ} {side side' : F → Fin 3 → E} (hs : Surface.SideLeTwo side)
    {f₁ f₂ : F} {k₁ k₂ : Fin 3}
    {θ : balancedFraction ω side' ≃ₐ[R] balancedFraction ω side}
    (h : IsHiattFlip ω side side' f₁ k₁ f₂ k₂ θ) {i j k l m : E}
    (h₁ : (fun n => side f₁ (k₁ + n)) = ![i, j, m]) (h₂ : (fun n => side f₂ (k₂ + n)) = ![i, l, k])
    {X : E → FractionField R ω (Surface.edgeForm side)}
    (hX : ∀ e, X e =
      toFractionField ω (Surface.edgeForm side) (monomial ω side (2 • Pi.single e 1)))
    {X' : E → balancedFraction ω side'}
    (hX' : ∀ e, (X' e : FractionField R ω (Surface.edgeForm side')) =
      toFractionField ω (Surface.edgeForm side') (monomial ω side' (2 • Pi.single e 1)))
    {q : R} (hq : q = (ω : R) ^ 4) :
    θ (X' i) = (X i)⁻¹ ∧ (∀ e ∉ [i, j, k, l, m], θ (X' e) = X e) ∧
    ([j, k, l, m].Nodup →
      θ (X' j) = (1 + q • X i) * X j ∧ θ (X' k) = (1 + q • (X i)⁻¹)⁻¹ * X k ∧
      θ (X' l) = (1 + q • X i) * X l ∧ θ (X' m) = (1 + q • (X i)⁻¹)⁻¹ * X m) ∧
    (j = l → k ≠ m →
      θ (X' j) = (1 + q • X i) * (1 + q ^ 3 • X i) * X j ∧
      θ (X' k) = (1 + q • (X i)⁻¹)⁻¹ * X k ∧ θ (X' m) = (1 + q • (X i)⁻¹)⁻¹ * X m) ∧
    (j = k → l ≠ m →
      θ (X' j) = X i * X j ∧ θ (X' l) = (1 + q • X i) * X l ∧
      θ (X' m) = (1 + q • (X i)⁻¹)⁻¹ * X m) ∧
    (j = l → k = m →
      θ (X' j) = (1 + q • X i) * (1 + q ^ 3 • X i) * X j ∧
      θ (X' k) = (1 + q • (X i)⁻¹)⁻¹ * (1 + q ^ 3 • (X i)⁻¹)⁻¹ * X k) ∧
    (j = k → l = m → θ (X' j) = X i * X j ∧ θ (X' l) = X i * X l) := by
  obtain ⟨hf, h₁₂, -, -⟩ := id h
  have h10 : side f₁ k₁ = i := by simpa using congrFun h₁ 0
  have h11 : side f₁ (k₁ + 1) = j := congrFun h₁ 1
  have h12 : side f₁ (k₁ + 2) = m := congrFun h₁ 2
  have h20 : side f₂ k₂ = i := by simpa using congrFun h₂ 0
  have h21 : side f₂ (k₂ + 1) = l := congrFun h₂ 1
  have h22 : side f₂ (k₂ + 2) = k := congrFun h₂ 2
  have hk : ∀ a : Fin 3, a ≠ a + 1 ∧ a ≠ a + 2 ∧ a + 1 ≠ a + 2 := by decide
  -- three different places never carry the same edge
  have hT : ∀ a b c : F × Fin 3, a ≠ b → b ≠ c → a ≠ c → side a.1 a.2 = side b.1 b.2 →
      side b.1 b.2 ≠ side c.1 c.2 := fun a b c hab hbc hac e1 e2 => by
    rcases hs a b c e1 e2 with e | e | e
    exacts [hab e, hbc e, hac e]
  have hi : ∀ f n, side f n = side f₁ k₁ → (f = f₁ ∧ n = k₁) ∨ (f = f₂ ∧ n = k₂) := by
    intro f n hfn
    by_contra hne
    rw [not_or] at hne
    exact hT (f, n) (f₁, k₁) (f₂, k₂) (fun e => hne.1 ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩)
      (fun e => hf (congrArg Prod.fst e))
      (fun e => hne.2 ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩) hfn h₁₂
  -- the sides of the square are not the diagonal
  have hji : j ≠ i := fun e => hT (f₁, k₁ + 1) (f₁, k₁) (f₂, k₂)
    (fun e => (hk k₁).1 (congrArg Prod.snd e).symm) (fun e => hf (congrArg Prod.fst e))
    (fun e => hf (congrArg Prod.fst e)) (by simp only [h11, h10, e]) h₁₂
  have hmi : m ≠ i := fun e => hT (f₁, k₁ + 2) (f₁, k₁) (f₂, k₂)
    (fun e => (hk k₁).2.1 (congrArg Prod.snd e).symm) (fun e => hf (congrArg Prod.fst e))
    (fun e => hf (congrArg Prod.fst e)) (by simp only [h12, h10, e]) h₁₂
  have hli : l ≠ i := fun e => hT (f₂, k₂ + 1) (f₁, k₁) (f₂, k₂)
    (fun e => hf (congrArg Prod.fst e).symm) (fun e => hf (congrArg Prod.fst e))
    (fun e => (hk k₂).1 (congrArg Prod.snd e).symm) (by simp only [h21, h10, e]) h₁₂
  have hki : k ≠ i := fun e => hT (f₂, k₂ + 2) (f₁, k₁) (f₂, k₂)
    (fun e => hf (congrArg Prod.fst e).symm) (fun e => hf (congrArg Prod.fst e))
    (fun e => (hk k₂).2.1 (congrArg Prod.snd e).symm) (by simp only [h22, h10, e]) h₁₂
  -- the values in terms of the numbers of places
  have hσ : ∀ e : E, ∀ n p : ℤ, (if m = e then 1 else 0) + (if k = e then 1 else 0) = n →
      (if j = e then 1 else 0) + (if l = e then 1 else 0) = p →
      Surface.edgeForm side (Pi.single e 1) (Pi.single i 1) = p - n := fun e n p hn hp => by
    have h3 := Surface.edgeForm_single_diag side f₁ k₁ f₂ k₂ hf h₁₂ hi (Pi.single e 1)
    rw [h10, h11, h12, h21, h22] at h3
    simp only [Pi.single_apply] at h3
    rw [h3, ← hn, ← hp]
    ring
  have hX0 : X i ≠ 0 := by
    rw [hX]
    exact toFractionField_monomial_ne_zero ω side _
  have hqu : ((ω ^ 4 : Rˣ) : R) = q := by rw [hq, Units.val_pow_eq_pow_val]
  have hu0 : ∀ u : Rˣ, (u : R) • X i ≠ 0 := fun u e => hX0 (u.isUnit.smul_eq_zero.1 e)
  have hinv : ∀ u : Rˣ, ((u : R) • X i)⁻¹ = ((u⁻¹ : Rˣ) : R) • (X i)⁻¹ := fun u =>
    inv_units_smul u (X i)
  have c00 : ∀ e : E, e ≠ i → (if m = e then 1 else 0) + (if k = e then 1 else 0) = (0 : ℤ) →
      (if j = e then 1 else 0) + (if l = e then 1 else 0) = (0 : ℤ) →
      (θ (X' e) : FractionField R ω (Surface.edgeForm side)) = X e := fun e he hn hp => by
    rw [isHiattFlip_sq h h₁ h₂ hX' he hn hp, sub_zero, dilogRatio_zero, one_mul, zero_smul,
      zero_add, hX]
  have c10 : ∀ e : E, e ≠ i → (if m = e then 1 else 0) + (if k = e then 1 else 0) = (0 : ℤ) →
      (if j = e then 1 else 0) + (if l = e then 1 else 0) = (1 : ℤ) →
      (θ (X' e) : FractionField R ω (Surface.edgeForm side)) = (1 + q • X i) * X e :=
    fun e he hn hp => by
      rw [isHiattFlip_sq h h₁ h₂ hX' he hn hp, sub_zero, dilogRatio_one, zero_smul, zero_add, hX,
        hX, hqu]
  have c20 : ∀ e : E, e ≠ i → (if m = e then 1 else 0) + (if k = e then 1 else 0) = (0 : ℤ) →
      (if j = e then 1 else 0) + (if l = e then 1 else 0) = (2 : ℤ) →
      (θ (X' e) : FractionField R ω (Surface.edgeForm side)) =
        (1 + q • X i) * (1 + q ^ 3 • X i) * X e := fun e he hn hp => by
    rw [isHiattFlip_sq h h₁ h₂ hX' he hn hp, sub_zero, zero_smul, zero_add, ← hX, ← hX,
      show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, dilogRatio_natCast, dilogPoly_succ, dilogPoly_one,
      dilogFactor, hqu, show 2 * ((1 : ℕ) : ℤ) + 1 = ((3 : ℕ) : ℤ) from rfl, zpow_natCast,
      Units.val_pow_eq_pow_val, hqu]
  have c01 : ∀ e : E, e ≠ i → (if m = e then 1 else 0) + (if k = e then 1 else 0) = (1 : ℤ) →
      (if j = e then 1 else 0) + (if l = e then 1 else 0) = (0 : ℤ) →
      (θ (X' e) : FractionField R ω (Surface.edgeForm side)) =
        (1 + q • (X i)⁻¹)⁻¹ * X e := fun e he hn hp => by
    rw [isHiattFlip_sq h h₁ h₂ hX' he hn hp,
      (toFractionField_monomial_add_sq ω side (hσ e 1 0 hn hp) hX).1, zero_sub, dilogRatio_neg_one,
      ← hX, zpow_neg_one, ← smul_mul_assoc, ← mul_assoc, inv_one_add_mul_self (hu0 _), hinv,
      inv_inv, hqu]
  have c02 : ∀ e : E, e ≠ i → (if m = e then 1 else 0) + (if k = e then 1 else 0) = (2 : ℤ) →
      (if j = e then 1 else 0) + (if l = e then 1 else 0) = (0 : ℤ) →
      (θ (X' e) : FractionField R ω (Surface.edgeForm side)) =
        (1 + q • (X i)⁻¹)⁻¹ * (1 + q ^ 3 • (X i)⁻¹)⁻¹ * X e := fun e he hn hp => by
    have h4 : dilogRatio (ω ^ 4) (X i) (-2) =
        ((1 + (((ω ^ 4)⁻¹ : Rˣ) : R) • X i) * (1 + ((((ω ^ 4) ^ 3)⁻¹ : Rˣ) : R) • X i))⁻¹ := by
      rw [dilogRatio_eq_prod, if_neg (by decide), show (-(-2 : ℤ)).toNat = 2 from rfl]
      simp [List.range_succ, zpow_neg]
    have h5 : (((ω ^ 4) ^ (2 * (0 - 2) : ℤ) : Rˣ) : R) • (X i * X i) =
        (((ω ^ 4)⁻¹ : Rˣ) : R) • X i * (((((ω ^ 4) ^ 3)⁻¹ : Rˣ) : R) • X i) := by
      rw [smul_mul_smul_comm, ← Units.val_mul]
      congr 2
      group
    rw [isHiattFlip_sq h h₁ h₂ hX' he hn hp,
      (toFractionField_monomial_add_sq ω side (hσ e 2 0 hn hp) hX).2, ← smul_mul_assoc, h5,
      ← mul_assoc, ← hX, zero_sub, h4, inv_one_add_mul_inv_one_add_mul (hu0 _) (hu0 _)
        (((Commute.refl _).smul_left _).smul_right _), hinv, hinv, inv_inv, inv_inv,
      Units.val_pow_eq_pow_val (ω ^ 4), hqu]
  have c11 : ∀ e : E, e ≠ i → (if m = e then 1 else 0) + (if k = e then 1 else 0) = (1 : ℤ) →
      (if j = e then 1 else 0) + (if l = e then 1 else 0) = (1 : ℤ) →
      (θ (X' e) : FractionField R ω (Surface.edgeForm side)) = X i * X e := fun e he hn hp => by
    rw [isHiattFlip_sq h h₁ h₂ hX' he hn hp,
      (toFractionField_monomial_add_sq ω side (hσ e 1 1 hn hp) hX).1, sub_self, dilogRatio_zero,
      zpow_zero, Units.val_one, one_smul, one_mul]
  have hjl : j = l → l ≠ k ∧ l ≠ m := fun e =>
    ⟨fun e' => hT (f₁, k₁ + 1) (f₂, k₂ + 1) (f₂, k₂ + 2) (fun e => hf (congrArg Prod.fst e))
      (fun e => (hk k₂).2.2 (congrArg Prod.snd e)) (fun e => hf (congrArg Prod.fst e))
      (by simp only [h11, h21, e]) (by simp only [h21, h22, e']),
    fun e' => hT (f₁, k₁ + 1) (f₂, k₂ + 1) (f₁, k₁ + 2) (fun e => hf (congrArg Prod.fst e))
      (fun e => hf (congrArg Prod.fst e).symm) (fun e => (hk k₁).2.2 (congrArg Prod.snd e))
      (by simp only [h11, h21, e]) (by simp only [h21, h12, e'])⟩
  have hjk : j = k → k ≠ l ∧ k ≠ m := fun e =>
    ⟨fun e' => hT (f₁, k₁ + 1) (f₂, k₂ + 2) (f₂, k₂ + 1) (fun e => hf (congrArg Prod.fst e))
      (fun e => (hk k₂).2.2 (congrArg Prod.snd e).symm) (fun e => hf (congrArg Prod.fst e))
      (by simp only [h11, h22, e]) (by simp only [h22, h21, e']),
    fun e' => hT (f₁, k₁ + 1) (f₂, k₂ + 2) (f₁, k₁ + 2) (fun e => hf (congrArg Prod.fst e))
      (fun e => hf (congrArg Prod.fst e).symm) (fun e => (hk k₁).2.2 (congrArg Prod.snd e))
      (by simp only [h11, h22, e]) (by simp only [h22, h12, e'])⟩
  refine ⟨?_, fun e he => ?_, fun hd => ?_, fun e he => ?_, fun e he => ?_, fun e e' => ?_,
    fun e e' => ?_⟩
  · have hv : ∀ x : E, x ≠ i → (2 • Pi.single i 1 : E → ℤ) x = 0 := fun x hx => by
      simp [hx]
    rw [h.2.2.2 _ (Surface.two_nsmul_mem_balancedExponents side' _) (X' i) (hX' i), h10, h11, h12,
      h21, h22, hv j hji, hv m hmi, hv l hli, hv k hki,
      show ((0 : ℤ) - 0 + 0 - 0) / 2 = 0 from rfl, flipFactor, if_pos le_rfl, hX,
      inv_toFractionField_monomial]
    simp only [Int.toNat_zero, List.range_zero, List.map_nil, List.prod_nil, one_mul]
    congr 2
    ext x
    rcases eq_or_ne x i with rfl | hx
    · simp
    · rw [Function.update_of_ne hx, hv x hx, Pi.neg_apply, hv x hx, neg_zero]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at he
    exact c00 e he.1 (by simp [Ne.symm he.2.2.1, Ne.symm he.2.2.2.2])
      (by simp [Ne.symm he.2.1, Ne.symm he.2.2.2.1])
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true] at hd
    obtain ⟨⟨d1, d2, d3⟩, ⟨d4, d5⟩, d6⟩ := hd
    refine ⟨c10 j hji ?_ ?_, c01 k hki ?_ ?_, c10 l hli ?_ ?_, c01 m hmi ?_ ?_⟩ <;>
      simp [d1, d2, d3, d4, d5, d6, Ne.symm d1, Ne.symm d2, Ne.symm d3, Ne.symm d4, Ne.symm d5,
        Ne.symm d6]
  · obtain ⟨d1, d2⟩ := hjl e
    subst e
    refine ⟨c20 j hji ?_ ?_, c01 k hki ?_ ?_, c01 m hmi ?_ ?_⟩ <;>
      simp [d1, d2, he, Ne.symm d1, Ne.symm d2, Ne.symm he]
  · obtain ⟨d1, d2⟩ := hjk e
    subst e
    refine ⟨c11 j hji ?_ ?_, c10 l hli ?_ ?_, c01 m hmi ?_ ?_⟩ <;>
      simp [d1, d2, he, Ne.symm d1, Ne.symm d2, Ne.symm he]
  · obtain ⟨d1, d2⟩ := hjl e
    subst e e'
    refine ⟨c20 j hji ?_ ?_, c02 k hki ?_ ?_⟩ <;> simp [d1, Ne.symm d1]
  · obtain ⟨d1, d2⟩ := hjk e
    subst e e'
    refine ⟨c11 j hji ?_ ?_, c11 l hli ?_ ?_⟩ <;> simp [d1, Ne.symm d1]

end Checks
