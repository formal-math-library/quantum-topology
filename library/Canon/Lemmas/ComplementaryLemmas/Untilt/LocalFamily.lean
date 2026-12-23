/-
Families of elements of perfect valuation rings over a topological space.
-/
import Mathlib.RingTheory.Valuation.ValuationRing
import Mathlib.Topology.Order
import Mathlib.FieldTheory.Perfect

/-!
# Families of elements of perfect valuation rings

Let `κ x` be perfect valuation rings of characteristic `p`, one for each point `x` of a topological
space `X`, and let `B` be a ring with maps to all of them, such that the sets of the points at which
an element `b` of `B` is nonzero and divides an element `a` are open. For a point `x₀` we consider
the families of elements of the rings `κ x` that near `x₀` are `p`-power roots of fractions of
elements of `B`. They form a perfect ring.

## Main definitions

* `ComplementaryLemmas.Untilt.localFamilies`: the ring of these families.

## Main results

* `ComplementaryLemmas.Untilt.IsLocalFamily.eventually_dvd`: if one family divides another at `x₀`, then
  near `x₀`.
* `ComplementaryLemmas.Untilt.exists_mul_eq`: then there is a quotient near `x₀`.
-/

open Topology Filter

namespace ComplementaryLemmas.Untilt

variable {p : ℕ} [Fact p.Prime] {X : Type*} [TopologicalSpace X] {κ : X → Type*}
  [∀ x, CommRing (κ x)] {B : Type*} [CommRing B] (e : ∀ x, B →+* κ x)

/-- A family of elements of the rings `κ x` that near `x₀` is a `p`-power root of a fraction of
elements of `B`. -/
def IsLocalFamily (p : ℕ) (x₀ : X) (a : ∀ x, κ x) : Prop :=
  ∃ (k : ℕ) (u v : B), e x₀ v ≠ 0 ∧ ∀ᶠ x in 𝓝 x₀, a x ^ p ^ k * e x v = e x u

variable {e} {x₀ : X} {a b : ∀ x, κ x} [∀ x, IsDomain (κ x)]

omit [Fact p.Prime] in
/-- The exponent of a family may be increased. -/
theorem IsLocalFamily.exists_add (ha : IsLocalFamily e p x₀ a) :
    ∃ k : ℕ, ∀ l : ℕ, ∃ u v : B, e x₀ v ≠ 0 ∧ ∀ᶠ x in 𝓝 x₀, a x ^ p ^ (k + l) * e x v = e x u := by
  obtain ⟨k, u, v, hv, h⟩ := ha
  refine ⟨k, fun l => ⟨u ^ p ^ l, v ^ p ^ l, ?_, h.mono fun x hx => ?_⟩⟩
  · rw [map_pow]
    exact pow_ne_zero _ hv
  · rw [map_pow, map_pow, ← hx, mul_pow, ← pow_mul, pow_add]

omit [Fact p.Prime] in
/-- Two families have a common exponent. -/
theorem IsLocalFamily.exists_common (ha : IsLocalFamily e p x₀ a) (hb : IsLocalFamily e p x₀ b) :
    ∃ (k : ℕ) (u v w z : B), e x₀ v ≠ 0 ∧ e x₀ z ≠ 0 ∧ ∀ᶠ x in 𝓝 x₀,
      a x ^ p ^ k * e x v = e x u ∧ b x ^ p ^ k * e x z = e x w := by
  obtain ⟨k, hk⟩ := ha.exists_add
  obtain ⟨l, hl⟩ := hb.exists_add
  obtain ⟨u, v, hv, h⟩ := hk l
  obtain ⟨w, z, hz, h'⟩ := hl k
  rw [add_comm l k] at h'
  exact ⟨k + l, u, v, w, z, hv, hz, h.and h'⟩

/-- In a valuation ring an element divides another if some of its powers does. -/
theorem dvd_of_pow_dvd {A : Type*} [CommRing A] [IsDomain A] [ValuationRing A] {a b : A} {n : ℕ}
    (hn : n ≠ 0) (h : b ^ n ∣ a ^ n) : b ∣ a := by
  refine (ValuationRing.dvd_total b a).elim id fun ⟨c, hc⟩ => ?_
  by_cases ha : a = 0
  · exact ha ▸ dvd_zero b
  · rw [hc, mul_pow, ← mul_one (a ^ n), mul_assoc, one_mul,
      mul_dvd_mul_iff_left (pow_ne_zero n ha)] at h
    exact hc ▸ ((isUnit_pow_iff hn).1 (isUnit_of_dvd_one h)).mul_right_dvd.2 dvd_rfl

section Open

variable [∀ x, ValuationRing (κ x)] (he : ∀ a b : B, IsOpen {x | e x b ∣ e x a ∧ e x b ≠ 0})
include he

/-- If `b` divides `a` at a point and is not zero there, then this holds at all points near it. -/
theorem IsLocalFamily.eventually_dvd (ha : IsLocalFamily e p x₀ a) (hb : IsLocalFamily e p x₀ b)
    (h : b x₀ ∣ a x₀) (h0 : b x₀ ≠ 0) : ∀ᶠ x in 𝓝 x₀, b x ∣ a x ∧ b x ≠ 0 := by
  obtain ⟨k, u, v, w, z, hv, hz, hab⟩ := ha.exists_common hb
  have hk : p ^ k ≠ 0 := pow_ne_zero k (Fact.out : p.Prime).ne_zero
  have h1 := hab.self_of_nhds
  have h2 : e x₀ (w * v) ∣ e x₀ (u * z) := by
    rw [map_mul, map_mul, ← h1.1, ← h1.2, mul_assoc, mul_assoc, mul_comm (e x₀ z)]
    exact mul_dvd_mul_right (pow_dvd_pow_of_dvd h _) _
  have h3 : e x₀ (w * v) ≠ 0 := by
    rw [map_mul, ← h1.2]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ h0) hz) hv
  filter_upwards [(he _ _).mem_nhds ⟨h2, h3⟩, hab, (he v v).mem_nhds ⟨dvd_rfl, hv⟩,
    (he z z).mem_nhds ⟨dvd_rfl, hz⟩] with x hx hab hv hz
  obtain ⟨h4, h5⟩ := hx
  rw [map_mul, ← hab.2] at h4 h5
  refine ⟨?_, fun h => h5 (by rw [h, zero_pow hk, zero_mul, zero_mul])⟩
  rw [map_mul, ← hab.1, mul_assoc, mul_assoc, mul_comm (e x z)] at h4
  exact dvd_of_pow_dvd hk ((mul_dvd_mul_iff_right (mul_ne_zero hv.2 hz.2)).1 h4)

end Open

variable (e p x₀) [∀ x, CharP (κ x) p]

/-- The ring of the families of elements of the rings `κ x` that near `x₀` are `p`-power roots of
fractions of elements of `B`. -/
def localFamilies : Subring (∀ x, κ x) where
  carrier := {a | IsLocalFamily e p x₀ a}
  one_mem' := ⟨0, 1, 1, by rw [map_one]; exact one_ne_zero, .of_forall fun x => by
    rw [map_one, Pi.one_apply, one_pow, one_mul]⟩
  zero_mem' := ⟨0, 0, 1, by rw [map_one]; exact one_ne_zero, .of_forall fun x => by
    rw [map_zero, Pi.zero_apply, pow_zero, pow_one, zero_mul]⟩
  mul_mem' := by
    rintro a b ha hb
    obtain ⟨k, u, v, w, z, hv, hz, h⟩ := IsLocalFamily.exists_common ha hb
    refine ⟨k, u * w, v * z, ?_, h.mono fun x hx => ?_⟩
    · rw [map_mul]
      exact mul_ne_zero hv hz
    · rw [map_mul, map_mul, ← hx.1, ← hx.2, Pi.mul_apply]
      ring
  add_mem' := by
    rintro a b ha hb
    obtain ⟨k, u, v, w, z, hv, hz, h⟩ := IsLocalFamily.exists_common ha hb
    refine ⟨k, u * z + w * v, v * z, ?_, h.mono fun x hx => ?_⟩
    · rw [map_mul]
      exact mul_ne_zero hv hz
    · rw [map_add, map_mul, map_mul, map_mul, ← hx.1, ← hx.2, Pi.add_apply, add_pow_char_pow]
      ring
  neg_mem' := by
    rintro a ⟨k, u, v, hv, h⟩
    refine ⟨k, -u, v, hv, h.mono fun x hx => ?_⟩
    rw [map_neg, ← hx, Pi.neg_apply, neg_pow, neg_one_pow_char_pow]
    ring

instance : Nontrivial (localFamilies p e x₀) :=
  ⟨0, 1, fun h => zero_ne_one (congrFun (congrArg Subtype.val h) x₀)⟩

instance : IsReduced (localFamilies p e x₀) :=
  isReduced_of_injective (localFamilies p e x₀).subtype Subtype.val_injective

instance : CharP (localFamilies p e x₀) p :=
  (CharP.charP_iff_prime_eq_zero Fact.out).2
    (Subtype.ext (funext fun x => CharP.cast_eq_zero (κ x) p))

instance [∀ x, PerfectRing (κ x) p] : PerfectRing (localFamilies p e x₀) p := by
  refine .ofSurjective _ p fun a => ?_
  choose b hb using fun x => surjective_frobenius (κ x) p (a.1 x)
  refine ⟨⟨b, ?_⟩, Subtype.ext (funext hb)⟩
  obtain ⟨k, u, v, hv, h⟩ := a.2
  refine ⟨k + 1, u, v, hv, h.mono fun x hx => ?_⟩
  rw [← hx, ← hb, frobenius_def, ← pow_mul, pow_succ']

/-- The value of a family at a point. -/
def familyAt (x : X) : localFamilies p e x₀ →+* κ x :=
  (Pi.evalRingHom κ x).comp (localFamilies p e x₀).subtype

/-- The family of the images of an element of `B`. -/
def familyOf : B →+* localFamilies p e x₀ :=
  (RingHom.pi e).codRestrict _ fun b => ⟨0, b, 1, by rw [map_one]; exact one_ne_zero,
    .of_forall fun x => by rw [map_one, mul_one, pow_zero, pow_one, RingHom.pi_apply]⟩

variable {p e x₀} [∀ x, ValuationRing (κ x)]
  (he : ∀ a b : B, IsOpen {x | e x b ∣ e x a ∧ e x b ≠ 0})
include he

/-- If a family divides another at a point and is not zero there, then there is a quotient near
this point. -/
theorem exists_mul_eq {a b : localFamilies p e x₀}
    (h : familyAt p e x₀ x₀ b ∣ familyAt p e x₀ x₀ a) (h0 : familyAt p e x₀ x₀ b ≠ 0) :
    ∃ d : localFamilies p e x₀, ∀ᶠ x in 𝓝 x₀,
      familyAt p e x₀ x a = familyAt p e x₀ x b * familyAt p e x₀ x d := by
  have hab := IsLocalFamily.eventually_dvd he a.2 b.2 h h0
  have hd : ∀ x, ∃ d, b.1 x ∣ a.1 x → a.1 x = b.1 x * d := fun x => by
    by_cases h : b.1 x ∣ a.1 x
    · exact h.imp fun _ h _ => h
    · exact ⟨0, fun h' => absurd h' h⟩
  choose d hd using hd
  refine ⟨⟨d, ?_⟩, hab.mono fun x hx => hd x hx.1⟩
  obtain ⟨k, u, v, w, z, hv, hz, huw⟩ := a.2.exists_common b.2
  refine ⟨k, u * z, v * w, ?_, ?_⟩
  · rw [map_mul, ← huw.self_of_nhds.2]
    exact mul_ne_zero hv (mul_ne_zero (pow_ne_zero _ h0) hz)
  · filter_upwards [huw, hab] with x hx hab
    rw [map_mul, map_mul, ← hx.1, ← hx.2, hd x hab.1]
    ring

end ComplementaryLemmas.Untilt
