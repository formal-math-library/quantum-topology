import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.GroupWithZero.Commute
import Mathlib.Algebra.GroupWithZero.Units.Lemmas
import Mathlib.Algebra.Group.Commute.Basic
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.Abel

/-!
# The pentagon recurrence in a division ring

In a division ring let `t` commute with two elements `x 0` and `x 1` such that
`x 1 * x 0 = t ^ 2 * (x 0 * x 1)`, and let `x (n + 2) = (1 + t * x (n + 1)) * (x n)⁻¹`. The
sequence `x` has period `5`. This is the relation of the quantum mutations of a feed of type
`A₂`: the composite of a mutation and the transposition of the two indices has order `5`.

## Main results

* `Cluster.pentagon_recurrence`: `x 5 = x 0` and `x 6 = x 1`.
* `Cluster.pentagon_iterate_two`: the fifth power of an endomorphism of a division ring given
  on two elements by the formulas of the quantum mutation of a feed of type `A₂` after the
  transposition of the indices fixes these elements.
* `Cluster.pentagon_iterate`: the same for the four elements and the formulas of the quantum
  mutation of the double of the feed.
-/

namespace Cluster

variable {D : Type*} [DivisionRing D]

/-- The pentagon recurrence. Let `t`, `x 0`, `x 1` be non-zero elements of a division ring such
that `t` commutes with `x 0` and `x 1` and `x 1 * x 0 = t ^ 2 * (x 0 * x 1)`, and let
`x (n + 2) = (1 + t * x (n + 1)) * (x n)⁻¹` for all `n`, the elements `x 2`, `x 3`, `x 4` being
non-zero. Then `x 5 = x 0` and `x 6 = x 1`. -/
theorem pentagon_recurrence {t : D} {x : ℕ → D} (ht : t ≠ 0) (ht0 : Commute t (x 0))
    (ht1 : Commute t (x 1)) (h01 : x 1 * x 0 = t ^ 2 * (x 0 * x 1))
    (hx : ∀ n, x (n + 2) = (1 + t * x (n + 1)) * (x n)⁻¹) (h0 : x 0 ≠ 0) (h1 : x 1 ≠ 0)
    (h2 : x 2 ≠ 0) (h3 : x 3 ≠ 0) (h4 : x 4 ≠ 0) : x 5 = x 0 ∧ x 6 = x 1 := by
  have hx2 : x 2 = (1 + t * x 1) * (x 0)⁻¹ := hx 0
  have hx3 : x 3 = (1 + t * x 2) * (x 1)⁻¹ := hx 1
  have hx4 : x 4 = (1 + t * x 3) * (x 2)⁻¹ := hx 2
  have hx5 : x 5 = (1 + t * x 4) * (x 3)⁻¹ := hx 3
  have hx6 : x 6 = (1 + t * x 5) * (x 4)⁻¹ := hx 4
  generalize x 0 = A at *
  generalize x 1 = B at *
  have ctA' : Commute t A⁻¹ := ht0.inv_right₀
  have ctB' : Commute t B⁻¹ := ht1.inv_right₀
  have ct2A' : Commute (t ^ 2) A⁻¹ := ctA'.pow_left 2
  have ct2B' : Commute (t ^ 2) B⁻¹ := ctB'.pow_left 2
  have ht2 : ∀ z : D, t⁻¹ * (t ^ 2 * z) = t * z := fun z => by
    rw [← mul_assoc, pow_two, ← mul_assoc, inv_mul_cancel₀ ht, one_mul]
  -- the commutation relations of the inverses
  have c2 : A⁻¹ * B = t ^ 2 * (B * A⁻¹) := by
    calc A⁻¹ * B = A⁻¹ * (B * A) * A⁻¹ := by
          rw [mul_assoc, mul_assoc, mul_inv_cancel₀ h0, mul_one]
      _ = A⁻¹ * (t ^ 2 * (A * B)) * A⁻¹ := by rw [h01]
      _ = t ^ 2 * (B * A⁻¹) := by
          rw [← mul_assoc, ← ct2A'.eq, mul_assoc (t ^ 2), ← mul_assoc A⁻¹, inv_mul_cancel₀ h0,
            one_mul, mul_assoc]
  have c3 : A * B⁻¹ = t ^ 2 * (B⁻¹ * A) := by
    calc A * B⁻¹ = B⁻¹ * (B * A) * B⁻¹ := by rw [inv_mul_cancel_left₀ h1]
      _ = B⁻¹ * (t ^ 2 * (A * B)) * B⁻¹ := by rw [h01]
      _ = t ^ 2 * (B⁻¹ * A) := by
          rw [← mul_assoc B⁻¹, ← ct2B'.eq, mul_assoc (t ^ 2), mul_assoc (t ^ 2), mul_assoc B⁻¹,
            mul_inv_cancel_right₀ h1]
  have c4 : B⁻¹ * A⁻¹ = t ^ 2 * (A⁻¹ * B⁻¹) := by
    have e := congrArg Inv.inv h01
    rw [mul_inv_rev, mul_inv_rev, mul_inv_rev] at e
    calc B⁻¹ * A⁻¹ = B⁻¹ * A⁻¹ * (t ^ 2)⁻¹ * t ^ 2 :=
          (inv_mul_cancel_right₀ (pow_ne_zero 2 ht) _).symm
      _ = A⁻¹ * B⁻¹ * t ^ 2 := by rw [← e]
      _ = t ^ 2 * (A⁻¹ * B⁻¹) := (ct2A'.mul_right ct2B').eq.symm
  -- closed forms
  have e3 : x 3 = B⁻¹ + t * (A⁻¹ * B⁻¹) + A⁻¹ := by
    have s : t * (t * B * A⁻¹) * B⁻¹ = A⁻¹ := by
      have s' : t * (t * B * A⁻¹) = A⁻¹ * B := by
        rw [c2, pow_two]
        simp only [mul_assoc]
      rw [s', mul_inv_cancel_right₀ h1]
    rw [hx3, hx2, add_mul 1 (t * _), one_mul, add_mul 1 (t * B), one_mul, mul_add, add_mul, s,
      mul_assoc t A⁻¹ B⁻¹, add_assoc]
  have e4 : x 4 = (1 + t⁻¹ * A) * B⁻¹ := by
    have s1 : B⁻¹ * ((1 + t * B) * A⁻¹) = B⁻¹ * A⁻¹ + t * A⁻¹ := by
      rw [add_mul, one_mul, mul_add, mul_assoc t B, ctB'.symm.left_comm,
        inv_mul_cancel_left₀ h1]
    have s2 : t⁻¹ * A * (B⁻¹ * A⁻¹ + t * A⁻¹) = t * B⁻¹ + 1 := by
      have s3 : t⁻¹ * A * (B⁻¹ * A⁻¹) = t * B⁻¹ := by
        rw [mul_assoc, ← mul_assoc A, c3, mul_assoc (t ^ 2), mul_assoc B⁻¹,
          mul_inv_cancel₀ h0, mul_one, ht2]
      have s4 : t⁻¹ * A * (t * A⁻¹) = 1 := by
        rw [mul_assoc, ht0.symm.left_comm, mul_inv_cancel₀ h0, mul_one, inv_mul_cancel₀ ht]
      rw [mul_add, s3, s4]
    have key : (1 + t⁻¹ * A) * B⁻¹ * x 2 = 1 + t * x 3 := by
      rw [hx2, e3, mul_assoc, s1, add_mul, one_mul, s2, c4, mul_add, mul_add, ← mul_assoc t t,
        ← pow_two]
      abel
    rw [hx4, ← key, mul_inv_cancel_right₀ h2]
  have e5 : x 5 = A := by
    have key : A * x 3 = 1 + t * x 4 := by
      rw [e3, e4, mul_add, mul_add, ht0.symm.left_comm, mul_inv_cancel_left₀ h0,
        mul_inv_cancel₀ h0, add_mul, one_mul, mul_add, mul_assoc t⁻¹, mul_inv_cancel_left₀ ht]
      abel
    rw [hx5, ← key, mul_inv_cancel_right₀ h3]
  have e6 : x 6 = B := by
    have key : B * x 4 = 1 + t * x 5 := by
      rw [e4, e5, add_mul, one_mul, mul_add, mul_inv_cancel₀ h1, mul_assoc t⁻¹,
        ht1.inv_left₀.symm.left_comm, ← mul_assoc B, h01, mul_assoc (t ^ 2),
        mul_inv_cancel_right₀ h1, ht2]
    rw [hx6, ← key, mul_inv_cancel_right₀ h4]
  exact ⟨e5, e6⟩

/-- The step of the pentagon recurrence for the products `b * u` and `a⁻¹ * v`, with the
parameter `t⁻¹`. Let `t`, `a`, `b`, `u`, `v` be non-zero elements of a division ring, `t`
commuting with the others, such that `b * a = t ^ 2 * (a * b)`, `b * v = t ^ 2 * (v * b)`,
and `a` commutes with `v`, `b` with `u`. If `1 + t * a⁻¹` is not zero, then the product of
`(1 + t * a⁻¹) * b⁻¹` and `(1 + t * (a * v⁻¹)) * (1 + t * a)⁻¹ * (v * u⁻¹)` is
`(1 + t⁻¹ * (a⁻¹ * v)) * (b * u)⁻¹`. -/
theorem pentagon_tilde_step {t a b u v : D} (ht : t ≠ 0) (hta : Commute t a)
    (htb : Commute t b) (htv : Commute t v) (ha : a ≠ 0) (hb : b ≠ 0) (hu : u ≠ 0)
    (hv : v ≠ 0) (hba : b * a = t ^ 2 * (a * b)) (hbv : b * v = t ^ 2 * (v * b))
    (hav : Commute a v) (hbu : Commute b u) (h2 : 1 + t * a⁻¹ ≠ 0) :
    (1 + t * a⁻¹) * b⁻¹ * ((1 + t * (a * v⁻¹)) * (1 + t * a)⁻¹ * (v * u⁻¹)) =
      (1 + t⁻¹ * (a⁻¹ * v)) * (b * u)⁻¹ := by
  have ht' : Commute t⁻¹ a := hta.inv_left₀
  have ht2 : ∀ z : D, t⁻¹ * (t ^ 2 * z) = t * z := fun z => by
    rw [← mul_assoc, pow_two, ← mul_assoc, inv_mul_cancel₀ ht, one_mul]
  -- `1 + t⁻¹ * a` is not zero
  have e1 : 1 + t * a⁻¹ = t * a⁻¹ * (1 + t⁻¹ * a) := by
    rw [mul_add, mul_one, mul_assoc, ← mul_assoc a⁻¹, ← ht'.inv_right₀.eq, mul_assoc t⁻¹,
      inv_mul_cancel₀ ha, mul_one, mul_inv_cancel₀ ht, add_comm]
  have h3 : 1 + t⁻¹ * a ≠ 0 := fun h => h2 (by rw [e1, h, mul_zero])
  -- `v * b` moves `1 + t⁻¹ * a` to `1 + t * a`
  have s1 : SemiconjBy (v * b) (1 + t⁻¹ * a) (1 + t * a) := by
    change v * b * (1 + t⁻¹ * a) = (1 + t * a) * (v * b)
    rw [mul_add, mul_one, add_mul, one_mul, mul_assoc v b, ← mul_assoc b, ← htb.inv_left₀.eq,
      mul_assoc t⁻¹, hba, ht2, mul_assoc t a, ← mul_assoc a v, hav.eq, mul_assoc v a,
      htv.left_comm]
  have s2 : (1 + t * a)⁻¹ * (v * b) = v * b * (1 + t⁻¹ * a)⁻¹ := s1.inv_right₀.eq.symm
  -- `b` commutes with `a * v⁻¹`
  have cbv : b * v⁻¹ = (t ^ 2)⁻¹ * (v⁻¹ * b) := by
    have e : v⁻¹ * (b * v) * v⁻¹ = v⁻¹ * (t ^ 2 * (v * b)) * v⁻¹ := by rw [hbv]
    rw [← mul_assoc, mul_inv_cancel_right₀ hv, ← mul_assoc v⁻¹, ← (htv.inv_right₀.pow_left 2).eq,
      mul_assoc (t ^ 2), inv_mul_cancel_left₀ hv, mul_assoc] at e
    rw [e, inv_mul_cancel_left₀ (pow_ne_zero 2 ht)]
  have cbp : Commute b (a * v⁻¹) := by
    change b * (a * v⁻¹) = a * v⁻¹ * b
    calc b * (a * v⁻¹) = t ^ 2 * (a * b) * v⁻¹ := by rw [← mul_assoc, hba]
      _ = t ^ 2 * (a * ((t ^ 2)⁻¹ * (v⁻¹ * b))) := by rw [← cbv]; simp only [mul_assoc]
      _ = t ^ 2 * ((t ^ 2)⁻¹ * (a * (v⁻¹ * b))) := by
          rw [((hta.pow_left 2).inv_left₀).symm.left_comm]
      _ = a * v⁻¹ * b := by rw [mul_inv_cancel_left₀ (pow_ne_zero 2 ht), mul_assoc]
  have cbp' : Commute b⁻¹ (1 + t * (a * v⁻¹)) :=
    ((Commute.one_right b).add_right (htb.symm.mul_right cbp)).inv_left₀
  -- `b⁻¹ * (v * b) = (t ^ 2)⁻¹ * v`
  have s3 : b⁻¹ * (v * b) = (t ^ 2)⁻¹ * v := by
    have e : v * b = (t ^ 2)⁻¹ * (b * v) := by
      rw [hbv, inv_mul_cancel_left₀ (pow_ne_zero 2 ht)]
    rw [e, ((htb.pow_left 2).inv_left₀.symm.inv_left₀).left_comm, inv_mul_cancel_left₀ hb]
  -- `v` commutes with `(1 + t⁻¹ * a)⁻¹`, and `1 + t⁻¹ * a` with `1 + t * (a * v⁻¹)`
  have cv : Commute v (1 + t⁻¹ * a)⁻¹ :=
    ((Commute.one_right v).add_right (htv.inv_left₀.symm.mul_right hav.symm)).inv_right₀
  have cap : Commute (1 + t⁻¹ * a) (1 + t * (a * v⁻¹)) := by
    have c1 : Commute (t⁻¹ * a) (a * v⁻¹) :=
      (hta.inv_left₀.mul_right htv.inv_left₀.inv_right₀).mul_left
        ((Commute.refl a).mul_right hav.inv_right₀)
    have c2 : Commute (t⁻¹ * a) t := ((Commute.refl t).inv_left₀).mul_left hta.symm
    exact (Commute.one_left _).add_left ((Commute.one_right _).add_right (c2.mul_right c1))
  -- the product with `b * u`
  have key : (1 + t * a⁻¹) * b⁻¹ * ((1 + t * (a * v⁻¹)) * (1 + t * a)⁻¹ * (v * u⁻¹)) *
      (b * u) = 1 + t⁻¹ * (a⁻¹ * v) := by
    have k1 : v * u⁻¹ * (b * u) = v * b := by
      rw [hbu.eq, mul_assoc, inv_mul_cancel_left₀ hu]
    calc (1 + t * a⁻¹) * b⁻¹ * ((1 + t * (a * v⁻¹)) * (1 + t * a)⁻¹ * (v * u⁻¹)) * (b * u)
        = (1 + t * a⁻¹) * (b⁻¹ * (1 + t * (a * v⁻¹))) * ((1 + t * a)⁻¹ * (v * b)) := by
          rw [← k1]
          simp only [mul_assoc]
      _ = (1 + t * a⁻¹) * ((1 + t * (a * v⁻¹)) * b⁻¹) * (v * b * (1 + t⁻¹ * a)⁻¹) := by
          rw [cbp'.eq, s2]
      _ = (1 + t * a⁻¹) * (1 + t * (a * v⁻¹)) * ((t ^ 2)⁻¹ * v) * (1 + t⁻¹ * a)⁻¹ := by
          rw [← s3]
          simp only [mul_assoc]
      _ = (t ^ 2)⁻¹ * (t * a⁻¹ * (1 + t * (a * v⁻¹))) * v := by
          rw [mul_assoc _ ((t ^ 2)⁻¹ * v), mul_assoc (t ^ 2)⁻¹ v, cv.eq, e1]
          have k2 : t * a⁻¹ * (1 + t⁻¹ * a) * (1 + t * (a * v⁻¹)) *
              ((t ^ 2)⁻¹ * ((1 + t⁻¹ * a)⁻¹ * v)) =
              (t ^ 2)⁻¹ * (t * a⁻¹ * ((1 + t * (a * v⁻¹)) * ((1 + t⁻¹ * a) *
                (1 + t⁻¹ * a)⁻¹))) * v := by
            rw [mul_assoc (t * a⁻¹), cap.eq]
            have c5 : Commute (t ^ 2)⁻¹ (t * a⁻¹ * ((1 + t * (a * v⁻¹)) * (1 + t⁻¹ * a))) := by
              have ca : Commute (t ^ 2)⁻¹ a := (hta.pow_left 2).inv_left₀
              have cv' : Commute (t ^ 2)⁻¹ v := (htv.pow_left 2).inv_left₀
              have ct : Commute (t ^ 2)⁻¹ t := ((Commute.refl t).pow_left 2).inv_left₀
              have ct' : Commute (t ^ 2)⁻¹ t⁻¹ := ct.inv_right₀
              exact (ct.mul_right ca.inv_right₀).mul_right
                (((Commute.one_right _).add_right
                  (ct.mul_right (ca.mul_right cv'.inv_right₀))).mul_right
                  ((Commute.one_right _).add_right (ct'.mul_right ca)))
            rw [← mul_assoc _ (t ^ 2)⁻¹, ← c5.eq]
            simp only [mul_assoc]
          rw [k2, mul_inv_cancel₀ h3, mul_one]
      _ = 1 + t⁻¹ * (a⁻¹ * v) := by
          have k3 : (1 + t * (a * v⁻¹)) * v = v + t * a := by
            rw [add_mul, one_mul, mul_assoc, mul_assoc, inv_mul_cancel₀ hv, mul_one]
          have k4 : ∀ z : D, (t ^ 2)⁻¹ * (t * z) = t⁻¹ * z := fun z => by
            rw [pow_two, mul_inv_rev, mul_assoc, inv_mul_cancel_left₀ ht]
          rw [mul_assoc, mul_assoc (t * a⁻¹), k3, mul_assoc t, k4, mul_add, mul_add,
            hta.inv_right₀.symm.left_comm, inv_mul_cancel₀ ha, mul_one, inv_mul_cancel₀ ht,
            add_comm]
  rw [← key, mul_inv_cancel_right₀ (mul_ne_zero hb hu)]

/-- The pentagon relation for the quantum mutation of a feed of type `A₂`, for elements of a
division ring. Let `t`, `a`, `b` be non-zero elements, `t` commuting with the others, such that
`b * a = t ^ 2 * (a * b)`. If an endomorphism `Φ` of the division ring fixes `t` and sends `a`
to `b * (1 + t * a⁻¹)⁻¹` and `b` to `a⁻¹`, then its fifth power fixes `a` and `b`. -/
theorem pentagon_iterate_two (Φ : D →+* D) {t a b : D} (ht : t ≠ 0) (hta : Commute t a)
    (htb : Commute t b) (ha : a ≠ 0) (hb : b ≠ 0) (hba : b * a = t ^ 2 * (a * b))
    (hΦt : Φ t = t) (hΦa : Φ a = b * (1 + t * a⁻¹)⁻¹) (hΦb : Φ b = a⁻¹) :
    Φ^[5] a = a ∧ Φ^[5] b = b := by
  have hne : ∀ (n : ℕ) (z : D), z ≠ 0 → Φ^[n] z ≠ 0 := fun n z hz => by
    rw [← RingHom.coe_pow]
    exact (map_ne_zero (Φ ^ n)).2 hz
  have hfix : ∀ n : ℕ, (Φ ^ n) t = t := fun n => by
    rw [RingHom.coe_pow]
    exact Function.iterate_fixed hΦt n
  have hstep : ∀ (n : ℕ) (y z : D),
      Φ^[n] ((1 + t * y) * z⁻¹) = (1 + t * Φ^[n] y) * (Φ^[n] z)⁻¹ := fun n y z => by
    rw [← RingHom.coe_pow, map_mul, map_add, map_one, map_mul, map_inv₀, hfix n]
  have hΦa' : (Φ a)⁻¹ = (1 + t * a⁻¹) * b⁻¹ := by rw [hΦa, mul_inv_rev, inv_inv]
  have hab' : a⁻¹ * b = t ^ 2 * (b * a⁻¹) := by
    calc a⁻¹ * b = a⁻¹ * (b * a) * a⁻¹ := by rw [mul_assoc, mul_inv_cancel_right₀ ha]
      _ = t ^ 2 * (b * a⁻¹) := by
          rw [hba, ← mul_assoc a⁻¹, ← (hta.inv_right₀.pow_left 2).eq, mul_assoc (t ^ 2),
            inv_mul_cancel_left₀ ha, mul_assoc]
  have rec1 : ∀ n, Φ^[n + 2] b = (1 + t * Φ^[n + 1] b) * (Φ^[n] b)⁻¹ := fun n => by
    have e : Φ^[2] b = (1 + t * Φ^[1] b) * b⁻¹ := by
      change Φ (Φ b) = (1 + t * Φ b) * b⁻¹
      rw [hΦb, map_inv₀, hΦa']
    rw [Function.iterate_add_apply, e, hstep n, ← Function.iterate_add_apply]
  obtain ⟨hb5, hb6⟩ := pentagon_recurrence (x := fun n => Φ^[n] b) ht htb
    (show Commute t (Φ b) by rw [hΦb]; exact hta.inv_right₀)
    (show Φ b * b = t ^ 2 * (b * Φ b) by rw [hΦb, hab']) rec1 hb (hne 1 b hb) (hne 2 b hb)
    (hne 3 b hb) (hne 4 b hb)
  refine ⟨?_, hb5⟩
  have e : Φ^[5] (Φ b) = Φ b := hb6
  rw [hΦb, ← RingHom.coe_pow, map_inv₀, inv_inj] at e
  rw [← RingHom.coe_pow]
  exact e

/-- The pentagon relation for the quantum mutation of the double of a feed of type `A₂`, for
elements of a division ring. Let `t`, `a`, `b`, `u`, `v` be non-zero elements, `t` commuting
with the others, such that `b * a = t ^ 2 * (a * b)`, `a * u = t ^ 2 * (u * a)`,
`b * v = t ^ 2 * (v * b)`, and `a` commutes with `v`, `b` with `u` and `u` with `v`. If an
endomorphism `Φ` of the division ring fixes `t` and sends `a` to `b * (1 + t * a⁻¹)⁻¹`, `b` to
`a⁻¹`, `u` to `v` and `v` to `(1 + t * (a * v⁻¹)) * (1 + t * a)⁻¹ * (v * u⁻¹)`, then its fifth
power fixes `a`, `b`, `u` and `v`. -/
theorem pentagon_iterate (Φ : D →+* D) {t a b u v : D} (ht : t ≠ 0) (hta : Commute t a)
    (htb : Commute t b) (htu : Commute t u) (htv : Commute t v) (ha : a ≠ 0) (hb : b ≠ 0)
    (hu : u ≠ 0) (hv : v ≠ 0) (hba : b * a = t ^ 2 * (a * b))
    (hau : a * u = t ^ 2 * (u * a)) (hbv : b * v = t ^ 2 * (v * b)) (hav : Commute a v)
    (hbu : Commute b u) (huv : Commute u v) (hΦt : Φ t = t)
    (hΦa : Φ a = b * (1 + t * a⁻¹)⁻¹) (hΦb : Φ b = a⁻¹) (hΦu : Φ u = v)
    (hΦv : Φ v = (1 + t * (a * v⁻¹)) * (1 + t * a)⁻¹ * (v * u⁻¹)) :
    Φ^[5] a = a ∧ Φ^[5] b = b ∧ Φ^[5] u = u ∧ Φ^[5] v = v := by
  have hne : ∀ (n : ℕ) (z : D), z ≠ 0 → Φ^[n] z ≠ 0 := fun n z hz => by
    rw [← RingHom.coe_pow]
    exact (map_ne_zero (Φ ^ n)).2 hz
  have hfix : ∀ n : ℕ, (Φ ^ n) t = t := fun n => by
    rw [RingHom.coe_pow]
    exact Function.iterate_fixed hΦt n
  have hstep : ∀ (n : ℕ) (s y z : D), (Φ ^ n) s = s →
      Φ^[n] ((1 + s * y) * z⁻¹) = (1 + s * Φ^[n] y) * (Φ^[n] z)⁻¹ := fun n s y z hs => by
    rw [← RingHom.coe_pow, map_mul, map_add, map_one, map_mul, map_inv₀, hs]
  have h2 : 1 + t * a⁻¹ ≠ 0 := fun h =>
    (map_ne_zero Φ).2 ha (by rw [hΦa, h, inv_zero, mul_zero])
  have hΦa' : (Φ a)⁻¹ = (1 + t * a⁻¹) * b⁻¹ := by rw [hΦa, mul_inv_rev, inv_inv]
  have cT : ∀ {z : D}, Commute t z → Commute (t ^ 2) z := fun h => h.pow_left 2
  have hT : t ^ 2 ≠ 0 := pow_ne_zero 2 ht
  -- the generators `a` and `b`
  obtain ⟨ha5, hb5⟩ := pentagon_iterate_two Φ ht hta htb ha hb hba hΦt hΦa hΦb
  have hab' : a⁻¹ * b = t ^ 2 * (b * a⁻¹) := by
    calc a⁻¹ * b = a⁻¹ * (b * a) * a⁻¹ := by rw [mul_assoc, mul_inv_cancel_right₀ ha]
      _ = t ^ 2 * (b * a⁻¹) := by
          rw [hba, ← mul_assoc a⁻¹, ← (cT hta.inv_right₀).eq, mul_assoc (t ^ 2),
            inv_mul_cancel_left₀ ha, mul_assoc]
  -- the products `b * u` and `a⁻¹ * v`
  have hw1 : Φ (b * u) = a⁻¹ * v := by rw [map_mul, hΦb, hΦu]
  have hw2 : Φ (a⁻¹ * v) = (1 + t⁻¹ * (a⁻¹ * v)) * (b * u)⁻¹ := by
    rw [map_mul, map_inv₀, hΦa', hΦv]
    exact pentagon_tilde_step ht hta htb htv ha hb hu hv hba hbv hav hbu h2
  have hfix' : ∀ n : ℕ, (Φ ^ n) t⁻¹ = t⁻¹ := fun n => by rw [map_inv₀, hfix n]
  have rec2 : ∀ n, Φ^[n + 2] (b * u) =
      (1 + t⁻¹ * Φ^[n + 1] (b * u)) * (Φ^[n] (b * u))⁻¹ := fun n => by
    have e : Φ^[2] (b * u) = (1 + t⁻¹ * Φ^[1] (b * u)) * (b * u)⁻¹ := by
      change Φ (Φ (b * u)) = (1 + t⁻¹ * Φ (b * u)) * (b * u)⁻¹
      rw [hw1, hw2]
    rw [Function.iterate_add_apply, e, hstep n t⁻¹ _ _ (hfix' n), ← Function.iterate_add_apply]
  have hbu0 : b * u ≠ 0 := mul_ne_zero hb hu
  have hvb : v * b = (t ^ 2)⁻¹ * (b * v) := by rw [hbv, inv_mul_cancel_left₀ hT]
  have hua : u * a⁻¹ = t ^ 2 * (a⁻¹ * u) := by
    calc u * a⁻¹ = a⁻¹ * (a * u) * a⁻¹ := by rw [inv_mul_cancel_left₀ ha]
      _ = t ^ 2 * (a⁻¹ * u) := by
          rw [hau, ← mul_assoc a⁻¹, ← (cT hta.inv_right₀).eq, mul_assoc (t ^ 2),
            mul_assoc (t ^ 2), mul_assoc a⁻¹, mul_inv_cancel_right₀ ha]
  have hcomm : a⁻¹ * v * (b * u) = t⁻¹ ^ 2 * (b * u * (a⁻¹ * v)) := by
    have l : a⁻¹ * v * (b * u) = b * a⁻¹ * (u * v) := by
      calc a⁻¹ * v * (b * u) = a⁻¹ * (v * b) * u := by simp only [mul_assoc]
        _ = (t ^ 2)⁻¹ * (a⁻¹ * b) * (v * u) := by
            rw [hvb, (cT hta.inv_right₀).inv_left₀.symm.left_comm]
            simp only [mul_assoc]
        _ = b * a⁻¹ * (u * v) := by
            rw [hab', inv_mul_cancel_left₀ hT, huv.eq]
    have r : t⁻¹ ^ 2 * (b * u * (a⁻¹ * v)) = b * a⁻¹ * (u * v) := by
      calc t⁻¹ ^ 2 * (b * u * (a⁻¹ * v)) = t⁻¹ ^ 2 * (b * (u * a⁻¹) * v) := by
            simp only [mul_assoc]
        _ = t⁻¹ ^ 2 * (t ^ 2 * (b * a⁻¹ * (u * v))) := by
            rw [hua, (cT htb).symm.left_comm]
            simp only [mul_assoc]
        _ = b * a⁻¹ * (u * v) := by rw [inv_pow, inv_mul_cancel_left₀ hT]
    rw [l, r]
  obtain ⟨hw5, hw6⟩ := pentagon_recurrence (x := fun n => Φ^[n] (b * u)) (inv_ne_zero ht)
    (htb.mul_right htu).inv_left₀
    (show Commute t⁻¹ (Φ (b * u)) by
      rw [hw1]
      exact (hta.inv_right₀.mul_right htv).inv_left₀)
    (show Φ (b * u) * (b * u) = t⁻¹ ^ 2 * (b * u * Φ (b * u)) by rw [hw1, hcomm]) rec2 hbu0
    (hne 1 _ hbu0) (hne 2 _ hbu0) (hne 3 _ hbu0) (hne 4 _ hbu0)
  have hu5 : Φ^[5] u = u := by
    have e : Φ^[5] (b * u) = b * u := hw5
    rw [← RingHom.coe_pow, map_mul, RingHom.coe_pow, hb5] at e
    exact mul_left_cancel₀ hb e
  have hv5 : Φ^[5] v = v := by
    have e : Φ^[5] (Φ (b * u)) = Φ (b * u) := hw6
    rw [hw1, ← RingHom.coe_pow, map_mul, map_inv₀, RingHom.coe_pow, ha5] at e
    exact mul_left_cancel₀ (inv_ne_zero ha) e
  exact ⟨ha5, hb5, hu5, hv5⟩

end Cluster
