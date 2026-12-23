import Canon.Lemmas.Braid.BandEmbedding
import Canon.Lemmas.Garside.BandCancel
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# Shifting the indices of band generators

In the monoid of positive band words on `n` strands, a generator moves through the element `δ`
at the cost of raising both of its strands by one, cyclically:
`a t s * δ = δ * a (t + 1) (s + 1)`, where the strand `n - 1` is followed by the strand `0`.
Since the monoid is cancellative, the band relations are therefore preserved when all strands
are raised by one, or lowered by one, and this gives two endomorphisms of the monoid, inverse to
each other.

## Main results

* `Braid.BandMonoid.a_mul_delta`: `a t s * δ = δ * a (t + 1) (s + 1)`.
* `Braid.BandMonoid.shiftHom`, `Braid.BandMonoid.unshiftHom`: the endomorphisms that raise and
  lower the strands of every generator, with their values on generators.
* `Braid.BandMonoid.toBraidGroup_delta`: the comparison homomorphism sends `δ` to the element
  `δ_n` of the braid group.
* `Braid.inv_dualGarside_mul_band_mul`: in the braid group,
  `δ⁻¹ * a t s * δ = a (t + 1) (s + 1)`.
-/

namespace Braid

open BraidGroup

variable {n : ℕ}

/-- The cyclic shift of `Fin n` sends `x` to `x + 1`, and the last element to `0`. -/
theorem val_finRotate_eq_ite (x : Fin n) :
    (finRotate n x).val = if x.val + 1 = n then 0 else x.val + 1 := by
  obtain _ | m := n
  · exact x.elim0
  rw [coe_finRotate]
  by_cases h : x = Fin.last m
  · rw [if_pos h, if_pos (by rw [h, Fin.val_last])]
  · rw [if_neg h, if_neg fun h' => h (Fin.ext (by rw [Fin.val_last]; omega))]

namespace BandMonoid

/-- A generator of two strands `s < t` moves through `δ` and has both strands raised. -/
theorem a_mul_delta_of_lt {t s : Fin n} (h : s < t) :
    a t s * delta n = delta n * a (finRotate n t) (finRotate n s) := by
  have hlt : s.val < t.val := h
  have htn := t.isLt
  have es : finRotate n s = ⟨s.val + 1, by omega⟩ :=
    Fin.ext (by rw [val_finRotate_eq_ite, if_neg (by omega)])
  rcases Nat.lt_or_ge (t.val + 1) n with ht | ht
  · have et : finRotate n t = ⟨t.val + 1, ht⟩ :=
      Fin.ext (by rw [val_finRotate_eq_ite, if_neg (by omega)])
    have key := (aNat_rel n).mul_delta hlt (show t.val < n - 1 by omega)
    rw [aNat_val, aNat_of_lt ht (show s.val + 1 < n by omega)] at key
    rw [es, et]
    exact key
  · have et : finRotate n t = ⟨0, by omega⟩ :=
      Fin.ext (by rw [val_finRotate_eq_ite, if_pos (by omega)])
    have key := (aNat_rel n).mul_delta_top (show s.val < n - 1 by omega)
    have e : aNat n (n - 1) s.val = a t s := by
      rw [aNat_of_lt (show n - 1 < n by omega) s.isLt]
      congr 1
      exact Fin.ext (by simp only; omega)
    rw [e, aNat_of_lt (show s.val + 1 < n by omega) (show 0 < n by omega)] at key
    rw [es, et, a_comm ⟨0, _⟩]
    exact key

/-- Every generator moves through `δ` and has both strands raised by one, cyclically:
`a t s * δ = δ * a (t + 1) (s + 1)`. -/
theorem a_mul_delta (t s : Fin n) :
    a t s * delta n = delta n * a (finRotate n t) (finRotate n s) := by
  rcases lt_trichotomy s t with h | h | h
  · exact a_mul_delta_of_lt h
  · subst h
    rw [a_self, a_self, one_mul, mul_one]
  · rw [a_comm t s, a_comm (finRotate n t)]
    exact a_mul_delta_of_lt h

/-- A product of two generators moves through `δ` and has all strands raised. -/
theorem a_mul_a_mul_delta (t s r q : Fin n) :
    a t s * a r q * delta n =
      delta n * (a (finRotate n t) (finRotate n s) * a (finRotate n r) (finRotate n q)) := by
  rw [mul_assoc, a_mul_delta r q, ← mul_assoc, a_mul_delta t s, mul_assoc]

/-- A product of two generators with lowered strands moves through `δ` from the right. -/
theorem delta_mul_a_mul_a (t s r q : Fin n) :
    a ((finRotate n).symm t) ((finRotate n).symm s) *
        a ((finRotate n).symm r) ((finRotate n).symm q) * delta n =
      delta n * (a t s * a r q) := by
  rw [a_mul_a_mul_delta]
  simp only [Equiv.apply_symm_apply]

/-- The endomorphism of the monoid of positive band words that raises both strands of every
generator by one, the strand `n - 1` being followed by the strand `0`. -/
def shiftHom (n : ℕ) : BandMonoid n →* BandMonoid n :=
  lift (fun t s => a (finRotate n t) (finRotate n s))
    (fun t s r q hst hqr h => mul_left_cancel' (X := delta n) (by
      rw [← a_mul_a_mul_delta, ← a_mul_a_mul_delta, a_mul_a_comm hst hqr h]))
    (fun t s r hrs hst => mul_left_cancel' (X := delta n) (by
      rw [← a_mul_a_mul_delta, ← a_mul_a_mul_delta, a_mul_a hrs hst]))
    (fun t s r hrs hst => mul_left_cancel' (X := delta n) (by
      rw [← a_mul_a_mul_delta, ← a_mul_a_mul_delta, a_mul_a' hrs hst]))

/-- The endomorphism of the monoid of positive band words that lowers both strands of every
generator by one, the strand `0` being followed by the strand `n - 1`. -/
def unshiftHom (n : ℕ) : BandMonoid n →* BandMonoid n :=
  lift (fun t s => a ((finRotate n).symm t) ((finRotate n).symm s))
    (fun t s r q hst hqr h => mul_right_cancel' (Z := delta n) (by
      rw [delta_mul_a_mul_a, delta_mul_a_mul_a, a_mul_a_comm hst hqr h]))
    (fun t s r hrs hst => mul_right_cancel' (Z := delta n) (by
      rw [delta_mul_a_mul_a, delta_mul_a_mul_a, a_mul_a hrs hst]))
    (fun t s r hrs hst => mul_right_cancel' (Z := delta n) (by
      rw [delta_mul_a_mul_a, delta_mul_a_mul_a, a_mul_a' hrs hst]))

/-- The raising endomorphism on a generator, for every pair of strands. -/
@[simp]
theorem shiftHom_a (t s : Fin n) :
    shiftHom n (a t s) = a (finRotate n t) (finRotate n s) := by
  rcases lt_trichotomy s t with h | h | h
  · exact lift_a _ _ _ _ h
  · subst h
    rw [a_self, a_self, map_one]
  · rw [a_comm t s, a_comm (finRotate n t)]
    exact lift_a _ _ _ _ h

/-- The lowering endomorphism on a generator, for every pair of strands. -/
@[simp]
theorem unshiftHom_a (t s : Fin n) :
    unshiftHom n (a t s) = a ((finRotate n).symm t) ((finRotate n).symm s) := by
  rcases lt_trichotomy s t with h | h | h
  · exact lift_a _ _ _ _ h
  · subst h
    rw [a_self, a_self, map_one]
  · rw [a_comm t s, a_comm ((finRotate n).symm t)]
    exact lift_a _ _ _ _ h

/-- Lowering after raising is the identity. -/
theorem unshiftHom_comp_shiftHom (n : ℕ) :
    (unshiftHom n).comp (shiftHom n) = MonoidHom.id (BandMonoid n) :=
  hom_ext fun t s _ => by
    rw [MonoidHom.comp_apply, shiftHom_a, unshiftHom_a, Equiv.symm_apply_apply,
      Equiv.symm_apply_apply, MonoidHom.id_apply]

/-- Raising after lowering is the identity. -/
theorem shiftHom_comp_unshiftHom (n : ℕ) :
    (shiftHom n).comp (unshiftHom n) = MonoidHom.id (BandMonoid n) :=
  hom_ext fun t s _ => by
    rw [MonoidHom.comp_apply, unshiftHom_a, shiftHom_a, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply, MonoidHom.id_apply]

/-- Every element moves through `δ` at the cost of the raising endomorphism:
`x * δ = δ * shiftHom x`. -/
theorem mul_delta (x : BandMonoid n) : x * delta n = delta n * shiftHom n x := by
  have hx : x ∈ Submonoid.closure {x : BandMonoid n | ∃ t s : Fin n, s < t ∧ x = a t s} := by
    rw [closure_a]
    exact Submonoid.mem_top x
  induction hx using Submonoid.closure_induction with
  | mem x hx =>
    obtain ⟨t, s, -, rfl⟩ := hx
    rw [shiftHom_a, a_mul_delta]
  | one => rw [map_one, one_mul, mul_one]
  | mul x y _ _ hx hy => rw [map_mul, mul_assoc, hy, ← mul_assoc, hx, mul_assoc]

/-- The comparison homomorphism sends the initial segments of `δ` to those of `δ_n`. -/
theorem toBraidGroup_desc {k : ℕ} (hk : k ≤ n - 1) :
    toBraidGroup n (BandFamily.desc (aNat n) 0 k) = ArtinFamily.descProd (σNat n) k := by
  induction k with
  | zero => rw [BandFamily.desc_zero, ArtinFamily.descProd_zero, map_one]
  | succ k ih =>
    rw [BandFamily.desc_succ, ArtinFamily.descProd_succ, map_mul, ih (by omega), zero_add,
      aNat_of_lt (show k + 1 < n by omega) (show k < n by omega), toBraidGroup_a,
      σNat_of_lt (show k < n - 1 by omega)]
    congr 1
    exact band_succ (⟨k, by omega⟩ : Fin (n - 1))

/-- The comparison homomorphism sends `δ` to the element `δ_n` of the braid group. -/
theorem toBraidGroup_delta (n : ℕ) : toBraidGroup n (delta n) = dualGarside n := by
  rw [dualGarside_eq_descProd]
  exact toBraidGroup_desc le_rfl

end BandMonoid

/-- In the braid group, conjugation `x ↦ δ⁻¹ * x * δ` raises both strands of a band generator by
one, cyclically. -/
theorem inv_dualGarside_mul_band_mul (t s : Fin n) :
    (dualGarside n)⁻¹ * band t s * dualGarside n = band (finRotate n t) (finRotate n s) := by
  have h := congrArg (BandMonoid.toBraidGroup n) (BandMonoid.a_mul_delta t s)
  rw [map_mul, map_mul, BandMonoid.toBraidGroup_a, BandMonoid.toBraidGroup_a,
    BandMonoid.toBraidGroup_delta] at h
  rw [mul_assoc, h, inv_mul_cancel_left]

end Braid
