import Canon.Braid.IndexShift
import Canon.Lemmas.Braid.BandInvariants

/-!
# Tests of the index-shifting automorphism

* on the braid group, `τ` is conjugation by `δ`; it raises both strands of every band generator
  cyclically, fixes `δ`, and its inverse lowers the strands;
* on the monoid of positive band words, `τ` raises both strands of every generator and its
  inverse lowers them; also there `τ` is conjugation by `δ`, in the form `x * δ = δ * τ x`;
* the two automorphisms agree under the comparison homomorphism from the monoid to the group;
* values on three strands, where `τ` permutes the three band generators cyclically and is not
  the identity, and on two strands, where it is the identity.
-/

namespace Braid

open BraidGroup

variable {n : ℕ}

/-- Property. On the braid group `τ` is conjugation by `δ`: `τ x = δ⁻¹ * x * δ`. -/
theorem indexShift_apply (x : BraidGroup n) :
    indexShift n x = (dualGarside n)⁻¹ * x * dualGarside n := by
  rw [indexShift, MulAut.conj_apply, inv_inv]

/-- Property. On the braid group `τ` raises both strands of a band generator by one, the strand
after `n - 1` being `0`: `τ (a t s) = a (t + 1) (s + 1)`. -/
theorem indexShift_band (t s : Fin n) :
    indexShift n (band t s) = band (finRotate n t) (finRotate n s) := by
  rw [indexShift_apply, inv_dualGarside_mul_band_mul]

/-- Property. The inverse of `τ` lowers both strands of a band generator by one, the strand
before `0` being `n - 1`: `τ⁻¹ (a t s) = a (t - 1) (s - 1)`. -/
theorem indexShift_symm_band (t s : Fin n) :
    (indexShift n).symm (band t s) = band ((finRotate n).symm t) ((finRotate n).symm s) := by
  rw [MulEquiv.symm_apply_eq, indexShift_band, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- Property. `τ` fixes `δ`. -/
theorem indexShift_dualGarside : indexShift n (dualGarside n) = dualGarside n := by
  rw [indexShift_apply, inv_mul_cancel, one_mul]

namespace BandMonoid

/-- Property. On the monoid of positive band words `τ` raises both strands of a generator by
one, the strand after `n - 1` being `0`: `τ (a t s) = a (t + 1) (s + 1)`. -/
theorem indexShift_a (t s : Fin n) :
    indexShift n (a t s) = a (finRotate n t) (finRotate n s) :=
  shiftHom_a t s

/-- Property. The inverse of `τ` lowers both strands of a generator by one, the strand before
`0` being `n - 1`: `τ⁻¹ (a t s) = a (t - 1) (s - 1)`. -/
theorem indexShift_symm_a (t s : Fin n) :
    (indexShift n).symm (a t s) = a ((finRotate n).symm t) ((finRotate n).symm s) :=
  unshiftHom_a t s

/-- Property. Also on the monoid `τ` is conjugation by `δ`, stated without inverses:
`x * δ = δ * τ x`. As the monoid is cancellative, this determines `τ`. -/
theorem mul_delta_eq (x : BandMonoid n) : x * delta n = delta n * indexShift n x :=
  mul_delta x

/-- Property. The two versions of `τ` agree under the comparison homomorphism from the monoid
of positive band words to the braid group. -/
theorem toBraidGroup_indexShift (x : BandMonoid n) :
    toBraidGroup n (indexShift n x) = Braid.indexShift n (toBraidGroup n x) := by
  have h := congrArg (toBraidGroup n) (mul_delta_eq x)
  rw [map_mul, map_mul, toBraidGroup_delta] at h
  rw [indexShift_apply, mul_assoc, h, inv_mul_cancel_left]

/-- Value. On three strands `τ` permutes the three generators cyclically:
`a 1 0 ↦ a 2 1 ↦ a 2 0 ↦ a 1 0`, the pair `(0, 2)` being read as `(2, 0)`. -/
theorem indexShift_three :
    indexShift 3 (a 1 0) = a 2 1 ∧ indexShift 3 (a 2 1) = a 2 0 ∧
      indexShift 3 (a 2 0) = a 1 0 := by
  refine ⟨indexShift_a 1 0, ?_, ?_⟩
  · rw [indexShift_a, a_comm]
    rfl
  · rw [indexShift_a, a_comm]
    rfl

/-- Non-example. On three strands `τ` is not the identity: it moves the generator `a 1 0`. -/
theorem indexShift_three_ne : indexShift 3 (a 1 0) ≠ a 1 0 := by
  rw [indexShift_three.1]
  intro h
  have h' := congrArg (fun x => toPerm 3 (toBraidGroup 3 x) 0) h
  simp only [toBraidGroup_a, toPerm_band] at h'
  revert h'
  decide

/-- Value. On two strands `τ` fixes the only generator, and so it is the identity. -/
theorem indexShift_two (x : BandMonoid 2) : indexShift 2 x = x := by
  have h : (indexShift 2).toMonoidHom = MonoidHom.id (BandMonoid 2) := by
    apply hom_ext
    intro t s hst
    have ht : t = 1 := by omega
    have hs : s = 0 := by omega
    subst ht hs
    change indexShift 2 (a 1 0) = a 1 0
    rw [indexShift_a, a_comm]
    rfl
  exact DFunLike.congr_fun h x

end BandMonoid

/-- Value. On three strands, `τ` sends the Artin generator `σ 0` to `σ 1` in the braid group,
that is `δ⁻¹ * σ 0 * δ = σ 1` for `δ = σ 1 * σ 0`. -/
theorem indexShift_three_σ : indexShift 3 (σ 0) = σ 1 := by
  have h0 : band (1 : Fin 3) 0 = σ (0 : Fin (3 - 1)) := band_succ (0 : Fin (3 - 1))
  have h1 : band (2 : Fin 3) 1 = σ (1 : Fin (3 - 1)) := band_succ (1 : Fin (3 - 1))
  rw [← h0, ← h1]
  exact indexShift_band 1 0

end Braid
