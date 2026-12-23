import Canon.Braid.Band
import Canon.Lemmas.Braid.IndexShift

/-!
# The index-shifting automorphism

Conjugation by the element `δ` of the braid group on `n` strands permutes the band generators:
it raises both strands of a band generator by one, the last strand being followed by the first.
The same rule on generators defines an automorphism of the monoid of positive band words, and
the two automorphisms agree under the comparison homomorphism from the monoid to the group.

## Main definitions

* `Braid.indexShift n`: the automorphism `τ` of the braid group, `x ↦ δ⁻¹ * x * δ`.
* `Braid.BandMonoid.indexShift n`: the automorphism `τ` of the monoid of positive band words,
  with `τ (a t s) = a (t + 1) (s + 1)`.
-/

namespace Braid

/-- The index-shifting automorphism `τ` of the braid group on `n` strands: the inner
automorphism `x ↦ δ⁻¹ * x * δ` given by the element `δ = dualGarside n`. It raises both strands
of every band generator by one, the strand after `n - 1` being `0`.

See more: standard textbooks
Convention: conjugation by δ is taken as x ↦ δ⁻¹ x δ, the direction that raises the indices of the band generators `Braid.band` for the element δ = `Braid.dualGarside`, as the source's formula asks; strands are numbered from 0, so indices are read modulo n in {0, …, n − 1}. -/
def indexShift (n : ℕ) : MulAut (BraidGroup n) :=
  MulAut.conj (dualGarside n)⁻¹

namespace BandMonoid

/-- The index-shifting automorphism `τ` of the monoid of positive band words on `n` strands:
the automorphism with `τ (a t s) = a (t + 1) (s + 1)` for all strands `t` and `s`, where the
strand after `n - 1` is `0`. Its inverse has `τ⁻¹ (a t s) = a (t - 1) (s - 1)`, where the strand
before `0` is `n - 1`.

See more: standard textbooks
Convention: strands are numbered from 0, so indices are read modulo n with values in {0, …, n − 1}; the generators satisfy `a t s = a s t`, so a pair of indices that comes out in the wrong order denotes the same generator. -/
def indexShift (n : ℕ) : BandMonoid n ≃* BandMonoid n :=
  MonoidHom.toMulEquiv (shiftHom n) (unshiftHom n) (unshiftHom_comp_shiftHom n)
    (shiftHom_comp_unshiftHom n)

end BandMonoid

end Braid
