import Canon.Lemmas.Braid.Basic
import Canon.Lemmas.Hecke.Basic

/-!
# The braid group in the Hecke algebra

When the parameter `b` is invertible, every generator `T i` of `HeckeAlgebraB R a b n` is a unit.
The Artin generators of the braid group on `n` strands can therefore be sent to them, and
`HeckeAlgebraB.braidHom a b n` is the resulting homomorphism from the braid group to the Hecke
algebra.
-/

namespace HeckeAlgebraB

variable {R : Type*} [CommRing R] (a b : R) [Invertible b] (n : ℕ)

/-- The generator `T i` of the Hecke algebra as a unit, for invertible `b`: its inverse is
`⅟b • (T i - a • 1)`. -/
def unitT (i : Fin (n - 1)) : (HeckeAlgebraB R a b n)ˣ where
  val := T a b i
  inv := ⅟b • (T a b i - a • (1 : HeckeAlgebraB R a b n))
  val_inv := T_mul_inv a b i
  inv_val := inv_mul_T a b i

/-- The homomorphism from the braid group on `n` strands to the group of units of the Hecke
algebra, for invertible `b`, that sends each Artin generator `σ i` to the generator `T i`. -/
def braidUnitHom : Braid.BraidGroup n →* (HeckeAlgebraB R a b n)ˣ :=
  Braid.BraidGroup.lift (unitT a b n)
    (fun i j h => Units.ext (T_comm a b i j h))
    (fun i j h => Units.ext (T_braid a b i j h.symm))

/-- The canonical homomorphism from the braid group on `n` strands to the Hecke algebra
`HeckeAlgebraB R a b n`, for invertible `b`: the multiplicative map that sends each Artin generator
`σ i` to the generator `T i` with the same index.  It exists because `T i` is a unit, with inverse
`⅟b • (T i - a • 1)`, which is therefore the image of the inverse of `σ i`; the image of a braid
is the product of these elements along any word that represents it.  For `b = 1` the images of a
generator and of its inverse differ by the scalar `a`, and the Hecke algebra is the quotient of
the group algebra of the braid group by these relations, the homomorphism being the inclusion of
the group in its group algebra followed by the quotient map.

See more: elias-hogancamp-torus-link-homology p.4
Convention: generators are numbered from 0; `a = Q - Q⁻¹`, `b = 1` give the source's Hecke algebra, the quotient of the group algebra of the braid group in which a crossing minus its inverse is `Q - Q⁻¹`, the map being the class of a braid, so that `T i` is the class of `σ i`; any invertible `b` is allowed. -/
def braidHom : Braid.BraidGroup n →* HeckeAlgebraB R a b n :=
  (Units.coeHom (HeckeAlgebraB R a b n)).comp (braidUnitHom a b n)

end HeckeAlgebraB
