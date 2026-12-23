import Canon.Lemmas.Hecke.IsOcneanuTrace

/-!
# The Ocneanu trace on the tower of Hecke algebras

`HeckeAlgebraB.ocneanuTrace a b z n` is the linear functional on the Hecke algebra on `n` strands
that belongs to the Ocneanu trace with parameter `z`, the one family of functionals on the tower
with the properties of `HeckeAlgebraB.IsOcneanuTrace`.
-/

namespace HeckeAlgebraB

variable {R : Type*} [CommRing R]

/-- The Ocneanu trace with parameter `z` on the tower of Hecke algebras with quadratic relation
`x ^ 2 = a x + b`: `ocneanuTrace a b z n` is the functional on the algebra on `n` strands of the
family that is an Ocneanu trace with parameter `z`.  There is such a family
(`HeckeAlgebraB.exists_isOcneanuTrace`) and only one (`HeckeAlgebraB.IsOcneanuTrace.eq`), so the
family is determined: it takes the value `1` at `1`, is compatible with the maps of the tower,
is a trace, and multiplies by `z` when the last generator is inserted.

Convention: the parameter `z` is the value on every generator, as in the source; the functional on `n` strands is given for every `n ≥ 0`, and on zero and on one strand it is the identification of the algebra with the ground ring.

See more: birman-brendle-braids-survey p.48 -/
noncomputable def ocneanuTrace (a b z : R) (n : ℕ) : HeckeAlgebraB R a b n →ₗ[R] R :=
  Classical.choose (exists_isOcneanuTrace a b z) n

end HeckeAlgebraB
