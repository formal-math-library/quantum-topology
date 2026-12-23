import Canon.BMW.Algebra
import Mathlib.Data.Complex.Basic

/-!
# The Birman–Murakami–Wenzl algebra with complex parameters

For nonzero complex numbers `l` and `m`, the Birman–Murakami–Wenzl algebra `C_n(l, m)` is the
complex algebra presented by invertible generators `G_1, …, G_{n-1}` and the relations of Birman
and Wenzl between them and the elements `E_i = m⁻¹ (G_i + G_i⁻¹) - 1`. It is the algebra
`BMWAlgebraB` over the field of complex numbers.

## Main definitions

* `ComplexBMWAlgebra l m n`: the algebra `C_n(l, m)`.
* `ComplexBMWAlgebra.G`, `ComplexBMWAlgebra.E`: its generators `G_i` and its elements `E_i`.
-/

/-- The Birman–Murakami–Wenzl algebra `C_n(l, m)` on `n` strands, for nonzero complex numbers
`l` and `m`: the algebra over the complex numbers presented by invertible generators
`G_1, …, G_{n-1}` and the relations of Birman and Wenzl between them and the elements
`E_i = m⁻¹ (G_i + G_i⁻¹) - 1`, that is, the algebra `BMWAlgebraB` over the field `ℂ` with the
parameters `a = l` and `z = m`.

See more: zinno-krammer-representation p.4
See more: ohtsuki-problems-invariants p.97
Convention: the source's `l` and `m` are the parameters `a` and `z` of `BMWAlgebraB`, given as units of `ℂ`; generators are numbered from `0`, so that `BMWAlgebraB.g i` is the source's `G_{i+1}`; for `n = 0`, outside the source's range, the algebra is `ℂ`, as it is for `n = 1`. -/
def ComplexBMWAlgebra (l m : ℂˣ) (n : ℕ) : Type :=
  BMWAlgebraB ℂ l m n
deriving Ring, Algebra ℂ

namespace ComplexBMWAlgebra

variable (l m : ℂˣ) {n : ℕ}

/-- The generator `G_{i+1}` of the algebra `C_n(l, m)`, a unit: the crossing of the strands `i`
and `i + 1`. -/
def G (i : Fin (n - 1)) : (ComplexBMWAlgebra l m n)ˣ :=
  BMWAlgebraB.g _ _ i

/-- The element `E_{i+1} = m⁻¹ (G_{i+1} + G_{i+1}⁻¹) - 1` of the algebra `C_n(l, m)`. -/
def E (i : Fin (n - 1)) : ComplexBMWAlgebra l m n :=
  ((m⁻¹ : ℂˣ) : ℂ) • ((G l m i : ComplexBMWAlgebra l m n) +
    ((G l m i)⁻¹ : (ComplexBMWAlgebra l m n)ˣ)) - 1

end ComplexBMWAlgebra
