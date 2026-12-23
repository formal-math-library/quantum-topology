/-
The extremal elements of the semiring of universally positive Laurent polynomials.
-/
import Canon.FockGoncharov.PositiveSpace

/-!
# The extremal elements of a positive space

On a positive space `X` the universally positive Laurent polynomials, the rational functions
that in every coordinate system of `X` are Laurent polynomials with non-negative integer
coefficients, form a semiring `L₊(X)`. Its extremal elements are the non-zero elements that
are not a sum of two non-zero elements of `L₊(X)`.

## Main definitions

* `FockGoncharov.extremalElements T`: the set `E(X)` of the extremal elements, for the positive
  space with the atlas `T`.
-/

namespace FockGoncharov

/-- **The extremal elements `E(X)`** of a positive space `X`: the elements `F ≠ 0` of the
semiring `L₊(X)` of the universally positive Laurent polynomials on `X` that cannot be written
as `F = G + H` with `G` and `H` both non-zero elements of `L₊(X)`.

See more: fock-goncharov-cluster-ensembles p.39
See more: fock-goncharov-moduli-local-systems p.56
See more: fock-goncharov-moduli-local-systems p.32
Convention: zero is not extremal; a family `T` that is not a positive atlas is outside the source's domain: there `goodPositive T` is the whole field and the definition is applied as written. The positive space is given by the charts `T i : E → K`, its coordinate systems read in a field `K` containing its rational functions, one for each morphism of the coordinate groupoid into the fixed object, and `L₊(X)` is `FockGoncharov.goodPositive T`. -/
def extremalElements {ι E K : Type*} [Field K] (T : ι → E → K) : Set K :=
  {F | F ∈ goodPositive T ∧ F ≠ 0 ∧
    ¬ ∃ G ∈ goodPositive T, ∃ H ∈ goodPositive T, G ≠ 0 ∧ H ≠ 0 ∧ F = G + H}

end FockGoncharov
