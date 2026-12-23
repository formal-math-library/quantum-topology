import Canon.Lemmas.FurtherNotions.TheorySpaces.AndersonSpectrum

/-!
# The Anderson dual of the sphere spectrum has its universal property

The spectrum `Iℤ(1)` that `FurtherNotions.TheorySpaces.andersonDual` chooses is the homotopy fibre of an
exponential map of spectra, so it has the property `SequentialSpectrum.IsAndersonDual 0`.

## Main results

* `FurtherNotions.TheorySpaces.isAndersonDual_andersonDual`
-/

namespace FurtherNotions.TheorySpaces

/-- The spectrum `Iℤ(1)` is an Anderson dual. -/
theorem isAndersonDual_andersonDual : andersonDual.IsAndersonDual 0 :=
  isExponentialFiber_andersonDual.isAndersonDual

end FurtherNotions.TheorySpaces
