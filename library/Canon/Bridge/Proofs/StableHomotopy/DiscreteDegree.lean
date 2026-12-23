import Canon.Bridge.Proofs.StableHomotopy.StableFibre
import Canon.Lemmas.StableHomotopy.DeformationClassDegree

/-!
# Deformation classes of discrete theories in the top degree

The fibre of `Σⁿ MTH_n^β → MTH^β` has only fixed classes in degree `n`, so a stable class that
gives a deformation class of discrete theories is zero on `π_{n+1}`.

## Main statements

* `SymmetryType.Stabilization.ReflectionLift.homotopyGroupMap_eq_one_of_mem_spanDeformationClasses`:
  the stable class is zero on `π_{n+1}`.
-/

noncomputable section

open CategoryTheory
open SequentialSpectrum (hoHomotopyGroupCommGrp)

namespace SymmetryType.Stabilization.ReflectionLift

variable {m : ℕ} {H : Type} [Group H] [TopologicalSpace H] {S : SymmetryType (m + 1) H}
  {T : S.Stabilization} (L : T.ReflectionLift) {J : SequentialSpectrum.{0}}

/-- A stable class that gives a deformation class of discrete theories is zero on
`π_{n+1}`. -/
theorem homotopyGroupMap_eq_one_of_mem_spanDeformationClasses
    (hproj : GSpectrum.borelWeakEquivalences ℤˣ L.stableSpan.proj)
    {u : SequentialSpectrum.HomotopyClasses T.madsenTillmann
      (SequentialSpectrum.suspension^[m + 1 + 1] J)}
    {x : L.SpanTheoryClasses J} (hu : L.IsSpanComparisonClass u x)
    {E : GSpectrum.RealExponentialSequence J (m + 1 + 1)} (hx : x ∈ L.SpanDeformationClasses E)
    (b : T.madsenTillmann.homotopyGroup ((m + 1 + 1 : ℕ) : ℤ)) :
    ((hoHomotopyGroupCommGrp ((m + 1 + 1 : ℕ) : ℤ)).map u).hom b = 1 :=
  L.homotopyGroupMap_eq_one_of_mem_spanDeformationClasses_of_fixed hproj
    (T.homotopyGroupMap_actMap_fiber_toEquivariantMadsenTillmann 0) hu hx b

end SymmetryType.Stabilization.ReflectionLift
