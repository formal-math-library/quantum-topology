import Canon.AlgebraicTopology.Spectrum.Thom.Pin2.Transfer

universe v u

open CategoryTheory

namespace Quaternion

/-- A transfer map `Tr : Thom(HP^∞, V) → X(−1)`: a transfer for the subgroup `Pin(2)` of `SU(2)` and
the unit sphere of `ℍ^∞`. Here `V` is the adjoint bundle of `SU(2)`, and `X(−1)` is the Thom spectrum
of the adjoint bundle of `Pin(2)`, which is the line bundle `λ` over `BPin(2)`.
See more: standard; hopkins-lin-shi-xu-10-8 p.35
Catalogue: ht-con-the-transfer-map-tr-thom-hp-infinity-v-to-x-1. -/
abbrev HPInfinityTransfer {D : Type u} [Category.{v} D]
    (Φ : Topology.FormalSuspension.{0} ⥤ D) : Type v :=
  Unitary.AdjointThomTransfer (le_top : pin2 ≤ ⊤) sp1UniversalSpace Φ

end Quaternion
