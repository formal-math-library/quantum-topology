import Canon.CategoryTheory.Limits.Final
import Mathlib.CategoryTheory.Limits.Types.Colimits

namespace CategoryTheory

open Limits

/-- The inclusion of the object `true` into the discrete category on `Bool`. -/
def widenProbeIncl : Discrete PUnit.{1} ⥤ Discrete Bool :=
  Discrete.functor fun _ ↦ ⟨true⟩

/-- The discrete diagram of types on `Bool` with the value `ℕ` at both objects. -/
def widenProbeDiagram : Discrete Bool ⥤ Type :=
  Discrete.functor fun _ ↦ ℕ

/-- The canonical map `colim_{*} (ℕ) ⟶ colim_{Bool} (ℕ, ℕ)`, a map of types (the target category
is `Type`, not `Top`).

See more: Dugger, A primer on homotopy colimits, §6.1, unnumbered.
Catalogue: ht-con-canonical-map-colim-i-x-colim-j-x. -/
noncomputable def widenProbeCanonicalMap :
    colimit (widenProbeIncl ⋙ widenProbeDiagram) ⟶ colimit widenProbeDiagram :=
  colimit.pre widenProbeDiagram widenProbeIncl

/-- The canonical map of the diagram of types sends the colimit leg at the one object to the
colimit leg of the diagram at `true`.

See more: Dugger, A primer on homotopy colimits, §6.1, unnumbered.
Catalogue: ht-con-canonical-map-colim-i-x-colim-j-x. -/
theorem widenProbe_ι_canonicalMap :
    colimit.ι (widenProbeIncl ⋙ widenProbeDiagram) ⟨PUnit.unit⟩ ≫ widenProbeCanonicalMap =
      colimit.ι widenProbeDiagram ⟨true⟩ :=
  colimit.ι_pre widenProbeDiagram widenProbeIncl ⟨PUnit.unit⟩

end CategoryTheory
