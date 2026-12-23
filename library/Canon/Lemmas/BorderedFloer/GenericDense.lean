/-
Generic properties hold for a dense set of admissible almost complex structures.
-/
import Canon.Lemmas.BorderedFloer.GenericStructure

/-!
# Generic properties hold on a dense set of admissible structures

A property of the almost complex structures of a bordered diagram is generic when it holds on a
dense `G_δ` set of the structures that are split over a given neighbourhood of the puncture. As each
admissible structure is split over such a neighbourhood, the property then holds for a dense set of
all admissible structures.

## Main results

* `BorderedFloer.dense_of_holdsForGenericStructure`
-/

open scoped Manifold Topology
open Set HeegaardFloer

namespace BorderedFloer

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}

/-- **A generic property holds for a dense set of admissible almost complex structures.** -/
theorem dense_of_holdsForGenericStructure {P : H.StructureFamily → Prop}
    (hP : H.HoldsForGenericStructure P) :
    Dense {J : H.admissibleStructures | P (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface)} := by
  rintro ⟨J, V, hV, hJ⟩
  obtain ⟨W, h₁, h₂, h₃⟩ := exists_splitRegion H
  have hVW : interior V ∩ W ∈ 𝓝 H.puncture :=
    Filter.inter_mem (interior_mem_nhds.2 hV) (h₁.mem_nhds h₂)
  obtain ⟨G, -, hG, hGP⟩ := hP (interior V ∩ W) (isOpen_interior.inter h₁)
    (mem_of_mem_nhds hVW) ((closure_mono inter_subset_right).trans h₃)
  let ι : H.structuresSplitOver (interior V ∩ W) → H.admissibleStructures := fun J' =>
    ⟨J', _, hVW, J'.2⟩
  have hι : Continuous ι := continuous_subtype_val.subtype_mk _
  exact map_mem_closure hι (hG ⟨J, hJ.1, fun s hs => ⟨(hJ.2 s hs).1, fun a ha =>
    (hJ.2 s hs).2 a (interior_subset ha.1)⟩⟩) fun J' hJ' => hGP J' hJ'

end BorderedFloer
