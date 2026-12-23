import Canon.Geometry.Manifold.Bordism.OpenClosed
import Canon.Lemmas.Bordism.ColouredUnitSquare

noncomputable section

namespace ColouredUnitSquare

open Set Topology Manifold SquareTwoBordism Filter
open scoped ContDiff

/-- Both faces are non-empty: `(0, 0)` lies on the black boundary `{t = 0}` and on the coloured
boundary `{s = 0}` (it is a corner of the square).
See more: Lauda–Pfeiffer, Open-closed strings, Definition 3.2, pdf p. 14.
Catalogue: qt-def-open-closed-cobordism. -/
theorem zero_zero_mem_faces {S : Type} (a b : S) :
    pt 0 0 ∈ (square a b).faces.face 0 ∧ pt 0 0 ∈ (square a b).faces.face 1 :=
  ⟨Or.inl rfl, Or.inl rfl⟩

end ColouredUnitSquare
