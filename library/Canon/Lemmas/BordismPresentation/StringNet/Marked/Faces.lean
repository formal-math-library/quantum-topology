import Canon.BordismPresentation.StringNet.Decomposition
import Canon.Lemmas.BordismPresentation.StringNet.Surgery.StarDisc

/-!
# Marked faces of a cell decomposition

In a marked face of a cell decomposition the edge from the marked point, the first corner of the
face, runs straight to the centre, where it comes in front of the legs across the sides.

## Main definitions

* `BordismPresentation.StringNets.markedArc`: the straight path from the first corner of a marked
  face to its centre.
* `BordismPresentation.StringNets.faceEnds`: the signed colours of the half-edges at the centre.
-/

namespace BordismPresentation.StringNets

open CategoryTheory Set
open _root_.BordismPresentation.StringNet
open scoped Manifold

universe s v u t

variable {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F}
  {base : {b : F → D // ∀ f, M.face (b f) = f}}

/-- The path from the first corner of a marked face straight to the centre of the polygon. -/
noncomputable def markedArc {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
    [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S}
    (Δ : CellDecomposition σ M base) {Φ : Set F} (f : Φ) (t : ℝ) : S :=
  Δ.cell f (t • squareCentre)

variable {C : Type u}

open scoped Classical in
/-- The end of the edge from the marked point of a face, if the face is marked. -/
noncomputable def markEnds {Φ : Set F} (Y : Φ → C) (f : F) : List (C × Bool) :=
  if h : f ∈ Φ then [(Y ⟨f, h⟩, false)] else []

/-- The signed colours of the half-edges at the centre of a face: the edge from the marked point,
if there is one, and the legs across the sides from the first side on. -/
noncomputable def faceEnds (base : {b : F → D // ∀ f, M.face (b f) = f})
    (o : _root_.StringNet.Orientation M) {Φ : Set F} (Y : Φ → C) (A : E → C) (f : F) :
    List (C × Bool) :=
  markEnds Y f ++ (_root_.StringNet.walk M (base.1 f)).map fun d => (A (M.edge d), o.1 d)

end BordismPresentation.StringNets
