import Canon.DefectTQFT.Bord.Spheres
import Canon.DefectTQFT.TrivialRT.Marking

/-!
# The spheres around the strata of the trivial Reshetikhin–Turaev theory

The two points around a surface and the circle around a line, for the labels of the trivial
Reshetikhin–Turaev theory.

## Main definitions

* `DefectTQFT.surfaceSphere σ`: the two labelled points around a surface.
* `DefectTQFT.LineMultimodule.lineSphere x`: the labelled circle around a line.
* `DefectTQFT.trivialRTAdjacency`: the adjacency maps, given those of the point labels.
-/

universe u

noncomputable section

namespace DefectTQFT

variable {k : Type u} [Field k] {P : Type (u + 1)}

/-- The region label `φ` as a label of index `3`. -/
def regionLabel (φ : kˣ) : Σ i, trivialRTLabels k P i := ⟨3, ULift.up φ⟩

/-- The two points around a surface: the source with negative, the target with positive sign. -/
def surfaceSphere (σ : SurfaceLabel k) : StratifiedComplex (trivialRTLabels k P) 3 :=
  twoPointSphere (L := trivialRTLabels k P) (ULift.up σ.source) (ULift.up σ.target)

/-- The circle around a line: it meets the sheets in their order, each with its sign, and after a
sheet runs through the region that follows it. -/
def LineMultimodule.lineSphere (x : LineMultimodule k) :
    StratifiedComplex (trivialRTLabels k P) 2 :=
  circleSphere (L := trivialRTLabels k P) (fun i => ((x.sheet i).surface, (x.sheet i).sign))
    fun i => ULift.up (if h : i < x.size then (x.sheet ⟨i, h⟩).after else x.bulk)

/-- The adjacency maps of the labels of the trivial Reshetikhin–Turaev theory, given those of
the point labels: a surface has a negative point in its source region and a positive one in its
target region, a line the circle of its sheets; the negative sign reverses all orientations.  A
stratum is oriented by its sphere, the direction away from it and the stratum, in this order, so the
sphere of a line runs against the positive loop along which its sheets are listed.  Read in this way
the maps `s`, `t` and `j` are those of the labels
(`DefectTQFT.exists_adjacencyReading_eulerRTData`).

See more: carqueville-meusburger-schaumann-3d-defect-tqft p.12
See more: crs-orbifolds-reshetikhin-turaev p.11
Convention: the signs of the surfaces at a line are those of the folding map (the first source); the picture in the second draws a positive surface with the other orientation. -/
def trivialRTAdjacency
    (f₀ : P → ℤˣ → StratifiedComplex.Class (trivialRTLabels k P) 1) :
    ∀ i : Fin 3, trivialRTLabels k P i.castSucc → ℤˣ →
      StratifiedComplex.Class (trivialRTLabels k P) (i + 1)
  | 0, x, ε => f₀ x ε
  | 1, x, ε =>
    if ε = 1 then .mk (LineMultimodule.lineSphere x).reverse
    else .mk (LineMultimodule.lineSphere x)
  | 2, x, ε => if ε = 1 then .mk (surfaceSphere x) else .mk (surfaceSphere x).reverse

end DefectTQFT
