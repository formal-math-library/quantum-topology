/-
The source, target and folding maps read off the adjacency spheres.
-/
import Canon.DefectTQFT.Gray.Picture
import Canon.DefectTQFT.Bord.DefectData
import Canon.AlgebraicTopology.TQFT.Defect.GrayCategory

/-!
# Reading defect data of dimension three

Defect data of dimension three prescribe a decorated pair of points around every surface label
and a decorated circle around every line label. These are recorded by the source and the target
of a surface and by the folding word of a line.

## Main definitions

* `DefectTQFT.stackMark`: what is drawn on a line crossing a stack of parallel surfaces.
* `DefectTQFT.AdjacencyReading D`: source, target and folding maps describing the spheres of `D`.
* `DefectTQFT.AdjacencyReading.data`: the labels of `D` with these three maps, with which the
  diagrams of its Gray category are drawn.
-/

noncomputable section

namespace DefectTQFT

universe u

section Stack

variable {L : Fin 4 → Type u}

/-- The height of the `i`-th of `N` equally spaced positions in the unit interval, counted from
the top. -/
def slot (N i : ℕ) : ℝ :=
  1 - ((i : ℝ) + 1) / ((N : ℝ) + 1)

/-- The surfaces of `l` at the equally spaced positions, the first at the highest: nearest the front
where the coordinate across the surfaces is that of a cube. -/
def evenlySpaced {α : Type u} (l : List α) : List (α × ℝ) :=
  l.zipIdx.map fun p => (p.1, slot l.length p.2)

/-- The bulk label after the first `k` of the oriented surfaces `l`, starting at `a`. -/
def bulkAfter (s t : L 2 → L 3) (a : L 3) (l : List (L 2 × ℤˣ)) : ℕ → L 3
  | 0 => a
  | k + 1 => l[k]?.elim a (DefectData₃.signedEnd t s)

/-- What is drawn at height `x` of a line crossing the oriented surfaces `l` at the given
heights, listed downwards, the bulk above all of them being `a`: a surface at its height, and
elsewhere the bulk reached after the surfaces above `x`. -/
def stackMark (s t : L 2 → L 3) (a : L 3) (l : List ((L 2 × ℤˣ) × ℝ)) (x : ℝ) : Mark L :=
  match l.find? fun p => decide (p.2 = x) with
  | some p => .surface p.1
  | none => .bulk (bulkAfter s t a (l.map Prod.fst) (l.countP fun p => decide (x < p.2)))

/-- The two points that stand for the sphere around a surface: the centres of the back and front
faces of the unit cube. The surface between them is the middle plane, positively framed by the
unit vectors of the last and of the middle coordinate. -/
def pointPair : Set (Fin 3 → ℝ) :=
  {![0, 1 / 2, 1 / 2], ![1, 1 / 2, 1 / 2]}

/-- The marks of the two points around a surface: the bulk `s` in front, `t` at the back. -/
def pairMark (s t : L 3) (q : Fin 3 → ℝ) : Mark L :=
  .bulk (if q 0 = 1 then s else t)

/-- The circle that stands for the sphere around a line: the boundary of the horizontal middle
square of the unit cube, about the vertical line in its centre. -/
def middleSquare : Set (Fin 3 → ℝ) :=
  {q | q 2 = 1 / 2 ∧ (∀ i, q i ∈ Set.Icc 0 1) ∧ (q 0 = 0 ∨ q 0 = 1 ∨ q 1 = 0 ∨ q 1 = 1)}

/-- The marks of the circle around a line with the word `l`: its letters on the side `1` of the
middle coordinate at decreasing first coordinate, so that they are met in this order
counterclockwise seen from above; `a` is the bulk if there is no letter. -/
def circleMark (s t : L 2 → L 3) (a : L 3) (l : List (L 2 × ℤˣ)) (q : Fin 3 → ℝ) : Mark L :=
  let start := bulkAfter s t a l l.length
  if q 1 = 1 then stackMark s t start (evenlySpaced l) (q 0) else .bulk start

end Stack

open StratifiedComplex

/-- The source, target and folding maps of defect data `D` of dimension three: maps
`s, t : D₂ → D₃` and `f` on `D₁`, between the label sets of `D`, such that `f₂ x = (s x, t x)`
and `f = f₁` for the adjacency maps `f₂` and `f₁` of `D`. The sphere around a surface label is a
pair of points, the source negative and the target positive, so that the arrow from the source to
the target followed by a positive frame of the surface is positive. The sphere around a line
label is a circle, in one bulk if `f` gives that bulk, and otherwise meeting the surfaces of the
folding word in its cyclic order along the positive loop about the line, the sign of a surface
being that of its orientation followed by the tangent of the loop.

See more: carqueville-meusburger-schaumann-3d-defect-tqft p.12
See more: carqueville-meusburger-schaumann-3d-defect-tqft p.13
See more: carqueville-runkel-schaumann-orbifolds-defect-tqft p.58

Convention: the relation between given D's adjacency maps and (s, t, f), not CMS 2.6's free data (`DefectData₃`). A stratum is oriented by sphere, outward, then surface/line, so + in the 0-sphere is the target and arrow s→t then surface is positive; loops right-handed; spheres compared up to PL homeomorphism. -/
structure AdjacencyReading (D : DefectData.{u} 3) : Type u where
  /-- The source of a surface. -/
  source : D.Label 2 → D.Label 3
  /-- The target of a surface. -/
  target : D.Label 2 → D.Label 3
  /-- The folding map. -/
  fold : D.Label 1 → D.Label 3 ⊕ Cycle (D.Label 2 × ℤˣ)
  fold_chain : ∀ X c, fold X = .inr c → c ≠ Cycle.nil ∧
    c.Chain fun a b => DefectData₃.signedEnd source target b = DefectData₃.signedEnd target source a
  surface_sphere : ∀ x, ∃ S, Class.mk S = D.adjacency 2 x 1 ∧
    Nonempty (S.PictureIso pointPair (pairMark (source x) (target x))
      fun q => [cubeOutward q, Pi.single 2 1, Pi.single 1 1])
  line_sphere : ∀ X, ∃ S, Class.mk S = D.adjacency 1 X 1 ∧ ∃ a l,
    fold X = (if l = [] then .inl a else .inr ↑l) ∧
      Nonempty (S.PictureIso middleSquare (circleMark source target a l)
        fun q => [cubeOutward q, Pi.single 2 1])

/-- The defect data `(D₃, D₂, D₁, s, t, f)` of a reading: the bulk, surface and line labels of
`D` with its source, target and folding maps.

See more: carqueville-meusburger-schaumann-3d-defect-tqft p.13

Convention: point labels, which the source's data do not have, are left out. -/
def AdjacencyReading.data {D : DefectData.{u} 3} (A : AdjacencyReading D) : DefectData₃.{u} where
  D3 := D.Label 3
  D2 := D.Label 2
  D1 := D.Label 1
  source := A.source
  target := A.target
  fold := A.fold
  fold_chain := A.fold_chain

end DefectTQFT

end
