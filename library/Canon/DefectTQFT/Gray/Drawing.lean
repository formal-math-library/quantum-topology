/-
Drawings of sequences of steps and of the bordisms that compose them.
-/
import Canon.DefectTQFT.Gray.Diagram
import Canon.DefectTQFT.Gray.Reading

/-!
# Cube diagrams

A word of surfaces is drawn as parallel planes in the unit cube, across the first coordinate, the
first letter nearest the front (first coordinate `1`), and a sequence of steps as the product with
the vertical interval of a string diagram in the horizontal square, read from the side `1` of the
middle coordinate to the side `0`, the steps in windows of equal width. The decorated spheres
between two such diagrams and the pictures of identities, compositions and tensorator are built from
these drawings.

## Main definitions

* `DefectTQFT.StepSequence.drawing`: the string diagram of a sequence in the square.
* `DefectTQFT.sphereMark`: the sphere between two parallel sequences.
* `DefectTQFT.productMark`, `vcompMark`, `hcompMark`, `boxMark`, `crossingMark`: the balls of
  the identity, the three compositions and the tensorator.
-/

noncomputable section

namespace DefectTQFT

universe u

variable {D : DefectData.{u} 3} {A : AdjacencyReading D} {a b c : D.Label 3}

/-- What is drawn at a point where the line or bend of a generator is, for every generator of a
family. -/
abbrev Glyph (A : AdjacencyReading D)
    (G : ∀ {c d : A.data.D3}, SurfaceWord A.data c d → SurfaceWord A.data c d → Type u) :
    Type u :=
  ∀ ⦃c d : A.data.D3⦄ ⦃src tgt : SurfaceWord A.data c d⦄, G src tgt → Mark D.Label

/-- The mark of a line: the cylinder over its point in a string diagram is a line with the label
and the orientation chosen for it.

See more: carqueville-meusburger-schaumann-3d-defect-tqft p.31

Convention: the orientation `1` is upwards. -/
def LineLabel.glyph : Glyph A LineLabel :=
  fun _ _ _ _ l => .line l.label l.sign

/-- The lines whose orientation belongs to `O`, drawn like all lines. -/
def LineLabel.glyphOn (O : Set ℤˣ) : Glyph A fun src tgt => {l : LineLabel src tgt // l.sign ∈ O} :=
  fun _ _ _ _ l => LineLabel.glyph l.1

/-- The surfaces of the words `src` and `tgt` meet at a line between them with the label `x` and the
orientation `σ`: the label is folded to the word met by the positive loop around the line, which is
the bulk around the line if both words are empty. -/
def SurfaceWord.MeetAt {a b : A.data.D3} (src tgt : SurfaceWord A.data a b) (x : D.Label 1)
    (σ : ℤˣ) : Prop :=
  A.data.fold x = if σ = 1 then (src.comp tgt.reverse).around else (tgt.comp src.reverse).around

variable {G : ∀ {c d : A.data.D3}, SurfaceWord A.data c d → SurfaceWord A.data c d → Type u}

/-- Every generator is drawn as a line of its two words or as a crease between an empty word and
a surface with its reverse. -/
def Glyph.IsLineOrFold (glyph : Glyph A G) : Prop :=
  ∀ {c d : A.data.D3} {src tgt : SurfaceWord A.data c d} (gen : G src tgt),
    (∃ (x : D.Label 1) (σ : ℤˣ), glyph gen = .line x σ ∧ src.MeetAt tgt x σ) ∨
      ∃ w : D.Label 2 × ℤˣ, glyph gen = .crease w.1 ∧
        (src.letters = [] ∧ tgt.letters = [(w.1, -w.2), w] ∨
          tgt.letters = [] ∧ src.letters = [(w.1, -w.2), w])

/-- The parallel planes of a word in the cube as met on a segment across them from the back
`x = 0` to the front `x = 1`, equally spaced: the first letter is nearest the front, in front of it
is the bulk where the word starts, and behind each plane the bulk reached so far.

See more: carqueville-meusburger-schaumann-3d-defect-tqft p.39
See more: carqueville-meusburger-schaumann-3d-defect-tqft p.30
See more: carqueville-meusburger-schaumann-3d-defect-tqft p.17

Convention: the bottom of the square, where a word starts, becomes the front `x = 1` of the cube, as planes are numbered from front to back on p.39 and a later factor is put in the negative x-direction on p.33. -/
def SurfaceWord.drawing (f : SurfaceWord A.data a b) (x : ℝ) : Mark D.Label :=
  stackMark A.source A.target a (evenlySpaced f.letters) x

/-- The positions across the planes of the surfaces of the word `l` when its block of `m` surfaces
after the first `L` has moved the part `p` of the way to one point, the others moving to
positions equally spaced around this point. -/
def converging {α : Type u} (p : ℝ) (L m : ℕ) (l : List α) : List (α × ℝ) :=
  l.zipIdx.map fun q => (q.1, (1 - p) * slot l.length q.2 +
    p * slot (l.length - m + 1) (if q.2 < L then q.2 else if q.2 < L + m then L else q.2 + 1 - m))

open Classical in
/-- The drawing of a step at time `t` and position `x` across the planes: until `1/4` and from `3/4`
on the surfaces are straight; in between those of the two blocks meet linearly at the point of the
generator, which is passed at time `1/2`. -/
def Step.drawing {f g : SurfaceWord A.data a b} (glyph : Glyph A G) (s : Step G f g) (t x : ℝ) :
    Mark D.Label :=
  let L := s.left.letters.length
  let R := s.right.letters.length
  let p := max 0 (1 - |4 * t - 2|)
  if t = 1 / 2 ∧ x = slot (L + 1 + R) L then glyph s.gen
  else if t ≤ 1 / 2 then
    stackMark A.source A.target a (converging p L s.src.letters.length f.letters) x
  else stackMark A.source A.target a (converging p L s.tgt.letters.length g.letters) x

namespace StepSequence

variable {f g h : SurfaceWord A.data a b}

/-- The drawing of a sequence at time `τ` and position `x` across the planes, each step taking
one unit of time; it is constant in time before and after. -/
def drawingAt (glyph : Glyph A G) : ∀ {g : SurfaceWord A.data a b},
    StepSequence G f g → ℝ → ℝ → Mark D.Label
  | _, .nil, _, x => f.drawing x
  | _, .cons p s, τ, x =>
    if τ ≤ p.gens.length then p.drawingAt glyph τ x else s.drawing glyph (τ - p.gens.length) x

/-- A representing diagram of a 2-morphism, drawn in the square with coordinates `x` across the
planes and `y`: time runs from `y = 1` to `y = 0`, in windows of equal width for the steps, the
surfaces are piecewise straight and meet at the points of the generators, each marked as `glyph`
says. For lines the mark is `LineLabel.glyph`, and the type of a line prescribes the surfaces that
meet at it, by the folding map.

See more: carqueville-meusburger-schaumann-3d-defect-tqft p.31
See more: carqueville-meusburger-schaumann-3d-defect-tqft p.39
See more: carqueville-meusburger-schaumann-3d-defect-tqft p.17

Convention: the first surface of a word is nearest the front `x = 1`, before and after the square the diagram is continued by its two words, and the glyph is left free so that lines and, with duals, folds are drawn alike. -/
def drawing (glyph : Glyph A G) (X : StepSequence G f g) (x y : ℝ) : Mark D.Label :=
  X.drawingAt glyph ((1 - y) * X.gens.length) x

end StepSequence

variable {f f' g g' h : SurfaceWord A.data a b}

/-- The decorated sphere `S_{X,X'}` of two parallel sequences, drawn on the boundary of the unit
cube: `X` at the bottom and `X'` at the top, the words on the two faces of the middle coordinate
and the bulks at the front and the back. The cube of the source has no strata in its interior, and
nothing is drawn off it. The function has a default value there: in the plane of a face it continues
what the face shows, and everywhere else, so inside the cube, it is the planes of `f`.

See more: carqueville-meusburger-schaumann-3d-defect-tqft p.32

Convention: the boundary of the unit cube stands for the round sphere by radial projection, and only the values on it have a meaning; elsewhere the default is `f`'s planes, in the plane of a face that face continued; the front is `x = 1`; the glyph, lines or lines and folds, is that of `StepSequence.drawing`. -/
def sphereMark (glyph : Glyph A G) (X X' : StepSequence G f g) (q : Fin 3 → ℝ) : Mark D.Label :=
  if q 2 = 1 then X'.drawing glyph (q 0) (q 1)
  else if q 2 = 0 then X.drawing glyph (q 0) (q 1)
  else if q 1 = 0 then g.drawing (q 0)
  else f.drawing (q 0)

/-- The coordinate with respect to the inner interval `[1/4, 3/4]` of the unit interval. -/
def innerCoord (x : ℝ) : ℝ :=
  2 * x - 1 / 2

/-- The point of the unit cube nearest to the coordinates with respect to its inner cube. -/
def innerClamp (q : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  max 0 (min 1 (innerCoord (q i)))

/-- What is drawn in a unit cube with the open inner cube `(1/4, 3/4)^3` removed, on whose
boundary the sphere of `X` and `X'` is drawn: at every point the mark of the nearest point of
this boundary. -/
def cellMark (glyph : Glyph A G) (X X' : StepSequence G f g) (q : Fin 3 → ℝ) : Mark D.Label :=
  sphereMark glyph X X' (innerClamp q)

/-- The box of the given size with the inner cubes removed from the unit cubes at the given
corners. -/
def boxWithHoles (size : Fin 3 → ℝ) (holes : List (Fin 3 → ℝ)) : Set (Fin 3 → ℝ) :=
  {q | (∀ i, q i ∈ Set.Icc 0 (size i)) ∧
    ∀ o ∈ holes, ∃ i, q i - o i ≤ 1 / 4 ∨ 3 / 4 ≤ q i - o i}

variable (glyph : Glyph A G)

/-- The marks of the cube over the diagram of `X`: the ball of the identity. -/
def productMark (X : StepSequence G f g) (q : Fin 3 → ℝ) : Mark D.Label :=
  X.drawing glyph (q 0) (q 1)

/-- The 3d diagram `Γ` of a vertical composite, as a picture: the cube of a 3-morphism `Ψ` from `Y`
to `W` on top of the cube of a 3-morphism `Φ` from `X` to `Y`. Each of the two unit cubes has one
vertex, in its middle, around which a small cube is left out; the sphere of the two diagrams of the
cube is drawn around it and continued outwards.

See more: carqueville-meusburger-schaumann-3d-defect-tqft p.36
See more: carqueville-meusburger-schaumann-3d-defect-tqft p.35
See more: carqueville-meusburger-schaumann-3d-defect-tqft p.37

Convention: this is only the picture of the 3d diagram `Γ` less small cubes around its two vertices, the bordism whose value under `Z` at `Φ` and `Ψ` is the composite `Ψ ∘ Φ`; it is drawn in a box of twice the height and not rescaled to a cube; in the removed cubes and outside of the box it has no meaning. -/
def vcompMark (X Y W : StepSequence G f g) (q : Fin 3 → ℝ) : Mark D.Label :=
  if q 2 ≤ 1 then cellMark glyph X Y q else cellMark glyph Y W (q - Pi.single 2 1)

/-- The 3d diagrams of a 3-morphism from `X` to `X'`, as pictures in the unit cube: there is one
vertex, in the middle, and outside of the small cube around it the sphere of `X` and `X'` is
continued outwards. Inside of the small cube, which is cut out before a theory is applied, anything
may be drawn. -/
abbrev CubePicture (glyph : Glyph A G) (X X' : StepSequence G f g) : Type u :=
  {Φ : (Fin 3 → ℝ) → Mark D.Label // Set.EqOn Φ (cellMark glyph X X') (boxWithHoles ![1, 1, 1] [0])}

/-- The 3d diagram with one vertex, in the middle of the cube, around which a small cube is left
out. -/
def cellPicture (X X' : StepSequence G f g) : CubePicture glyph X X' :=
  ⟨cellMark glyph X X', fun _ _ => rfl⟩

/-- The 3d diagram `Γ'` of a horizontal composite, as a picture: the 3d diagrams `Φ` of a 3-morphism
from `X` to `X'` and `Ψ` of one from `Y` to `Y'` next to each other, `Ψ` in the direction of
decreasing middle coordinate. They meet in a face that shows the word `g`, which `X` and `X'` lead
to and `Y` and `Y'` start from.

See more: carqueville-meusburger-schaumann-3d-defect-tqft p.36
See more: carqueville-meusburger-schaumann-3d-defect-tqft p.34

Convention: only the picture of `Γ'` less small cubes around its vertices, the bordism whose value under `Z` is `Z(Γ')`; its box is twice as deep, not rescaled; off the box and in the cubes it has no meaning; `X : f → g` is first, at the high end of the middle coordinate; `⊗` glues along a 1-morphism, here `g`. In full: this is only the picture of the 3d diagram `Γ'` less small cubes around its two vertices, the bordism whose value under `Z` at the 3-morphisms is the composite `Z(Γ')`; it is drawn in a box of twice the depth and not rescaled to a cube; in the removed cubes and outside of the box it has no meaning; `X : f → g` is composed first, which puts it at the high end of the middle coordinate; `⊗` glues along a common 1-morphism, here `g`. -/
def hcompMark {glyph : Glyph A G} {X X' : StepSequence G f g} {Y Y' : StepSequence G g h}
    (Φ : CubePicture glyph X X') (Ψ : CubePicture glyph Y Y') (q : Fin 3 → ℝ) : Mark D.Label :=
  if 1 ≤ q 1 then Φ.1 (q - Pi.single 1 1) else Ψ.1 q

section Box

variable {a b c : D.Label 3} {f f' : SurfaceWord A.data a b} {g g' : SurfaceWord A.data b c}

/-- The marks of the cube between `X` and `X'` in front and high in the middle coordinate, the one
between `Y` and `Y'` at the back and low, and straight surfaces in the two other cubes. -/
def boxMark (X X' : StepSequence G f f') (Y Y' : StepSequence G g g') (q : Fin 3 → ℝ) :
    Mark D.Label :=
  if 1 ≤ q 0 then
    if 1 ≤ q 1 then cellMark glyph X X' (q - (Pi.single 0 1 + Pi.single 1 1))
    else f'.drawing (innerCoord (q 0 - 1))
  else
    if 1 ≤ q 1 then g.drawing (innerCoord (q 0))
    else cellMark glyph Y Y' q

/-- The decorations of the cube with a crossing of `X` and `Y`, as a picture: in front the diagram
of `X`, which moves from high to low middle coordinate as the height increases, and at the back that
of `Y`, which moves from low to high, so that it leads from the order `X`, then `Y` to the order
`Y`, then `X`. With the names of the source, where `Y` is in front and `X` at the back, the bottom
is `(X □ 1) ⊗ (1 □ Y)`, in which `Y` acts first, and the top is `(1 □ Y) ⊗ (X □ 1)`, as for
`σ_{X,Y}` in (3.5). This is only the picture of the cube on p.37: the bordism with this picture is
`Presentation.crossing`, and its value under a theory is the tensorator.

See more: carqueville-meusburger-schaumann-3d-defect-tqft p.37

Convention: `X` is the front factor, traversed first, which the source calls `Y`; this is only the picture of the diagram, whose value under `Z` is the tensorator, drawn in a box of twice its width and depth, outside of which it has no meaning. -/
def crossingMark (X : StepSequence G f f') (Y : StepSequence G g g') (q : Fin 3 → ℝ) :
    Mark D.Label :=
  if 1 ≤ q 0 then X.drawing glyph (innerCoord (q 0 - 1)) (innerCoord (q 1 - (1 - q 2)))
  else Y.drawing glyph (innerCoord (q 0)) (innerCoord (q 1 - q 2))

end Box

end DefectTQFT

end
