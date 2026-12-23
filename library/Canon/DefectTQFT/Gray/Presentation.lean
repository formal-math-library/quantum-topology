/-
Presentations of the diagrams of a defect theory by decorated spheres and balls.
-/
import Canon.DefectTQFT.Gray.Drawing
import Canon.DefectTQFT.Bord.Monoidal

/-!
# Presentations of the cube diagrams

A field theory is evaluated on decorated objects and bordisms. A presentation chooses, for all
parallel sequences of steps, a decorated sphere with a chart on the sphere between their
diagrams, and decorated balls with charts on the pictures of the identities, the compositions
and the crossing in which the inner spheres fill the holes.

## Main definitions

* `DefectTQFT.DefectBordism.IsBall`, `DefectTQFT.DefectBordism.IsBallWithHoles`: bordisms given
  by a picture.
* `FurtherTheory.SphereChoice glyph`: the choices of spheres.
* `DefectTQFT.Presentation glyph`: the choices of spheres and balls.
-/

noncomputable section

namespace DefectTQFT

universe u

open StratifiedComplex

variable {D : DefectData.{u} 3} {M N S T : DefectObj D} {W : StratifiedComplex D.Label 0}
  {X : Set (Fin 3 → ℝ)} {μ ν ν' : (Fin 3 → ℝ) → Mark D.Label}
  {n n' : (Fin 3 → ℝ) → List (Fin 3 → ℝ)}

/-- The point `x` of an object attached by the marking `m` of its vertices sits at `r` in the
chart `φ`. -/
def StratifiedComplex.PictureIso.SitsAt (φ : W.PictureIso X μ n) (m : ℕ → ℕ) (x : M.complex.Space)
    (r : Fin 3 → ℝ) : Prop :=
  ∃ y : W.Space, y.1 = markPoint m (M.complex.support x.1) x.1 ∧ (φ.toHomeomorph y).1 = r

/-- The point of the boundary of the inner cube of the unit cube at the corner `o` that stands for
the point `q` of the boundary of the unit cube. -/
def holePlace (o q : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  o i + 1 / 4 + q i / 2

/-- The vertex of a disjoint union that comes from the vertex `v` of the first summand. -/
def firstSummand (v : ℕ) : ℕ :=
  2 * v

/-- The vertex of a disjoint union that comes from the vertex `v` of the second summand. -/
def secondSummand (v : ℕ) : ℕ :=
  2 * v + 1

/-- The object drawn by `ψ` on the boundary of the unit cube is attached by `m` as the boundary of
the inner cube of the unit cube at the corner `o`. -/
def StratifiedComplex.PictureIso.FillsHole (φ : W.PictureIso X μ n)
    (ψ : S.complex.PictureIso cubeBoundary ν n') (m : ℕ → ℕ) (o : Fin 3 → ℝ) : Prop :=
  ∀ x, φ.SitsAt m x (holePlace o (ψ.toHomeomorph x).1)

/-- The boundary of the box of the given size. -/
def boxBoundary (size : Fin 3 → ℝ) : Set (Fin 3 → ℝ) :=
  {r | (∀ i, r i ∈ Set.Icc 0 (size i)) ∧ ∃ i, r i = 0 ∨ r i = size i}

/-- The object drawn by `ψ` on the boundary of the unit cube is attached by `m` as the boundary of
the box of the given size, after a rescaling `ρ`: a homeomorphism of the two boundaries that takes
each face to the corresponding face and, at the points with the property `K`, lines parallel to the
first axis to such lines. -/
def StratifiedComplex.PictureIso.IsRescaledBoundary (φ : W.PictureIso X μ n)
    (ψ : N.complex.PictureIso cubeBoundary ν n') (m : ℕ → ℕ) (size : Fin 3 → ℝ)
    (K : (Fin 3 → ℝ) → Prop) : Prop :=
  ∃ ρ : cubeBoundary ≃ₜ boxBoundary size,
    (∀ q i, (q.1 i = 0 → (ρ q).1 i = 0) ∧ (q.1 i = 1 → (ρ q).1 i = size i)) ∧
    (∀ q q', K q.1 → (∀ j, j ≠ 0 → q'.1 j = q.1 j) → ∀ j, j ≠ 0 → (ρ q').1 j = (ρ q).1 j) ∧
    ∀ x, φ.SitsAt m x (ρ (ψ.toHomeomorph x)).1

/-- The object drawn by `ψ` is attached as the boundary of the box of the given size after a
rescaling that keeps the lines across the surfaces on the bottom and the top and on the two faces at
the ends of the middle coordinate. -/
def StratifiedComplex.PictureIso.IsOuterBoundary (φ : W.PictureIso X μ n)
    (ψ : N.complex.PictureIso cubeBoundary ν n') (m : ℕ → ℕ) (size : Fin 3 → ℝ) : Prop :=
  φ.IsRescaledBoundary ψ m size fun q => ∃ i ∈ ({1, 2} : Finset (Fin 3)), q i = 0 ∨ q i = 1

/-- The bordism is the ball with the marks `μ`: it is isomorphic to this picture on the box of the
given size, with the outgoing end, drawn by `ψ`, on the boundary of the box. -/
def DefectBordism.IsBall (W : DefectBordism M N) (μ : (Fin 3 → ℝ) → Mark D.Label)
    (size : Fin 3 → ℝ) (ψ : N.complex.PictureIso cubeBoundary ν n) : Prop :=
  ∃ φ : W.complex.PictureIso (boxWithHoles size []) μ (fun _ => []),
    φ.IsOuterBoundary ψ W.outMap size

/-- The bordism out of two spheres is the ball with two holes and the marks `μ`: it is isomorphic to
this picture on the box of the given size less the inner cubes at the corners `o` and `o'`, with the
outgoing end, drawn by `ψ`, on the boundary of the box and the two spheres, drawn by `ψS` and `ψT`,
around the holes. -/
def DefectBordism.IsBallWithHoles {ν'' : (Fin 3 → ℝ) → Mark D.Label}
    {n'' : (Fin 3 → ℝ) → List (Fin 3 → ℝ)} (W : DefectBordism (S.tensor T) N)
    (μ : (Fin 3 → ℝ) → Mark D.Label) (size : Fin 3 → ℝ) (ψ : N.complex.PictureIso cubeBoundary ν n)
    (ψS : S.complex.PictureIso cubeBoundary ν' n') (o : Fin 3 → ℝ)
    (ψT : T.complex.PictureIso cubeBoundary ν'' n'') (o' : Fin 3 → ℝ) : Prop :=
  ∃ φ : W.complex.PictureIso (boxWithHoles size [o, o']) μ (fun _ => []),
    φ.IsOuterBoundary ψ W.outMap size ∧
    φ.FillsHole ψS (fun v => W.inMap (firstSummand v)) o ∧
    φ.FillsHole ψT (fun v => W.inMap (secondSummand v)) o'

end DefectTQFT

namespace FurtherTheory

open DefectTQFT

universe u

/-- A choice of defect spheres: for parallel sequences `X` and `X'` a decorated surface
`S_{X,X'}`, given up to the homeomorphism `sphereChart` as the boundary of the cube with `X` on
the bottom and `X'` on the top. For generators drawn by lines and folds these spheres are
constructed from the cube in `FurtherNotions.DefectSphere.spheres`, and every choice is isomorphic to
the constructed one by a unique isomorphism that keeps the places on the sphere.

See more: carqueville-meusburger-schaumann-3d-defect-tqft p.32
See more: carqueville-meusburger-schaumann-3d-defect-tqft p.31

Convention: the boundary of the cube stands for the round sphere by radial projection, so any surface with a chart on the picture is a representative, as diagrams are up to isotopy; for lines and folds such spheres are constructed, and any two choices differ by a unique isomorphism. -/
structure SphereChoice {D : DefectTQFT.DefectData.{u} 3} {A : AdjacencyReading D}
    {G : ∀ {c d : A.data.D3}, SurfaceWord A.data c d → SurfaceWord A.data c d → Type u}
    (glyph : Glyph A G) : Type u where
  /-- The sphere of two parallel sequences. -/
  sphere : ∀ {a b : A.data.D3} {f g : SurfaceWord A.data a b},
    StepSequence G f g → StepSequence G f g → DefectObj D
  /-- The chart of a sphere on the boundary of the cube between the diagrams. -/
  sphereChart : ∀ {a b : A.data.D3} {f g : SurfaceWord A.data a b} (X X' : StepSequence G f g),
    (sphere X X').complex.PictureIso cubeBoundary (sphereMark glyph X X') fun q => [cubeOutward q]

end FurtherTheory

namespace DefectTQFT

universe u

variable {D : DefectData.{u} 3}

/-- A choice of the decorated manifolds of the construction of `T'_Z`, with no theory applied
yet. The spheres `S_{X,X'}` are those of the inherited `FurtherTheory.SphereChoice`. The further
fields are the defect balls that the construction evaluates afterwards: the cube over a diagram,
the cube with two balls removed for each of the three ways to put two cubes together, the spheres
of the composed cubes pointwise on the boundaries of the holes in the order of composition, and
the cube of a crossing.

For the glyphs of lines and of lines and folds such choices exist for every reading of the
adjacency data, and any two differ by isomorphisms of their spheres that respect every ball. A
theory is applied to them in `Presentation.operations`.


Convention: a choice of what Z is evaluated on (in `operations`): p.32's spheres, the balls of pp.35-37 and the tensorator's (3.21); for lines/folds it exists, unique up to iso (proved); any object charted on a picture represents it; rescaling keeps faces and, on horizontal/middle ones, lines across surfaces; cubes are balls there and project radially; windows are equal; diagrams are up to isotopy. 

See more: carqueville-meusburger-schaumann-3d-defect-tqft p.31
See more: carqueville-meusburger-schaumann-3d-defect-tqft p.32
See more: carqueville-meusburger-schaumann-3d-defect-tqft p.35
See more: carqueville-meusburger-schaumann-3d-defect-tqft p.36
See more: carqueville-meusburger-schaumann-3d-defect-tqft p.37 -/
structure Presentation {A : AdjacencyReading D}
    {G : ∀ {c d : A.data.D3}, SurfaceWord A.data c d → SurfaceWord A.data c d → Type u}
    (glyph : Glyph A G) : Type u extends FurtherTheory.SphereChoice glyph where
  /-- The ball of the identity. -/
  idBall : ∀ {a b : A.data.D3} {f g : SurfaceWord A.data a b} (X : StepSequence G f g),
    DefectBordism (DefectObj.empty D) (sphere X X)
  idBall_isBall : ∀ {a b : A.data.D3} {f g : SurfaceWord A.data a b} (X : StepSequence G f g),
    (idBall X).IsBall (productMark glyph X) ![1, 1, 1] (sphereChart X X)
  /-- The ball of vertical composition. -/
  vcomp : ∀ {a b : A.data.D3} {f g : SurfaceWord A.data a b} (X Y W : StepSequence G f g),
    DefectBordism ((sphere X Y).tensor (sphere Y W)) (sphere X W)
  vcomp_isBall : ∀ {a b : A.data.D3} {f g : SurfaceWord A.data a b}
    (X Y W : StepSequence G f g),
    (vcomp X Y W).IsBallWithHoles (vcompMark glyph X Y W) ![1, 1, 2] (sphereChart X W)
      (sphereChart X Y) 0 (sphereChart Y W) (Pi.single 2 1)
  /-- The ball of horizontal composition. -/
  hcomp : ∀ {a b : A.data.D3} {f g h : SurfaceWord A.data a b} (X X' : StepSequence G f g)
    (Y Y' : StepSequence G g h),
    DefectBordism ((sphere X X').tensor (sphere Y Y')) (sphere (X.comp Y) (X'.comp Y'))
  hcomp_isBall : ∀ {a b : A.data.D3} {f g h : SurfaceWord A.data a b}
    (X X' : StepSequence G f g) (Y Y' : StepSequence G g h),
    (hcomp X X' Y Y').IsBallWithHoles
      (hcompMark (cellPicture glyph X X') (cellPicture glyph Y Y')) ![1, 2, 1]
      (sphereChart (X.comp Y) (X'.comp Y')) (sphereChart X X') (Pi.single 1 1) (sphereChart Y Y') 0
  /-- The ball of the Gray product. -/
  box : ∀ {a b c : A.data.D3} {f f' : SurfaceWord A.data a b} {g g' : SurfaceWord A.data b c}
    (X X' : StepSequence G f f') (Y Y' : StepSequence G g g'),
    DefectBordism ((sphere X X').tensor (sphere Y Y')) (sphere (X.box Y) (X'.box Y'))
  box_isBall : ∀ {a b c : A.data.D3} {f f' : SurfaceWord A.data a b}
    {g g' : SurfaceWord A.data b c} (X X' : StepSequence G f f') (Y Y' : StepSequence G g g'),
    (box X X' Y Y').IsBallWithHoles (boxMark glyph X X' Y Y') ![2, 2, 1]
      (sphereChart (X.box Y) (X'.box Y'))
      (sphereChart X X') (Pi.single 0 1 + Pi.single 1 1) (sphereChart Y Y') 0
  /-- The crossing cube. -/
  crossing : ∀ {a b c : A.data.D3} {f f' : SurfaceWord A.data a b}
    {g g' : SurfaceWord A.data b c} (X : StepSequence G f f') (Y : StepSequence G g g'),
    DefectBordism (DefectObj.empty D)
      (sphere ((X.box (.nil (f := g))).comp (StepSequence.box (.nil (f := f')) Y))
        ((StepSequence.box (.nil (f := f)) Y).comp (X.box (.nil (f := g')))))
  crossing_isBall : ∀ {a b c : A.data.D3} {f f' : SurfaceWord A.data a b}
    {g g' : SurfaceWord A.data b c} (X : StepSequence G f f') (Y : StepSequence G g g'),
    (crossing X Y).IsBall (crossingMark glyph X Y) ![2, 2, 1] (sphereChart _ _)

end DefectTQFT

end
