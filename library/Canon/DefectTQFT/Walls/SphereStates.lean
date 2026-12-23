/-
The states of a sphere with two walls.
-/
import Canon.CGP.Cylinder
import Canon.DefectTQFT.RT.Theory
import Canon.DefectTQFT.Walls.WallBicategory
import Canon.Lemmas.DefectTQFT.Orbifold.Crossing.Coaction
import Canon.Skein.Module.RibbonCoefficients

/-!
# The states of a sphere with two walls

A small sphere around a point where one line between two walls becomes another meets the lines in
two points and the walls in two arcs between them.  In the defect theory made of a
Reshetikhin–Turaev theory its state space, the set of labels of the point, is the image of the
cylinder over the sphere, in which the walls are drawn as ribbons.

* `Supplements.IsTwicePuncturedSphere S X Y`: a sphere with two punctures.
* `Supplements.IsBallWith ball`: the solid ball with drawings put into it.
* `DefectTQFT.WallLabel.withWalls X Y f`: a morphism with the two walls around it.
* `DefectTQFT.WallLabel.sphereStates.cylinderImage map u X Y`: the image of the cylinder.
* `DefectTQFT.WallLabel.sphereStates Z X Y`: the state space.
-/

universe v u

open BordismB CategoryTheory DGGPR MonoidalCategory RibbonGraphB Set TensorCat
open scoped Manifold

noncomputable section

namespace Supplements

variable {E : Type u} [Category.{v} E] [MonoidalCategory E] [RightRigidCategory E]

/-- The decorated surface `S` is a sphere with two punctures, a negative one of colour `X` and a
positive one of colour `Y`. -/
def IsTwicePuncturedSphere (S : DecoratedSurface E) (X Y : E) : Prop :=
  Nonempty (S.surface.carrier ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧
    ∃ p q, S.marks = {p, q} ∧ p.positive = false ∧ p.colour = X ∧ q.positive = true ∧ q.colour = Y

/-- The cobordisms `ball D` are the solid ball bounded by `S` with the drawing `D` put into it: the
graph in the ball is `D` in a cube, and outside the cube it is the same for all `D`. -/
def IsBallWith {S : DecoratedSurface E} {x y : FreeMonoidalCategory (E × Bool)}
    (ball : RibbonDiagramB E x y → DecoratedCobordism DecoratedSurface.empty S) : Prop :=
  ∃ (W : BordismB DecoratedSurface.empty.surface S.surface) (β : ℝ × ℝ × ℝ → W.carrier)
    (T : ManifoldFigure E (𝓡∂ (2 + 1)) W.carrier)
    (K : RibbonDiagramB E x y → CobordismGraph (S := DecoratedSurface.empty) (S' := S) W),
    Nonempty (W.carrier ≃ₜ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧
      IsOrientedCube W.orientation β ∧ ∀ D, ball D = ⟨W, K D, 0⟩ ∧
        ManifoldFigure.part (K D).figure (β '' Icc 0 1) = Figure.image (𝓡∂ (2 + 1)) β D.figure ∧
        ManifoldFigure.part (K D).figure (β '' Icc 0 1)ᶜ = T

end Supplements

namespace DefectTQFT.WallLabel

variable {E : Type u} [Category.{v} E] [MonoidalCategory E] [BraidedCategory E]
  [RightRigidCategory E] [PivotalCategoryB E] {A B : E} [MonObj A] [MonObj B] {F G : WallLabel A B}

/-- The morphism `f` from the line `X` to the line `Y`, with the walls `F` and `G` around it drawn
as ribbons in the plane of the drawing, `F` on the left and `G` on the right.  They leave the line
`X` below `f` by the coactions of `F` and `G` and end on the line `Y` above it by the actions. -/
def withWalls (X Y : Bimod (.mk F.algebra.obj) (.mk G.algebra.obj)) (f : X.X ⟶ Y.X) :
    RibbonDiagramB E (FreeMonoidalCategory.of (X.X, true)) (FreeMonoidalCategory.of (Y.X, true)) :=
  let a := FreeMonoidalCategory.of (F.algebra.obj, true)
  let b := FreeMonoidalCategory.of (G.algebra.obj, true)
  let x := FreeMonoidalCategory.of (X.X, true)
  let y := FreeMonoidalCategory.of (Y.X, true)
  let left (N : RibbonDiagramB E x y) :=
    (RibbonDiagramB.coupon x (a.tensor x) (coLeft (A := F.algebra.obj) X.actLeft)).comp
      (((RibbonDiagramB.id a).tensor N).comp (RibbonDiagramB.coupon (a.tensor y) y Y.actLeft))
  let right (N : RibbonDiagramB E x y) :=
    (RibbonDiagramB.coupon x (x.tensor b) (coRight (A := G.algebra.obj) X.actRight)).comp
      ((N.tensor (RibbonDiagramB.id b)).comp (RibbonDiagramB.coupon (y.tensor b) y Y.actRight))
  (RibbonDiagramB.id x).comp
    ((left (right (RibbonDiagramB.coupon x y f))).comp (RibbonDiagramB.id y))

variable {k : Type v} [Field k]

open Supplements in
/-- The image of the cylinder over the sphere, in a theory given by its spaces and its maps: the
morphisms `g` whose state lies in the image of the map of `C`.  Here `S` is the sphere with the two
points alone as punctures, and the state of a morphism is that of the solid ball with this coupon on
the lines, so that the states fill the space of `S`.  The cobordism `C` is the cylinder over `S`
with ribbons for the walls: its map takes the ball with a coupon to the ball with this coupon and
the walls around it. -/
def sphereStates.cylinderImage {obj : DecoratedSurface E → ModuleCat.{v} k}
    (map : ∀ {S T : DecoratedSurface E}, DecoratedCobordism S T → (obj S ⟶ obj T))
    (u : 𝟙_ (ModuleCat.{v} k) ≅ obj DecoratedSurface.empty)
    (X Y : Bimod (.mk F.algebra.obj) (.mk G.algebra.obj)) : Set (X.X ⟶ Y.X) :=
  let x := FreeMonoidalCategory.of (X.X, true)
  let y := FreeMonoidalCategory.of (Y.X, true)
  {g | ∃ (S : DecoratedSurface E) (C : DecoratedCobordism S S)
    (ball : RibbonDiagramB E x y → DecoratedCobordism DecoratedSurface.empty S),
    let state (f : X.X ⟶ Y.X) := fillingVector map u (ball (RibbonDiagramB.coupon x y f))
    IsTwicePuncturedSphere S X.X Y.X ∧ IsBallWith ball ∧ Function.Bijective state ∧
      (∃ ψ, CGP.IsCylinderMap C.toBordismB id ψ) ∧
      (∀ f, (map C).hom (state f) = fillingVector map u (ball (withWalls X Y f))) ∧
      state g ∈ LinearMap.range (map C).hom}

variable [Preadditive E] [Linear k E] {θ : 𝟭 E ≅ 𝟭 E} {r : k}

/-- The **state space of the sphere** on which two arcs, labelled by the walls `F` and `G`, run
between two points, labelled by the lines `X` and `Y`, in the defect theory made of the
Reshetikhin–Turaev theory `Z` of `E`.  It consists of the maps of bimodules from `X` to `Y`, as in
the source's example: `FurtherNotions.WallStates.coe_sphereStates`.  Its elements label the points at
which the line `X` becomes the line `Y`.

In `Z` the sphere with the two points alone has the morphisms from `X` to `Y` as its states: a
morphism stands for the ball with this coupon.  The cylinder over the sphere puts ribbons for the
two walls around the coupon, and the state space is the image of this map.  Ribbons for the phases
of `A` and `B` do not change it: `FurtherNotions.WallStates.coe_sphereStates_eq_range_withPhases`.

See more: kmrs-domain-walls-between p.18; kmrs-domain-walls-between p.17
Convention: only the sphere of the source's example, its states given as morphisms; the cylinder is known by its action on them; a wall is one ribbon, and those of the phases, which the source contracts, are left out; `X` and `Y` may be any bimodules; over `ℂ` such data exist and the span is the image (proved); `0` if no such data exist. -/
def sphereStates (Z : RTTheory k θ r) (X Y : Bimod (.mk F.algebra.obj) (.mk G.algebra.obj)) :
    Submodule k (X.X ⟶ Y.X) :=
  .span k (sphereStates.cylinderImage Z.map Z.unit X Y)

end DefectTQFT.WallLabel

end
