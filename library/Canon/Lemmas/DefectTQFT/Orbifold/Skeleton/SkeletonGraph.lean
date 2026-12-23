/-
The ribbon graph of the foam dual to a triangulation and skeleta of its discs.
-/
import Canon.Lemmas.DefectTQFT.Orbifold.Skeleton.Cubes
import Canon.Lemmas.DefectTQFT.Orbifold.Skeleton.Graph

/-!
# The ribbon graph of a dual foam with skeleta

The ribbonisation of a foam consists of its lines and points and of the lines of the skeleta of its
discs.  Here the foam is dual to a triangulation.  Its ribbon graph is drawn in balls about the
points and in tubes along the lines of the foam.  In every ball one sees the coupon of the point, the
lines that end there and the skeleta of the six discs there.  In every tube one sees the line and
beside it the strands of the skeleta of the three discs there.

## Main definitions

* `DefectTQFT.IsDualIn`: the lines and points of the foam as a graph, with cubes about them.
* `DefectTQFT.SpecialOrbifoldDatum.IsSkeletonGraph`: the ribbon graph of the foam and of skeleta.
-/

open BordismB CategoryTheory MonoidalCategory RibbonDiagramB RibbonGraphB
open FurtherTheorems.GeneralisedOrbifolds

noncomputable section

universe w v u

namespace DefectTQFT

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {R R' : DGGPR.DecoratedSurface C} {W : BordismB R.surface R'.surface}
  {τ : OrderedTriangulation R.surface} {τ' : OrderedTriangulation R'.surface}
  {t : BordismTriangulation W τ τ'}

/-- The graph `Γ` consists of **the lines and points dual to a triangulation**, with the colours `M`
and the coupons `f`.  The balls and tubes lie about its points and along its lines: every ball shows
one coupon and every tube one ribbon. -/
structure IsDualIn (ball : t.toTriangulation.Simplex 3 → ℝ × ℝ × ℝ → W.carrier)
    (tube : t.toTriangulation.Simplex 2 → ℝ × ℝ × ℝ → W.carrier)
    (M : t.toTriangulation.Simplex 2 → C)
    (f : ∀ s : t.toTriangulation.Simplex 3,
      lineProduct (fun i => M (s.face i)) (!decide (t.sign s = 1)) ⟶
        lineProduct (fun i => M (s.face i)) (decide (t.sign s = 1)))
    (Γ : DGGPR.CobordismGraph (S := R) (S' := R') W) : Prop where
  areDualCubes : AreDualCubes t ball tube
  exists_isAlongDual : ∃ (line : Fin Γ.diagram.graph.ribbons ≃ t.toTriangulation.Simplex 2)
    (point : Fin Γ.diagram.graph.coupons ≃ t.toTriangulation.Simplex 3),
    IsAlongDual t Γ line point ∧ (∀ ρ, Γ.diagram.colouring.ribbon ρ = M (line ρ)) ∧
      ∀ c, Arrow.mk (Γ.diagram.colouring.coupon c) = Arrow.mk (f (point c))
  isDrawnIn : IsDrawnIn ball tube (R := fun F => .of (M F, true)) (fun s => pointCoupon _ (f s))
    Γ.figure

/-- The coupon `f` at the point dual to a tetrahedron as a ribbon graph. -/
def pointGraph (M : Fin 4 → C) : ∀ {side : Bool},
    (lineProduct M (!side) ⟶ lineProduct M side) →
      (lineProduct (fun i => ribbon (M i)) (!side) ⟶ lineProduct (fun i => ribbon (M i)) side)
  | true, f => couponGraph _ _ f
  | false, f => couponGraph _ _ f

namespace SpecialOrbifoldDatum

variable [BraidedCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  {θ : 𝟭 C ≅ 𝟭 C} (D : SpecialOrbifoldDatum k θ)

open scoped Classical in
/-- **The ribbon graph of the foam** dual to the triangulation `t` **and of the skeleta** `S` of its
discs.  The discs have the label `A`, with a point `γ e` on the disc dual to `e`; `m F` and `a s` are
the labels of the lines and of the other points, as in the graph `Γ`.

In the ball about a point `G` shows the coupon of this point, the lines that end there and the lines
of the skeleta as `A`-ribbons, with coupons for the product, the coproduct, the action and the
coaction where they end.  In the tube about a line it shows this line and the strands beside it.  The
rest consists of the lines that end at the two ends of the bordism.  If no line of the skeleta turns
round, the directions are those of a local order.

See more: cmrss-reshetikhin-turaev-tqfts p.17
Convention: up to isotopy inside the balls; each disc has a point, through which its skeleton passes, as on p.19 of the source; the lines of the skeleta are directed along the way round the disc, and where one turns round, its two halves meet in a coupon for the pairing of `A`; the 0-skeleta at the two ends of the bordism are empty. -/
def IsSkeletonGraph (t : BordismTriangulation W τ τ') (S : ∀ e, DiscSkeleton t e)
    (m : t.toTriangulation.Simplex 2 → D.LineLabel)
    (γ : t.toTriangulation.Simplex 1 → (D.A ⟶ D.A))
    (a : ∀ s : t.toTriangulation.Simplex 3,
      lineProduct (fun i => (m (s.face i)).1) (!decide (t.sign s = 1)) ⟶
        lineProduct (fun i => (m (s.face i)).1) (decide (t.sign s = 1)))
    (G : DGGPR.CobordismGraph (S := R) (S' := R') W) : Prop :=
  ∃ (ball : t.toTriangulation.Simplex 3 → ℝ × ℝ × ℝ → W.carrier)
    (tube : t.toTriangulation.Simplex 2 → ℝ × ℝ × ℝ → W.carrier)
    (Γ : DGGPR.CobordismGraph (S := R) (S' := R') W)
    (P : PointPictures t fun F => (D.actedLine (m F)).ribbonLine.rowWith
      fun j => (S (F.face j)).strands F),
    IsDualIn ball tube (fun F => (m F).1) a Γ ∧
    (∀ s, Arrow.mk (GraphCat.homMk (P s)) = Arrow.mk ((skeletonCorners S s).graph
      (fun i j => if h : i < j then γ (s.edge i j h) else 𝟙 _)
      (fun i => (D.actedLine (m (s.face i))).ribbonLine) (pointGraph _ (a s)))) ∧
    IsDrawnIn ball tube P G.figure ∧
    ManifoldFigure.part G.figure (cubePoints ball tube)ᶜ =
      ManifoldFigure.part Γ.figure (cubePoints ball tube)ᶜ

end SpecialOrbifoldDatum

end DefectTQFT

end
