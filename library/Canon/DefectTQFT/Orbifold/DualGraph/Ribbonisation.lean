/-
The ribbonisation of the foam dual to an ordered triangulation.
-/
import Canon.DefectTQFT.Orbifold.DualGraph.Picture
import Canon.Lemmas.DefectTQFT.Orbifold.Crossing.Coaction
import Canon.Skein.Module.RibbonCoefficients

/-!
# The ribbonisation of the foam dual to a triangulation

The Poincaré dual of an ordered triangulation of a bordism is a foam: a disc for every edge, a line
for every triangle and a point for every tetrahedron, half-discs and lines with an end at the
boundary.  Its discs have the label `A` and a point on each of them, labelled by an endomorphism of
`A`; its lines are labelled by objects on which `A` acts for each of the three discs there, its
points by morphisms.  Reshetikhin–Turaev theories read it as a ribbon graph, its ribbonisation: the
lines and points of the foam stay, and every disc becomes a network of `A`-lines drawn on it.

## Main definitions

* `DefectTQFT.dualPuncture τ s X`: the point dual to a triangle as a puncture.
* `DefectTQFT.surfaceWithDualPoints D S τ`: the surface `S` with the points dual to the triangles of
  `τ` as punctures, coloured by the special orbifold datum `D`.
* `DefectTQFT.SpecialOrbifoldDatum.IsRibbonisation D t m γ a G`: the ribbon graph `G` in the
  bordism is a ribbonisation of the foam dual to the triangulation `t`, with the labels `m` of the
  lines, `γ` of the points of the discs and `a` of the other points.
* `DefectTQFT.SpecialOrbifoldDatum.discLabel D t e`,
  `DefectTQFT.SpecialOrbifoldDatum.pointLabel D t s`: the labels of these points for the special
  orbifold datum `D`.
-/

open scoped Manifold
open BordismB CategoryTheory ComonObj MonoidalCategory MonObj RibbonGraphB Set

noncomputable section

universe w v u

namespace DefectTQFT

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The point dual to the triangle `a < b < c` of a surface as a puncture of the colour `X`: the
barycentre, framed in the direction from `a` to `c` and positive exactly when the triangle is
negative. -/
def dualPuncture {S : ClosedOrientedManifold 2} (τ : OrderedTriangulation S)
    (s : τ.toTriangulation.Simplex 2) (X : C) : DGGPR.MarkedPoint C S where
  pt := triangleLine s 0
  positive := decide (τ.sign s = -1)
  vec := mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (triangleLine s) 0 1
  vec_ne_zero := mfderiv_triangleLine_ne_zero τ.isOfClass s
  colour := X

variable [BraidedCategory C] [RightRigidCategory C]

/-- The surface `S` with the dual of the ordered triangulation `τ`, decorated by the special
orbifold datum `D` and **ribbonised**: the points dual to the triangles become punctures, whose
colour is the label `T` of the lines of a foam.  Their signs are those on the sphere around a point
`α` of a foam: negative on the two lines that end at `α` and positive on the two that begin there.

See more: cmrss-reshetikhin-turaev-tqfts p.16; crs-orbifolds-reshetikhin-turaev p.34
Convention: the defect surface is dual to `τ`, its lines have empty 0-skeleta (no punctures); a triangle of sign `+1` has a negative point, as around `α` on p.14 of crs-orbifolds-reshetikhin-turaev (opposite to p.41 of carqueville-runkel-schaumann-orbifolds-defect-tqft); framed from lowest to highest vertex -/
def surfaceWithDualPoints {k : Type w} [Field k] [Preadditive C] [Linear k C] {θ : 𝟭 C ≅ 𝟭 C}
    (D : SpecialOrbifoldDatum k θ) (S : ExtendedSurface) (τ : OrderedTriangulation S.surface) :
    DGGPR.DecoratedSurface C where
  toExtendedSurface := S
  marks := Set.range fun s => dualPuncture τ s D.T
  finite_marks := Set.finite_range _
  injOn_pt := by
    rintro _ ⟨s, rfl⟩ _ ⟨s', rfl⟩ h
    rw [triangleLine_zero_injective h]

/-- The ribbon graph `N` is a plane **network** of `A`-lines with `n` points `γ`: it is built, by
putting graphs side by side and on top of each other, from strands, from coupons for the product and
the coproduct of `A` and from `n` coupons `γ`. -/
def IsNetwork {A : C} [FrobeniusObj A] (γ : A ⟶ A) {X Y : FreeMonoidalCategory (C × Bool)}
    (N : RibbonDiagramB C X Y) (n : ℕ) : Prop :=
  let a := FreeMonoidalCategory.of (A, true)
  ∀ P : ∀ {X Y : FreeMonoidalCategory (C × Bool)}, RibbonDiagramB C X Y → ℕ → Prop,
    (∀ {X Y : FreeMonoidalCategory (C × Bool)} (s : X ⟶ Y), P (.struct s) 0) →
    P (.coupon a (a.tensor a) Δ[A]) 0 → P (.coupon (a.tensor a) a μ[A]) 0 → P (.coupon a a γ) 1 →
    (∀ {X Y Z Q R i j}, @P X Y Q i → @P Y Z R j → P (Q.comp R) (i + j)) →
    (∀ {X Y X' Y' Q R i j}, @P X Y Q i → @P X' Y' R j → P (Q.tensor R) (i + j)) → P N n

variable {k : Type w} [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C}

namespace SpecialOrbifoldDatum

variable (D : SpecialOrbifoldDatum k θ)

/-- The labels of lines at which three discs with the label `A` meet: objects on which `A` acts from
the left, for the disc dual to the edge `ac` of the triangle `a < b < c`, and twice from the right,
for those of `ab` and `bc`. -/
abbrev LineLabel : Type _ := Σ M : C, BimoduleStructure D.A (D.A ⊗ D.A) M

/-- The line dual to the triangle `F`, with the label `L` and with the networks `N e` on those discs
whose edges `e` have `f e = F`.  Both ends of a network lie on the line: there are coupons for the
coaction and for the action of `A` for this disc. -/
def lineWithNetworks {X Y : ClosedOrientedManifold 2} {W : BordismB X Y}
    {τ : OrderedTriangulation X} {τ' : OrderedTriangulation Y} (t : BordismTriangulation W τ τ')
    (f : t.toTriangulation.Simplex 1 → t.toTriangulation.Simplex 2)
    (N : t.toTriangulation.Simplex 1 → RibbonDiagramB C
      (FreeMonoidalCategory.of (D.A, true)) (FreeMonoidalCategory.of (D.A, true)))
    (L : D.LineLabel) (F : t.toTriangulation.Simplex 2) :
    RibbonDiagramB C (FreeMonoidalCategory.of (L.1, true)) (FreeMonoidalCategory.of (L.1, true)) :=
  let a := FreeMonoidalCategory.of (D.A, true)
  let l := FreeMonoidalCategory.of (L.1, true)
  let id := RibbonDiagramB.id l
  let left (r : D.A ⊗ L.1 ⟶ L.1) (N : RibbonDiagramB C a a) :=
    (RibbonDiagramB.coupon l (a.tensor l) (coLeft (A := D.A) r)).comp
      ((N.tensor id).comp (RibbonDiagramB.coupon (a.tensor l) l r))
  let right (r : L.1 ⊗ D.A ⟶ L.1) (N : RibbonDiagramB C a a) :=
    (RibbonDiagramB.coupon l (l.tensor a) (coRight (A := D.A) r)).comp
      ((id.tensor N).comp (RibbonDiagramB.coupon (l.tensor a) l r))
  let network (i : Fin 3) := if f (F.face i) = F then ![right (actFactorSnd L.2.actRight),
    left L.2.actLeft, right (actFactorFst L.2.actRight)] i (N (F.face i)) else id
  id.comp (((network 0).comp ((network 1).comp (network 2))).comp id)

/-- The ribbon graph `G` in the bordism `W` is a **ribbonisation** of the foam dual to the ordered
triangulation `t`.  For any admissible skeleta of the discs there is also the ribbon graph of the
foam with these skeleta, and in a Reshetikhin–Turaev theory it has the same map as `G`:
`DefectTQFT.isSkeletonGraph_map_eq_isRibbonisation`.  The discs of the foam have the label `A`, with
a point of the label `γ e` on the disc dual to every edge `e`; the line dual to every triangle `F`
has the label `m F` and the point dual to every tetrahedron `s` the label `a s`.

The lines and points of the foam form the graph `G₀`.  On the disc dual to every edge `e` a skeleton
is drawn, a network `N e` of `A`-lines through its point: it has two ends, both on one of the lines
around the disc, that dual to a triangle `f e`.  So `G` is `G₀` but in a ball `β F` about a point of
the line dual to every triangle `F`, in which it shows this line with these networks.

See more: cmrss-reshetikhin-turaev-tqfts p.17; cmrss-reshetikhin-turaev-tqfts p.16; cmrss-reshetikhin-turaev-tqfts p.19
Convention: the defect bordism is the foam dual to an ordered triangulation; each of its discs has a point defect `γ e`, as on p.19 of cmrss-reshetikhin-turaev-tqfts, through which the skeleton of the disc passes: one further coupon; a skeleton has both ends on one line around its disc and none at the ends of the bordism. -/
def IsRibbonisation {R R' : DGGPR.DecoratedSurface C} {W : BordismB R.surface R'.surface}
    {τ : OrderedTriangulation R.surface} {τ' : OrderedTriangulation R'.surface}
    (t : BordismTriangulation W τ τ') (m : t.toTriangulation.Simplex 2 → D.LineLabel)
    (γ : t.toTriangulation.Simplex 1 → (D.A ⟶ D.A)) (a : t.toTriangulation.Simplex 3 → Arrow C)
    (G : DGGPR.CobordismGraph (S := R) (S' := R') W) : Prop :=
  ∃ (G₀ : DGGPR.CobordismGraph (S := R) (S' := R') W)
    (line : Fin G₀.diagram.graph.ribbons ≃ t.toTriangulation.Simplex 2)
    (point : Fin G₀.diagram.graph.coupons ≃ t.toTriangulation.Simplex 3)
    (f : t.toTriangulation.Simplex 1 → t.toTriangulation.Simplex 2)
    (N : t.toTriangulation.Simplex 1 → RibbonDiagramB C
      (FreeMonoidalCategory.of (D.A, true)) (FreeMonoidalCategory.of (D.A, true)))
    (β : t.toTriangulation.Simplex 2 → ℝ × ℝ × ℝ → W.carrier),
    let ball := fun F => β F '' Icc 0 1
    IsAlongDual t G₀ line point ∧
    (∀ ρ, G₀.diagram.colouring.ribbon ρ = (m (line ρ)).1) ∧
    (∀ c, Arrow.mk (G₀.diagram.colouring.coupon c) = a (point c)) ∧
    (∀ e, e.1 ⊆ (f e).1 ∧ IsNetwork (γ e) (N e) 1) ∧
    (∀ F, IsOrientedCube W.orientation (β F) ∧
      (∃ h, ∃ u ∈ Icc (0 : ℝ) 1, G₀.diagram.strand (line.symm F) u ∈ openCube ∧
        G₀.chart h (G₀.diagram.strand (line.symm F) u) ∈ ball F) ∧
      ManifoldFigure.part G₀.figure (ball F) = Figure.image (𝓡∂ (2 + 1)) (β F)
        (RibbonDiagramB.id (FreeMonoidalCategory.of ((m F).1, true))).figure ∧
      ManifoldFigure.part G.figure (ball F) = Figure.image (𝓡∂ (2 + 1)) (β F)
        (D.lineWithNetworks t f N (m F) F).figure) ∧
    Pairwise (Function.onFun Disjoint ball) ∧
    ManifoldFigure.part G.figure (⋃ F, ball F)ᶜ = ManifoldFigure.part G₀.figure (⋃ F, ball F)ᶜ

variable {X Y : ClosedOrientedManifold 2} {W : BordismB X Y} {τ : OrderedTriangulation X}
  {τ' : OrderedTriangulation Y} (t : BordismTriangulation W τ τ')

/-- The label of the point on the disc dual to the edge `e`: `ψ²`, and `ψ` on a half-disc, that is
if `e` lies in one of the two ends. A disc that meets neither end has `ψ²`
(`DefectTQFT.RibbonisationSanity.discLabel_of_notMem_ends`), one that meets an end has `ψ`
(`DefectTQFT.RibbonisationSanity.discLabel_of_mem_ends`).

See more: crs-orbifolds-reshetikhin-turaev p.34; cmrss-reshetikhin-turaev-tqfts p.21 -/
def discLabel (e : t.toTriangulation.Simplex 1) : D.A ⟶ D.A :=
  D.psiPow (dualWeight t e.1)

/-- The label of the point dual to the tetrahedron `s`: `α` if it is positive and `ᾱ` if it is
negative. Coupons with these labels fit the lines there: the foam dual to the boundary of the
4-simplex has ribbonisations with them (`DefectTQFT.SphereDual.exists_isRibbonisation_pointLabel`).

See more: cmrss-reshetikhin-turaev-tqfts p.21; cmrss-reshetikhin-turaev-tqfts p.20 -/
def pointLabel (s : t.toTriangulation.Simplex 3) : Arrow C :=
  if t.sign s = 1 then Arrow.mk D.alpha else Arrow.mk D.alphaBar

end SpecialOrbifoldDatum

end DefectTQFT

end
