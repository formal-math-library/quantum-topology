/-
Families of fillings that show diagrams in one column.
-/
import Canon.DGGPR.Proofs.Local.CubeFamily
import Canon.Homfly.GraphBasis.Proofs.Setting
import Canon.RibbonGraph.Deformation

/-!
# Families of cobordisms that show diagrams in one column

The cube families of expressions ask for the drawing itself in the cube.  Here the cube holds any
diagram between the two rows, so that a family can show diagrams that only deform to drawings.

## Main definitions

* `SkeinStructure.GraphBasis.diagramColumnFigure`: the figure of a diagram between rows,
  continued to the column by straight ribbons.
* `SkeinStructure.GraphBasis.IsDiagramFamily`: cobordisms that show diagrams in one column and
  are one cobordism outside of it.
* `SkeinStructure.GraphBasis.IsLocalFunction`: functions of cobordisms with substitution in these
  families.
* `SkeinStructure.GraphBasis.HasDiagramSubstitution`: substitution for the vectors of fillings.

## Main results

* `SkeinStructure.GraphBasis.diagramColumnFigure_eq_columnFigure`: for drawings these are the
  figures of the cube families.
* `SkeinStructure.GraphBasis.IsLocalTheory.isLocalFunction`: the vectors of fillings are local.
-/

open scoped Manifold ContDiff
open CategoryTheory MonoidalCategory RibbonGraphB DGGPR DGGPR.Spanning Set

noncomputable section

universe w v u

namespace SkeinStructure.GraphBasis

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {X Y : FreeMonoidalCategory (C × Bool)}

/-- The figure of a diagram between two rows, continued in the slab of the column by the straight
ribbons over its source below and over its target above: `columnFigure` for a diagram in place of
an expression. -/
def diagramColumnFigure
    (F : Diagram (RibbonDiagramB.boundary X) (RibbonDiagramB.boundary Y)) : Figure C :=
  ({z ∈ ((RibbonDiagramB.boundary X).cylinder.map (shift (-1))).1 ∪ F.figure.1 ∪
      ((RibbonDiagramB.boundary Y).cylinder.map (shift 1)).1 | z.1 ∈ columnSlab}, F.figure.2)

/-- The column figure of a drawing is that of its expression. -/
theorem diagramColumnFigure_eq_columnFigure {E : RibbonDiagramB C X Y}
    {F : Diagram (RibbonDiagramB.boundary X) (RibbonDiagramB.boundary Y)}
    (h : F.figure = E.figure) : diagramColumnFigure F = columnFigure E := by
  rw [diagramColumnFigure, h]
  rfl

variable {S S' : DecoratedSurface C} {ι : Type*}

/-- The cobordisms `W i` show the diagrams `F i` in the column of one chart and are one
cobordism outside of it. -/
def IsDiagramFamily (W : ι → DecoratedCobordism S S')
    (F : ι → Diagram (RibbonDiagramB.boundary X) (RibbonDiagramB.boundary Y)) : Prop :=
  ∃ (B : BordismB S.surface S'.surface) (χ : ℝ × ℝ × ℝ → B.carrier) (U : Set (ℝ × ℝ × ℝ))
    (rest : BordismFigure C B.carrier) (n : ℤ),
    IsOpen U ∧ column ⊆ U ∧ ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ χ U ∧ InjOn χ U ∧
    (∀ p ∈ U, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      B.orientation χ p) ∧
    (∀ z ∈ rest.1, z.1 ∉ χ '' columnSlab) ∧ (∀ w ∈ rest.2, ∀ q, w.1 q ∉ χ '' column) ∧
    ∀ i, ∃ ψ : (W i).toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ B.carrier,
      CGP.IsBordismEquiv (W i).toBordismB B ψ ∧ (W i).weight = n ∧
        (W i).graph.figure.map ψ =
          rest ⊔ Figure.image (𝓡∂ (2 + 1)) χ (diagramColumnFigure (F i))

/-- A cube family of drawings is a family of these diagrams. -/
theorem IsDiagramFamily.of_isCubeFamily {W : ι → DecoratedCobordism S S'}
    {E : ι → RibbonDiagramB C X Y}
    {F : ι → Diagram (RibbonDiagramB.boundary X) (RibbonDiagramB.boundary Y)}
    (hF : ∀ i, (F i).figure = (E i).figure) (h : IsCubeFamily W E) : IsDiagramFamily W F := by
  obtain ⟨B, χ, U, rest, n, h⟩ := h
  refine ⟨B, χ, U, rest, n, h.isOpen, h.column_subset, h.contMDiffOn, h.injOn, h.preservesAt,
    h.rest_ribbons, h.rest_coupons, fun i => ?_⟩
  rw [diagramColumnFigure_eq_columnFigure (hF i)]
  exact h.member i

variable [BraidedCategory C] [Preadditive C]

/-- A function `v` of cobordisms with values in a module is **local** if it is the same for
diffeomorphic cobordisms and a vanishing combination of the values of expressions gives the
vanishing of that combination of the values of `v` on every family of cobordisms that show, in one
column, diagrams deformable to the drawings of these expressions, and agree outside. -/
structure IsLocalFunction (k : Type*) [CommRing k] [Linear k C] (θ : 𝟭 C ≅ 𝟭 C) {N : Type*}
    [AddCommGroup N] [Module k N] (v : DecoratedCobordism S S' → N) : Prop where
  /-- Diffeomorphic cobordisms have one value. -/
  congr : ∀ {W W' : DecoratedCobordism S S'}, W.IsDiffeomorphic W' → v W = v W'
  /-- Substitution in a column. -/
  substitution : ∀ {ι : Type} [Fintype ι] {X Y : FreeMonoidalCategory (C × Bool)}
    {E : ι → RibbonDiagramB C X Y}
    (F : ι → Diagram (RibbonDiagramB.boundary X) (RibbonDiagramB.boundary Y)),
    (∀ a, ∃ G : Diagram (RibbonDiagramB.boundary X) (RibbonDiagramB.boundary Y),
      (F a).IsDeformableTo G ∧ G.figure = (E a).figure) →
    ∀ c : ι → k, ∑ a, c a • RibbonDiagramB.eval θ (E a) = 0 →
    ∀ W : ι → DecoratedCobordism S S', IsDiagramFamily W F → ∑ a, c a • v (W a) = 0

variable {k : Type w} [Field k] [Linear k C] {obj : DecoratedSurface C → ModuleCat.{w} k}

/-- A vanishing combination of the values of expressions gives the vanishing of that combination
of the vectors of every family of fillings that show, in one column, diagrams deformable to the
drawings of these expressions, and agree outside. -/
def HasDiagramSubstitution (θ : 𝟭 C ≅ 𝟭 C)
    (map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T))
    (u : 𝟙_ (ModuleCat.{w} k) ≅ obj DecoratedSurface.empty) : Prop :=
  ∀ {ι : Type} [Fintype ι] {X Y : FreeMonoidalCategory (C × Bool)}
    {E : ι → RibbonDiagramB C X Y}
    (F : ι → Diagram (RibbonDiagramB.boundary X) (RibbonDiagramB.boundary Y)),
    (∀ a, ∃ G : Diagram (RibbonDiagramB.boundary X) (RibbonDiagramB.boundary Y),
      (F a).IsDeformableTo G ∧ G.figure = (E a).figure) →
    ∀ c : ι → k, ∑ a, c a • RibbonDiagramB.eval θ (E a) = 0 →
    ∀ {S : DecoratedSurface C} (W : ι → DecoratedCobordism DecoratedSurface.empty S),
      IsDiagramFamily W F → ∑ a, c a • fillingVector map u (W a) = 0

variable {θ : 𝟭 C ≅ 𝟭 C}
  {map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T)}
  {μ : ∀ S T : DecoratedSurface C, obj S ⊗ obj T ≅ obj (S.sum T)}
  {u : 𝟙_ (ModuleCat.{w} k) ≅ obj DecoratedSurface.empty}

/-- Diffeomorphic fillings have one vector. -/
theorem IsLocalTheory.fillingVector_congr (hT : IsLocalTheory θ obj map μ u)
    {S : DecoratedSurface C} {W W' : DecoratedCobordism DecoratedSurface.empty S}
    (h : W.IsDiffeomorphic W') : fillingVector map u W = fillingVector map u W' := by
  rw [fillingVector, fillingVector, hT.functor.map_congr _ _ h]

/-- The vector of a filling is a local function of the filling. -/
theorem IsLocalTheory.isLocalFunction (hT : IsLocalTheory θ obj map μ u)
    (hS : HasDiagramSubstitution θ map u) (S : DecoratedSurface C) :
    IsLocalFunction k θ (fillingVector map u (S := S)) where
  congr := hT.fillingVector_congr
  substitution F hF c hc W hW := hS F hF c hc W hW

end SkeinStructure.GraphBasis

end
