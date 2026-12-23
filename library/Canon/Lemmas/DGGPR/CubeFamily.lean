/-
Families of decorated cobordisms that differ in one cube.
-/
import Canon.Lemmas.DGGPR.LawsHold.GluingCongr
import Canon.Lemmas.CGP.DiffeomorphicEquivalence
import Canon.RibbonDiagram.Figure

/-!
# Families of decorated cobordisms that differ in one cube

Decorated cobordisms that show given expressions with common rows of ends in the cube of a chart,
continued by straight ribbons below and above it, and are one cobordism with one figure and one
weight away from this column.

## Main definitions

* `DGGPR.Spanning.column`: the column `[0, 1]² × [-1, 2]` and its slab without the two ends.
* `DGGPR.Spanning.columnFigure`: the figure of an expression continued to the column.
* `DGGPR.Spanning.IsCubeFamilyIn`: the family in a given chart with a given figure outside.
* `DGGPR.Spanning.IsCubeFamily`: the family in some chart.

## Main results

* `DGGPR.Spanning.IsCubeFamily.comp`, `DGGPR.Spanning.IsCubeFamily.of_isDiffeomorphic`.
-/

open scoped Manifold ContDiff
open CategoryTheory MonoidalCategory RibbonGraphB Set

noncomputable section

universe w v u

namespace DGGPR.Spanning

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The column `[0, 1]² × [-1, 2]` over the cube. -/
def column : Set (ℝ × ℝ × ℝ) :=
  {p | (p.1, p.2.1) ∈ unitSquare ∧ p.2.2 ∈ Icc (-1 : ℝ) 2}

/-- The column without its bottom and top faces. -/
def columnSlab : Set (ℝ × ℝ × ℝ) :=
  {p | (p.1, p.2.1) ∈ unitSquare ∧ p.2.2 ∈ Ioo (-1 : ℝ) 2}

lemma columnSlab_subset_column : columnSlab ⊆ column :=
  fun _ h => ⟨h.1, Ioo_subset_Icc_self h.2⟩

lemma isCompact_column : IsCompact column := by
  have : column = (fun q : (ℝ × ℝ) × ℝ => (q.1.1, q.1.2, q.2)) ''
      (unitSquare ×ˢ Icc (-1 : ℝ) 2) := by
    ext p
    exact ⟨fun h => ⟨((p.1, p.2.1), p.2.2), h, rfl⟩, by rintro ⟨q, hq, rfl⟩; exact hq⟩
  rw [this]
  refine (IsCompact.prod ?_ isCompact_Icc).image (by fun_prop)
  exact isCompact_Icc.prod isCompact_Icc

lemma isPreconnected_column : _root_.IsPreconnected column := by
  have : column = Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 2) :=
    Set.ext fun _ => and_assoc
  rw [this]
  exact isPreconnected_Icc.prod (isPreconnected_Icc.prod isPreconnected_Icc)

/-- The vertical translation of space by `a`. -/
def shift (a : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (p.1, p.2.1, p.2.2 + a)

variable {X Y : FreeMonoidalCategory (C × Bool)}

/-- The figure of an expression in the cube, continued in the slab of the column by the straight
ribbons over its source below and over its target above. -/
def columnFigure (E : RibbonDiagramB C X Y) : Figure C :=
  ({z ∈ ((RibbonDiagramB.boundary X).cylinder.map (shift (-1))).1 ∪ E.figure.1 ∪
      ((RibbonDiagramB.boundary Y).cylinder.map (shift 1)).1 | z.1 ∈ columnSlab}, E.figure.2)

variable {S S' : DecoratedSurface C} {ι : Type w}

/-- The cobordisms `W i` show the expressions `E i` in the column of the chart `χ` of the bordism
`B`, defined on the open set `U`, and have the figure `rest` elsewhere and the weight `n`. -/
structure IsCubeFamilyIn (W : ι → DecoratedCobordism S S') (E : ι → RibbonDiagramB C X Y)
    (B : BordismB S.surface S'.surface) (χ : ℝ × ℝ × ℝ → B.carrier) (U : Set (ℝ × ℝ × ℝ))
    (rest : BordismFigure C B.carrier) (n : ℤ) : Prop where
  /-- The chart is defined on an open set. -/
  isOpen : IsOpen U
  /-- The chart is defined on the column. -/
  column_subset : column ⊆ U
  /-- The chart is smooth. -/
  contMDiffOn : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ χ U
  /-- The chart is injective. -/
  injOn : InjOn χ U
  /-- The chart preserves orientations. -/
  preservesAt : ∀ p ∈ U,
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt B.orientation χ p
  /-- The ribbons of the common figure avoid the slab. -/
  rest_ribbons : ∀ z ∈ rest.1, z.1 ∉ χ '' columnSlab
  /-- The coupons of the common figure avoid the column. -/
  rest_coupons : ∀ w ∈ rest.2, ∀ q, w.1 q ∉ χ '' column
  /-- Every member is the common figure and its expression, on the bordism `B`. -/
  member : ∀ i, ∃ ψ : (W i).toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ B.carrier,
    CGP.IsBordismEquiv (W i).toBordismB B ψ ∧ (W i).weight = n ∧
      (W i).graph.figure.map ψ = rest ⊔ Figure.image (𝓡∂ (2 + 1)) χ (columnFigure (E i))

/-- The cobordisms `W i` show the expressions `E i` in the cube of one chart and are one
cobordism outside of it. -/
def IsCubeFamily (W : ι → DecoratedCobordism S S') (E : ι → RibbonDiagramB C X Y) : Prop :=
  ∃ (B : BordismB S.surface S'.surface) (χ : ℝ × ℝ × ℝ → B.carrier) (U : Set (ℝ × ℝ × ℝ))
    (rest : BordismFigure C B.carrier) (n : ℤ), IsCubeFamilyIn W E B χ U rest n

variable {W : ι → DecoratedCobordism S S'} {E : ι → RibbonDiagramB C X Y}

/-- Part of a family, repetitions allowed, is a family. -/
theorem IsCubeFamily.comp {κ : Type*} (h : IsCubeFamily W E) (f : κ → ι) :
    IsCubeFamily (W ∘ f) (E ∘ f) := by
  obtain ⟨B, χ, U, rest, n, h⟩ := h
  exact ⟨B, χ, U, rest, n, ⟨h.isOpen, h.column_subset, h.contMDiffOn, h.injOn, h.preservesAt,
    h.rest_ribbons, h.rest_coupons, fun i => h.member (f i)⟩⟩

/-- Diffeomorphic cobordisms form the same family. -/
theorem IsCubeFamily.of_isDiffeomorphic (h : IsCubeFamily W E)
    {W' : ι → DecoratedCobordism S S'} (hW : ∀ i, (W' i).IsDiffeomorphic (W i)) :
    IsCubeFamily W' E := by
  obtain ⟨B, χ, U, rest, n, h⟩ := h
  refine ⟨B, χ, U, rest, n, ⟨h.isOpen, h.column_subset, h.contMDiffOn, h.injOn, h.preservesAt,
    h.rest_ribbons, h.rest_coupons, fun i => ?_⟩⟩
  obtain ⟨ψ, hψ, hn, hf⟩ := h.member i
  obtain ⟨φ, hφ, hg, hw⟩ := hW i
  refine ⟨φ.trans ψ, hφ.trans hψ, hw.trans hn, ?_⟩
  rw [Diffeomorph.coe_trans, ← BordismFigure.map_map_of_mem φ ψ _
    (fun _ _ => φ.mdifferentiable (by simp) _) (fun _ _ => ψ.mdifferentiable (by simp) _), hg, hf]

end DGGPR.Spanning

end
