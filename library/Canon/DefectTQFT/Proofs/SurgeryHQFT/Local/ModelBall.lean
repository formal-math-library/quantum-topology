/-
Local models of relations between dual graphs.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Local.PieceFigure
import Canon.DefectTQFT.Proofs.FRS.DrawingFamily
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loose.Basic

/-!
# Model balls

A model ball is a family of systems of tetrahedra in one compact set of space that have the same
free faces, with the same germs at their barycentres, and whose coloured dual graphs differ only
by upright drawings in one column.  A linear relation between the values of the drawings then
holds between the values of systems that differ by a copy of the model.

## Main definitions

* `DefectTQFT.ModelBall C ι n`: the models.
-/

open Set Function Filter CategoryTheory MonoidalCategory
open scoped Manifold ContDiff Topology
open RibbonGraphB DGGPR.Spanning
open LatticeConjectures.Skein (IsSpaceChart)

noncomputable section

universe v u

namespace DefectTQFT

open TetraSystem

/-- A family of coloured systems in a compact set of space with `n` common free faces, whose dual
graphs differ by drawings in one column. -/
structure ModelBall (C : Type u) [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
    (ι : Type) (n : ℕ) where
  /-- The set in space. -/
  space : Set (ℝ × ℝ × ℝ)
  isCompact_space : IsCompact space
  /-- The systems. -/
  system : ι → TetraSystem space (Subtype.val ⁻¹' frontier space)
  /-- The numbering of the free faces. -/
  outer : ∀ i, Fin n → Fin (system i).card × Fin 4
  outer_injective : ∀ i, Function.Injective (outer i)
  mate_eq_none_iff : ∀ i a, (system i).mate a = none ↔ ∃ k, outer i k = a
  /-- Corresponding free faces are the same singular triangle. -/
  cell_outer : ∀ i i' k (q : stdSimplex ℝ (Fin 3)),
    (system i).cell (outer i k).1 (stdSimplex.map (outer i k).2.succAbove q) =
      (system i').cell (outer i' k).1 (stdSimplex.map (outer i' k).2.succAbove q)
  /-- They have the same inward germ at the barycentre. -/
  germ_outer : ∀ i i' k, ∀ᶠ w : ℝ × ℝ × ℝ in 𝓝 0, 0 ≤ w.2.2 →
    (system i).spaceChart (outer i k).1 (inward (outer i k).2 w.1 w.2.1 w.2.2) =
      (system i').spaceChart (outer i' k).1 (inward (outer i' k).2 w.1 w.2.1 w.2.2)
  outgoing_outer : ∀ i i' k, (system i).outgoing (outer i k) = (system i').outgoing (outer i' k)
  isInnerRegular : ∀ i, (system i).IsInnerRegular
  /-- The colours. -/
  data : ∀ i, (system i).DualData C
  obj_outer : ∀ i i' k, (data i).obj (outer i k) = (data i').obj (outer i' k)
  /-- The points at the bottom of the drawings. -/
  bottom : Boundary C
  /-- The points at the top of the drawings. -/
  top : Boundary C
  isCentred_bottom : bottom.IsCentred
  isCentred_top : top.IsCentred
  /-- The drawings. -/
  drawing : ι → Diagram bottom top
  drawing_upright : ∀ i c, ∀ q ∈ unitSquare, ((drawing i).plaque c q).1 = 1 / 2 ∧
    ∃ s : ℝ, 0 < s ∧ fderiv ℝ ((drawing i).plaque c) q (0, 1) = (0, 0, s)
  /-- The column. -/
  chart : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ
  /-- The domain of the column. -/
  domain : Set (ℝ × ℝ × ℝ)
  isSpaceChart : IsSpaceChart (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation)
    chart domain
  column_subset : column ⊆ domain
  mapsTo_chart : MapsTo chart domain (interior space)
  /-- The common part of the dual graphs. -/
  rest : Set (Σ x : ℝ × ℝ × ℝ, TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) x ×
      TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) x × C) × Set ((unitSquare → ℝ × ℝ × ℝ) × Arrow C)
  rest_strands : ∀ z ∈ rest.1, z.1 ∉ chart '' columnSlab
  rest_coupons : ∀ w ∈ rest.2, ∀ q, w.1 q ∉ chart '' column
  /-- The dual graphs are the common part and the drawings in the column. -/
  figure_eq : ∀ i, Figure.image 𝓘(ℝ, ℝ × ℝ × ℝ) id (data i).spaceFigure =
    rest ⊔ Figure.image 𝓘(ℝ, ℝ × ℝ × ℝ) chart (RT.drawingColumn bottom top (drawing i).figure)

end DefectTQFT

end
