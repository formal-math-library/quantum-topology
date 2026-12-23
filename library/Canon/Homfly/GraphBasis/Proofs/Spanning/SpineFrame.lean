/-
Columns round the coupons, the ribbons and the cuts of a spine.
-/
import Canon.Homfly.GraphBasis.Proofs.Spanning.Chart
import Canon.Homfly.GraphBasis.Proofs.Spanning.Drawable
import Canon.Homfly.GraphBasis.Proofs.Spanning.StraightBall
import Canon.Lemmas.RibbonDiagram.CouponDiagram

/-!
# Frames of spines

A frame of a spine cuts every ribbon near its bases in short columns, its cuts, and has a column
round every coupon, its legs being graphs over the height there, and one along the rest of every
ribbon, so that the ends of these columns lie in the middles of the cuts.

## Main definitions

* `SkeinStructure.GraphBasis.shape`: the points of the ribbons of a diagram in the open cube,
  with given colours.
* `SkeinStructure.GraphBasis.SpineFrame`: frames.
-/

open CategoryTheory MonoidalCategory DGGPR DGGPR.Spanning RibbonGraphB Set
open scoped ContDiff

noncomputable section

universe v u

namespace SkeinStructure.GraphBasis

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The points of the ribbons of `D` in the open cube with the colours `col`. -/
def shape {A B : Boundary C} (D : Diagram A B) (col : Fin D.graph.ribbons → C) :
    Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) :=
  {z | z.1 ∈ openCube ∧ ∃ r, ∃ s ∈ Icc (0 : ℝ) 1, ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ c : ℝ,
    z = (D.strand r s, (a * outward (D.graph.dir r)) • deriv (D.strand r) s,
      b • D.framing r s + c • deriv (D.strand r) s, col r)}

variable (C) in
/-- The second coordinates of the points of the row of `n` entries. -/
def rowPos (n : ℕ) (i : Fin n) : ℝ :=
  RibbonDiagramB.rowY (RibbonDiagramB.listRow (List.replicate n ((𝟙_ C : C), true)))
    (i.cast (by rw [RibbonDiagramB.ends_listRow, List.length_replicate]))

variable {S : DecoratedSurface C} (M : DecoratedCobordism DecoratedSurface.empty S)

/-- The row over the top base of the coupon `c` for the colours `col` of the ribbons. -/
def legRow (col : Fin M.graph.diagram.graph.ribbons → C) (c : Fin M.graph.diagram.graph.coupons) :
    FreeMonoidalCategory (C × Bool) :=
  RibbonDiagramB.listRow ((M.graph.diagram.graph.legs c true).map
    fun b => (col b.1, M.graph.diagram.graph.upward b false))

/-- The places of the cuts: both bases of every ribbon, one for an annulus. -/
abbrev SpineCut : Type :=
  {b : Fin M.graph.diagram.graph.ribbons × Bool //
    M.graph.diagram.graph.annular b.1 = true → b.2 = false}

open Classical in
/-- The heights of the middle of a cut, in the direction of the ribbon, with all that follows
towards a free base. -/
def cutInterval (b : SpineCut M) : Set ℝ :=
  if M.graph.diagram.graph.IsFree b.1 then
    if b.1.2 = M.graph.diagram.graph.dir b.1.1 then Ioo (3 / 8) 3 else Ioo (-2) (5 / 8)
  else Ioo (3 / 8) (5 / 8)

/-- The column of a cut with its middle. -/
def cutBox (b : SpineCut M) : Set (ℝ × ℝ × ℝ) :=
  {p | (p.1, p.2.1) ∈ unitSquare ∧ p.2.2 ∈ Icc (-1 : ℝ) 2 ∪ cutInterval M b}

/-- The middle of a cut, over the open square. -/
def cutCore (b : SpineCut M) : Set (ℝ × ℝ × ℝ) :=
  {p | (p.1, p.2.1) ∈ openSquare ∧ p.2.2 ∈ cutInterval M b}

/-- The columns that remain: round the coupons and along the ribbons. -/
abbrev SpineRegion : Type :=
  Fin M.graph.diagram.graph.coupons ⊕ Fin M.graph.diagram.graph.ribbons

/-- **A frame of a spine.** -/
structure SpineFrame where
  /-- A thin neighbourhood of the spine. -/
  V : Set (ℝ × ℝ × ℝ)
  /-- The length of the straight ends in the regions. -/
  δ : ℝ
  /-- The cuts, along the ribbons. -/
  cut : SpineCut M → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ
  /-- Their domains. -/
  cutDom : SpineCut M → Set (ℝ × ℝ × ℝ)
  /-- The regions. -/
  region : SpineRegion M → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ
  /-- Their domains. -/
  regionDom : SpineRegion M → Set (ℝ × ℝ × ℝ)
  /-- The first coordinates of the legs of the coupons over the height. -/
  legFst : ∀ c, Fin (M.graph.diagram.graph.legs c true).length → ℝ → ℝ
  /-- Their second coordinates. -/
  legSnd : ∀ c, Fin (M.graph.diagram.graph.legs c true).length → ℝ → ℝ
  /-- The slopes of their framings. -/
  legSlope : ∀ c, Fin (M.graph.diagram.graph.legs c true).length → ℝ → ℝ
  /-- The straight ends have a positive length. -/
  δ_pos : 0 < δ
  /-- They are above the squares of the coupons. -/
  δ_lt : δ < 1 / 3
  /-- The neighbourhood is open. -/
  isOpen_V : IsOpen V
  /-- It lies in the drawing space. -/
  V_subset : V ⊆ drawingSpace M
  /-- It holds the spine. -/
  support_subset : M.graph.diagram.support ∩ openCube ⊆ V
  /-- It holds short vertical tubes below the marked points. -/
  tube_end : ∀ a ∈ M.graph.top.pts, ∃ Q ε, IsOpen Q ∧ a.1 ∈ Q ∧ 0 < ε ∧
    ∀ q ∈ Q, ∀ z ∈ Ioo (1 - ε) 1, ((q.1, q.2, z) : ℝ × ℝ × ℝ) ∈ V
  /-- The cuts are embedded, with all that follows them towards a free base. -/
  cut_chart : ∀ b, IsChartInto (drawingSpace M) (cutBox M b) (cutDom b) (cut b)
  /-- In the box of a cut the neighbourhood is what lies over the open square. -/
  cut_mem : ∀ b, ∀ p ∈ cutBox M b, cut b p ∈ V ↔ (p.1, p.2.1) ∈ openSquare
  /-- Different cuts are disjoint. -/
  cut_disjoint : Pairwise fun b b' => Disjoint (cut b '' cutBox M b) (cut b' '' cutBox M b')
  /-- The spine is the axis of every cut, in the direction of the ribbon. -/
  cut_shape : ∀ (col : Fin M.graph.diagram.graph.ribbons → C) (b : SpineCut M),
    {z ∈ shape M.graph.diagram col | z.1 ∈ cut b '' cutBox M b} =
      (Figure.map (cut b) (rowLines (.of (col b.1.1, true)) (fun a _ => a)
        (Icc (-1) 2 ∪ cutInterval M b), ∅)).1
  /-- The middle of a cut at a free base rises to the top face. -/
  face_limit : ∀ b, M.graph.diagram.graph.IsFree b.1 → ∀ η > (0 : ℝ),
    ∃ z₀ ∈ cutInterval M b, ∀ p ∈ cutBox M b,
      (if b.1.2 = M.graph.diagram.graph.dir b.1.1 then z₀ ≤ p.2.2 else p.2.2 ≤ z₀) →
        1 - η < (cut b p).2.2
  /-- The regions are embedded columns. -/
  region_chart : ∀ R, IsChartInto (drawingSpace M) column (regionDom R) (region R)
  /-- Different regions are disjoint. -/
  region_disjoint : Pairwise fun R R' => Disjoint (region R '' column) (region R' '' column)
  /-- In a region the neighbourhood is over the middle of the column or in middles of cuts. -/
  region_capture : ∀ R, ∀ p ∈ column, region R p ∈ V →
    p ∈ middleBox δ ∨ ∃ b, region R p ∈ cut b '' cutCore M b
  /-- The regions and the middles of the cuts cover the neighbourhood. -/
  cover : ∀ p ∈ V, (∃ R, p ∈ region R '' columnSlab) ∨ ∃ b, p ∈ cut b '' cutCore M b
  /-- The spine is the axis of the region of a ribbon, in its direction. -/
  edge_shape : ∀ (col : Fin M.graph.diagram.graph.ribbons → C) (r),
    {z ∈ shape M.graph.diagram col | z.1 ∈ region (.inr r) '' columnSlab} =
      (Figure.map (region (.inr r))
        (rowLines (.of (col r, true)) (fun a _ => a) (Ioo (-1) 2), ∅)).1
  /-- The middle of every cut meets a straight end of the region of its ribbon. -/
  cut_meets : ∀ b, ∃ t ∈ Ioo (3 / 8 : ℝ) (5 / 8), ∃ z ∈ Ioo (-1 : ℝ) 2,
    (z ≤ δ ∨ 1 - δ ≤ z) ∧ cut b (1 / 2, 1 / 2, t) = region (.inr b.1.1) (1 / 2, 1 / 2, z)
  /-- The region of a coupon carries the standard square onto the square of the coupon. -/
  plaque_eq : ∀ c, ∀ q ∈ unitSquare,
    region (.inl c) (RibbonDiagramB.square q) = M.graph.diagram.plaque c q
  /-- The legs are smooth over the height. -/
  leg_smooth : ∀ c i, ContDiff ℝ ∞ (legFst c i) ∧ ContDiff ℝ ∞ (legSnd c i) ∧
    ContDiff ℝ ∞ (legSlope c i)
  /-- They are attached across the top base of the standard square. -/
  leg_attached : ∀ c i, legFst c i (2 / 3) = 1 / 2 ∧ deriv (legFst c i) (2 / 3) = 0 ∧
    legSnd c i (2 / 3) ∈ Ioo (1 / 4 : ℝ) (3 / 4)
  /-- They are over the open square. -/
  leg_mem : ∀ c i, ∀ z ∈ Icc (2 / 3 : ℝ) 2,
    legFst c i z ∈ Ioo (0 : ℝ) 1 ∧ legSnd c i z ∈ Ioo (0 : ℝ) 1
  /-- They are in their order. -/
  leg_order : ∀ c, ∀ z ∈ Icc (2 / 3 : ℝ) 2, StrictMono fun i => legSnd c i z
  /-- In the straight end they are vertical over the points of the row. -/
  leg_straight : ∀ c i, ∀ z ∈ Icc (1 - δ) 2,
    legFst c i z = 1 / 2 ∧ legSnd c i z = rowPos C _ i ∧ legSlope c i z = 0
  /-- The spine in the region of a coupon consists of the legs. -/
  vertex_shape : ∀ (col : Fin M.graph.diagram.graph.ribbons → C) (c),
    {z ∈ shape M.graph.diagram col | z.1 ∈ region (.inl c) '' columnSlab} =
      (Figure.map (region (.inl c))
        ({w | ∃ i, ∃ z ∈ Ico (2 / 3 : ℝ) 2, ∃ x > (0 : ℝ), ∃ y > (0 : ℝ), ∃ k : ℝ,
          w = ((legFst c i z, legSnd c i z, z),
            (x * outward (M.graph.diagram.graph.upward
              ((M.graph.diagram.graph.legs c true).get i) false)) •
                ((deriv (legFst c i) z, deriv (legSnd c i) z, 1) : ℝ × ℝ × ℝ),
            y • ((1, legSlope c i z, 0) : ℝ × ℝ × ℝ) +
              k • ((deriv (legFst c i) z, deriv (legSnd c i) z, 1) : ℝ × ℝ × ℝ),
            col ((M.graph.diagram.graph.legs c true).get i).1)}, ∅)).1

end SkeinStructure.GraphBasis

end
