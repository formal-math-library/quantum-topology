/-
What a surgery trade shows in its column.
-/
import Canon.DGGPR.Proofs.ClosedInvariant.TradeCoords
import Canon.DGGPR.Proofs.ClosedInvariant.TradeData

/-!
# The column of a surgery trade

In the coordinates of the column the graph of a trade is the right straight strand and the core
the left one, when the core runs through the left strand only.

## Main results

* `DGGPR.Spanning.IsSurgeryTrade.exists_of_mem_graph`,
  `DGGPR.Spanning.IsSurgeryTrade.exists_of_mem_core`: the points in the column.
* `DGGPR.Spanning.IsSurgeryTrade.mem_graph_place`: the right strand is covered.
* `DGGPR.Spanning.IsSurgeryTrade.graph_coupons_eq`: the coupons are outside.
* `DGGPR.Spanning.IsSurgeryTrade.mem_figure_iff_of_mem`,
  `DGGPR.Spanning.IsSurgeryTrade.mem_figure_iff_of_notMem`: the graph with the coupon.
-/

open scoped Manifold ContDiff
open CategoryTheory MonoidalCategory RibbonGraphB Set

noncomputable section

universe v u

namespace DGGPR.Spanning.IsSurgeryTrade

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S S' : DecoratedSurface C} {G : C} {p : C × Bool}
  {f : RibbonDiagramB.obj (FreeMonoidalCategory.tensor (.of (G, true)) (.of p)) ⟶
    RibbonDiagramB.obj (FreeMonoidalCategory.tensor (.of (G, true)) (.of p))}
  {V W : DecoratedCobordism S S'} {τ : Fin 1 → Circle × ℂ → V.toBordismB.carrier}
  {σ : Fin 1 → Circle × ℂ → W.toBordismB.carrier}
  {ψ : V.toBordismB.carrier → W.toBordismB.carrier} {χ : ℝ × ℝ × ℝ → V.toBordismB.carrier}
  {U : Set (ℝ × ℝ × ℝ)} {graph rest : BordismFigure C V.toBordismB.carrier}
  (h : IsSurgeryTrade (FreeMonoidalCategory.tensor (.of (G, true)) (.of p)) f G V W τ σ ψ χ U
    graph rest)
  (hleft : ∀ t ∈ Ioo (-1 : ℝ) 2, χ (1 / 2, 1 / 4, t) ∈ Canon.coreCircle (τ 0) ∧
    χ (1 / 2, 3 / 4, t) ∉ Canon.coreCircle (τ 0))

include h

/-- The coordinates stay in the domain of the chart. -/
theorem columnCoords_mem (z : EuclideanSpace ℝ (Fin 3)) : columnCoords z ∈ U :=
  h.column_subset (columnSlab_subset_column (columnCoords_mem_columnSlab z))

/-- The common figure outside avoids the coordinates. -/
theorem notMem_rest {ζ} (hζ : ζ ∈ rest.1) (z : EuclideanSpace ℝ (Fin 3)) :
    ζ.1 ≠ χ (columnCoords z) := fun e =>
  h.rest_ribbons ζ hζ ⟨_, columnCoords_mem_columnSlab z, e.symm⟩

/-- A point of the graph and the core in the column is a point of one of the two strands. -/
private theorem exists_strandPoint {ζ} (hζ : ζ ∈ (graph ⊔ coreFigure (τ 0) G).1)
    {z : EuclideanSpace ℝ (Fin 3)} (hz : ζ.1 = χ (columnCoords z)) :
    ∃ z₀ ∈ strandPoints (1 / 4) true G ∪ strandPoints (3 / 4) p.2 p.1,
      z₀.1 = columnCoords z ∧ pushPoint χ z₀ = ζ := by
  rw [h.graph_core] at hζ
  rcases hζ with hr | ⟨z₀, hz₀, e⟩
  · exact absurd hz (h.notMem_rest hr z)
  rw [columnFigure_id_pair] at hz₀
  refine ⟨z₀, hz₀, h.injOn ?_ (h.columnCoords_mem z) ((congrArg Sigma.fst e).trans hz), e⟩
  have hm : z₀.1 ∈ columnSlab := by
    rcases hz₀ with ⟨t, ht, -, -, -, -, -, rfl⟩ | ⟨t, ht, -, -, -, -, -, rfl⟩ <;>
      exact ⟨by norm_num [unitSquare, mem_prod], ht⟩
  exact h.column_subset (columnSlab_subset_column hm)

include hleft

/-- **The graph in the column** is the right strand. -/
theorem exists_of_mem_graph {ζ} (hζ : ζ ∈ graph.1) {z : EuclideanSpace ℝ (Fin 3)}
    (hz : ζ.1 = χ (columnCoords z)) : z = !₂[strandPlace, z 1, 0] ∧
      ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ w : ℝ, pushPoint χ
        (columnCoords z, (0, 0, a * outward p.2), (b, 0, w), p.1) = ζ := by
  obtain ⟨z₀, hz₀, e, rfl⟩ := h.exists_strandPoint (ζ := ζ) (Or.inl hζ) hz
  rcases hz₀ with ⟨t, ht, a, ha, b, hb, w, rfl⟩ | ⟨t, ht, a, ha, b, hb, w, rfl⟩
  · exact absurd (hleft t ht).1 (h.graph_ribbons _ hζ)
  · exact ⟨(eq_of_columnCoords_eq e.symm).2 rfl, a, ha, b, hb, w, by rw [← e]⟩

/-- **The core in the column** is the left strand. -/
theorem exists_of_mem_core {ζ} (hζ : ζ ∈ (coreFigure (τ 0) G).1) {z : EuclideanSpace ℝ (Fin 3)}
    (hz : ζ.1 = χ (columnCoords z)) : z = !₂[-strandPlace, z 1, 0] ∧
      ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ w : ℝ, pushPoint χ
        (columnCoords z, (0, 0, a * outward true), (b, 0, w), G) = ζ := by
  obtain ⟨z₀, hz₀, e, rfl⟩ := h.exists_strandPoint (ζ := ζ) (Or.inr hζ) hz
  rcases hz₀ with ⟨t, ht, a, ha, b, hb, w, rfl⟩ | ⟨t, ht, a, ha, b, hb, w, rfl⟩
  · exact ⟨(eq_of_columnCoords_eq e.symm).1 rfl, a, ha, b, hb, w, by rw [← e]⟩
  · exact absurd (fst_mem_of_mem_coreFigure _ _ hζ) (hleft t ht).2

/-- The core runs along the left place. -/
theorem core_place (u : ℝ) :
    χ (columnCoords !₂[-strandPlace, u, 0]) ∈ Canon.coreCircle (τ 0) := by
  rw [(columnCoords_strand u).1]
  exact (hleft _ (by
    constructor <;> linarith [(abs_lt.1 (abs_squash_lt u)).1, (abs_lt.1 (abs_squash_lt u)).2])).1

/-- **The right strand is covered** by the graph. -/
theorem mem_graph_place (u : ℝ) :
    χ (columnCoords !₂[strandPlace, u, 0]) ∈ Sigma.fst '' graph.1 := by
  rw [(columnCoords_strand u).2]
  have ht : 1 / 2 + 3 / 2 * squash u ∈ Ioo (-1 : ℝ) 2 := by
    constructor <;> linarith [(abs_lt.1 (abs_squash_lt u)).1, (abs_lt.1 (abs_squash_lt u)).2]
  have hz : pushPoint χ (((1 / 2 : ℝ), (3 / 4 : ℝ), 1 / 2 + 3 / 2 * squash u),
      ((0 : ℝ), (0 : ℝ), 1 * outward p.2), ((1 : ℝ), (0 : ℝ), (0 : ℝ)), p.1) ∈
      (graph ⊔ coreFigure (τ 0) G).1 := by
    rw [h.graph_core, columnFigure_id_pair]
    exact Or.inr ⟨_, Or.inr ⟨_, ht, 1, one_pos, 1, one_pos, 0, rfl⟩, rfl⟩
  rcases hz with hg | hc
  · exact ⟨_, hg, rfl⟩
  · exact absurd (fst_mem_of_mem_coreFigure _ _ hc) (hleft _ ht).2

omit hleft

/-- **The coupons of the graph** are those outside the column. -/
theorem graph_coupons_eq : graph.2 = rest.2 := by
  have e := congrArg Prod.snd h.graph_core
  rw [columnFigure_id_pair] at e
  change graph.2 ∪ ∅ = rest.2 ∪ _ at e
  rw [union_empty] at e
  rw [e, union_eq_left]
  rintro w ⟨w₀, hw₀, -⟩
  exact hw₀.elim

/-- **The graph with the coupon at a point in the column.** -/
theorem mem_figure_iff_of_mem {ζ} {z : EuclideanSpace ℝ (Fin 3)}
    (hz : ζ.1 = χ (columnCoords z)) :
    ζ ∈ V.graph.figure.1 ↔ ∃ z₀ ∈ (columnFigure (RibbonDiagramB.coupon
      (FreeMonoidalCategory.tensor (.of (G, true)) (.of p))
      (FreeMonoidalCategory.tensor (.of (G, true)) (.of p)) f)).1,
        z₀.1 = columnCoords z ∧ pushPoint χ z₀ = ζ := by
  rw [h.figure_eq]
  refine ⟨?_, fun ⟨z₀, hz₀, _, e⟩ => Or.inr ⟨z₀, hz₀, e⟩⟩
  rintro (hr | ⟨z₀, hz₀, e⟩)
  · exact absurd hz (h.notMem_rest hr z)
  · exact ⟨z₀, hz₀, h.injOn (h.column_subset (columnSlab_subset_column hz₀.2))
      (h.columnCoords_mem z) ((congrArg Sigma.fst e).trans hz), e⟩

/-- **The graph with the coupon away from the cube** is the graph with the core. -/
theorem mem_figure_iff_of_notMem {B : Set (ℝ × ℝ × ℝ)}
    (hoff : ∀ z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C, z.1 ∉ B →
      (z ∈ (columnFigure (RibbonDiagramB.coupon
        (FreeMonoidalCategory.tensor (.of (G, true)) (.of p))
        (FreeMonoidalCategory.tensor (.of (G, true)) (.of p)) f)).1 ↔
      z ∈ (columnFigure (RibbonDiagramB.id
        (FreeMonoidalCategory.tensor (.of (G, true)) (.of p)) : RibbonDiagramB C _ _)).1))
    {ζ : Σ x : V.toBordismB.carrier,
      TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C}
    (hζ : ζ.1 ∉ χ '' B) :
    ζ ∈ V.graph.figure.1 ↔ ζ ∈ (graph ⊔ coreFigure (τ 0) G).1 := by
  rw [h.figure_eq, h.graph_core]
  refine or_congr Iff.rfl ⟨?_, ?_⟩ <;> rintro ⟨z₀, hz₀, e⟩
  · exact ⟨z₀, (hoff z₀ fun hm => hζ ⟨_, hm, congrArg Sigma.fst e⟩).1 hz₀, e⟩
  · exact ⟨z₀, (hoff z₀ fun hm => hζ ⟨_, hm, congrArg Sigma.fst e⟩).2 hz₀, e⟩

end DGGPR.Spanning.IsSurgeryTrade

end
