/-
What a figure shows at the cuts of a frame of a spine.
-/
import Canon.Homfly.GraphBasis.Proofs.Spanning.SpineFrame
import Canon.Homfly.GraphBasis.Proofs.Spanning.Tubes

/-!
# Figures at the cuts

## Main definitions

* `SkeinStructure.GraphBasis.IsInFrame`: shown figures in the neighbourhood of the spine.
* `SkeinStructure.GraphBasis.IsStraightAt`: figures that are one straight strand in the closed
  middle of a cut.
-/

open CategoryTheory MonoidalCategory DGGPR DGGPR.Spanning RibbonGraphB Set
open scoped ContDiff

noncomputable section

universe v u

namespace SkeinStructure.GraphBasis

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S : DecoratedSurface C} {M : DecoratedCobordism DecoratedSurface.empty S}

/-- The closed middle of a cut, with all that follows towards a free base. -/
def cutWindow (M : DecoratedCobordism DecoratedSurface.empty S) (b : SpineCut M) :
    Set (ℝ × ℝ × ℝ) :=
  overSquare (Icc (3 / 8) (5 / 8) ∪ cutInterval M b)

/-- A closed middle is in the box of its cut. -/
theorem cutWindow_subset_cutBox (b : SpineCut M) : cutWindow M b ⊆ cutBox M b :=
  overSquare_mono (union_subset_union_left _ (Icc_subset_Icc (by norm_num) (by norm_num)))

/-- A middle is in its closed middle. -/
theorem cutCore_subset_cutWindow (b : SpineCut M) : cutCore M b ⊆ cutWindow M b :=
  fun _ h => ⟨⟨Ioo_subset_Icc_self h.1.1, Ioo_subset_Icc_self h.1.2⟩, Or.inr h.2⟩

/-- A shown figure in the neighbourhood of the spine. -/
structure IsInFrame (F : SpineFrame M) (G : Figure C) : Prop where
  /-- The figure is shown. -/
  shown : IsShown M G
  /-- Its ribbons. -/
  ribbons : ∀ z ∈ G.1, z.1 ∈ F.V
  /-- Its coupons. -/
  coupons : ∀ w ∈ G.2, ∀ q, w.1 q ∈ F.V

/-- In the closed middle of the cut `b` the figure is one straight strand of the colour `c` in the
direction of the ribbon. -/
def IsStraightAt (F : SpineFrame M) (b : SpineCut M) (c : C) (G : Figure C) : Prop :=
  IsStraightOver (F.cut b) (Icc (3 / 8) (5 / 8) ∪ cutInterval M b) (some c) G

/-- The spine is one straight strand in every cut. -/
theorem SpineFrame.mem_shape_iff (F : SpineFrame M) (col : Fin M.graph.diagram.graph.ribbons → C)
    (b : SpineCut M) {H : Set ℝ} (hH : H ⊆ Icc (-1) 2 ∪ cutInterval M b)
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C} (hz : z.1 ∈ F.cut b '' overSquare H) :
    z ∈ shape M.graph.diagram col ↔ ∃ c ∈ some (col b.1.1), ∃ t ∈ H, ∃ x > (0 : ℝ), ∃ y > (0 : ℝ),
      ∃ k, z = push (F.cut b) ((1 / 2, 1 / 2, t), (0, 0, x), (y, 0, k), c) := by
  have hbox : z.1 ∈ F.cut b '' cutBox M b := image_mono (overSquare_mono hH) hz
  rw [← and_iff_left (a := z ∈ shape M.graph.diagram col) hbox]
  refine (Set.ext_iff.1 (F.cut_shape col b) z).trans ⟨?_, ?_⟩
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨t, ht, x, hx, y, hy, k, rfl⟩ := mem_rowLines_of.1 hw
    obtain ⟨p, hp, e⟩ := hz
    obtain ⟨-, hsub, -, hinj, -⟩ := F.cut_chart b
    obtain rfl : p = (1 / 2, 1 / 2, t) := hinj (hsub (overSquare_mono hH hp))
      (hsub ⟨⟨by norm_num [unitSquare], by norm_num [unitSquare]⟩, ht⟩) e
    exact ⟨_, rfl, t, hp.2, x, hx, y, hy, k, rfl⟩
  · rintro ⟨_, ⟨⟩, t, ht, x, hx, y, hy, k, rfl⟩
    exact ⟨_, mem_rowLines_of.2 ⟨t, hH ht, x, hx, y, hy, k, rfl⟩, rfl⟩

end SkeinStructure.GraphBasis

end
