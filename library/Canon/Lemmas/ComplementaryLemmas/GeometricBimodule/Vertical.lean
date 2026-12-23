import Canon.Lemmas.ComplementaryLemmas.GeometricBimodule.Crossingless
import Canon.Lemmas.ComplementaryLemmas.GeometricBimodule.Unit

/-!
# The bimodule of the vertical tangle

The picture of `2 n` straight vertical strands is a flat tangle, and the vertical code describes it.
So its bimodule is the arc ring.
-/

open CategoryTheory TangleB KhovanovArc Set

noncomputable section

namespace ComplementaryLemmas.GeometricBimodule

variable {n : ℕ}

/-- The strand over the `k`-th marked point. -/
def strand (k : Fin (2 * n)) (s : ℝ) : ℝ × ℝ :=
  (((k : ℕ) : ℝ) + 1, s)

/-- Strands over different points are disjoint. -/
theorem strand_eq_iff {k l : Fin (2 * n)} {s t : ℝ} : strand k s = strand l t ↔ k = l ∧ s = t := by
  simp [strand, Fin.ext_iff]

variable (n) in
/-- The vertical tangle of `2 n` strands. -/
def verticalTangle : FlatTangle n n where
  carrier := FlatTangle.vert n
  isFlatTangle := by
    refine ⟨
      { nA := 2 * n
        nL := 0
        arc := strand
        loop := fun j => j.elim0
        smooth_arc := fun k => contDiff_const.prodMk contDiff_id
        smooth_loop := fun j => j.elim0
        periodic := fun j => j.elim0
        immersion_arc := fun k s _ => .inr (by simp [strand])
        immersion_loop := fun j => j.elim0
        arc_inj := fun k l s _ t _ h => strand_eq_iff.1 h
        loop_inj := fun j => j.elim0
        arc_ne_loop := fun _ j => j.elim0
        arc_mem := fun _ _ hs => hs
        loop_mem := fun j => j.elim0
        ends := fun x => ?_
        vertical := fun _ => ⟨1, one_pos, fun _ _ => ⟨rfl, rfl⟩⟩ }, ?_⟩
    · exact ⟨fun ⟨k, h⟩ => h.elim (fun h => ⟨⟨k, h.1⟩, .inl h.2.symm⟩) fun h =>
          ⟨⟨k, h.1⟩, .inr h.2.symm⟩,
        fun ⟨k, h⟩ => ⟨k, h.imp (fun h => ⟨k.2, h.symm⟩) fun h => ⟨k.2, h.symm⟩⟩⟩
    · exact (congrArg _ (iUnion_of_empty _)).trans (union_empty _)

/-- Each strand is a connected part of the vertical tangle. -/
theorem strand_mem_connectedComponentIn (k : Fin (2 * n)) {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    strand k s ∈ connectedComponentIn (verticalTangle n).carrier (strand k t) :=
  (isPreconnected_Icc.image (strand k)
    (continuous_const.prodMk continuous_id).continuousOn).subset_connectedComponentIn
      (mem_image_of_mem _ ht) (subset_iUnion (fun k => strand k '' Icc 0 1) k)
        (mem_image_of_mem _ hs)

/-- The vertical tangle has no circles. -/
theorem hasNoCircles_verticalTangle : FlatTangle.HasNoCircles (verticalTangle n).carrier := by
  refine Subset.antisymm (fun _ hx => hx.1) fun x hx => ⟨hx, ?_⟩
  obtain ⟨k, t, ht, rfl⟩ := mem_iUnion.1 hx
  exact ⟨strand k 0, strand_mem_connectedComponentIn k ⟨le_rfl, zero_le_one⟩ ht, .inl rfl⟩

/-- The vertical code describes the vertical tangle. -/
theorem isCode_vertical :
    IsCode (vertical n) (TemperleyLiebB.Diagram.id (2 * n)) (verticalTangle n) where
  isEmpty := Fin.isEmpty'
  edge_inr _ := rfl
  draws := by
    rintro (k | k)
    · exact strand_mem_connectedComponentIn k ⟨zero_le_one, le_rfl⟩ ⟨le_rfl, zero_le_one⟩
    · exact strand_mem_connectedComponentIn k ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
  loops := (numCircles_eq_zero hasNoCircles_verticalTangle).symm

/-- **The bimodule of the vertical tangle is the arc ring.** -/
def unitIso (n : ℕ) : unitBimodule n ≅ flat (verticalTangle n) :=
  (verticalIso n).symm ≪≫ flatIso isCode_vertical

end ComplementaryLemmas.GeometricBimodule
