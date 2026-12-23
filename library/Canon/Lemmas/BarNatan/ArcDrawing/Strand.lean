/-
The strands of a picture of a planar arc diagram.
-/
import Canon.Lemmas.BarNatan.ArcDrawing.Placing
import Canon.Lemmas.BarNatan.Underlying.Surface

/-!
# The strands of a picture

The components of the union of the strands of a picture are named by the marked points and by the
loops of its wiring diagram.
-/

open Set Metric Function FurtherNotions BarNatan CylinderCobordism Underlying

noncomputable section

namespace RefinedNotions.ArcPicture

variable {d : ℕ} {ks : Fin d → ℕ} {k : ℕ} {p : Fin k → ℂ} {P : ArcPicture ks p}
  {D : ArcDiagram (Fin d) ks k}

/-- The marked points lie on the strands. -/
theorem point_mem (x : ArcEnd (Fin d) ks k) : P.point x ∈ P.strands := by
  rcases x with q | ⟨i, q⟩
  · exact (P.strands_inter_sphere.symm.subset (mem_range_self q)).1
  · have h : ‖(2 * markedPoint (ks i) q : ℂ)‖ = 2 := by simp [norm_markedPoint]
    exact (P.hole_mem_strands_iff i (h.le.trans (by norm_num))).2 ⟨q, 2, le_rfl, by simp⟩

namespace IsPictureOf

variable (hP : P.IsPictureOf D)
include hP

/-- The closed strands are numbered by the loops of the wiring diagram. -/
theorem nonempty_equiv : Nonempty (Fin D.loops ≃
    {K | K ∈ pieces P.strands ∧ ∀ x, P.point x ∉ K}) := by
  have h : {K | K ∈ pieces P.strands ∧ ∀ x, P.point x ∉ K}.encard = D.loops := hP.encard_eq
  have := (finite_of_encard_eq_coe h).to_subtype
  refine ⟨(Finite.equivFinOfCardEq ?_).symm⟩
  rw [Nat.card_coe_set_eq, ncard_def, h]
  rfl

/-- The strand with a marked point, or with a number. -/
def strand : ArcEnd (Fin d) ks k ⊕ Fin D.loops → Set ℂ :=
  Sum.elim (fun x => connectedComponentIn P.strands (P.point x)) fun l => hP.nonempty_equiv.some l

/-- The strands are the components of their union. -/
theorem strand_mem_pieces (a : ArcEnd (Fin d) ks k ⊕ Fin D.loops) :
    hP.strand a ∈ pieces P.strands := by
  rcases a with x | l
  exacts [⟨_, point_mem x, rfl⟩, (hP.nonempty_equiv.some l).2.1]

/-- A marked point lies on its strand. -/
theorem point_mem_strand (x : ArcEnd (Fin d) ks k) : P.point x ∈ hP.strand (Sum.inl x) :=
  mem_connectedComponentIn (point_mem x)

/-- Every point of the strands lies on one of them. -/
theorem exists_mem_strand {z : ℂ} (hz : z ∈ P.strands) : ∃ a, z ∈ hP.strand a := by
  have h := mem_connectedComponentIn hz
  by_cases hx : ∃ x, P.point x ∈ connectedComponentIn P.strands z
  · obtain ⟨x, hx⟩ := hx
    exact ⟨Sum.inl x, (connectedComponentIn_eq hx).subset h⟩
  · obtain ⟨l, hl⟩ := hP.nonempty_equiv.some.surjective ⟨_, ⟨z, hz, rfl⟩, not_exists.1 hx⟩
    exact ⟨Sum.inr l, (congrArg Subtype.val hl).symm.subset h⟩

/-- **Two names of one strand** are equal or the two ends of one arc. -/
theorem eq_or_of_mem_strand {a b : ArcEnd (Fin d) ks k ⊕ Fin D.loops} {z : ℂ}
    (ha : z ∈ hP.strand a) (hb : z ∈ hP.strand b) :
    a = b ∨ ∃ x, a = Sum.inl x ∧ b = Sum.inl (D.pair x) := by
  have h := eq_of_mem_pieces (hP.strand_mem_pieces a) (hP.strand_mem_pieces b) ha hb
  rcases a with x | l <;> rcases b with y | m
  · refine ((hP.mem_iff x y).1 (h.symm.subset (hP.point_mem_strand y))).imp ?_ ?_
    · rintro rfl
      rfl
    · rintro rfl
      exact ⟨x, rfl, rfl⟩
  · exact absurd (h.subset (hP.point_mem_strand x)) ((hP.nonempty_equiv.some m).2.2 x)
  · exact absurd (h.symm.subset (hP.point_mem_strand y)) ((hP.nonempty_equiv.some l).2.2 y)
  · exact Or.inl (congrArg Sum.inr (hP.nonempty_equiv.some.injective (Subtype.ext h)))

/-- The two ends of an arc are on one strand. -/
theorem strand_pair (x : ArcEnd (Fin d) ks k) :
    hP.strand (Sum.inl (D.pair x)) = hP.strand (Sum.inl x) :=
  (connectedComponentIn_eq ((hP.mem_iff x (D.pair x)).2 (Or.inr rfl))).symm

/-- The strands are connected. -/
theorem isConnected_strand (a : ArcEnd (Fin d) ks k ⊕ Fin D.loops) :
    IsConnected (hP.strand a) := by
  obtain ⟨z, hz, h⟩ := hP.strand_mem_pieces a
  exact h ▸ isConnected_connectedComponentIn_iff.2 hz

/-- The strands are compact. -/
theorem isCompact_strand (a : ArcEnd (Fin d) ks k ⊕ Fin D.loops) : IsCompact (hP.strand a) :=
  P.isCompact_strands.of_isClosed_subset
    (isClosed_of_mem_pieces P.isClosed_strands (hP.strand_mem_pieces a))
    (subset_of_mem_pieces (hP.strand_mem_pieces a))

end IsPictureOf

end RefinedNotions.ArcPicture

end
