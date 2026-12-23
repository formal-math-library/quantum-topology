/-
The closed arcs of a picture that is put together from pictures.
-/
import Canon.Lemmas.BarNatan.ArcPicture.Placing.Sides

/-!
# The closed arcs of the result

Pictures are placed into the holes of a picture.  The closed arcs of the result are the closed arcs
of all these pictures and the closed curves that appear when the other arcs are joined.

## Main definitions and results

* `BarNatan.ArcPicture.placedLoop`: these curves, for numberings of the closed arcs of the pictures.
* `BarNatan.ArcPicture.bijOn_placedLoop`: they are all closed arcs of the result.
-/

open Set Metric Jordan

noncomputable section

namespace BarNatan.ArcPicture

variable {ι : Type} {ks : ι → ℕ} {k : ℕ} {κ : ι → Type} {ls : ∀ i, κ i → ℕ}
  {D : ArcPicture ι ks k} {E : ∀ i, ArcPicture (κ i) (ls i) (ks i)}
  {G : ArcDiagram ι ks k} {K : ∀ i, ArcDiagram (κ i) (ls i) (ks i)} {Λ : Type*} {M : ι → Type*}

/-- The closed arcs `L` of a picture, the closed arcs `L' i` of the pictures in its holes and the
closed curves through seams. -/
def placedLoop (G : ArcDiagram ι ks k) (K : ∀ i, ArcDiagram (κ i) (ls i) (ks i))
    (D : ArcPicture ι ks k) (E : ∀ i, ArcPicture (κ i) (ls i) (ks i)) (L : Λ → Set ℂ)
    (L' : ∀ i, M i → Set ℂ) : Λ ⊕ (Σ i, M i) ⊕ ArcDiagram.SubstLoop G K → Set ℂ :=
  Sum.elim L (Sum.elim (fun x => D.inHole x.1 (E x.1).toHoledDisc '' L' x.1 x.2)
    fun c => seamCurve G K D E c.1.out)

variable [Fintype ι] [∀ i, Fintype (κ i)]
  (hθ : ∀ i p, (E i).angle (Sum.inl p) = D.angle (Sum.inr ⟨i, p⟩))
  (hG : ∀ x, ∃ A ∈ D.arcs, IsArc A (D.mark x) (D.mark (G.pair x)))
  (hK : ∀ i x, ∃ A ∈ (E i).arcs, IsArc A ((E i).mark x) ((E i).mark ((K i).pair x)))
  {L : Λ → Set ℂ} {L' : ∀ i, M i → Set ℂ} (hL : BijOn L univ {A ∈ D.arcs | IsJordanCurve A})
  (hL' : ∀ i, BijOn (L' i) univ {A ∈ (E i).arcs | IsJordanCurve A})
include hθ hG hK

/-- The closed curves through seams. -/
theorem isJordanCurve_seamCurve_out (c : ArcDiagram.SubstLoop G K) :
    IsJordanCurve (seamCurve G K D E c.1.out) :=
  isJordanCurve_seamCurve hθ hG hK fun w hw =>
    c.2 w ((Quotient.sound (Setoid.symm' _ hw)).trans c.1.out_eq)

include hL hL'
variable [DecidableEq ι] [∀ i, DecidableEq (κ i)]

/-- **The closed arcs of the result.** -/
theorem bijOn_placedLoop :
    BijOn (placedLoop G K D E L L') univ {A ∈ placedArcs G K D E | IsJordanCurve A} := by
  have hi := fun i => D.isHomeomorph_inHole i (E i).toHoledDisc
  have hLm := fun l => hL.mapsTo (mem_univ l)
  have hLm' := fun i l => (hL' i).mapsTo (mem_univ l)
  have hc := isJordanCurve_seamCurve_out hθ hG hK
  -- a closed curve through seams contains a point of a circle
  have hcm : ∀ c : ArcDiagram.SubstLoop G K, ∃ y, D.mark y ∈ seamCurve G K D E c.1.out := by
    intro c
    obtain ⟨i, p, -, h₁⟩ := exists_onSubstLoop hθ hG hK (hc c)
    rw [← h₁]
    exact ⟨Sum.inr ⟨i, p⟩, seamArc_subset_seamCurve _ (mark_mem_arcAt (P := D) (Sum.inr ⟨i, p⟩))⟩
  have hball : ∀ i l, D.inHole i (E i).toHoledDisc '' L' i l ⊆ ball (D.centre i) (D.radius i) := by
    rintro i l _ ⟨z, hz, rfl⟩
    exact (D.inHole_mem_ball i _).2
      (subset_inner_of_isJordanCurve (hLm' i l).1 (hLm' i l).2 hz).1
  refine ⟨?_, injOn_univ.2 ?_, ?_⟩
  · rintro (l | ⟨i, l⟩ | c) -
    · exact ⟨.inl (.inl (hLm l)), (hLm l).2⟩
    · exact ⟨.inl (.inr (mem_iUnion.2 ⟨i, _, hLm' i l, rfl⟩)),
        (hLm' i l).2.image ((hi i).homeomorph _)⟩
    · exact ⟨.inr ⟨_, rfl⟩, hc c⟩
  · refine Function.Injective.sumElim (injOn_univ.1 hL.injOn)
      (Function.Injective.sumElim ?_ ?_ ?_) ?_
    · rintro ⟨i, l⟩ ⟨j, m⟩ hlm
      obtain ⟨z, hz⟩ := (hLm' i l).2.nonempty.image (D.inHole i (E i).toHoledDisc)
      obtain rfl : i = j := by_contra fun hij => disjoint_left.1 (D.pairwise_disjoint hij)
        (ball_subset_closedBall (hball i l hz)) (ball_subset_closedBall (hball j m (hlm.subset hz)))
      rw [(hL' i).injOn (mem_univ l) (mem_univ m) ((hi i).injective.image_injective hlm)]
    · intro c c' hcc
      by_contra hne
      obtain ⟨z, hz⟩ := (hc c).nonempty
      exact disjoint_left.1 (disjoint_curveUnion (ArcDiagram.substArc_involutive _ _)
        ArcDiagram.substSeam_involutive (seamMark_substSeam hθ) (eq_or_of_seamMark_mem hθ hG hK)
          (seamArc_inter_subset hθ hG hK) fun h₁ =>
            hne (Subtype.ext (Quotient.out_equiv_out.1 h₁))) hz (hcc.subset hz)
    · rintro ⟨i, l⟩ c hlc
      obtain ⟨y, hy⟩ := hcm c
      exact (D.range_circleMap_subset_surface _ (D.mark_mem y)).2
        (mem_iUnion.2 ⟨i, hball i l (hlc ▸ hy)⟩)
    · rintro l (⟨i, m⟩ | c) hlm
      · obtain ⟨z, hz⟩ := (hLm l).2.nonempty
        exact (subset_inner_of_isJordanCurve (hLm l).1 (hLm l).2 hz).2
          (mem_iUnion.2 ⟨i, ball_subset_closedBall (hball i m (hlm.subset hz))⟩)
      · obtain ⟨y, hy⟩ := hcm c
        exact (D.disjoint_inner_range _).le_bot
          ⟨subset_inner_of_isJordanCurve (hLm l).1 (hLm l).2 (hlm ▸ hy), D.mark_mem y⟩
  · rintro A ⟨(hA | hA) | ⟨z, rfl⟩, hAJ⟩
    · obtain ⟨l, -, rfl⟩ := hL.surjOn hA
      exact ⟨.inl l, mem_univ _, rfl⟩
    · obtain ⟨i, A, hA', rfl⟩ := mem_iUnion.1 hA
      obtain ⟨l, -, rfl⟩ := (hL' i).surjOn hA'
      exact ⟨.inr (.inl ⟨i, l⟩), mem_univ _, rfl⟩
    · have hz := (isJordanCurve_seamCurve_iff hθ hG hK).1 hAJ
      exact ⟨.inr (.inr ⟨⟦z⟧, fun x hx => hz x (Quotient.exact hx.symm)⟩), mem_univ _,
        seamCurve_eq (Quotient.mk_out z)⟩

end BarNatan.ArcPicture

end
