/-
Drawn links with at most one crossing over a disc.
-/
import Canon.Bridge.Proofs.KhRTwo.Arcs
import Canon.Bridge.Proofs.KhRTwo.States

/-!
# Cleared discs

If a link has at most one crossing over a disc, and no strand there returns to a point, then every
arc of its diagram passes outside the disc: an arc that stays inside would start and end at the one
crossing, or be a whole component.

## Main results

* `KhRTwo.exists_isOver_compl`: every marked point lies over a point off the disc.
* `KhRTwo.exists_markedCircle_eq`: every circle of every state passes over the outside.
* `KhRTwo.eq_of_crossingPoint_mem`, `KhRTwo.exists_markedCircle_eq_of_disc`: the record of a drawn
  link over a round disc with at most one crossing.
-/

noncomputable section

open Canon.LinkHomology FoamCat Real Set

namespace KhRTwo

variable {Z : Canon.DrawnDiagram} {K : Set (ℝ × ℝ)}

/-- **Every arc passes off the disc.** -/
theorem exists_isOver_compl (hK : IsClosed K)
    (hone : ∀ x x', Z.drawing.crossingPoint x ∈ K → Z.drawing.crossingPoint x' ∈ K → x = x')
    (hloop : ∀ i s t, s < t → (∀ u ∈ Icc s t, Z.link.shadow i u ∈ K) →
      Z.link.shadow i s ≠ Z.link.shadow i t)
    (q : MarkedPoint Z.diagram.toUnorientedDiagram) : ∃ y ∈ Kᶜ, IsOver Z q y := by
  have key : ∀ x : Fin Z.diagram.numCrossings × Bool,
      ∃ y ∈ Kᶜ, IsOver Z (.inl (x.1, Z.diagram.outSlot x.1 x.2)) y := by
    intro x
    by_contra! hno
    obtain ⟨c, b, -, hcomp, δ, hδ, -, ⟨k, hk⟩, hgap⟩ := Z.drawing.next x.1 x.2
    have hlt : (Z.drawing.strand x).2 < (Z.drawing.strand x).2 + δ := lt_add_of_pos_right _ hδ
    have hin : Ioo (Z.drawing.strand x).2 ((Z.drawing.strand x).2 + δ) ⊆
        Z.link.shadow (Z.drawing.strand x).1 ⁻¹' K := by
      intro u hu
      by_contra hu'
      have h := isOver_pointAt (hgap u hu)
      rw [pointAt_of_isLast (x := x) ⟨_, hu.1.le, ⟨rfl, 0, by simp⟩,
        fun w hw => hgap w ⟨hw.1, hw.2.trans_lt hu.2⟩⟩] at h
      exact hno _ hu' h
    have hcl := closure_minimal hin (hK.preimage (continuous_shadow Z.link _))
    rw [closure_Ioo hlt.ne] at hcl
    have h₁ := shadow_strand Z.drawing x
    have h₂ : Z.link.shadow (Z.drawing.strand x).1 ((Z.drawing.strand x).2 + δ) =
        Z.drawing.crossingPoint c := by
      rw [hk, shadow_add_int, ← hcomp, shadow_strand Z.drawing (c, b)]
    have hx := hone _ _ (h₁ ▸ mem_preimage.1 (hcl (left_mem_Icc.2 hlt.le)))
      (h₂ ▸ mem_preimage.1 (hcl (right_mem_Icc.2 hlt.le)))
    exact hloop _ _ _ hlt hcl (by rw [h₁, h₂, ← hx])
  rcases q with z | j
  · obtain ⟨x, hz | hz⟩ := exists_outSlot Z.diagram z <;> obtain ⟨y, hy, h⟩ := key x <;>
      rw [← hz] at h
    · exact ⟨y, hy, h⟩
    · exact ⟨y, hy, h.of_samePlace (.inr ⟨z, rfl, rfl⟩)⟩
  · by_contra! hno
    refine hloop (Z.drawing.freeCircle j).1 0 1 zero_lt_one (fun u _ => ?_) ?_
    · by_contra hu
      have h := isOver_pointAt (not_isDoublePoint_freeCircle Z.drawing j u)
      rw [pointAt_freeCircle] at h
      exact hno _ hu h
    · simpa using (shadow_add_int Z.link (Z.drawing.freeCircle j).1 0 1).symm

/-- **Every circle of every state passes off the disc.** -/
theorem exists_markedCircle_eq (hK : IsClosed K)
    (hone : ∀ x x', Z.drawing.crossingPoint x ∈ K → Z.drawing.crossingPoint x' ∈ K → x = x')
    (hloop : ∀ i s t, s < t → (∀ u ∈ Icc s t, Z.link.shadow i u ∈ K) →
      Z.link.shadow i s ≠ Z.link.shadow i t)
    (B : Finset (Fin Z.diagram.numCrossings)) (k : Z.diagram.toUnorientedDiagram.Circle B) :
    ∃ q, ∃ y ∈ Kᶜ, IsOver Z q y ∧ markedCircle q B = k := by
  obtain ⟨q, hq⟩ := KhRTwo.markedCircle_surjective B k
  obtain ⟨y, hy, h⟩ := exists_isOver_compl hK hone hloop q
  exact ⟨q, y, hy, h, hq⟩

section Disc

variable {X : DrawnLink} {D : Diagram.PlaneDiagram X.numComponents} {c : EuclideanSpace ℝ (Fin 2)}
  {r : ℝ}

/-- The mirrored link passes over the disc where the diagram does. -/
theorem shadow_mem_roundDisc (hD : D.IsProjectionOf X.link) (hr : 0 ≤ r) {i : Fin X.numComponents}
    {t : ℝ} : (mirrorDrawn X).link.shadow i t ∈ Canon.roundDisc (c 0, c 1) r ↔
      D i (2 * π * t) ∈ Metric.closedBall c r := by
  rw [hD.1, Metric.mem_closedBall, EuclideanSpace.dist_eq, Real.sqrt_le_left hr, Fin.sum_univ_two,
    Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]
  rfl

/-- **At most one crossing of the record** lies over a disc with at most one crossing. -/
theorem eq_of_crossingPoint_mem (hD : D.IsProjectionOf X.link) (hr : 0 ≤ r)
    (hone : (D.crossings ∩ Metric.closedBall c r).Subsingleton)
    {x x' : Fin (mirrorDrawn X).diagram.numCrossings}
    (hx : (mirrorDrawn X).drawing.crossingPoint x ∈ Canon.roundDisc (c 0, c 1) r)
    (hx' : (mirrorDrawn X).drawing.crossingPoint x' ∈ Canon.roundDisc (c 0, c 1) r) : x = x' := by
  have key : ∀ z : Fin (mirrorDrawn X).diagram.numCrossings,
      (mirrorDrawn X).drawing.crossingPoint z ∈ Canon.roundDisc (c 0, c 1) r →
      !₂[((mirrorDrawn X).drawing.crossingPoint z).1, ((mirrorDrawn X).drawing.crossingPoint z).2] ∈
        D.crossings ∩ Metric.closedBall c r := by
    intro z hz
    rw [← shadow_strand (mirrorDrawn X).drawing (z, true)] at hz ⊢
    refine ⟨?_, ?_⟩
    · obtain ⟨q, -, hne, hq⟩ := (((mirrorDrawn X).drawing.mem_range _).1 ⟨(z, true), rfl⟩).2
      refine ⟨_, q.1, 2 * π * ((mirrorDrawn X).drawing.strand (z, true)).2, 2 * π * q.2, hD.1 _ _,
        (hD.1 _ _).trans (congrArg (fun y : ℝ × ℝ => !₂[y.1, y.2]) hq), fun ⟨hi, k, hk⟩ =>
          hne ⟨hi.symm, k, mul_left_cancel₀ two_pi_pos.ne' (by linear_combination hk)⟩⟩
    · exact mem_of_eq_of_mem (hD.1 _ _).symm ((shadow_mem_roundDisc hD hr).1 hz)
  have h := hone (key x hx) (key x' hx')
  refine crossingPoint_injective (mirrorDrawn X).drawing (Prod.ext ?_ ?_)
  · simpa using congrFun (congrArg WithLp.ofLp h) 0
  · simpa using congrFun (congrArg WithLp.ofLp h) 1

/-- **Every circle of every state of the record** passes off a disc with at most one crossing, in
which no strand returns to a point. -/
theorem exists_markedCircle_eq_of_disc (hD : D.IsProjectionOf X.link) (hr : 0 ≤ r)
    (hone : (D.crossings ∩ Metric.closedBall c r).Subsingleton)
    (hloop : ∀ i s t, s < t → (∀ u ∈ Icc s t, D i u ∈ Metric.closedBall c r) → D i s ≠ D i t)
    (B : Finset (Fin (mirrorDrawn X).diagram.numCrossings))
    (k : (mirrorDrawn X).diagram.toUnorientedDiagram.Circle B) :
    ∃ q, ∃ y ∈ (Canon.roundDisc (c 0, c 1) r)ᶜ, IsOver (mirrorDrawn X) q y ∧
      markedCircle q B = k := by
  refine exists_markedCircle_eq (isClosed_le (by fun_prop) continuous_const)
    (fun x x' => eq_of_crossingPoint_mem hD hr hone) (fun i s t hst h e => ?_) B k
  refine hloop i (2 * π * s) (2 * π * t) (by gcongr) (fun u hu => ?_) ?_
  · have h' := (shadow_mem_roundDisc (t := u / (2 * π)) hD hr).1 (h _
      ⟨by rw [le_div_iff₀' two_pi_pos]; exact hu.1, by rw [div_le_iff₀' two_pi_pos]; exact hu.2⟩)
    rwa [mul_div_cancel₀ _ two_pi_pos.ne'] at h'
  · exact (hD.1 _ _).trans ((congrArg (fun y : ℝ × ℝ => !₂[y.1, y.2]) e).trans (hD.1 _ _).symm)

end Disc

end KhRTwo

end
