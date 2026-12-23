import Canon.Bridge.Proofs.Knot.Movie.AgreeingPlaces

/-!
# The places at a saddle over a disc

Where drawings show a saddle over a disc, the places over the disc are the ends of the band before
and its sides after. Over a larger region with at most two places in each drawing there are no
others, and the free circles away from the band keep their points.

## Main results

* `Canon.LinkDiagram.Drawing.IsSaddleOver.meetsOver_disc_iff`,
  `Canon.LinkDiagram.Drawing.IsSaddleOver.meetsOver_iff`;
* `Canon.LinkDiagram.Drawing.IsSaddleOver.range_freeCircle_eq`.
-/

noncomputable section

open Set

namespace Canon.LinkDiagram

namespace SaddleBand

variable {D : LinkDiagram} (b : D.SaddleBand)

/-- A band has two different ends or two different sides. -/
theorem not_samePlace_ends_or_newEnds :
    ¬ D.SamePlace b.ends.1 b.ends.2 ∨ ¬ (D.saddle b).SamePlace b.newEnds.1 b.newEnds.2 := by
  cases b with
  | betweenEdges x u hx hu ne inFace =>
    refine .inl ?_
    rintro (e | ⟨z, e₁, e₂⟩)
    · exact ne (Sum.inl_injective e)
    · obtain rfl := Sum.inl_injective e₁
      have := Sum.inl_injective e₂
      rw [this, D.isOutgoing_edge, hu] at hx
      simp at hx
  | edgeCircle x i =>
    refine .inl ?_
    rintro (e | ⟨z, e₁, -⟩)
    exacts [Sum.inl_ne_inr e, Sum.inr_ne_inl e₁]
  | onEdge x =>
    refine .inr ?_
    rintro (e | ⟨z, e₁, -⟩)
    exacts [Sum.inl_ne_inr e, Sum.inr_ne_inl e₁]
  | betweenCircles i j ne =>
    refine .inl ?_
    rintro (e | ⟨z, e₁, -⟩)
    exacts [ne (Sum.inr_injective e), Sum.inr_ne_inl e₁]
  | onCircle i =>
    refine .inr ?_
    rintro (e | ⟨z, e₁, -⟩)
    exacts [(Fin.castSucc_lt_last i).ne (Sum.inr_injective e), Sum.inr_ne_inl e₁]

end SaddleBand

namespace Drawing

variable {D : LinkDiagram} {L L' : Link} {V : D.Drawing L} {centre : ℝ × ℝ} {radius : ℝ}

private theorem isClosed_roundDisc : IsClosed (roundDisc centre radius) :=
  isClosed_le (by fun_prop) continuous_const

private theorem openRoundDisc_subset : openRoundDisc centre radius ⊆ roundDisc centre radius :=
  fun _ hy => le_of_lt (show _ < radius ^ 2 from hy)

/-- The places over a disc with two arcs and no crossing are those of the arcs. -/
theorem HasTwoArcsOver.meetsOver_iff
    {r r' : (Fin D.numCrossings × Fin 4) ⊕ Fin D.numFreeCircles}
    (h : V.HasTwoArcsOver centre radius r r')
    (hcr : ∀ c, V.crossingPoint c ∉ roundDisc centre radius)
    (p : (Fin D.numCrossings × Fin 4) ⊕ Fin D.numFreeCircles) :
    V.MeetsOver (roundDisc centre radius) p ↔ D.SamePlace r p ∨ D.SamePlace r' p := by
  obtain ⟨x, y, hx, hy, hxi, hyi, -, -, -, hcov⟩ := h
  set X := L.image ∩ cylinderOver (roundDisc centre radius)
  refine ⟨fun ⟨q, hq, hqd⟩ => ?_, ?_⟩
  · have key : ∀ {r x}, V.LiesOn r x →
        L.curve q.1 q.2 ∈ connectedComponentIn X (L.curve x.1 x.2) → D.SamePlace r p := by
      intro r x hx hqC
      have hsub : connectedComponentIn X (L.curve x.1 x.2) ⊆ X := connectedComponentIn_subset _ _
      obtain ⟨s, hs⟩ := V.exists_liesOn_of_isPreconnected isPreconnected_connectedComponentIn
        ⟨_, hqC⟩ (hsub.trans inter_subset_left) fun i u hu hd => by
          obtain ⟨c, hc⟩ := V.exists_crossingPoint_of_isDoublePoint hd
          exact hcr c (hc ▸ (hsub hu).2)
      exact (V.samePlace_of_liesOn hx (hs x.1 x.2 (mem_connectedComponentIn
        (connectedComponentIn_nonempty_iff.1 ⟨_, hqC⟩)))).trans
        (V.samePlace_of_liesOn (hs q.1 q.2 hqC) hq)
    rcases hcov (show L.curve q.1 q.2 ∈ X from ⟨mem_iUnion.2 ⟨_, _, rfl⟩, hqd⟩) with h' | h'
    exacts [.inl (key hx h'), .inr (key hy h')]
  · rintro (e | e)
    exacts [⟨x, V.liesOn_samePlace e hx, openRoundDisc_subset hxi⟩,
      ⟨y, V.liesOn_samePlace e hy, openRoundDisc_subset hyi⟩]

variable {b : D.SaddleBand} {V' : (D.saddle b).Drawing L'}

/-- The drawings of a saddle over a disc agree off it. -/
theorem IsSaddleOver.agreesOff (h : V.IsSaddleOver V' centre radius) :
    V.AgreesOff V' (roundDisc centre radius) := by
  obtain ⟨-, ⟨hout, -, -, -, himg⟩, -, -⟩ := h
  have hc : ∀ k, V'.crossingPoint k = V.crossingPoint k := fun k =>
    (hout k (Finset.notMem_empty _)).2.2
  refine .of_same isClosed_roundDisc (fun x hx => ?_) (fun k => ⟨k, (hc k).symm⟩)
    fun k => ⟨k, hc k⟩
  have hx' : x ∉ cylinderOver (openRoundDisc centre radius) := fun h => hx (openRoundDisc_subset h)
  exact ⟨fun h => (himg.subset ⟨h, hx'⟩).1, fun h => (himg.superset ⟨h, hx'⟩).1⟩

/-- The places over the disc of a saddle are the ends of its band before and the sides after. -/
theorem IsSaddleOver.meetsOver_disc_iff (h : V.IsSaddleOver V' centre radius) :
    (∀ p, V.MeetsOver (roundDisc centre radius) p ↔ b.IsEndPlace p) ∧
      ∀ p, V'.MeetsOver (roundDisc centre radius) p ↔ b.IsSidePlace p := by
  obtain ⟨hcr, -, h₁, h₂⟩ := h
  exact ⟨fun p => (h₁.meetsOver_iff (fun c => (hcr c).1) p).trans (b.isEndPlace_iff p).symm,
    fun p => (h₂.meetsOver_iff (fun c => (hcr c).2) p).trans (b.isSidePlace_iff p).symm⟩

/-- Over a region around the disc with at most two places in each drawing, the places are the
ends before and the sides after. -/
theorem IsSaddleOver.meetsOver_iff (h : V.IsSaddleOver V' centre radius) {A : Set (ℝ × ℝ)}
    (hsub : roundDisc centre radius ⊆ A)
    (hV : ∃ R : Finset ((Fin D.numCrossings × Fin 4) ⊕ Fin D.numFreeCircles),
      R.card ≤ 2 ∧ ∀ p, V.MeetsOver A p → ∃ r ∈ R, D.SamePlace r p)
    (hV' : ∃ R : Finset ((Fin (D.saddle b).numCrossings × Fin 4) ⊕
        Fin (D.saddle b).numFreeCircles),
      R.card ≤ 2 ∧ ∀ p, V'.MeetsOver A p → ∃ r ∈ R, (D.saddle b).SamePlace r p) :
    (∀ p, V.MeetsOver A p ↔ b.IsEndPlace p) ∧ ∀ p, V'.MeetsOver A p ↔ b.IsSidePlace p := by
  obtain ⟨hend, hside⟩ := h.meetsOver_disc_iff
  have e₁ := (hend _).2 ((b.isEndPlace_iff b.ends.1).2 (.inl (.inl rfl)))
  have e₂ := (hend _).2 ((b.isEndPlace_iff b.ends.2).2 (.inr (.inl rfl)))
  have s₁ := (hside _).2 ((b.isSidePlace_iff b.newEnds.1).2 (.inl (.inl rfl)))
  have s₂ := (hside _).2 ((b.isSidePlace_iff b.newEnds.2).2 (.inr (.inl rfl)))
  have hne := b.not_samePlace_ends_or_newEnds
  exact ⟨fun p => ⟨fun hp => (hend p).1 (h.agreesOff.meetsOver_of_two_places isClosed_roundDisc
      hsub hV hV' e₁ e₂ s₁ s₂ hne hp), fun hp => ((hend p).2 hp).imp fun _ =>
          And.imp_right (hsub ·)⟩,
    fun p => ⟨fun hp => (hside p).1 (h.agreesOff.symm.meetsOver_of_two_places isClosed_roundDisc
      hsub hV' hV s₁ s₂ e₁ e₂ hne.symm hp),
      fun hp => ((hside p).2 hp).imp fun _ => And.imp_right (hsub ·)⟩⟩

/-- A free circle away from the band keeps its points. -/
theorem IsSaddleOver.range_freeCircle_eq (h : V.IsSaddleOver V' centre radius)
    {k : Fin D.numFreeCircles} {l : Fin b.numFreeCircles} (hk : ¬ b.IsEndPlace (.inr k))
    (he : b.point (.inr k) = .inr l) :
    range (L'.curve (V'.freeCircle l).1) = range (L.curve (V.freeCircle k).1) := by
  obtain ⟨l', -, hl'⟩ := h.agreesOff.circle' k fun e => hk ((h.meetsOver_disc_iff.1 _).1 e)
  obtain ⟨-, ⟨-, -, -, hcirc, -⟩, -, -⟩ := h
  obtain ⟨q, q', hq, hq', -, hqq⟩ := hcirc k
  replace hq' : V'.LiesOn (.inr l) q' := he ▸ hq'
  obtain ⟨u, hu⟩ := hl'.subset ⟨q.2, congrArg (L.curve · q.2) (show q.1 = _ from hq).symm⟩
  obtain rfl : l' = l := V'.freeCircle.injective (Subtype.ext
    ((L'.eq_imp _ _ _ _ (hu.trans hqq)).1.trans (show q'.1 = _ from hq')))
  exact hl'.symm

end Drawing

end Canon.LinkDiagram

end
