/-
The strands inside a ring as free arcs.
-/
import Canon.Lemmas.Checks.CodeMoves.Forget
import Canon.Lemmas.Checks.CodeMoves.Kept
import Canon.Lemmas.Checks.CodeMoves.RingCode
import Canon.Lemmas.Diagram.Layout.OfSubdivision

/-!
# The frame outside a ring

Let a ring surround a face of a code.  The frame of the crossings other than the corners of the
face has one arc for each strand along a side of the face: the strand enters at one crossing of
the ring, passes two corners and leaves at another crossing of the ring.  The ring itself joins the
ends of these arcs, so there is a spanning forest without them.

## Main definitions and results

* `Checks.CodeMoves.strandArc`: the arc of a strand inside the ring.
* `Checks.CodeMoves.exists_forest_ring`: a spanning forest without these arcs.
* `Checks.CodeMoves.exists_isLayout_ring`: a diagram which differs from the code with the ring
  only inside the ring is a layout of the frame, if its strands inside the ring are stacked.
-/

open Set Diagram Diagram.Layout Diagram.PD
open scoped Manifold

noncomputable section

namespace Checks.CodeMoves

variable {k n : ℕ} {Y Z : PD} {a : ZMod n → Y.Dart} {u : Y.Crossing → Z.Crossing}
  {w : ZMod n × Bool → Z.Crossing} {o : Z.Orientation} {comp : Z.Dart → Fin k}
  {par : Z.Dart → ℝ}

/-- The other leg of the strand of a leg, inside the ring. -/
def other (l : ZMod n × Bool) : ZMod n × Bool := if l.2 then (l.1 + 1, false) else (l.1 - 1, true)

/-- The number of the strand of a leg: that of the corner at which the side of the face begins. -/
def strand (l : ZMod n × Bool) : ZMod n := if l.2 then l.1 else l.1 - 1

/-- A strand has two legs. -/
theorem other_other (l : ZMod n × Bool) : other (other l) = l := by
  obtain ⟨j, _ | _⟩ := l <;> simp [other]

/-- The two legs of a strand have its number. -/
theorem strand_other (l : ZMod n × Bool) : strand (other l) = strand l := by
  obtain ⟨j, _ | _⟩ := l <;> simp [other, strand]

/-- Three steps around the ring lead from one leg of a strand to the other. -/
theorem next_next_next (j : ZMod n) : next (next (next (other (j, true)))) = (j, true) := by
  simp [other, next]

/-- The crossings other than the corners of the face. -/
def offFace (a : ZMod n → Y.Dart) (u : Y.Crossing → Z.Crossing) : Set Z.Crossing :=
  {c | ∀ j, u (a j).1 ≠ c}

/-- A leg as a dart of the code with the ring. -/
def legDart (a : ZMod n → Y.Dart) (u : Y.Crossing → Z.Crossing) (l : ZMod n × Bool) : Z.Dart :=
  (u (leg a l).1, (leg a l).2)

/-- The legs are at the corners. -/
theorem legDart_notMem (l : ZMod n × Bool) : (legDart a u l).1 ∉ offFace a u := fun h => by
  obtain ⟨j, _ | _⟩ := l <;> exact h j rfl

namespace IsRing

variable (hr : IsRing a u w)
include hr

/-- The crossings of the ring are no corners. -/
theorem mem_offFace (l : ZMod n × Bool) : w l ∈ offFace a u := fun j e => by
  have := hr.bijective.1 (show Sum.elim u w (.inl (a j).1) = Sum.elim u w (.inr l) from e)
  simp at this

/-- Inside the ring a strand runs from one leg along a side of the face to the other leg. -/
theorem edge_opp_legDart (l : ZMod n × Bool) :
    Z.edge (Z.opp (legDart a u l)) = Z.opp (legDart a u (other l)) := by
  have e1 : ∀ j, Z.opp (legDart a u (j, false)) = (u (a j).1, (a j).2) := fun j =>
    Prod.ext rfl (by
      have key : ∀ i : ZMod 4, i + 2 + 2 = i := by decide
      exact key _)
  have e2 : ∀ j, Z.opp (legDart a u (j, true)) = (u (a j).1, (a j).2 + 1) := fun j =>
    Prod.ext rfl (by
      have key : ∀ i : ZMod 4, i + 1 + 2 + 2 = i + 1 := by decide
      exact key _)
  obtain ⟨j, _ | _⟩ := l
  · show _ = Z.opp (legDart a u (j - 1, true))
    have h1 := hr.edge_face (j - 1)
    rw [sub_add_cancel] at h1
    rw [e1, e2, ← h1, Z.edge_edge]
  · show _ = Z.opp (legDart a u (j + 1, false))
    rw [e1, e2, hr.edge_face]

end IsRing

variable (h : IsCourse o comp par) (hr : IsRing a u w)

/-- The arc of a strand inside the ring, from the leg at which it enters. -/
def strandArc {l : ZMod n × Bool} (hl : o.out (w l, 0) = true) :
    (keptFrame h (offFace a u)).Arc :=
  keptArc h (d := (w l, 0)) ⟨hr.mem_offFace l, hl⟩

/-- A strand that does not enter at one of its legs enters at the other. -/
theorem out_other (hr : IsRing a u w) {l : ZMod n × Bool} (hl : o.out (w l, 0) = false) :
    o.out (w (other l), 0) = true := by
  have h1 : Z.edge (legDart a u (other l)) = (w (other l), 0) := hr.edge_leg _
  have h2 : Z.edge (legDart a u l) = (w l, 0) := hr.edge_leg _
  have h3 := hr.edge_opp_legDart l
  have h4 : o.out (legDart a u (other l)) = !o.out (legDart a u l) := by
    have := congrArg o.out h3
    rw [o.out_edge, o.out_opp, o.out_opp, Bool.not_not] at this
    rw [this, Bool.not_not]
  rw [← h2, o.out_edge] at hl
  rw [← h1, o.out_edge, h4, hl]
  rfl

/-- The corners that a strand passes are inside its arc, which ends at the other leg. -/
theorem inArc_strandArc {l : ZMod n × Bool} (hl : o.out (w l, 0) = true) :
    (keptFrame h (offFace a u)).InArc (strandArc h hr hl)
        (comp (legDart a u l), par (legDart a u l)) ∧
      (keptFrame h (offFace a u)).InArc (strandArc h hr hl)
        (comp (legDart a u (other l)), par (legDart a u (other l))) ∧
      SamePoint (comp (w (other l), 0), par (w (other l), 0))
        ((keptFrame h (offFace a u)).endPoint (strandArc h hr hl) true) := by
  have h1 : Z.edge (w l, 0) = legDart a u l := by
    rw [← hr.edge_leg l, Z.edge_edge]
    rfl
  have h3 : Z.edge (Z.opp (Z.opp (legDart a u (other l)))) = (w (other l), 0) := by
    rw [Z.opp_opp]
    exact hr.edge_leg _
  obtain ⟨u₁, u₂, u₃, l1, l2, l3, s1, s2, s3, hfree⟩ := h.exists_two_steps
    {d | d.1 ∈ offFace a u} hl h1 (hr.edge_opp_legDart l) h3
    ⟨legDart_notMem l, legDart_notMem l⟩ ⟨legDart_notMem _, legDart_notMem _⟩
  rw [(h.opp _).1, (h.opp _).2] at s2
  have ha : SameParam (comp (w l, 0)) (comp (w l, 0)) (par (w l, 0)) (par (w l, 0)) :=
    ⟨rfl, 0, by simp⟩
  refine ⟨?_, ?_, ?_⟩
  · refine Frame.InArc.congr (y := (comp (w l, 0), u₁)) s1 ?_
    exact inArc_keptFrame h _ ha l1 fun t ht e he => hfree t ⟨ht.1, by linarith [ht.2]⟩ e he
  · refine Frame.InArc.congr (y := (comp (w l, 0), u₂)) s2 ?_
    exact inArc_keptFrame h _ ha (l1.trans l2) fun t ht e he =>
      hfree t ⟨ht.1, by linarith [ht.2]⟩ e he
  · exact samePoint_keptFrame h _ (hr.mem_offFace _) ha (l1.trans (l2.trans l3)) s3
      fun t ht e he => hfree t ht e he

/-- **A spanning forest without the strands inside the ring.** -/
theorem exists_forest_ring : ∃ T : Finset (keptFrame h (offFace a u)).Arc,
    (∀ (l : ZMod n × Bool) (hl : o.out (w l, 0) = true), strandArc h hr hl ∉ T) ∧
      ({ keptFrame h (offFace a u) with tree := T } : Frame k).IsForest ∧
        ({ keptFrame h (offFace a u) with tree := T } : Frame k).IsSpanning := by
  let F := keptFrame h (offFace a u)
  let X : Set F.Arc := {e | ∃ (l : ZMod n × Bool) (hl : o.out (w l, 0) = true),
    e = strandArc h hr hl}
  let J : CirclePoint k → CirclePoint k → Prop := Relation.EqvGen fun x y => F.SameNode x y ∨
    ∃ a, a ∉ X ∧ SamePoint x (F.endPoint a false) ∧ SamePoint y (F.endPoint a true)
  have hsame : ∀ l (i j : ZMod 4), J (comp (w l, i), par (w l, i)) (comp (w l, j), par (w l, j)) :=
    fun l i j => Relation.EqvGen.rel _ _ (Or.inl (sameNode_keptFrame h (hr.mem_offFace l) rfl))
  have hnot : ∀ l (i : ZMod 4) (hi : i ≠ 0) (hl : o.out (w l, i) = true),
      keptArc h (K := offFace a u) (d := (w l, i)) ⟨hr.mem_offFace l, hl⟩ ∉ X := by
    rintro l i hi hl ⟨l', hl', e⟩
    exact hi (congrArg Prod.snd (keptArc_inj h e))
  have harc : ∀ l i l' i', i ≠ 0 → o.out (w l, i) = true → Z.edge (w l, i) = (w l', i') →
      J (comp (w l, i), par (w l, i)) (comp (w l', i'), par (w l', i')) := by
    intro l i l' i' hi hl he
    obtain ⟨δ, hδ, hs, hfree⟩ := h.step (w l, i) hl
    rw [he] at hs
    refine Relation.EqvGen.rel _ _ (Or.inr ⟨_, hnot l i hi hl, SamePoint.refl _,
      samePoint_keptFrame h ⟨hr.mem_offFace l, hl⟩ (hr.mem_offFace l') ⟨rfl, 0, by simp⟩
        (by linarith : par (w l, i) < par (w l, i) + δ) hs fun t ht e _ hes => ?_⟩)
    refine hfree (t - par (w l, i)) ⟨by linarith [ht.1], by linarith [ht.2]⟩ e ?_
    rwa [add_sub_cancel]
  have hnext : ∀ l,
      J (comp (w l, 0), par (w l, 0)) (comp (w (next l), 0), par (w (next l), 0)) := by
    intro l
    refine Relation.EqvGen.trans _ _ _ (hsame l 0 3)
      (Relation.EqvGen.trans _ _ _ ?_ (hsame (next l) 1 0))
    cases hl : o.out (w l, 3)
    · have h1 : Z.edge (w (next l), 1) = (w l, 3) := by rw [← hr.edge_ring l, Z.edge_edge]
      have h2 : o.out (w (next l), 1) = true := by rw [← hr.edge_ring l, o.out_edge, hl]; rfl
      exact Relation.EqvGen.symm _ _ (harc _ 1 l 3 (by decide) h2 h1)
    · exact harc l 3 _ 1 (by decide) hl (hr.edge_ring l)
  have hcross : ∀ j : ZMod n, J (comp (w (other (j, true)), 0), par (w (other (j, true)), 0))
      (comp (w (j, true), 0), par (w (j, true), 0)) := fun j => by
    have := Relation.EqvGen.trans _ _ _ (hnext (other (j, true)))
      (Relation.EqvGen.trans _ _ _ (hnext _) (hnext _))
    rwa [next_next_next] at this
  obtain ⟨T, hT, hF, hS⟩ := F.exists_forest_avoiding X <| by
    rintro _ ⟨l, hl, rfl⟩
    have hend := (inArc_strandArc h hr hl).2.2
    refine Relation.EqvGen.trans _ (comp (w (other l), 0), par (w (other l), 0)) _ ?_
      (Relation.EqvGen.rel _ _ (Or.inl (Or.inl hend)))
    show J (comp (w l, 0), par (w l, 0)) _
    obtain ⟨j, _ | _⟩ := l
    · have := hcross (j - 1)
      rwa [show other (j - 1, true) = (j, false) by simp [other]] at this
    · exact Relation.EqvGen.symm _ _ (hcross j)
  exact ⟨T, fun l hl hmem => hT _ hmem ⟨l, hl, rfl⟩, hF, hS⟩

/-- Every corner on a strand is inside its arc. -/
theorem exists_inArc_strandArc (l : ZMod n × Bool) :
    ∃ (l' : ZMod n × Bool) (hl' : o.out (w l', 0) = true), strand l' = strand l ∧
      (keptFrame h (offFace a u)).InArc (strandArc h hr hl')
        (comp (legDart a u l), par (legDart a u l)) := by
  cases hl : o.out (w l, 0)
  · have := (inArc_strandArc h hr (out_other hr hl)).2.1
    rw [other_other] at this
    exact ⟨other l, out_other hr hl, strand_other l, this⟩
  · exact ⟨l, hl, rfl, (inArc_strandArc h hr hl).1⟩

open Classical in
/-- The rank of an arc: the layer of the strand inside the ring. -/
def ringRank (lay : ZMod n → ℕ) (e : (keptFrame h (offFace a u)).Arc) : ℕ :=
  if hx : ∃ (l : ZMod n × Bool) (hl : o.out (w l, 0) = true), strandArc h hr hl = e
    then lay (strand hx.choose) else 0

/-- The rank of a strand is its layer. -/
theorem ringRank_strandArc (lay : ZMod n → ℕ) {l : ZMod n × Bool} (hl : o.out (w l, 0) = true) :
    ringRank h hr lay (strandArc h hr hl) = lay (strand l) := by
  have hx : ∃ (l' : ZMod n × Bool) (hl' : o.out (w l', 0) = true),
      strandArc h hr hl' = strandArc h hr hl := ⟨l, hl, rfl⟩
  obtain ⟨hl', he⟩ := hx.choose_spec
  have h1 := congrArg Prod.fst (keptArc_inj h he)
  have h2 := hr.bijective.1 (show Sum.elim u w (.inr hx.choose) = Sum.elim u w (.inr l) from h1)
  rw [ringRank, dif_pos hx, Sum.inr.inj h2]

/-- **A diagram that differs from the code with the ring only inside the ring** is a layout of the
frame outside the ring, if the strands inside the ring are stacked by their layers. -/
theorem exists_isLayout_ring {T : Finset (keptFrame h (offFace a u)).Arc}
    (hT : ∀ (l : ZMod n × Bool) (hl : o.out (w l, 0) = true), strandArc h hr hl ∉ T)
    {lay : ZMod n → ℕ} {W : PD} {o' : W.Orientation} {D : PlaneDiagram k}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k}
    (hD : D.IsProjectionOf L) {comp' : W.Dart → Fin k} {par' : W.Dart → ℝ}
    (hm : W.IsMarking o' D comp' par') {σ : Equiv.Perm (Fin k)} {φ : Fin k → ℝ → ℝ}
    (hφ : ∀ i, IsCircleReparam (φ i)) {comp₀ : W.Dart → Fin k} {par₀ : W.Dart → ℝ}
    (hW : IsCourse o' comp₀ par₀)
    (hplace : ∀ d, SameParam (σ (comp₀ d)) (comp' d) (φ (comp₀ d) (par₀ d)) (par' d))
    (v : offFace a u → W.Crossing)
    (hv : ∀ (c : offFace a u) i, comp₀ (v c, i) = comp (c.1, i) ∧ par₀ (v c, i) = par (c.1, i) ∧
      W.isOver (v c, i) = Z.isOver (c.1, i) ∧ o'.out (v c, i) = o.out (c.1, i))
    (hother : ∀ c, (∃ c', v c' = c) ∨ ∃ l l',
      SamePoint (comp₀ (W.underDart c), par₀ (W.underDart c))
        (comp (legDart a u l), par (legDart a u l)) ∧
      SamePoint (comp₀ (W.overDart c), par₀ (W.overDart c))
        (comp (legDart a u l'), par (legDart a u l')) ∧ lay (strand l) < lay (strand l')) :
    ∃ (η : ℝ) (p : Fin k → ℝ → EuclideanSpace ℝ (Fin 2)) (z : Fin k → ℝ → ℝ),
      IsLayout { keptFrame h (offFace a u) with tree := T } η (ringRank h hr lay) p z ∧
        ∃ hs : IsSpatial p z, hs.link.IsotopicB (L.reindex σ) := by
  obtain ⟨η₀, hη₀⟩ := ({ hW.frame with tree := Finset.univ } :
    Frame k).eventually_isMargin.exists
  obtain ⟨p, z, hp, hs⟩ := hW.exists_layout Finset.univ hD hφ hplace hm.2.1 hm.2.2.1 hm.2.2.2.1
    hη₀ (rank := fun _ => 0) fun x y e hne hpair => absurd
      (hW.isPair_of_doublePoint hm hφ hplace e hne) hpair
  have hodd : ∀ c, W.oddOver (v c) = Z.oddOver c.1 := fun c => (hv c 1).2.2.1
  have hover : ∀ c : offFace a u, SamePoint ((keptFrame h (offFace a u)).over c)
      (comp₀ (W.overDart (v c)), par₀ (W.overDart (v c))) := fun c => by
    rw [(over_keptFrame h c).1]
    unfold overDart
    rw [hodd, (hv c _).1, (hv c _).2.1]
    exact SamePoint.refl _
  have hunder : ∀ c : offFace a u, SamePoint ((keptFrame h (offFace a u)).under c)
      (comp₀ (W.underDart (v c)), par₀ (W.underDart (v c))) := fun c => by
    rw [(over_keptFrame h c).2]
    unfold underDart
    rw [hodd, (hv c _).1, (hv c _).2.1]
    exact SamePoint.refl _
  have hsign : ∀ c : offFace a u, ((o.out (c.1, 0) == o.out (c.1, 1)) != Z.oddOver c.1) =
      ((o'.out (v c, 0) == o'.out (v c, 1)) != W.oddOver (v c)) := fun c => by
    rw [(hv c 0).2.2.2, (hv c 1).2.2.2, hodd]
  obtain ⟨η, hη⟩ := exists_isLayout_of_forget (F := { keptFrame h (offFace a u) with tree := T })
    (rank := ringRank h hr lay) hp (fun c => ⟨v c, hover c, hunder c, hsign c⟩)
    (fun c => by
      rcases hother c with ⟨c', rfl⟩ | ⟨l, l', h1, h2, h3⟩
      · exact Or.inl ⟨c', hover c', hunder c'⟩
      · obtain ⟨l₁, hl₁, e₁, i₁⟩ := exists_inArc_strandArc h hr l
        obtain ⟨l₂, hl₂, e₂, i₂⟩ := exists_inArc_strandArc h hr l'
        refine Or.inr ⟨_, _, hT l₁ hl₁, hT l₂ hl₂, i₁.congr h1, i₂.congr h2, ?_⟩
        rw [ringRank_strandArc, ringRank_strandArc, e₁, e₂]
        exact h3)
  exact ⟨η, p, z, hη, hs⟩

end Checks.CodeMoves
