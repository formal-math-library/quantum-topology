/-
The arcs inside a disc closed up outside it.
-/
import Canon.FoamCategories.Ball.Proofs.HeldLayered.InnerChains
import Canon.FoamCategories.Ball.Proofs.HeldLayered.OuterArcs
import Canon.Lemmas.FoamCategories.Lasagna.Insertion

/-!
# Closing the arcs outside the disc

Two diagrams that agree outside a round disc and have no crossings inside are completed to diagrams
without crossings: the arcs of the first inside, whose ends do not interlace, are closed up by
disjoint polygons outside, from the point where an arc goes out back to the point where it comes in,
and the inside of the second fits into the same exterior.

## Main results

* `FloerLinks.LocalMaps.exists_chainClosure`: **the completions.**
-/

noncomputable section

open GlFoam FoamCat Set

namespace FloerLinks.LocalMaps

/-- **Nested arcs inside a disc close up outside to a diagram without crossings, whose exterior
also completes a second diagram that agrees with the first outside.** -/
theorem exists_chainClosure {o : ℝ × ℝ} {ρ : ℝ} (hρ : 0 < ρ) {D D' : DrawnDiagram} {m k l : ℕ}
    (hag : AgreeOutside D D' (roundDisc o ρ) m) (hm : D.numCrossings = m)
    (hm' : D'.numCrossings = m) (hrim' : TouchesRimAtEnds D' (roundDisc o ρ))
    (C : InnerChains (roundDisc o ρ) D k l) (hnest : C.IsNested o ρ) :
    ∃ (F F' : DrawnDiagram)
      (label : {e // ¬InDisc F (roundDisc o ρ) e} → Fin k),
      AgreeOutside F F' (roundDisc o ρ) 0 ∧ F.numCrossings = 0 ∧ F'.numCrossings = 0 ∧
      SameInside D F (roundDisc o ρ) m 0 ∧ SameInside D' F' (roundDisc o ρ) m 0 ∧
      Function.Surjective label ∧
      (∀ x y, F.head x.1 = F.tail y.1 → label x = label y) ∧
      (∀ x y, label x = label y → Relation.EqvGen
        (fun x y : {e // ¬InDisc F (roundDisc o ρ) e} => F.head x.1 = F.tail y.1) x y) ∧
      (∀ x, F.tail x.1 ∈ roundDisc o ρ → F.tail x.1 = C.target (label x)) ∧
      ∀ x, F.head x.1 ∈ roundDisc o ρ → F.head x.1 = C.source (label x) := by
  classical
  obtain ⟨θ₀, φ, hφ, hwin, hends, hlink⟩ := hnest
  obtain ⟨W, v, hW, hv0, hvW, hvinj, hvrim, hvmeet⟩ :=
    exists_outerArcs (o := o) hρ hφ hwin hlink
  obtain ⟨hconv, -, hint, -, -, hD, -, -, -⟩ := id hag
  have hsrc : ∀ j, v j (W j) = C.source j := fun j => (hvW j).trans (hends j).1.symm
  have htgt : ∀ j, v j 0 = C.target j := fun j => (hv0 j).trans (hends j).2.symm
  have hinner : ∀ j i, i ≤ W j → v j i ∉ interior (roundDisc o ρ) := by
    intro j i hi h
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · exact (C.target_rim j).1 (htgt j ▸ h)
    rcases eq_or_lt_of_le hi with rfl | hlt
    · exact (C.source_rim j).1 (hsrc j ▸ h)
    rcases hvrim j i hlt _ (left_mem_segment ℝ _ _) (interior_subset h) with ⟨h0, -⟩ | ⟨-, he⟩
    · omega
    · have := (hvinj j j i (i + 1) hlt.le hlt he).2
      omega
  have hmid : ∀ j i, i ≤ W j → v j i ∈ (roundDisc o ρ) → i = 0 ∨ i = W j := by
    intro j i hi h
    refine or_iff_not_imp_left.2 fun h0 => by_contra fun hne => ?_
    have hlt : i < W j := lt_of_le_of_ne hi hne
    rcases hvrim j i hlt _ (left_mem_segment ℝ _ _) h with ⟨h1, -⟩ | ⟨-, he⟩
    · exact h0 h1
    · have := (hvinj j j i (i + 1) hlt.le hlt he).2
      omega
  have hnotDisc : ∀ j i, i < W j → ¬(v j i ∈ (roundDisc o ρ) ∧ v j (i + 1) ∈ (roundDisc o ρ)) := by
    rintro j i hi ⟨h1, h2⟩
    have := hmid j i hi.le h1
    have := hmid j (i + 1) hi h2
    have := hW j
    omega
  have houter : ∀ j i, i < W j → ∀ x ∈ segment ℝ (v j i) (v j (i + 1)),
      x ∉ interior (roundDisc o ρ) := by
    intro j i hi x hx h
    rcases hvrim j i hi x hx (interior_subset h) with ⟨-, rfl⟩ | ⟨-, rfl⟩
    exacts [hinner j i hi.le h, hinner j (i + 1) hi h]
  -- the rim ends of the segments in the disc
  have htailU : ∀ (f : {e // InDisc D (roundDisc o ρ) e}), D.tail f.1 ∉ interior (roundDisc o ρ) →
      ∃ j, D.tail f.1 = v j (W j) := fun f hf => by
    obtain ⟨j, -, h⟩ := C.tail_rim f hf
    exact ⟨j, by rw [hsrc, h]⟩
  have hheadU : ∀ (f : {e // InDisc D (roundDisc o ρ) e}), D.head f.1 ∉ interior (roundDisc o ρ) →
      ∃ j, D.head f.1 = v j 0 := fun f hf => by
    obtain ⟨j, -, h⟩ := C.head_rim f hf
    exact ⟨j, by rw [htgt, h]⟩
  have htail : ∀ (f : {e // InDisc D (roundDisc o ρ) e}) j i, i < W j → D.tail f.1 ≠ v j i := by
    intro f j i hi h
    obtain ⟨j', h'⟩ := htailU f (h ▸ hinner j i hi.le)
    obtain ⟨rfl, rfl⟩ := hvinj j j' i (W j') hi.le le_rfl (h.symm.trans h')
    omega
  have hhead : ∀ (f : {e // InDisc D (roundDisc o ρ) e}) j i, i < W j →
      D.head f.1 ≠ v j (i + 1) := by
    intro f j i hi h
    obtain ⟨j', h'⟩ := hheadU f (h ▸ hinner j (i + 1) hi)
    exact Nat.succ_ne_zero i (hvinj j j' (i + 1) 0 hi (Nat.zero_le _) (h.symm.trans h')).2
  let X := {e // InDisc D (roundDisc o ρ) e} ⊕ Σ j, Fin (W j)
  let tl : X → ℝ × ℝ := Sum.elim (fun f => D.tail f.1) fun p => v p.1 p.2
  let hd : X → ℝ × ℝ := Sum.elim (fun f => D.head f.1) fun p => v p.1 (p.2 + 1)
  have hsig : ∀ (p q : Σ j, Fin (W j)), p.1 = q.1 → (p.2 : ℕ) = q.2 → p = q := by
    rintro ⟨j, i⟩ ⟨j', i'⟩ h h'
    cases h
    exact Sigma.ext rfl (heq_of_eq (Fin.ext h'))
  have tlinj : Function.Injective tl := by
    rintro (f | p) (g | q) h
    · exact congrArg Sum.inl (Subtype.ext (D.tail_injective h))
    · exact absurd h (htail f _ _ q.2.isLt)
    · exact absurd h.symm (htail g _ _ p.2.isLt)
    · obtain ⟨hj, hi⟩ := hvinj p.1 q.1 p.2 q.2 p.2.isLt.le q.2.isLt.le h
      exact congrArg Sum.inr (hsig p q hj hi)
  have hdinj : Function.Injective hd := by
    rintro (f | p) (g | q) h
    · exact congrArg Sum.inl (Subtype.ext (D.head_injective h))
    · exact absurd h (hhead f _ _ q.2.isLt)
    · exact absurd h.symm (hhead g _ _ p.2.isLt)
    · obtain ⟨hj, hi⟩ := hvinj p.1 q.1 (p.2 + 1) (q.2 + 1) p.2.isLt q.2.isLt h
      exact congrArg Sum.inr (hsig p q hj (Nat.succ_injective hi))
  have hnext : ∀ x, ∃ y, tl y = hd x := by
    rintro (f | ⟨j, i⟩)
    · by_cases hf : D.head f.1 ∈ interior (roundDisc o ρ)
      · obtain ⟨g, hg⟩ := (D.existsUnique_next f.1).exists
        refine ⟨.inl ⟨g, by_contra fun hout => ?_⟩, hg⟩
        exact notMem_interior_of_not_inDisc hD hout (left_mem_segment ℝ _ _) (hg ▸ hf)
      · obtain ⟨j, hj⟩ := hheadU f hf
        exact ⟨.inr ⟨j, ⟨0, by have := hW j; omega⟩⟩, hj.symm⟩
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt i.isLt) with hi | hi
      · obtain ⟨-, f, -, hf⟩ := C.source_rim j
        refine ⟨.inl f, ?_⟩
        show D.tail f.1 = v j ((i : ℕ) + 1)
        rw [hf, show (i : ℕ) + 1 = W j from hi, hsrc]
      · exact ⟨.inr ⟨j, ⟨i + 1, hi⟩⟩, rfl⟩
  have hprev : ∀ x, ∃ y, hd y = tl x := by
    rintro (f | ⟨j, i⟩)
    · by_cases hf : D.tail f.1 ∈ interior (roundDisc o ρ)
      · obtain ⟨g, hg⟩ := (D.existsUnique_prev f.1).exists
        refine ⟨.inl ⟨g, by_contra fun hout => ?_⟩, hg⟩
        exact notMem_interior_of_not_inDisc hD hout (right_mem_segment ℝ _ _) (hg ▸ hf)
      · obtain ⟨j, hj⟩ := htailU f hf
        refine ⟨.inr ⟨j, ⟨W j - 1, by have := hW j; omega⟩⟩, ?_⟩
        show v j (W j - 1 + 1) = D.tail f.1
        rw [hj, Nat.sub_add_cancel (by have := hW j; omega)]
    · rcases Nat.eq_zero_or_pos (i : ℕ) with hi | hi
      · obtain ⟨-, f, -, hf⟩ := C.target_rim j
        refine ⟨.inl f, ?_⟩
        show D.head f.1 = v j i
        rw [hf, hi, htgt]
      · refine ⟨.inr ⟨j, ⟨i - 1, by omega⟩⟩, ?_⟩
        show v j ((i : ℕ) - 1 + 1) = v j i
        rw [Nat.sub_add_cancel hi]
  have hends' : ∀ (f : {e // InDisc D (roundDisc o ρ) e}) (p : Σ j, Fin (W j)) x,
      x ∈ segment ℝ (D.tail f.1) (D.head f.1) → x ∈ segment ℝ (v p.1 p.2) (v p.1 (p.2 + 1)) →
      x ∈ ({D.tail f.1, D.head f.1} : Set (ℝ × ℝ)) ∧
        x ∈ ({v p.1 p.2, v p.1 (p.2 + 1)} : Set (ℝ × ℝ)) := by
    intro f p x hx hx'
    have hpair : ({D.tail f.1, D.head f.1} : Set (ℝ × ℝ)) ⊆ (roundDisc o ρ) :=
      insert_subset f.2.1 (singleton_subset_iff.2 f.2.2)
    rw [← convexHull_pair] at hx
    refine ⟨mem_of_mem_convexHull_of_notMem_interior hconv hpair hx
      (houter _ _ p.2.isLt x hx'), ?_⟩
    rcases hvrim _ _ p.2.isLt x hx' (convexHull_min hpair hconv.convex hx) with ⟨-, h⟩ | ⟨-, h⟩
    exacts [.inl h, .inr h]
  let ε : X ≃ Fin (Fintype.card X) := Fintype.equivFin X
  let F : DrawnDiagram :=
    { numEdges := Fintype.card X
      tail := fun i => tl (ε.symm i)
      head := fun i => hd (ε.symm i)
      colour := fun _ => 1
      colour_pos := fun _ => one_pos
      tail_ne_head := fun i => by
        generalize ε.symm i = y
        rcases y with f | p
        · exact D.tail_ne_head f.1
        · intro h
          have := (hvinj p.1 p.1 p.2 (p.2 + 1) p.2.isLt.le p.2.isLt h).2
          omega
      existsUnique_next := fun i => by
        obtain ⟨y, hy⟩ := hnext (ε.symm i)
        exact ⟨ε y, by simpa using hy, fun z hz =>
          ε.symm_apply_eq.1 (tlinj (hz.trans hy.symm))⟩
      existsUnique_prev := fun i => by
        obtain ⟨y, hy⟩ := hprev (ε.symm i)
        exact ⟨ε y, by simpa using hy, fun z hz =>
          ε.symm_apply_eq.1 (hdinj (hz.trans hy.symm))⟩
      colour_next := fun _ _ _ => rfl
      numCrossings := 0
      overEdge := Fin.elim0
      underEdge := Fin.elim0
      crossing_injective := fun x => x.elim (fun c => c.elim0) fun c => c.elim0
      crosses := fun c => c.elim0
      meet := fun i i' hne _ => by
        have hne' := ε.symm.injective.ne hne
        generalize ε.symm i = y at hne'
        generalize ε.symm i' = z at hne'
        rcases y with f | p <;> rcases z with g | q
        · refine D.meet f.1 g.1 (fun h => hne' (congrArg Sum.inl (Subtype.ext h))) fun c => ?_
          obtain ⟨h1, h2⟩ := not_inDisc_of_outer hconv.convex hint hD
            (c := c) (hm ▸ c.isLt)
          exact ⟨fun h => h1 (h.1 ▸ f.2), fun h => h1 (h.1 ▸ g.2)⟩
        · exact fun x hx => hends' f q x hx.1 hx.2
        · exact fun x hx => (hends' g p x hx.2 hx.1).symm
        · rintro x ⟨hx, hx'⟩
          refine ⟨by_contra fun h => hne' ?_, by_contra fun h => hne' ?_⟩
          · obtain ⟨hj, hi⟩ := hvmeet p.1 q.1 p.2 q.2 p.2.isLt q.2.isLt x hx hx' h
            exact congrArg Sum.inr (hsig p q hj hi)
          · obtain ⟨hj, hi⟩ := hvmeet q.1 p.1 q.2 p.2 q.2.isLt p.2.isLt x hx' hx h
            exact congrArg Sum.inr (hsig p q hj.symm hi.symm)
      quad_edge := fun c => c.elim0
      quad_quad := fun c => c.elim0 }
  have hiff : ∀ i, InDisc F (roundDisc o ρ) i ↔ ∃ f, ε.symm i = .inl f := fun i => by
    show tl (ε.symm i) ∈ (roundDisc o ρ) ∧ hd (ε.symm i) ∈ (roundDisc o ρ) ↔ _
    rcases ε.symm i with f | p
    · exact ⟨fun _ => ⟨f, rfl⟩, fun _ => f.2⟩
    · exact ⟨fun h => absurd h (hnotDisc _ _ p.2.isLt), by simp⟩
  have hfits : FitsDisc F (roundDisc o ρ) 0 := by
    refine ⟨Nat.zero_le _, fun i => (em _).imp id fun h => ?_, fun c => c.elim0, fun c => c.elim0⟩
    rw [hiff] at h
    refine eq_empty_iff_forall_notMem.2 fun x hx => ?_
    have hx1 : x ∈ segment ℝ (tl (ε.symm i)) (hd (ε.symm i)) := hx.1
    rcases hy : ε.symm i with f | p
    · exact h ⟨f, hy⟩
    · rw [hy] at hx1
      exact houter _ _ p.2.isLt x hx1 hx.2
  have hsame : SameInside D F (roundDisc o ρ) m 0 := by
    refine ⟨?_, by rw [hm]; simp [F], fun c c' hc => absurd hc (by rw [not_le]; exact hm ▸ c.isLt)⟩
    ext x
    constructor
    · rintro ⟨e, he, rfl⟩
      exact ⟨ε (.inl ⟨e, he⟩), (hiff _).2 ⟨⟨e, he⟩, by simp⟩, by simp [F, tl, hd]⟩
    · rintro ⟨i, hi, rfl⟩
      obtain ⟨f, hf⟩ := (hiff i).1 hi
      exact ⟨f.1, f.2, by simp [F, hf, tl, hd]⟩
  obtain ⟨F', hagF, hsame'⟩ := exists_insertion (E := F) hag hsame hrim' (fun _ => rfl) hfits
  have hout : ∀ x : {e // ¬InDisc F (roundDisc o ρ) e}, ∃ p, ε.symm x.1 = .inr p := fun x => by
    rcases h : ε.symm x.1 with f | p
    · exact absurd ((hiff _).2 ⟨f, h⟩) x.2
    · exact ⟨p, rfl⟩
  choose arc harc using hout
  have harc_tail : ∀ x, F.tail x.1 = v (arc x).1 (arc x).2 := fun x => by
    show tl (ε.symm x.1) = _
    rw [harc x]; rfl
  have harc_head : ∀ x, F.head x.1 = v (arc x).1 ((arc x).2 + 1) := fun x => by
    show hd (ε.symm x.1) = _
    rw [harc x]; rfl
  have hmk : ∀ p : Σ j, Fin (W j), ¬InDisc F (roundDisc o ρ) (ε (.inr p)) := fun p h => by
    obtain ⟨f, hf⟩ := (hiff _).1 h
    simp at hf
  have harc_mk : ∀ p, arc ⟨ε (.inr p), hmk p⟩ = p := fun p =>
    Sum.inr_injective ((harc _).symm.trans (ε.symm_apply_apply _))
  have harc_inj : Function.Injective arc := fun x y h =>
    Subtype.ext (ε.symm.injective (by rw [harc x, harc y, h]))
  refine ⟨F, F', fun x => (arc x).1, hagF, rfl, ?_, hsame, hsame',
    fun j => ⟨⟨ε (.inr ⟨j, ⟨0, by have := hW j; omega⟩⟩), hmk _⟩, ?_⟩, fun x y h => ?_,
    fun x y h => ?_, fun x h => ?_, fun x h => ?_⟩
  · have := hsame'.2.1
    omega
  · show (arc _).1 = j
    rw [harc_mk]
  · rw [harc_head, harc_tail] at h
    exact (hvinj _ _ _ _ (arc x).2.isLt (arc y).2.isLt.le h).1
  · have key : ∀ j i (hi : i < W j), Relation.EqvGen
        (fun x y : {e // ¬InDisc F (roundDisc o ρ) e} => F.head x.1 = F.tail y.1)
        ⟨ε (.inr ⟨j, ⟨0, Nat.zero_lt_of_lt hi⟩⟩), hmk _⟩
        ⟨ε (.inr ⟨j, ⟨i, hi⟩⟩), hmk _⟩ := by
      intro j i
      induction i with
      | zero => exact fun _ => .refl _
      | succ i ih =>
        intro hi
        refine .trans _ _ _ (ih (Nat.lt_of_succ_lt hi)) (.rel _ _ ?_)
        rw [harc_head, harc_tail, harc_mk, harc_mk]
    have hx : x = ⟨ε (.inr (arc x)), hmk _⟩ := harc_inj (harc_mk _).symm
    have hy : y = ⟨ε (.inr (arc y)), hmk _⟩ := harc_inj (harc_mk _).symm
    rw [hx, hy]
    change (arc x).1 = (arc y).1 at h
    generalize hp : arc x = p at h ⊢
    generalize hq : arc y = q at h ⊢
    obtain ⟨j, i, hi⟩ := p
    obtain ⟨j', i', hi'⟩ := q
    obtain rfl : j = j' := h
    exact .trans _ _ _ (.symm _ _ (key j i hi)) (key j i' hi')
  · show F.tail x.1 = C.target (arc x).1
    rw [harc_tail] at h ⊢
    rcases hmid _ _ (arc x).2.isLt.le h with h0 | h0
    · rw [h0, htgt]
    · exact absurd h0 (arc x).2.isLt.ne
  · show F.head x.1 = C.source (arc x).1
    rw [harc_head] at h ⊢
    rcases hmid _ _ (arc x).2.isLt h with h0 | h0
    · exact absurd h0 (Nat.succ_ne_zero _)
    · rw [show ((arc x).2 : ℕ) + 1 = W (arc x).1 from h0, hsrc]

end FloerLinks.LocalMaps

end
