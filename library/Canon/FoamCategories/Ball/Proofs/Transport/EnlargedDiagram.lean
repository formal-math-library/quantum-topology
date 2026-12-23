/-
The diagram of an inner diagram continued to the outer segments of another.
-/
import Canon.FoamCategories.Ball.Proofs.Transport.EnlargedPiece

/-!
# Diagrams in nested discs

Broken lines that join the segments of a diagram in a disc to those of another outside a larger one
make a diagram that fits both discs, with the tangle of the first in the smaller.

## Main results

* `FloerLinks.Enlarging.Joins.exists_diagram`: the diagram.
-/

open Set GlFoam FoamCat
open FloerLinks.MovePlacement FloerLinks.Adapted

noncomputable section

namespace FloerLinks.Enlarging

variable {ι : Type} [Finite ι] {R P : DrawnDiagram} {U₀ U : Set (ℝ × ℝ)} {m₀ m n : ℕ}
  {v : ι → ℕ → ℝ × ℝ} {fwd : ι → Bool}

/-- **The diagram in nested discs.**  It fits both discs, is the first diagram in the smaller one
and has the segments of the broken lines between. -/
theorem Joins.exists_diagram (hj : Joins R P U₀ U m₀ m n v fwd) (hRA : CrossingsApart R)
    (hPA : CrossingsApart P) :
    ∃ E : DrawnDiagram, CrossingsApart E ∧ FitsDisc E U m ∧ FitsDisc E U₀ m ∧
      SameInside R E U₀ m₀ m ∧
      {x | ∃ e, InDisc E U e ∧ ¬InDisc E U₀ e ∧ x = (E.tail e, E.head e)} =
        range (Joins.ends (n := n) v fwd) := by
  classical
  set W := hj.whole
  obtain ⟨E, e₀, f₀, hn, hET, hEX, hval⟩ : ∃ (E : DrawnDiagram)
      (e₀ : {e // ¬InDisc P U e} ⊕ ((ι × Fin n) ⊕ {f // InDisc R U₀ f}) ≃ Fin E.numEdges)
      (f₀ : Fin m ⊕ (Empty ⊕ Fin (R.numCrossings - m₀)) ≃ Fin E.numCrossings),
      E.numCrossings = m + (R.numCrossings - m₀) ∧
      (∀ a, E.tail (e₀ a) = W.tail a ∧ E.head (e₀ a) = W.head a) ∧
      (∀ y, E.overEdge (f₀ y) = e₀ (W.overEdge y) ∧ E.underEdge (f₀ y) = e₀ (W.underEdge y)) ∧
      (∀ y, (f₀ (.inl y) : ℕ) = y) ∧ ∀ j, (f₀ (.inr (.inr j)) : ℕ) = m + j := by
    let ei := Finite.equivFin ({e // ¬InDisc P U e} ⊕ ((ι × Fin n) ⊕ {f // InDisc R U₀ f}))
    let fi : Fin m ⊕ (Empty ⊕ Fin (R.numCrossings - m₀)) ≃ Fin (m + (R.numCrossings - m₀)) :=
      (Equiv.sumCongr (Equiv.refl _) (Equiv.emptySum Empty _)).trans finSumFinEquiv
    exact ⟨W.toDiagram hj.whole_isClosed ei fi, ei, fi, rfl,
      fun a => ⟨congrArg W.tail (ei.symm_apply_apply a), congrArg W.head (ei.symm_apply_apply a)⟩,
      fun y => ⟨congrArg (fun z => ei (W.overEdge z)) (fi.symm_apply_apply y),
        congrArg (fun z => ei (W.underEdge z)) (fi.symm_apply_apply y)⟩,
      fun y => congrArg Fin.val (show fi (.inl y) = Fin.castAdd _ y from
        finSumFinEquiv_apply_left y),
      fun j => congrArg Fin.val (show fi (.inr (.inr j)) = Fin.natAdd _ j from
        finSumFinEquiv_apply_right j)⟩
  have hcases : ∀ x : Fin E.numCrossings, (∃ y : Fin m, x = f₀ (.inl y) ∧ (x : ℕ) = y) ∨
      ∃ j, x = f₀ (.inr (.inr j)) ∧ (x : ℕ) = m + j := fun x => by
    obtain ⟨y | (⟨⟨⟩⟩ | j), rfl⟩ := f₀.surjective x
    exacts [.inl ⟨y, rfl, hval.1 y⟩, .inr ⟨j, rfl, hval.2 j⟩]
  have hsub : U₀ ⊆ U := fun _ h => interior_subset (hj.subset h)
  have houter : ∀ d, ¬InDisc E U (e₀ (.inl d)) := fun d => by
    show ¬(E.tail _ ∈ _ ∧ E.head _ ∈ _)
    rw [(hET _).1, (hET _).2]
    exact d.2
  have hinner : ∀ a, InDisc E U (e₀ (.inr a)) := fun a => by
    show E.tail _ ∈ _ ∧ E.head _ ∈ _
    rw [(hET _).1, (hET _).2]
    exact hj.inner_inside a
  have hcore : ∀ g, InDisc E U₀ (e₀ (.inr (.inr g))) := fun g => by
    show E.tail _ ∈ _ ∧ E.head _ ∈ _
    rw [(hET _).1, (hET _).2]
    exact g.2
  have hring : ∀ a, ¬InDisc E U₀ (e₀ (.inr (.inl a))) := fun a => by
    show ¬(E.tail _ ∈ _ ∧ E.head _ ∈ _)
    rw [(hET _).1, (hET _).2]
    rintro ⟨h₁, h₂⟩
    change (Joins.ends v fwd a).1 ∈ U₀ at h₁
    change (Joins.ends v fwd a).2 ∈ U₀ at h₂
    cases hf : fwd a.1 <;>
      simp only [Joins.ends, hf, Bool.false_eq_true, if_false, if_true] at h₁ h₂
    · exact absurd (hj.eq_zero_of_mem a.1 a.2.2 h₁) (Nat.succ_ne_zero _)
    · exact absurd (hj.eq_zero_of_mem a.1 a.2.2 h₂) (Nat.succ_ne_zero _)
  have hseg₀ : ∀ a, segment ℝ (E.tail (e₀ a)) (E.head (e₀ a)) =
      segment ℝ (W.tail a) (W.head a) := fun a => by rw [(hET a).1, (hET a).2]
  refine ⟨E, ?_, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro e e' hee
    obtain ⟨a, rfl⟩ := e₀.surjective e
    obtain ⟨b, rfl⟩ := e₀.surjective e'
    rw [(hET a).2, (hET b).1] at hee
    have hp : ∀ p, E.IsPlain (e₀ (.inr (.inl p))) := fun p x => by
      rcases hcases x with ⟨y, rfl, -⟩ | ⟨j, rfl, -⟩ <;>
        simp [hEX, W, Joins.whole, Piece.glue, Joins.inner, e₀.injective.eq_iff]
    rcases a with d | (p | g)
    · rcases b with d' | (p | g')
      · refine (hPA d.1 d'.1 hee).imp (fun hpl x => ?_) (fun hpl x => ?_) <;>
          rcases hcases x with ⟨y, rfl, -⟩ | ⟨j, rfl, -⟩ <;>
          simp [hEX, W, Joins.whole, Piece.glue, Joins.outer, Piece.ofDiagram,
            e₀.injective.eq_iff, ← Subtype.val_inj, hpl _]
      · exact .inr (hp p)
      · have hd : R.tail g'.1 = P.head d.1 := hee
        exact absurd (hd ▸ hj.subset g'.2.1)
          (notMem_interior_of_not_inDisc hj.fit d.2 (right_mem_segment ℝ _ _))
    · exact .inl (hp p)
    · rcases b with d' | (p | g')
      · have hd : P.tail d'.1 = R.head g.1 := hee
        exact absurd (hd ▸ hj.subset g.2.2)
          (notMem_interior_of_not_inDisc hj.fit d'.2 (left_mem_segment ℝ _ _))
      · exact .inr (hp p)
      · refine (hRA g.1 g'.1 hee).imp (fun hpl x => ?_) (fun hpl x => ?_) <;>
          rcases hcases x with ⟨y, rfl, -⟩ | ⟨j, rfl, -⟩ <;>
          simp [hEX, W, Joins.whole, Piece.glue, Joins.inner, Joins.innerPiece, Piece.ofDiagram,
            e₀.injective.eq_iff, ← Subtype.val_inj, hpl _]
  · omega
  · intro e
    obtain ⟨d | a, rfl⟩ := e₀.surjective e
    · refine .inr ?_
      rw [hseg₀]
      exact eq_empty_iff_forall_notMem.2 fun z hz =>
        notMem_interior_of_not_inDisc hj.fit d.2 hz.1 hz.2
    · exact .inl (hinner a)
  · intro x hx
    rcases hcases x with ⟨y, rfl, -⟩ | ⟨j, rfl, hv⟩
    · simp only [corners, hEX, hET]
      exact hj.fit.2.2.1 (Fin.castLE hj.fit.1 y) y.2
    · omega
  · intro x hx
    rcases hcases x with ⟨y, rfl, hv⟩ | ⟨j, rfl, -⟩
    · omega
    · rw [(hEX _).1, (hEX _).2]
      exact ⟨hinner _, hinner _⟩
  · omega
  · intro e
    obtain ⟨d | (p | g), rfl⟩ := e₀.surjective e
    · refine .inr ?_
      rw [hseg₀]
      exact eq_empty_iff_forall_notMem.2 fun z hz =>
        notMem_interior_of_not_inDisc hj.fit d.2 hz.1 (hj.subset (interior_subset hz.2))
    · refine .inr ?_
      rw [hseg₀]
      exact eq_empty_iff_forall_notMem.2 fun z hz => hj.notMem_interior hz.1 hz.2
    · exact .inl (hcore g)
  · intro x hx
    rcases hcases x with ⟨y, rfl, -⟩ | ⟨j, rfl, hv⟩
    · simp only [corners, hEX, hET]
      exact eq_empty_iff_forall_notMem.2 fun z hz =>
        eq_empty_iff_forall_notMem.1 (hj.fit.2.2.1 (Fin.castLE hj.fit.1 y) y.2) z
          ⟨hz.1, hj.subset (interior_subset hz.2)⟩
    · omega
  · intro x hx
    rcases hcases x with ⟨y, rfl, hv⟩ | ⟨j, rfl, -⟩
    · omega
    · rw [(hEX _).1, (hEX _).2]
      exact ⟨hcore _, hcore _⟩
  · ext z
    constructor
    · rintro ⟨f, hf, rfl⟩
      exact ⟨e₀ (.inr (.inr ⟨f, hf⟩)), hcore _, by rw [(hET _).1, (hET _).2]; rfl⟩
    · rintro ⟨e, he, rfl⟩
      obtain ⟨d | (p | g), rfl⟩ := e₀.surjective e
      · exact absurd ⟨hsub he.1, hsub he.2⟩ (houter d)
      · exact absurd he (hring p)
      · exact ⟨g.1, g.2, by rw [(hET _).1, (hET _).2]; rfl⟩
  · have := hj.fit₀.1
    omega
  · intro x x' hx hxx
    rcases hcases x' with ⟨y, rfl, hv⟩ | ⟨j, rfl, hv⟩
    · omega
    obtain rfl : x = Joins.innerIndex j := Fin.ext (show (x : ℕ) = m₀ + j by omega)
    simp only [(hEX _).1, (hEX _).2, (hET _).1, (hET _).2]
    exact ⟨rfl, rfl, rfl, rfl⟩
  · ext z
    constructor
    · rintro ⟨e, he, he', rfl⟩
      obtain ⟨d | (p | g), rfl⟩ := e₀.surjective e
      · exact absurd he (houter d)
      · exact ⟨p, by rw [(hET _).1, (hET _).2]; rfl⟩
      · exact absurd (hcore g) he'
    · rintro ⟨p, rfl⟩
      exact ⟨e₀ (.inr (.inl p)), hinner _, hring p, by rw [(hET _).1, (hET _).2]; rfl⟩

end FloerLinks.Enlarging

end
