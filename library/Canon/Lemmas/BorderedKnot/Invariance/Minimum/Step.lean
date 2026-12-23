/-
The move that takes a minimum one place to the left across two crossings.
-/
import Canon.Lemmas.BorderedKnot.Invariance.AssociativityChains
import Canon.Lemmas.BorderedKnot.Invariance.Minimum.BasicMoves
import Canon.Lemmas.BorderedKnot.Invariance.MinimumStep
import Canon.Lemmas.BorderedKnot.Invariance.Rows
import Canon.Lemmas.BorderedKnot.Invariance.WordAssembly

/-!
# A minimum with two crossings above it

Below a type D structure the minimum at `c + 1` and the minimum at `c` with two crossings above it
give equivalent products.  The bimodules are equivalent, and the product of the stack can be
bracketed one piece at a time because the chains of arcs and pairs leave below it.

## Main results

* `BorderedKnot.isInvariantMove_step`: the move keeps products up to equivalence.
-/

namespace BorderedKnot

open SliceAlgebra Diagram DAOperations MinimumStack

attribute [local instance] Classical.propDecidable

variable {m k : ℕ} {S : Finset ℕ} {f : ℕ → ℕ}

namespace DAOperations

/-- A renaming of the outer bimodule renames the box product. -/
theorem IsRelabelling.box_outer {m₃ k₃ m₂ k₂ m₁ k₁ : ℕ} {S₃ S₂ S₁ : Finset ℕ}
    {P Q : DAOperations m₃ k₃ S₃ m₂ k₂ S₂} {e : P.Gen ≃ Q.Gen} (he : IsRelabelling P Q e)
    (A : DAOperations m₂ k₂ S₂ m₁ k₁ S₁) :
    ∃ e' : (P.box A).Gen ≃ (Q.box A).Gen, IsRelabelling (P.box A) (Q.box A) e' ∧
      ∀ p, (e' p).1 = (e p.1.1, p.1.2) := by
  refine ⟨{
    toFun := fun p => ⟨(e p.1.1, p.1.2), (he.right _).trans p.2⟩
    invFun := fun p => ⟨(e.symm p.1.1, p.1.2), by
      have := he.right (e.symm p.1.1)
      rw [e.apply_symm_apply] at this
      exact this.symm.trans p.2⟩
    left_inv := fun p => Subtype.ext (Prod.ext (e.symm_apply_apply _) rfl)
    right_inv := fun p => Subtype.ext (Prod.ext (e.apply_symm_apply _) rfl) },
    ⟨fun p => he.left _, fun _ => rfl, fun p => congrArg (· + A.maslov p.1.2) (he.maslov _),
      fun p => congrArg (· + A.alexander p.1.2) (he.alexander _), fun p as q => ?_⟩, fun _ => rfl⟩
  exact finsum_congr fun bs => congrArg _ (he.op p.1.1 bs q.1.1)

/-- A box with a fixed inner bimodule keeps renamings. -/
theorem IsRelabelledTo.box_outer {m₃ k₃ m₂ k₂ m₁ k₁ : ℕ} {S₃ S₂ S₁ : Finset ℕ}
    {P Q : DAOperations m₃ k₃ S₃ m₂ k₂ S₂} (h : P.IsRelabelledTo Q)
    (A : DAOperations m₂ k₂ S₂ m₁ k₁ S₁) : (P.box A).IsRelabelledTo (Q.box A) :=
  let ⟨_, he⟩ := h
  let ⟨e, he, _⟩ := he.box_outer A
  ⟨e, he⟩

/-- When only the arc from `a` to `b` turns back and the pairing does not join its ends, every
chain leaves. -/
theorem exists_chain_of_turn {W : ℕ ⊕ ℕ → ℕ ⊕ ℕ} {a b : ℕ}
    (hA : IsOrientedMatching m S 0 ∅ (Sum.map f id)) (ha : a ∈ Finset.Icc 1 m)
    (hb : b ∈ Finset.Icc 1 m) (hout : ∀ s, s ≠ a → s ≠ b → ∃ u, W (Sum.inr s) = Sum.inl u)
    (hWa : W (Sum.inr a) = Sum.inr b) (hWb : W (Sum.inr b) = Sum.inr a) (hf : f a ≠ b) (s : ℕ) :
    ∃ u, Chain W f (W (Sum.inr s)) u := by
  obtain ⟨-, -, a3, -⟩ := pairing_spec hA ha
  obtain ⟨-, b2, b3, -⟩ := pairing_spec hA hb
  have hf' : f b ≠ a := fun e => hf ((congrArg f e).symm.trans b2)
  by_cases h : s ≠ a ∧ s ≠ b
  · obtain ⟨u, hu⟩ := hout s h.1 h.2
    exact ⟨u, hu ▸ .out u⟩
  simp only [not_and_or, not_not] at h
  rcases h with rfl | rfl
  · obtain ⟨u, hu⟩ := hout _ hf' b3
    exact ⟨u, hWa ▸ .turn b u (hu ▸ .out u)⟩
  · obtain ⟨u, hu⟩ := hout _ a3 hf
    exact ⟨u, hWb ▸ .turn a u (hu ▸ .out u)⟩

/-- The chains through a crossing realise its pairing. -/
theorem chain_crossing (i t : ℕ) :
    Chain (crossingArcs i) f (crossingArcs i (Sum.inl t)) (crossingPairing i f t) :=
  .turn _ _ (.out _)

/-- The chains through a minimum realise its pairing. -/
theorem chain_minimum {c : ℕ} (hc : 1 ≤ c) (hcm : c + 1 ≤ m)
    (hA : IsOrientedMatching m S 0 ∅ (Sum.map f id)) (hf : f c ≠ c + 1) (t : ℕ) :
    Chain (minimumArcs c) f (minimumArcs c (Sum.inl t)) (minimumPairing c f t) := by
  obtain ⟨-, -, a3, -⟩ := pairing_spec hA (Finset.mem_Icc.2 ⟨hc, (by omega : c ≤ m)⟩)
  obtain ⟨-, b2, b3, -⟩ := pairing_spec hA (Finset.mem_Icc.2 ⟨(by omega : 1 ≤ c + 1), hcm⟩)
  have hf' : f (c + 1) ≠ c := fun e => hf ((congrArg f e).symm.trans b2)
  have hout : ∀ r, r ≠ c → r ≠ c + 1 →
      Chain (minimumArcs c) f (minimumArcs c (Sum.inr r)) (dropEnds c r) := fun r h h' => by
    simp only [minimumArcs, Sum.elim_inr, h, h', if_false, dropEnds]
    exact .out _
  refine .turn (shiftUp c t) _ ?_
  unfold minimumPairing
  split_ifs with h h'
  · rw [h]
    simpa [minimumArcs] using Chain.turn _ _ (hout _ hf' b3)
  · rw [h']
    simpa [minimumArcs] using Chain.turn _ _ (hout _ a3 hf)
  · exact hout _ h h'

end DAOperations

/-- The stack of a minimum and two crossings over a type D structure may be bracketed piece by
piece. -/
theorem stack_box_assoc {p : ℕ} (hp : 1 ≤ p) (hm : p + 1 + 1 ≤ m)
    {M : DAOperations (m - 2) (k - 1) (minimumPoints (p + 1) S) m k (innerPoints p S)}
    (hM : M.IsDABimodule) (hMA : M.IsGradedBy (minimumArcs p))
    {A : DAOperations m k S 0 0 ∅} (hA : A.IsDABimodule) (hAf : A.IsGradedBy (Sum.map f id))
    (hf : f (p + 1) ≠ p + 1 + 1) :
    IsEquivalentD (minimumPairing (p + 1) f) ((stack M).box A)
      (M.box ((positiveCrossing m k (betweenPoints p S) (p + 1)).box
        ((positiveCrossing m k S p).box A))) := by
  have hr : ∀ i, RunsThrough m m (crossingArcs i) := fun i =>
    ⟨fun t _ => ⟨_, rfl⟩, fun t _ => ⟨_, rfl⟩⟩
  have hP₁ : (positiveCrossing m k (betweenPoints p S) (p + 1)).IsDABimodule :=
    positiveCrossing_isDABimodule
  have hP₂ : (positiveCrossing m k S p).IsDABimodule := positiveCrossing_isDABimodule
  have hW₁ := positiveCrossing_isGradedBy (k := k) (S := betweenPoints p S) (i := p + 1)
    (m := m) (by omega) hm
  have hW₂ := positiveCrossing_isGradedBy (k := k) (S := S) (i := p) (m := m) hp (by omega)
  have hs₁ := settled_of_through (X := M) hP₁ hW₁ (hr (p + 1))
  have hM₁ := hs₁.isDABimodule_box hM hP₁
  have hM₁W := isGradedBy_box_of_through hMA hW₁ (hr (p + 1)) hM₁
  obtain ⟨hX, hXW⟩ :=
    stack_isGradedBy hp hm (fun _ _ _ _ => positiveCrossing_isDABimodule) hM hMA
  obtain ⟨-, hA₂, hA₂f⟩ := positiveCrossing_box hp (by omega) hP₂ hA hAf
  obtain ⟨-, hA₁, hA₁f⟩ := positiveCrossing_box (i := p + 1) (by omega) hm hP₁ hA₂ hA₂f
  have hf₂ : crossingPairing p f p ≠ p + 1 + 1 := fun e => hf <| by
    rw [crossingPairing, Equiv.swap_apply_left, Equiv.swap_apply_def] at e
    split_ifs at e <;> omega
  have hf₁ : crossingPairing (p + 1) (crossingPairing p f) p ≠ p + 1 := fun e => hf₂ <| by
    rw [crossingPairing.eq_def (p + 1), show Equiv.swap (p + 1) (p + 1 + 1) p = p from
      Equiv.swap_apply_of_ne_of_ne (by omega) (by omega), Equiv.swap_apply_def] at e
    split_ifs at e <;> omega
  have hI : ∀ t, 1 ≤ t → t ≤ m → t ∈ Finset.Icc 1 m := fun t h h' => Finset.mem_Icc.2 ⟨h, h'⟩
  have hch : ∀ s, ∃ u, Chain (minimumArcs (p + 1)) f (minimumArcs (p + 1) (Sum.inr s)) u :=
    exists_chain_of_turn hAf.1 (hI (p + 1) (by omega) (by omega))
      (hI (p + 1 + 1) (by omega) hm) (fun s h h' => by simp [minimumArcs, h, h'])
      (by simp [minimumArcs]) (by simp [minimumArcs]) hf
  have hch₂ : ∀ s, ∃ u, Chain (throughArcs (minimumArcs p) (crossingArcs (p + 1)))
      (crossingPairing p f)
      (throughArcs (minimumArcs p) (crossingArcs (p + 1)) (Sum.inr s)) u :=
    exists_chain_of_turn hA₂f.1 (hI p hp (by omega)) (hI (p + 1 + 1) (by omega) hm)
      (fun s h h' => by
        simp only [throughArcs, pushPoint, pullPoint, minimumArcs, crossingArcs, Sum.elim_inr,
          Function.comp_apply, Sum.elim_inl, id, Equiv.swap_apply_def]
        split_ifs <;> first | omega | exact ⟨_, rfl⟩)
      (by
        simp only [throughArcs, pushPoint, pullPoint, minimumArcs, crossingArcs, Sum.elim_inr,
          Function.comp_apply, Sum.elim_inl, id, Equiv.swap_apply_def]
        grind)
      (by
        simp only [throughArcs, pushPoint, pullPoint, minimumArcs, crossingArcs, Sum.elim_inr,
          Function.comp_apply, Sum.elim_inl, id, Equiv.swap_apply_def]
        grind) hf₂
  have hch₁ : ∀ s, ∃ u, Chain (minimumArcs p) (crossingPairing (p + 1) (crossingPairing p f))
      (minimumArcs p (Sum.inr s)) u :=
    exists_chain_of_turn hA₁f.1 (hI p hp (by omega)) (hI (p + 1) (by omega) (by omega))
      (fun s h h' => by simp [minimumArcs, h, h'])
      (by simp [minimumArcs]) (by simp [minimumArcs]) hf₁
  have e₂ := box_assoc_of_chains hM₁ hM₁W hP₂ hW₂ hA hAf (by omega) hA₂f.1
    (fun t _ => chain_crossing p t) (fun s _ => ⟨_, .out _⟩) (fun s _ => hch₂ s)
    (settled_of_through hP₂ hW₂ (hr p)) (settled_of_chains hXW hA hAf fun s _ => hch s)
  have e₁ := box_assoc_of_chains hM hMA hP₁ hW₁ hA₂ hA₂f (by omega) hA₁f.1
    (fun t _ => chain_crossing (p + 1) t) (fun s _ => ⟨_, .out _⟩) (fun s _ => hch₁ s)
    hs₁ (settled_of_chains hM₁W hA₂ hA₂f fun s _ => hch₂ s)
  exact .trans _ _ _ (.rel _ _ (Or.inr e₂)) (.rel _ _ (Or.inr e₁))

/-- A product below a minimum with its upward points written in another way. -/
theorem equivalentAlong_minimum {n k c : ℕ} {S T : Finset ℕ} (hT : minimumPoints c S = T)
    {B : DAOperations n k S 0 0 ∅} {R : DAOperations (n - 2) (k - 1) T 0 0 ∅}
    (h : IsEquivalentD f R ((reducedMinimumOver n k T c S).box B))
    (cL : ((reducedMinimumOver n k (minimumPoints c S) c S).box B).Gen → List Corner)
    (cR : R.Gen → List Corner) (dL dR : Prop) {lL : ∀ a b, (cL a).length = (cL b).length}
    {tL : IsIteratedProduct ((reducedMinimumOver n k (minimumPoints c S) c S).box B) cL dL}
    {lR : ∀ a b, (cR a).length = (cR b).length} {tR : IsIteratedProduct R cR dR} :
    PartialProduct.EquivalentAlong f
      ⟨_, _, _, (reducedMinimumOver n k (minimumPoints c S) c S).box B, cL, dL, lL, tL⟩
      ⟨_, _, _, R, cR, dR, lR, tR⟩ := by
  subst hT
  exact .symm (.mk _ _ _ _ _ _ h)

/-- A minimum with two crossings above it and the minimum one place to the right give equivalent
products below every partial product. -/
theorem isInvariantMove_step (c : ℕ) (hc : 1 ≤ c) :
    IsInvariantMove [Piece.crossing true c, Piece.crossing true (c + 1), Piece.cup c]
      [Piece.cup (c + 1)] := by
  intro l m A f hA hx hy hfx hfy
  obtain ⟨n, k, S, X, corners, dfd⟩ := A
  obtain ⟨-, hn, hS, -, hX, hAf⟩ := hA
  dsimp only at hn hS hX hAf
  subst hn hS
  simp only [lineAfter_cons, lineAfter_nil, Option.bind_eq_some_iff, Option.some.injEq,
    exists_eq_right] at hy
  obtain ⟨-, -, hcl, -, -, -⟩ := Piece.nextLine_spec hy
  obtain ⟨-, hone⟩ := minimumPoints_of_nextLine hy
  simp only [Elementary.ends] at hcl
  have hf : f (c + 1) ≠ c + 1 + 1 := hfy.1 rfl
  have hm : c + 1 + 1 ≤ l.length := by omega
  have hS := upwardPoints_subset l
  have hcross : ∀ (T : Finset ℕ) (i : ℕ), 1 ≤ i → i + 1 ≤ l.length →
      (positiveCrossing l.length k T i).IsDABimodule :=
    fun _ _ _ _ => positiveCrossing_isDABimodule
  obtain ⟨Y, hY, hE⟩ := exists_minimum_succ_equivalent (k := k) hcross hS hc hm hone
  have hM := minimum_isDABimodule (k := k) hcross hc (by omega) (innerPoints_subset hS hc hm)
    (innerPoints_legs hone)
  have hMA := minimum_isGradedBy (k := k) hcross hc (by omega) (innerPoints_subset hS hc hm)
    (innerPoints_legs hone)
  rw [minimumPoints_innerPoints] at hM hMA
  have hmatch := minimumPairing_isOrientedMatching (c := c + 1) (by omega) hm
    (stack_isGradedBy hc hm hcross hM hMA).2.1 hAf.1 hf
  have hbox : (Y.box X).IsEquivalentAlong (Sum.map (minimumPairing (c + 1) f) id)
      ((stack (reducedMinimumOver l.length k (minimumPoints (c + 1) (upwardPoints l)) c
        (innerPoints c (upwardPoints l)))).box X) :=
    hE.box_chains hX hAf (by omega) hmatch
      (fun t _ => chain_minimum (by omega) hm hAf.1 hf t) fun s _ =>
      exists_chain_of_turn hAf.1 (a := c + 1) (b := c + 1 + 1)
        (Finset.mem_Icc.2 ⟨by omega, by omega⟩) (Finset.mem_Icc.2 ⟨by omega, hm⟩)
        (fun s h h' => by simp [minimumArcs, h, h'])
        (by simp [minimumArcs]) (by simp [minimumArcs]) hf s
  have key : IsEquivalentD (minimumPairing (c + 1) f)
      ((reducedMinimumOver l.length k (minimumPoints (c + 1) (upwardPoints l)) (c + 1)
        (upwardPoints l)).box X) _ :=
    .trans _ _ _ (.rel _ _ (Or.inr (hY.box_outer X)))
      (.trans _ _ _ (.rel _ _ (Or.inl hbox)) (stack_box_assoc hc hm hM hMA hX hAf hf))
  refine PartialProduct.EquivalentAlong.congr (f := minimumPairing (c + 1) f) ?_ ?_
  · simp only [List.foldl_cons, List.foldl_nil, PartialProduct.addPiece_crossing hc true,
      PartialProduct.addPiece_crossing (show 1 ≤ c + 1 by omega) true, Piece.cup,
      PartialProduct.addPiece_min hc, PartialProduct.addPiece_min (show 1 ≤ c + 1 by omega),
      PartialProduct.addPositive, PartialProduct.addMinimum, PartialProduct.addCrossing,
      PartialProduct.addTurn, cond_true]
    exact equivalentAlong_minimum (minimumPoints_innerPoints c) key _ _ _ _
  · intro t _
    obtain ⟨-, -, ha, -⟩ := pairing_spec hAf.1 (t := c + 1) (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
    obtain ⟨-, hb', hb, -⟩ :=
      pairing_spec hAf.1 (t := c + 1 + 1) (Finset.mem_Icc.2 ⟨by omega, hm⟩)
    have hf' : f (c + 1 + 1) ≠ c + 1 := fun e => hf ((congrArg f e).symm.trans hb')
    have hshift : Equiv.swap c (c + 1) (Equiv.swap (c + 1) (c + 1 + 1) (shiftUp c t)) =
        shiftUp (c + 1) t := by
      simp only [shiftUp, Equiv.swap_apply_def]
      split_ifs <;> omega
    have hdrop : ∀ b, b ≠ c + 1 → b ≠ c + 1 + 1 →
        dropEnds c (Equiv.swap (c + 1) (c + 1 + 1) (Equiv.swap c (c + 1) b)) =
          dropEnds (c + 1) b := fun b h h' => by
      simp only [dropEnds, Equiv.swap_apply_def]
      split_ifs <;> omega
    have hσ : ∀ b, (Equiv.swap (c + 1) (c + 1 + 1) (Equiv.swap c (c + 1) b) = c ↔ b = c + 1) ∧
        (Equiv.swap (c + 1) (c + 1 + 1) (Equiv.swap c (c + 1) b) = c + 1 ↔ b = c + 1 + 1) :=
      fun b => by
        simp only [Equiv.swap_apply_def]
        constructor <;> split_ifs <;> omega
    have h₁ : Equiv.swap c (c + 1) (Equiv.swap (c + 1) (c + 1 + 1) c) = c + 1 := by
      rw [Equiv.swap_apply_of_ne_of_ne (a := c + 1) (by omega) (by omega), Equiv.swap_apply_left]
    have h₂ : Equiv.swap c (c + 1) (Equiv.swap (c + 1) (c + 1 + 1) (c + 1)) = c + 1 + 1 := by
      rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
    simp only [pairingBelow_cons, pairingBelow_nil, Piece.pairingBelow, Piece.crossing, Piece.cup,
      ↓reduceIte]
    simp only [minimumPairing, crossingPairing, hshift, (hσ _).1, (hσ _).2, h₁, h₂]
    split_ifs with h h'
    · exact (hdrop _ hf' hb).symm
    · exact (hdrop _ ha hf).symm
    · exact (hdrop _ h h').symm

end BorderedKnot
