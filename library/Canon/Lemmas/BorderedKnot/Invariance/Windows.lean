/-
Windows of pieces as bimodules below a product of rows.
-/
import Canon.Lemmas.BorderedKnot.BoxAdapted
import Canon.Lemmas.BorderedKnot.Invariance.AssociativityChains
import Canon.Lemmas.BorderedKnot.Invariance.CrossingWord
import Canon.Lemmas.BorderedKnot.Invariance.Rows
import Canon.Lemmas.BorderedKnot.Invariance.WordAssembly

/-!
# Windows of pieces

A bimodule carries a pairing of the line above it to a pairing of the line below it when it is
graded by arcs whose chains realise the new pairing and leave nothing closed.  Two bimodules that
carry pairings one after the other act as their box product, so equivalent windows act
equivalently below every graded type D structure.

This file contains lemmas and auxiliary definitions for them only.

## Main definitions

* `BorderedKnot.DAOperations.Carries`: a bimodule carries a pairing to another one.
* `BorderedKnot.IsWindow`: a bimodule is the window of a word of pieces.

## Main results

* `BorderedKnot.DAOperations.Carries.assoc`: two bimodules act as their product.
* `BorderedKnot.DAOperations.Carries.box_through`: arcs that run through compose.
* `BorderedKnot.DAOperations.Carries.isEquivalentD`: equivalent windows act equivalently.
* `BorderedKnot.IsWindow.append`: a window with one more piece.
* `BorderedKnot.isInvariantMove_of_windows`: equivalent windows give an invariant move.
-/

namespace BorderedKnot

open SliceAlgebra DAOperations Diagram

attribute [local instance] Classical.propDecidable

namespace DAOperations

variable {m₄ k₄ m₃ k₃ m₂ k₂ : ℕ} {S₄ S₃ S₂ : Finset ℕ}
variable {W WX WT : ℕ ⊕ ℕ → ℕ ⊕ ℕ} {f f₁ g : ℕ → ℕ}

/-- A bimodule graded by arcs `W` whose chains with the pairs `f` above it realise the pairing
`g` below it and all leave below it. -/
structure Carries (X : DAOperations m₃ k₃ S₃ m₂ k₂ S₂) (W : ℕ ⊕ ℕ → ℕ ⊕ ℕ) (f g : ℕ → ℕ) :
    Prop where
  bimodule : X.IsDABimodule
  adapted : X.IsGradedBy W
  points : 1 ≤ m₃
  matching : IsOrientedMatching m₃ S₃ 0 ∅ (Sum.map g id)
  out : ∀ t ∈ Finset.Icc 1 m₃, Chain W f (W (Sum.inl t)) (g t)
  leave : ∀ s ∈ S₂ ∩ Finset.Icc 1 m₂, ∃ u, Chain W f (W (Sum.inr s)) u

namespace Carries

variable {X Y : DAOperations m₃ k₃ S₃ m₂ k₂ S₂} {A : DAOperations m₂ k₂ S₂ 0 0 ∅}

/-- Whatever else is graded by the same arcs carries the same pairings. -/
theorem of_adapted (h : X.Carries W f g) (hY : Y.IsDABimodule) (hYW : Y.IsGradedBy W) :
    Y.Carries W f g :=
  ⟨hY, hYW, h.points, h.matching, h.out, h.leave⟩

/-- The product with a type D structure above it is defined. -/
theorem settled (h : X.Carries W f g) (hA : A.IsDABimodule) (hAf : A.IsGradedBy (Sum.map f id)) :
    Settled X A :=
  settled_of_chains h.adapted hA hAf h.leave

/-- The product is a type D structure graded by the carried pairing. -/
theorem box (h : X.Carries W f g) (hA : A.IsDABimodule) (hAf : A.IsGradedBy (Sum.map f id)) :
    (X.box A).IsDABimodule ∧ (X.box A).IsGradedBy (Sum.map g id) :=
  have hB := (h.settled hA hAf).isDABimodule_box h.bimodule hA
  ⟨hB, isGradedBy_box_of_chains h.adapted hAf h.points h.matching h.out hB⟩

/-- Equivalent windows act equivalently. -/
theorem isEquivalentD (h : X.Carries W f g) (hXY : X.IsEquivalentAlong W Y)
    (hA : A.IsDABimodule) (hAf : A.IsGradedBy (Sum.map f id)) :
    IsEquivalentD g (X.box A) (Y.box A) :=
  Relation.EqvGen.rel _ _ (Or.inl (hXY.box_chains hA hAf h.points h.matching h.out h.leave))

/-- Two bimodules one below the other act as their box product. -/
theorem assoc {X : DAOperations m₄ k₄ S₄ m₃ k₃ S₃} {T : DAOperations m₃ k₃ S₃ m₂ k₂ S₂}
    {g : ℕ → ℕ} (hX : X.Carries WX f₁ g) (hT : T.Carries WT f f₁)
    (hXT : (X.box T).Carries W f g) (hs : Settled X T)
    (hA : A.IsDABimodule) (hAf : A.IsGradedBy (Sum.map f id)) :
    IsEquivalentD g ((X.box T).box A) (X.box (T.box A)) :=
  Relation.EqvGen.rel _ _ (Or.inr (box_assoc_of_chains hX.bimodule hX.adapted hT.bimodule
    hT.adapted hA hAf hT.points hT.matching hT.out hT.leave hX.leave hs (hXT.settled hA hAf)))

/-- A bimodule below a product of bimodules: what carries pairings takes equivalent type D
structures to equivalent ones. -/
theorem box_inner {f : ℕ → ℕ} {P Q : DAOperations m₂ k₂ S₂ 0 0 ∅} (h : X.Carries W f g)
    (hPQ : IsEquivalentD f P Q) : IsEquivalentD g (X.box P) (X.box Q) :=
  hPQ.box_inner h.bimodule fun _ hT hTW => h.box hT hTW

/-- Below arcs that run through, chains are moved along them. -/
theorem chain_through {T : DAOperations m₂ k₂ S₂ m₃ k₃ S₃} (hT : T.Carries WT f f₁)
    (hr : RunsThrough m₂ m₃ WT) (hf : IsOrientedMatching m₃ S₃ 0 ∅ (Sum.map f id))
    (hWX : IsOrientedMatching m₄ S₄ m₂ S₂ WX)
    {p : ℕ ⊕ ℕ} {u : ℕ} (hc : Chain WX f₁ p u) (hp : p ∈ boundaryPoints m₄ m₂) :
    Chain (throughArcs WX WT) f (pushPoint WT p) u := by
  induction hc with
  | out u => exact Chain.out u
  | turn r u hc ih =>
    have hrm := Finset.inr_mem_disjSum.1 hp
    obtain ⟨hm, -, -, -⟩ := hT.adapted
    obtain ⟨s, hs⟩ := hr.1 r hrm
    have hsm := (hm _ (Finset.inl_mem_disjSum.2 hrm)).1
    rw [hs] at hsm
    obtain ⟨t, ht⟩ := hr.2 _ (pairing_spec hf (Finset.inr_mem_disjSum.1 hsm)).1
    obtain rfl : t = f₁ r := by
      have e := hT.out r hrm
      rw [hs] at e
      cases e with
      | turn _ _ e =>
        rw [ht] at e
        cases e
        rfl
    show Chain (throughArcs WX WT) f (WT (Sum.inl r)) u
    rw [hs]
    refine Chain.turn s u ?_
    have hpull : pullPoint WT (Sum.inr (f s)) = Sum.inr (f₁ r) := by simp [pullPoint, ht]
    simp only [throughArcs, Function.comp_apply, hpull]
    exact ih (hWX _ (Finset.inr_mem_disjSum.2 (pairing_spec hT.matching hrm).1)).1

/-- A product with an inner bimodule whose arcs run through carries the composite pairings. -/
theorem box_through {X : DAOperations m₄ k₄ S₄ m₂ k₂ S₂} {T : DAOperations m₂ k₂ S₂ m₃ k₃ S₃}
    {g : ℕ → ℕ} (hX : X.Carries WX f₁ g) (hT : T.Carries WT f f₁)
    (hr : RunsThrough m₂ m₃ WT) (hf : IsOrientedMatching m₃ S₃ 0 ∅ (Sum.map f id)) :
    (X.box T).Carries (throughArcs WX WT) f g := by
  have hB := (settled_of_through hT.bimodule hT.adapted hr).isDABimodule_box hX.bimodule
    hT.bimodule
  obtain ⟨hWX, -⟩ := hX.adapted
  obtain ⟨hWT, -⟩ := hT.adapted
  refine ⟨hB, isGradedBy_box_of_through hX.adapted hT.adapted hr hB, hX.points, hX.matching,
    fun t ht => ?_, fun s hs => ?_⟩
  · exact chain_through hT hr hf hWX (hX.out t ht) (hWX _ (Finset.inl_mem_disjSum.2 ht)).1
  · obtain ⟨hsS, hs⟩ := Finset.mem_inter.1 hs
    obtain ⟨t, ht⟩ := hr.2 s hs
    obtain ⟨hm, -, -, hor⟩ := hWT _ (Finset.inr_mem_disjSum.2 hs)
    rw [ht] at hm hor
    have htS : t ∈ S₂ := by simpa [IsUpward, hsS] using hor
    obtain ⟨u, hu⟩ := hX.leave t (Finset.mem_inter.2 ⟨htS, Finset.inl_mem_disjSum.1 hm⟩)
    refine ⟨u, ?_⟩
    have := chain_through hT hr hf hWX hu
      (hWX _ (Finset.inr_mem_disjSum.2 (Finset.inl_mem_disjSum.1 hm))).1
    simpa [throughArcs, pullPoint, ht] using this

end Carries

variable {m k c : ℕ} {S T : Finset ℕ} {f : ℕ → ℕ}

/-- A bimodule with the arcs of a crossing carries pairings through the crossing. -/
theorem carries_crossingArcs {X : DAOperations m k T m k S} (hX : X.IsDABimodule)
    (hXW : X.IsGradedBy (crossingArcs c)) (hm : 1 ≤ m)
    (hf : IsOrientedMatching m S 0 ∅ (Sum.map f id)) :
    X.Carries (crossingArcs c) f (crossingPairing c f) where
  bimodule := hX
  adapted := hXW
  points := hm
  matching := crossingPairing_isOrientedMatching hXW.1 hf
  out _ _ := Chain.turn _ _ (Chain.out _)
  leave _ _ := ⟨_, Chain.out _⟩

/-- A bimodule with the arcs of a maximum carries pairings through the maximum. -/
theorem carries_maximumArcs {X : DAOperations (m + 2) k₂ T m k S} (hX : X.IsDABimodule)
    (hXW : X.IsGradedBy (maximumArcs c)) (hc : 1 ≤ c) (hcm : c ≤ m + 1)
    (hf : IsOrientedMatching m S 0 ∅ (Sum.map f id)) :
    X.Carries (maximumArcs c) f (maximumPairing c f) where
  bimodule := hX
  adapted := hXW
  points := by omega
  matching := maximumPairing_isOrientedMatching hc hcm hXW.1 hf
  out t _ := by
    by_cases h1 : t = c
    · subst h1
      simpa [maximumArcs, maximumPairing] using Chain.out (W := maximumArcs t) (f := f) (t + 1)
    by_cases h2 : t = c + 1
    · subst h2
      simpa [maximumArcs, maximumPairing] using Chain.out (W := maximumArcs c) (f := f) c
    simp only [maximumArcs, maximumPairing, Sum.elim_inl, h1, h2, if_false]
    exact Chain.turn _ _ (Chain.out _)
  leave _ _ := ⟨_, Chain.out _⟩

/-- A bimodule with the arcs of a minimum carries pairings that do not join its two ends through
the minimum. -/
theorem carries_minimumArcs {X : DAOperations (m - 2) k₂ T m k S} (hX : X.IsDABimodule)
    (hXW : X.IsGradedBy (minimumArcs c)) (hc : 1 ≤ c) (hcm : c + 1 ≤ m)
    (hf : IsOrientedMatching m S 0 ∅ (Sum.map f id)) (hfc : f c ≠ c + 1) :
    X.Carries (minimumArcs c) f (minimumPairing c f) := by
  obtain ⟨a1, -, a3, -⟩ := pairing_spec hf (Finset.mem_Icc.2 ⟨hc, (by omega : c ≤ m)⟩)
  obtain ⟨-, b2, b3, -⟩ := pairing_spec hf (Finset.mem_Icc.2 ⟨(by omega : 1 ≤ c + 1), hcm⟩)
  have hf' : f (c + 1) ≠ c := fun e => hfc ((congrArg f e).symm.trans b2)
  have hout : ∀ r, r ≠ c → r ≠ c + 1 →
      Chain (minimumArcs c) f (minimumArcs c (Sum.inr r)) (dropEnds c r) := fun r h h' => by
    simp only [minimumArcs, Sum.elim_inr, h, h', if_false]
    exact Chain.out _
  have hend : Chain (minimumArcs c) f (minimumArcs c (Sum.inr c)) (dropEnds c (f (c + 1))) ∧
      Chain (minimumArcs c) f (minimumArcs c (Sum.inr (c + 1))) (dropEnds c (f c)) := by
    constructor
    · simpa [minimumArcs] using Chain.turn _ _ (hout _ hf' b3)
    · simpa [minimumArcs] using Chain.turn _ _ (hout _ a3 hfc)
  have hm : 1 ≤ m - 2 := by
    have := Finset.mem_Icc.1 a1
    omega
  refine ⟨hX, hXW, hm, minimumPairing_isOrientedMatching hc hcm hXW.1 hf hfc,
    fun t ht => ?_, fun s _ => ?_⟩
  · show Chain (minimumArcs c) f (Sum.inr (shiftUp c t)) (minimumPairing c f t)
    refine Chain.turn _ _ ?_
    by_cases h1 : f (shiftUp c t) = c
    · rw [minimumPairing, if_pos h1, h1]
      exact hend.1
    by_cases h2 : f (shiftUp c t) = c + 1
    · rw [minimumPairing, if_neg h1, if_pos h2, h2]
      exact hend.2
    rw [minimumPairing, if_neg h1, if_neg h2]
    exact hout _ h1 h2
  · by_cases h1 : s = c
    · exact ⟨dropEnds c (f (c + 1)), by rw [h1]; exact hend.1⟩
    by_cases h2 : s = c + 1
    · exact ⟨dropEnds c (f c), by rw [h2]; exact hend.2⟩
    exact ⟨_, hout _ h1 h2⟩

/-- A bimodule with another name for its upward points below. -/
abbrev retarget {S₂' : Finset ℕ} (X : DAOperations m₃ k₃ S₃ m₂ k₂ S₂) (h : S₃ = S₂') :
    DAOperations m₃ k₃ S₂' m₂ k₂ S₂ :=
  h ▸ X

/-- The straight bimodule carries every pairing to itself. -/
theorem carries_straight (hm : 1 ≤ m) (hf : IsOrientedMatching m S 0 ∅ (Sum.map f id)) :
    (straight m k S).Carries Sum.swap f f where
  bimodule := straight_isDABimodule
  adapted := straight_isGradedBy
  points := hm
  matching := hf
  out _ _ := Chain.turn _ _ (Chain.out _)
  leave _ _ := ⟨_, Chain.out _⟩

end DAOperations

variable {m k m₂ k₂ c : ℕ} {S S₂ : Finset ℕ} {W : ℕ ⊕ ℕ → ℕ ⊕ ℕ} {f : ℕ → ℕ}
variable {w : List Piece} {T : DAOperations m₂ k₂ S₂ m k S}

/-- The word `w` is the window of the bimodule `T` with arcs `W` below lines paired by `f`: the
bimodule carries `f` to the pairing below the word and has the same products, which are type D
structures graded by that pairing. -/
structure IsWindow (w : List Piece) (f : ℕ → ℕ) (T : DAOperations m₂ k₂ S₂ m k S)
    (W : ℕ ⊕ ℕ → ℕ ⊕ ℕ) : Prop where
  carries : T.Carries W f (pairingBelow w f)
  acts : ∀ (X : DAOperations m k S 0 0 ∅) (cX : X.Gen → List Corner) (d : Prop)
    (hl : ∀ g g', (cX g).length = (cX g').length) (ht : IsIteratedProduct X cX d),
    X.IsDABimodule → X.IsGradedBy (Sum.map f id) →
      PartialProduct.EquivalentTo (pairingBelow w f)
          (w.foldl PartialProduct.addPiece ⟨m, k, S, X, cX, d, hl, ht⟩) (T.box X) ∧
        (w.foldl PartialProduct.addPiece ⟨m, k, S, X, cX, d, hl, ht⟩).module.IsDABimodule ∧
        (w.foldl PartialProduct.addPiece ⟨m, k, S, X, cX, d, hl, ht⟩).module.IsGradedBy
          (Sum.map (pairingBelow w f) id)

/-- No pieces are the window of the straight bimodule. -/
theorem isWindow_nil (hm : 1 ≤ m) (hf : IsOrientedMatching m S 0 ∅ (Sum.map f id)) :
    IsWindow [] f (straight m k S) Sum.swap :=
  ⟨carries_straight hm hf, fun X cX d hl ht hX hXf => ⟨.mk X _ cX d
    (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inr (straight_box hX)))), hX, hXf⟩⟩

/-- A crossing is the window of its bimodule. -/
theorem isWindow_crossing (positive : Bool) (hc : 1 ≤ c) (hcm : c + 1 ≤ m)
    (hf : IsOrientedMatching m S 0 ∅ (Sum.map f id)) :
    IsWindow [Piece.crossing positive c] f (crossingOf positive m k S c) (crossingArcs c) := by
  have hC : (crossingOf positive m k S c).Carries (crossingArcs c) f
      (pairingBelow [Piece.crossing positive c] f) := by
    cases positive
    · exact carries_crossingArcs negativeCrossing_isDABimodule
        (negativeCrossing_isGradedBy hc hcm) (by omega) hf
    · exact carries_crossingArcs positiveCrossing_isDABimodule
        (positiveCrossing_isGradedBy hc hcm) (by omega) hf
  refine ⟨hC, fun X cX d hl ht hX hXf => ?_⟩
  rw [List.foldl_cons, List.foldl_nil, PartialProduct.addPiece_crossing hc]
  cases positive <;> exact ⟨.mk _ _ _ _ (Relation.EqvGen.refl _), hC.box hX hXf⟩

/-- A maximum is the window of its bimodule. -/
theorem isWindow_max (u : Bool) (hS : S ⊆ Finset.Icc 1 m) (hc : 1 ≤ c) (hcm : c ≤ m + 1)
    (hf : IsOrientedMatching m S 0 ∅ (Sum.map f id)) :
    IsWindow [(.max, c, u)] f (maximum m k S c u) (maximumArcs c) := by
  have hC : (maximum m k S c u).Carries (maximumArcs c) f (pairingBelow [(.max, c, u)] f) :=
    carries_maximumArcs (maximum_isDABimodule hS hc hcm) (maximum_isGradedBy hS hc hcm) hc hcm hf
  refine ⟨hC, fun X cX d hl ht hX hXf => ?_⟩
  rw [List.foldl_cons, List.foldl_nil, PartialProduct.addPiece_max hc]
  exact ⟨.mk _ _ _ _ (Relation.EqvGen.refl _), hC.box hX hXf⟩

/-- A minimum that closes no circle is the window of its bimodule. -/
theorem isWindow_min (u : Bool) (hS : S ⊆ Finset.Icc 1 m) (hc : 1 ≤ c) (hcm : c + 1 ≤ m)
    (hone : c ∈ S ↔ c + 1 ∉ S) (hf : IsOrientedMatching m S 0 ∅ (Sum.map f id))
    (hfc : f c ≠ c + 1) :
    IsWindow [(.min, c, u)] f (reducedMinimumOver m k (minimumPoints c S) c S) (minimumArcs c) := by
  have hcross : ∀ (T : Finset ℕ) (i : ℕ), 1 ≤ i → i + 1 ≤ m →
      (positiveCrossing m k T i).IsDABimodule := fun _ _ _ _ => positiveCrossing_isDABimodule
  have hC : (reducedMinimumOver m k (minimumPoints c S) c S).Carries (minimumArcs c) f
      (pairingBelow [(.min, c, u)] f) :=
    carries_minimumArcs (minimum_isDABimodule hcross hc hcm hS hone)
      (minimum_isGradedBy hcross hc hcm hS hone) hc hcm hf hfc
  refine ⟨hC, fun X cX d hl ht hX hXf => ?_⟩
  rw [List.foldl_cons, List.foldl_nil, PartialProduct.addPiece_min hc]
  exact ⟨.mk _ _ _ _ (Relation.EqvGen.refl _), hC.box hX hXf⟩

namespace IsWindow

variable {m₃ k₃ : ℕ} {S₃ : Finset ℕ} {x : Piece} {X : DAOperations m₃ k₃ S₃ m₂ k₂ S₂}
  {WX WC : ℕ ⊕ ℕ → ℕ ⊕ ℕ}

/-- A window with one more piece below it is the window of the box product. -/
theorem append (hw : IsWindow w f T W) (hx : IsWindow [x] (pairingBelow w f) X WX)
    (hs : Settled X T) (hC : (X.box T).Carries WC f (pairingBelow (w ++ [x]) f)) :
    IsWindow (w ++ [x]) f (X.box T) WC := by
  refine ⟨hC, fun M cM d hl ht hM hMf => ?_⟩
  have e : pairingBelow (w ++ [x]) f = x.pairingBelow (pairingBelow w f) :=
    pairingBelow_append w [x] f
  rw [e] at hC
  rw [List.foldl_append, e]
  obtain ⟨hA, hA₁, hA₂⟩ := hw.acts M cM d hl ht hM hMf
  generalize w.foldl PartialProduct.addPiece ⟨m, k, S, M, cM, d, hl, ht⟩ = A at hA hA₁ hA₂ ⊢
  cases hA with
  | @mk _ _ _ Y _ cY dY h lY tY =>
    obtain ⟨hB, hB₁, hB₂⟩ := hx.acts Y cY dY lY tY hA₁ hA₂
    exact ⟨hB.trans (Relation.EqvGen.trans _ _ _ (hx.carries.box_inner h)
      (Relation.EqvGen.symm _ _
        (DAOperations.Carries.assoc hx.carries hw.carries hC hs hM hMf))), hB₁, hB₂⟩

/-- Below arcs that run through, a window takes one more piece with the composite arcs. -/
theorem append_of_through (hw : IsWindow w f T W) (hx : IsWindow [x] (pairingBelow w f) X WX)
    (hr : RunsThrough m₂ m W) (hf : IsOrientedMatching m S 0 ∅ (Sum.map f id)) :
    IsWindow (w ++ [x]) f (X.box T) (throughArcs WX W) := by
  refine hw.append hx (settled_of_through hw.carries.bimodule hw.carries.adapted hr) ?_
  rw [pairingBelow_append]
  exact hx.carries.box_through hw.carries hr hf

/-- One more crossing below arcs that run through. -/
theorem crossing (hw : IsWindow w f T W) (hr : RunsThrough m₂ m W)
    (hf : IsOrientedMatching m S 0 ∅ (Sum.map f id)) (positive : Bool) (hc : 1 ≤ c)
    (hcm : c + 1 ≤ m₂) :
    IsWindow (w ++ [Piece.crossing positive c]) f ((crossingOf positive m₂ k₂ S₂ c).box T)
      (throughArcs (crossingArcs c) W) :=
  hw.append_of_through (isWindow_crossing positive hc hcm hw.carries.matching) hr hf

/-- One more maximum below arcs that run through. -/
theorem maximum (hw : IsWindow w f T W) (hr : RunsThrough m₂ m W)
    (hf : IsOrientedMatching m S 0 ∅ (Sum.map f id)) (u : Bool) (hS : S₂ ⊆ Finset.Icc 1 m₂)
    (hc : 1 ≤ c) (hcm : c ≤ m₂ + 1) :
    IsWindow (w ++ [(.max, c, u)]) f ((BorderedKnot.maximum m₂ k₂ S₂ c u).box T)
      (throughArcs (maximumArcs c) W) :=
  hw.append_of_through (isWindow_max u hS hc hcm hw.carries.matching) hr hf

/-- One more minimum below arcs that run through, closing no circle. -/
theorem minimum (hw : IsWindow w f T W) (hr : RunsThrough m₂ m W)
    (hf : IsOrientedMatching m S 0 ∅ (Sum.map f id)) (u : Bool) (hS : S₂ ⊆ Finset.Icc 1 m₂)
    (hc : 1 ≤ c) (hcm : c + 1 ≤ m₂) (hone : c ∈ S₂ ↔ c + 1 ∉ S₂)
    (hne : pairingBelow w f c ≠ c + 1) :
    IsWindow (w ++ [(.min, c, u)]) f
      ((BorderedKnot.reducedMinimumOver m₂ k₂ (minimumPoints c S₂) c S₂).box T)
      (throughArcs (minimumArcs c) W) :=
  hw.append_of_through (isWindow_min u hS hc hcm hone hw.carries.matching hne) hr hf

/-- A window may be read with another name for its upward points below. -/
theorem cast {S₂' : Finset ℕ} (hw : IsWindow w f T W) (h : S₂ = S₂') :
    IsWindow w f (T.retarget h) W := by
  subst h
  exact hw

/-- Equivalent windows give equivalent products. -/
theorem equivalentAlong {v : List Piece} {T' : DAOperations m₂ k₂ S₂ m k S}
    {W' : ℕ ⊕ ℕ → ℕ ⊕ ℕ} (hw : IsWindow w f T W) (hv : IsWindow v f T' W')
    (h : T.IsEquivalentAlong W T') {M : DAOperations m k S 0 0 ∅} {cM : M.Gen → List Corner}
    {d : Prop} {hl : ∀ g g', (cM g).length = (cM g').length} {ht : IsIteratedProduct M cM d}
    (hM : M.IsDABimodule) (hMf : M.IsGradedBy (Sum.map f id))
    (hg : ∀ t ∈ Finset.Icc 1 m₂, pairingBelow v f t = pairingBelow w f t) :
    PartialProduct.EquivalentAlong (pairingBelow w f)
      (w.foldl PartialProduct.addPiece ⟨m, k, S, M, cM, d, hl, ht⟩)
      (v.foldl PartialProduct.addPiece ⟨m, k, S, M, cM, d, hl, ht⟩) :=
  ((hw.acts M cM d hl ht hM hMf).1.trans (hw.carries.isEquivalentD h hM hMf)).along
    ((hv.acts M cM d hl ht hM hMf).1.congr hg)

end IsWindow

/-- Words whose windows are equivalent below every line form an invariant move. -/
theorem isInvariantMove_of_windows {x y : List Piece}
    (h : ∀ (l n : List Bool) (k : ℕ) (f : ℕ → ℕ), 2 * k = l.length → lineAfter x l = some n →
      lineAfter y l = some n → IsOrientedMatching l.length (upwardPoints l) 0 ∅ (Sum.map f id) →
        IsCircleFree f x → IsCircleFree f y →
          (∀ t ∈ Finset.Icc 1 n.length, pairingBelow y f t = pairingBelow x f t) ∧
          ∃ (k₂ : ℕ) (P Q : DAOperations n.length k₂ (upwardPoints n) l.length k (upwardPoints l))
            (W W' : ℕ ⊕ ℕ → ℕ ⊕ ℕ),
            IsWindow x f P W ∧ IsWindow y f Q W' ∧ P.IsEquivalentAlong W Q) :
    IsInvariantMove x y := by
  rintro l n ⟨m, k, S, M, cM, d, hl, ht⟩ f ⟨-, hm, hS, hk, hM, hMf⟩ hx hy hcx hcy
  dsimp only at hm hS hk hM hMf
  subst hm hS
  obtain ⟨hg, k₂, P, Q, W, W', hP, hQ, hPQ⟩ := h l n k f hk hx hy hMf.1 hcx hcy
  exact hP.equivalentAlong hQ hPQ hM hMf hg

end BorderedKnot
