/-
Two selections with common nodes, spliced.
-/
import Canon.Bridge.Proofs.SmithConjecture.Exchange.Nodes
import Canon.Bridge.Proofs.SmithConjecture.Exchange.Walks

/-!
# Splices

Colours of two patterns that jump at one locus and do not select both arcs at any other crossing
select pieces that meet only at the locus, in every crossing of it one piece of each pattern. In
each triangle the pieces form paths between selected ends and circles, so every selected end has
another at the far end of its path.

## Main definitions

* `SmithConjecture.Exchange.Splice`: two such selections.
* `SmithConjecture.Exchange.dartsIn`, `SmithConjecture.Exchange.turn`,
  `SmithConjecture.Exchange.Splice.piece`: the darts and how they are joined.
* `SmithConjecture.Exchange.endsOf`, `SmithConjecture.Exchange.Splice.farEnd`: the ends and paths.

## Main results

* `SmithConjecture.Exchange.Splice.farEnd_spec`: paths pair the ends.
* `SmithConjecture.Exchange.Splice.walk_invariant`: values alike along pieces and turns are alike
  at both ends of a path.
-/

open Finset

noncomputable section

namespace SmithConjecture.Exchange

open Canon Canon.TetraComplex SmithConjecture.Engine

variable {V : Type*} [LinearOrder V] {K : TetraComplex V}

/-- Colours of two patterns that jump at the same locus and nowhere else select crossing arcs. -/
structure Splice (P : K.Pattern) (t : Finset V × ℤ → ℝ) (Q : K.Pattern)
    (s : Finset V × ℤ → ℝ) (γ : Finset (ArcPair V)) (a b : Finset V × ℤ → ZMod 2) : Prop where
  setting : Setting P t Q s
  locus : IsLocus P t Q s γ
  left : IsColour P t Q s a (jumpOf γ)
  right : IsColour Q s P t b (jumpOf (γ.image flipPair))
  apart : ∀ d ∈ crossings P t Q s, d ∉ γ → before P t Q s a (jumpOf γ) d = 1 →
    before Q s P t b (jumpOf (γ.image flipPair)) (flipPair d) = 0

/-- A dart: a node seen from a piece of one of the two patterns. -/
abbrev Dart (V : Type*) := Node V ⊕ Node V

/-- An end: a point of one of the two patterns. -/
abbrev End (V : Type*) := (Finset V × ℤ) ⊕ (Finset V × ℤ)

variable {P Q : K.Pattern} {t s : Finset V × ℤ → ℝ} {γ : Finset (ArcPair V)}
  {a b : Finset V × ℤ → ZMod 2} {F : Finset V}

/-- Turning at a crossing into the other pattern. -/
def turn : Dart V → Dart V
  | .inl (.inr c) => .inr (.inr (flipPair c))
  | .inr (.inr c) => .inl (.inr (flipPair c))
  | d => d

/-- The dart at an end. -/
def endDart : End V → Dart V :=
  Sum.map Sum.inl Sum.inl

/-- The edge of an end. -/
def endEdge : End V → Finset V :=
  Sum.elim Prod.fst Prod.fst

/-- The place of an end. -/
def endPlace (t s : Finset V × ℤ → ℝ) : End V → ℝ :=
  Sum.elim t s

/-- The selected ends. -/
def endsOf (P : K.Pattern) (a : Finset V × ℤ → ZMod 2) (Q : K.Pattern)
    (b : Finset V × ℤ → ZMod 2) : Finset (End V) :=
  ({x ∈ P.pts | a x = 1}).disjSum {x ∈ Q.pts | b x = 1}

/-- The darts in a triangle. -/
def dartsIn (P : K.Pattern) (a : Finset V × ℤ → ZMod 2) (Q : K.Pattern)
    (b : Finset V × ℤ → ZMod 2) (γ : Finset (ArcPair V)) (F : Finset V) : Finset (Dart V) :=
  (nodesIn P γ a F).disjSum (nodesIn Q (γ.image flipPair) b F)

/-- Where a dart lies. -/
def dartPoint (P : K.Pattern) (t : Finset V × ℤ → ℝ) (Q : K.Pattern) (s : Finset V × ℤ → ℝ) :
    Dart V → V → ℝ :=
  Sum.elim (nodePoint P t Q s) (nodePoint Q s P t)

omit [LinearOrder V] in
/-- Flipping twice does nothing. -/
theorem flipPair_flipPair (c : ArcPair V) : flipPair (flipPair c) = c := rfl

/-- The roles in a splice can be exchanged. -/
theorem Splice.symm (h : Splice P t Q s γ a b) : Splice Q s P t (γ.image flipPair) b a := by
  have e : (γ.image flipPair).image flipPair = γ := by
    rw [Finset.image_image]
    exact Finset.image_id'
  refine ⟨h.setting.symm, h.setting.isLocus_flip h.locus, h.right, e.symm ▸ h.left,
    fun d hd hn h1 => ?_⟩
  rw [e]
  have hd' : flipPair d ∈ crossings P t Q s := h.setting.symm.flipPair_mem_crossings.2 hd
  refine ((by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) _).resolve_right fun h2 => ?_
  have := h.apart _ hd' (fun hγ => hn (Finset.mem_image.2 ⟨_, hγ, rfl⟩)) h2
  rw [flipPair_flipPair, h1] at this
  exact one_ne_zero this

omit [LinearOrder V] in
/-- Turning twice does nothing. -/
theorem turn_turn : Function.Involutive (turn (V := V)) := by
  rintro ((x | c) | (x | c)) <;> rfl

omit [LinearOrder V] in
/-- Turning fixes exactly the ends. -/
theorem turn_eq_self {d : Dart V} : turn d = d ↔ ∃ e, endDart e = d := by
  rcases d with (x | c) | (x | c)
  · exact iff_of_true rfl ⟨.inl x, rfl⟩
  · refine iff_of_false (fun e => Sum.inr_ne_inl e) ?_
    rintro ⟨x | x, e⟩ <;> simp [endDart] at e
  · exact iff_of_true rfl ⟨.inr x, rfl⟩
  · refine iff_of_false (fun e => Sum.inl_ne_inr e) ?_
    rintro ⟨x | x, e⟩ <;> simp [endDart] at e

/-- Turning stays among the darts. -/
theorem turn_mem {d : Dart V} (hd : d ∈ dartsIn P a Q b γ F) : turn d ∈ dartsIn P a Q b γ F := by
  rcases d with (x | c) | (x | c)
  · exact hd
  · simp only [dartsIn, nodesIn, turn, Finset.inl_mem_disjSum, Finset.inr_mem_disjSum,
      Finset.mem_filter, Finset.mem_image] at hd ⊢
    exact ⟨⟨c, hd.1, rfl⟩, hd.2⟩
  · exact hd
  · simp only [dartsIn, nodesIn, turn, Finset.inl_mem_disjSum, Finset.inr_mem_disjSum,
      Finset.mem_filter, Finset.mem_image] at hd ⊢
    obtain ⟨⟨c', hc', rfl⟩, hF⟩ := hd
    exact ⟨hc', hF⟩

/-- The selected ends on a rim are the darts at ends. -/
theorem endDart_mem {e : End V} :
    endDart e ∈ dartsIn P a Q b γ F ↔ e ∈ endsOf P a Q b ∧ endEdge e ⊆ F := by
  rcases e with x | x <;>
    simp only [endDart, Sum.map_inl, Sum.map_inr, dartsIn, nodesIn, endsOf, endEdge, Sum.elim_inl,
      Sum.elim_inr, Finset.inl_mem_disjSum, Finset.inr_mem_disjSum, Finset.mem_filter] <;>
    tauto

/-- Turning does not move a dart of the triangle. -/
theorem Splice.dartPoint_turn (h : Splice P t Q s γ a b) {d : Dart V}
    (hd : d ∈ dartsIn P a Q b γ F) {v : V} (hv : v ∈ F) :
    dartPoint P t Q s (turn d) v = dartPoint P t Q s d v := by
  rcases d with (x | c) | (x | c)
  · rfl
  · simp only [dartsIn, nodesIn, Finset.inl_mem_disjSum, Finset.inr_mem_disjSum,
      Finset.mem_filter] at hd
    exact ((h.setting.meet_spec (h.locus.isMateClosed.subset hd.1)).2.2 v (hd.2.symm ▸ hv)).symm
  · rfl
  · simp only [dartsIn, nodesIn, Finset.inr_mem_disjSum, Finset.mem_filter] at hd
    exact ((h.setting.symm.meet_spec ((h.setting.isLocus_flip h.locus).isMateClosed.subset
      hd.1)).2.2 v (hd.2.symm ▸ hv)).symm

variable (h : Splice P t Q s γ a b) (hF : F ∈ K.triangles)

/-- The other dart of the piece at a dart. -/
def Splice.piece (d : {d // d ∈ dartsIn P a Q b γ F}) : {d // d ∈ dartsIn P a Q b γ F} :=
  ⟨Sum.map (pieceEnd P t Q s γ a F) (pieceEnd Q s P t (γ.image flipPair) b F) d.1, by
    obtain ⟨n | n, hd⟩ := d
    · exact Finset.inl_mem_disjSum.2 (h.left.pieceEnd_spec h.setting h.locus.isMateClosed.subset
        hF (Finset.inl_mem_disjSum.1 hd)).1
    · exact Finset.inr_mem_disjSum.2 (h.right.pieceEnd_spec h.setting.symm
        (h.setting.isMateClosed_flip h.locus.isMateClosed).subset hF
        (Finset.inr_mem_disjSum.1 hd)).1⟩

/-- Turning among the darts of a triangle. -/
def turnIn (d : {d // d ∈ dartsIn P a Q b γ F}) : {d // d ∈ dartsIn P a Q b γ F} :=
  ⟨turn d.1, turn_mem d.2⟩

/-- Pieces are two darts each. -/
theorem Splice.piece_spec :
    Function.Involutive (h.piece hF) ∧ ∀ d, h.piece hF d ≠ d := by
  have hl := fun {n} (hn : n ∈ nodesIn P γ a F) =>
    h.left.pieceEnd_spec h.setting h.locus.isMateClosed.subset hF hn
  have hr := fun {n} (hn : n ∈ nodesIn Q (γ.image flipPair) b F) =>
    h.right.pieceEnd_spec h.setting.symm
      (h.setting.isMateClosed_flip h.locus.isMateClosed).subset hF hn
  refine ⟨?_, ?_⟩ <;> rintro ⟨n | n, hd⟩
  · exact Subtype.ext (congrArg Sum.inl (hl (Finset.inl_mem_disjSum.1 hd)).2.2.1)
  · exact Subtype.ext (congrArg Sum.inr (hr (Finset.inr_mem_disjSum.1 hd)).2.2.1)
  · exact fun e => (hl (Finset.inl_mem_disjSum.1 hd)).2.2.2
      (Sum.inl_injective (congrArg Subtype.val e))
  · exact fun e => (hr (Finset.inr_mem_disjSum.1 hd)).2.2.2
      (Sum.inr_injective (congrArg Subtype.val e))

/-- Turning in a triangle is an involution. -/
theorem turnIn_turnIn :
    Function.Involutive (turnIn (P := P) (Q := Q) (a := a) (b := b) (γ := γ) (F := F)) :=
  fun d => Subtype.ext (turn_turn d.1)

/-- The dart at a selected end on the rim. -/
def endIn {e : End V} (he : e ∈ endsOf P a Q b) (heF : endEdge e ⊆ F) :
    {d // d ∈ dartsIn P a Q b γ F} :=
  ⟨endDart e, endDart_mem.2 ⟨he, heF⟩⟩

/-- The far end of the path from an end. -/
def Splice.farEnd (e : End V) : End V :=
  if he : e ∈ endsOf P a Q b ∧ endEdge e ⊆ F then
    ((otherEnd (h.piece hF) turnIn (endIn he.1 he.2)).1).map (Sum.elim id fun c => c.2.1)
      (Sum.elim id fun c => c.2.1)
  else e

/-- The dart at the far end. -/
theorem Splice.endDart_farEnd {e : End V} (he : e ∈ endsOf P a Q b) (heF : endEdge e ⊆ F) :
    endDart (h.farEnd hF e) = (otherEnd (h.piece hF) turnIn (endIn he heF)).1 := by
  obtain ⟨hα, hne⟩ := h.piece_spec hF
  have hfix : turnIn (endIn (γ := γ) he heF) = endIn he heF :=
    Subtype.ext (turn_eq_self.2 ⟨e, rfl⟩)
  obtain ⟨h₁, -, -⟩ := otherEnd_spec hα hne turnIn_turnIn hfix
  obtain ⟨u, hu⟩ := turn_eq_self.1 (congrArg Subtype.val h₁)
  rw [Splice.farEnd, dif_pos ⟨he, heF⟩, ← hu]
  rcases u with u | u <;> rfl

/-- **Paths pair the ends**: the far end is another selected end on the rim, and its far end is
the first. -/
theorem Splice.farEnd_spec {e : End V} (he : e ∈ endsOf P a Q b) (heF : endEdge e ⊆ F) :
    (h.farEnd hF e ∈ endsOf P a Q b ∧ endEdge (h.farEnd hF e) ⊆ F) ∧ h.farEnd hF e ≠ e ∧
      h.farEnd hF (h.farEnd hF e) = e := by
  obtain ⟨hα, hne⟩ := h.piece_spec hF
  have hfix : turnIn (endIn (γ := γ) he heF) = endIn he heF :=
    Subtype.ext (turn_eq_self.2 ⟨e, rfl⟩)
  obtain ⟨-, h₂, h₃⟩ := otherEnd_spec hα hne turnIn_turnIn hfix
  have hd := h.endDart_farEnd hF he heF
  have hmem := endDart_mem.1
    (hd.symm ▸ (otherEnd (h.piece hF) turnIn (endIn (γ := γ) he heF)).2)
  have hinj : Function.Injective (endDart (V := V)) :=
    Sum.inl_injective.sumMap Sum.inl_injective
  refine ⟨hmem, fun e' => h₂ (Subtype.ext ?_), hinj ?_⟩
  · rw [← hd, e']
    rfl
  · rw [h.endDart_farEnd hF hmem.1 hmem.2,
      show endIn hmem.1 hmem.2 = otherEnd (h.piece hF) turnIn (endIn he heF) from Subtype.ext hd, h₃]
    rfl

/-- **Values along a path**: values alike along pieces and turns are alike at the ends. -/
theorem Splice.walk_invariant {M : Type*} (W : Dart V → M)
    (hpiece : ∀ d, W (h.piece hF d).1 = W d.1) (hturn : ∀ d ∈ dartsIn P a Q b γ F, W (turn d) = W d)
    {e : End V} (he : e ∈ endsOf P a Q b) (heF : endEdge e ⊆ F) :
    W (endDart (h.farEnd hF e)) = W (endDart e) := by
  rw [h.endDart_farEnd hF he heF, otherEnd]
  generalize Function.minimalPeriod _ _ / 2 = k
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.comp_apply, turnIn, hturn _ (Subtype.coe_prop _),
      hpiece]
    exact ih

end SmithConjecture.Exchange
