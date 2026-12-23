/-
The code glued from two codes of bordered diagrams.
-/
import Canon.Lemmas.BorderedFloer.CodeGluing.Basic

/-!
# The glued code

Two bordered diagrams are glued by cutting small discs out around their extra points and
identifying the circles so that the two orientations agree: the end `k` of the first meets the end
`1 - k` of the second and the corner `j` meets the corner `-j`.  So the first loop of either
diagram continues into the second loop of the other, and two generators fit together exactly when
they lie in the same idempotent.  A closed code is said to be glued from two bordered codes when
its arcs, circles and marked corners are as this picture says; only arcs through at most one of
the two extra points are prescribed, the others bound marked faces.

## Main definitions

* `BorderedFloer.CodeGluing.IsGluedCode`: closed codes glued from two bordered codes.

## Main statements

* `BorderedFloer.CodeGluing.IsGluedCode.symm`: the two pieces may be exchanged.
* `BorderedFloer.CodeGluing.IsGluedCode.faceNext_mem`: the marked corners fill whole faces.
-/

namespace BorderedFloer.CodeGluing

open Finset Function HeegaardFloer

variable {m₁ m₂ n g₁ g₂ G : ℕ} {p₁ : Fin m₁} {edge₁ : Fin m₁ × ZMod 4 → Fin m₁ × ZMod 4}
  {low₁ : Fin m₁ → Fin g₁ ⊕ Fin 2} {up₁ : Fin m₁ → Fin (g₁ + 1)}
  {P₁ : Finset (Fin m₁ × ZMod 4)} {p₂ : Fin m₂} {edge₂ : Fin m₂ × ZMod 4 → Fin m₂ × ZMod 4}
  {low₂ : Fin m₂ → Fin g₂ ⊕ Fin 2} {up₂ : Fin m₂ → Fin (g₂ + 1)}
  {P₂ : Finset (Fin m₂ × ZMod 4)}

/-- The closed code `(edge, circ, P)` is glued from the two bordered codes, its crossings and
circles being theirs by `e`, `a` and `b`. -/
structure IsGluedCode (p₁ : Fin m₁) (edge₁ : Fin m₁ × ZMod 4 → Fin m₁ × ZMod 4)
    (low₁ : Fin m₁ → Fin g₁ ⊕ Fin 2) (up₁ : Fin m₁ → Fin (g₁ + 1))
    (P₁ : Finset (Fin m₁ × ZMod 4)) (p₂ : Fin m₂)
    (edge₂ : Fin m₂ × ZMod 4 → Fin m₂ × ZMod 4) (low₂ : Fin m₂ → Fin g₂ ⊕ Fin 2)
    (up₂ : Fin m₂ → Fin (g₂ + 1)) (P₂ : Finset (Fin m₂ × ZMod 4))
    (e : {p // p ≠ p₁} ⊕ {q // q ≠ p₂} ≃ Fin n) (a : (Fin g₁ ⊕ Fin g₂) ⊕ Fin 2 ≃ Fin G)
    (b : Fin (g₁ + 1) ⊕ Fin (g₂ + 1) ≃ Fin G) (edge : Fin n × ZMod 4 → Fin n × ZMod 4)
    (circ : Fin n × Bool → Fin G) (P : Finset (Fin n × ZMod 4)) : Prop where
  /-- An arc has two ends. -/
  edge_edge : ∀ d, edge (edge d) = d
  /-- The arcs of the first piece away from its extra point. -/
  edge_left : ∀ (p p' : {p // p ≠ p₁}) (k k' : ZMod 4),
    edge₁ (p.1, k) = (p'.1, k') → edge (e (Sum.inl p), k) = (e (Sum.inl p'), k')
  /-- The arcs of the second piece away from its extra point. -/
  edge_right : ∀ (q q' : {q // q ≠ p₂}) (k k' : ZMod 4),
    edge₂ (q.1, k) = (q'.1, k') → edge (e (Sum.inr q), k) = (e (Sum.inr q'), k')
  /-- An arc from the first piece continues beyond its extra point in the second. -/
  edge_left_right : ∀ (p : {p // p ≠ p₁}) (q : {q // q ≠ p₂}) (k k' j : ZMod 4),
    edge₁ (p.1, k) = (p₁, j) → edge₂ (p₂, 1 - j) = (q.1, k') →
      edge (e (Sum.inl p), k) = (e (Sum.inr q), k')
  /-- An arc from the second piece continues beyond its extra point in the first. -/
  edge_right_left : ∀ (q : {q // q ≠ p₂}) (p : {p // p ≠ p₁}) (k k' j : ZMod 4),
    edge₂ (q.1, k) = (p₂, j) → edge₁ (p₁, 1 - j) = (p.1, k') →
      edge (e (Sum.inr q), k) = (e (Sum.inl p), k')
  /-- The lower circles of the first piece, with its loops. -/
  circ_left : ∀ p, circ (e (Sum.inl p), false) = a (Sum.map Sum.inl id (low₁ p.1))
  /-- The lower circles of the second piece, its loops joined crosswise to those of the first. -/
  circ_right : ∀ q, circ (e (Sum.inr q), false) = a (Sum.map Sum.inr Fin.rev (low₂ q.1))
  /-- The upper circles. -/
  circ_upper : ∀ z, circ (e z, true) = b (Sum.map (fun p => up₁ p.1) (fun q => up₂ q.1) z)
  /-- The marked corners of the first piece, and those of its faces that meet a marked face. -/
  mem_left : ∀ p k, (e (Sum.inl p), k) ∈ P ↔
    (p.1, k) ∈ P₁ ∨ ∃ j, (p₁, j) ∈ faceOf edge₁ (p.1, k) ∧ (p₂, -j) ∈ P₂
  /-- The marked corners of the second piece, and those of its faces that meet a marked face. -/
  mem_right : ∀ q k, (e (Sum.inr q), k) ∈ P ↔
    (q.1, k) ∈ P₂ ∨ ∃ j, (p₂, j) ∈ faceOf edge₂ (q.1, k) ∧ (p₁, -j) ∈ P₁

/-- The arc behind a step to the next corner. -/
theorem edge_eq_of_faceNext_eq {d : Fin m₁ × ZMod 4} {p : Fin m₁} {k : ZMod 4}
    (h : faceNext edge₁ d = (p, k)) : edge₁ d = (p, k + 1) := by
  obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
  exact Prod.ext h₁ (sub_eq_iff_eq_add.1 h₂)

namespace IsLoopCode

variable {low : Fin m₁ → Fin g₁ ⊕ Fin 2}

/-- An unmarked face has at most one corner at the extra point, and then three in all. -/
theorem faceOf_filter (h : IsLoopCode p₁ edge₁ low P₁) {j : ZMod 4} {d : Fin m₁ × ZMod 4}
    (hd : d ∉ P₁) (hj : (p₁, j) ∈ faceOf edge₁ d) :
    (faceOf edge₁ d).card = 3 ∧ (faceOf edge₁ d).filter (fun e => e.1 = p₁) = {(p₁, j)} := by
  have hs := h.hasSmallFaces d hd
  rw [if_pos (Finset.mem_image.2 ⟨_, hj, rfl⟩)] at hs
  obtain ⟨x, hx⟩ := Finset.card_eq_one.1 hs.2
  have : (p₁, j) ∈ (faceOf edge₁ d).filter (fun e => e.1 = p₁) :=
    Finset.mem_filter.2 ⟨hj, rfl⟩
  rw [hx, Finset.mem_singleton] at this
  exact ⟨hs.1, this ▸ hx⟩

/-- Marked corners fill whole faces. -/
theorem mem_iff_of_mem_faceOf (h : IsLoopCode p₁ edge₁ low P₁) {c d : Fin m₁ × ZMod 4}
    (hc : c ∈ faceOf edge₁ d) : c ∈ P₁ ↔ d ∈ P₁ := by
  obtain ⟨n, rfl⟩ := (mem_faceOf_iff h.edge_edge).1 hc
  exact iterate_mem_iff h.faceNext_mem n d

/-- An unmarked face meets the extra point in one corner only. -/
theorem eq_of_mem_faceOf (h : IsLoopCode p₁ edge₁ low P₁) {i j : ZMod 4}
    (hj : (p₁, j) ∉ P₁) (hi : (p₁, i) ∈ faceOf edge₁ (p₁, j)) : i = j := by
  have he := (h.faceOf_filter hj hi).2
  have : (p₁, j) ∈ (faceOf edge₁ (p₁, j)).filter (fun e => e.1 = p₁) :=
    Finset.mem_filter.2 ⟨FloerAnalysis.CodeDarts.mem_faceOf_self h.edge_edge _, rfl⟩
  rw [he, Finset.mem_singleton] at this
  exact (congrArg Prod.snd this).symm

/-- The next corner after an unmarked corner at the extra point lies elsewhere. -/
theorem faceNext_fst_ne (h : IsLoopCode p₁ edge₁ low P₁) {j : ZMod 4}
    (hj : (p₁, j) ∉ P₁) : (faceNext edge₁ (p₁, j)).1 ≠ p₁ := fun e => by
  have hmem : faceNext edge₁ (p₁, j) ∈ faceOf edge₁ (p₁, j) :=
    (mem_faceOf_iff h.edge_edge).2 ⟨1, rfl⟩
  have hfix : IsFixedPt (faceNext edge₁) (p₁, j) := by
    refine Prod.ext e (h.eq_of_mem_faceOf hj ?_)
    have hpair : (p₁, (faceNext edge₁ (p₁, j)).2) = faceNext edge₁ (p₁, j) := Prod.ext e.symm rfl
    rwa [hpair]
  have h3 := (h.faceOf_filter hj (FloerAnalysis.CodeDarts.mem_faceOf_self h.edge_edge _)).1
  rw [FloerAnalysis.CodeDarts.card_faceOf h.edge_edge,
    minimalPeriod_eq_one_iff_isFixedPt.2 hfix] at h3
  omega

end IsLoopCode

namespace IsGluedCode

variable {e : {p // p ≠ p₁} ⊕ {q // q ≠ p₂} ≃ Fin n} {a : (Fin g₁ ⊕ Fin g₂) ⊕ Fin 2 ≃ Fin G}
  {b : Fin (g₁ + 1) ⊕ Fin (g₂ + 1) ≃ Fin G} {edge : Fin n × ZMod 4 → Fin n × ZMod 4}
  {circ : Fin n × Bool → Fin G} {P : Finset (Fin n × ZMod 4)}
  (H : IsGluedCode p₁ edge₁ low₁ up₁ P₁ p₂ edge₂ low₂ up₂ P₂ e a b edge circ P)
  (h₁ : IsLoopCode p₁ edge₁ low₁ P₁) (h₂ : IsLoopCode p₂ edge₂ low₂ P₂)

include H in
/-- The two pieces may be exchanged. -/
theorem symm : IsGluedCode p₂ edge₂ low₂ up₂ P₂ p₁ edge₁ low₁ up₁ P₁
    ((Equiv.sumComm _ _).trans e)
    (((Equiv.sumComm _ _).sumCongr Fin.revPerm).trans a) ((Equiv.sumComm _ _).trans b)
    edge circ P where
  edge_edge := H.edge_edge
  edge_left := H.edge_right
  edge_right := H.edge_left
  edge_left_right := H.edge_right_left
  edge_right_left := H.edge_left_right
  circ_left q := by
    refine (H.circ_right q).trans ?_
    rcases low₂ q.1 with i | s <;> rfl
  circ_right p := by
    refine (H.circ_left p).trans ?_
    rcases low₁ p.1 with i | s <;> simp
  circ_upper z := by
    refine (H.circ_upper z.swap).trans ?_
    rcases z with q | p <;> rfl
  mem_left := H.mem_right
  mem_right := H.mem_left

include H in
/-- The next corner stays in the first piece away from its extra point. -/
theorem faceNext_left (p p' : {p // p ≠ p₁}) {k k' : ZMod 4}
    (h : faceNext edge₁ (p.1, k) = (p'.1, k')) :
    faceNext edge (e (Sum.inl p), k) = (e (Sum.inl p'), k') := by
  have he : edge₁ (p.1, k) = (p'.1, k' + 1) := edge_eq_of_faceNext_eq h
  rw [faceNext, H.edge_left p p' k (k' + 1) he]
  exact Prod.ext rfl (add_sub_cancel_right _ _)

include H in
/-- At its extra point it passes into the second piece. -/
theorem faceNext_left_right (p : {p // p ≠ p₁}) (q : {q // q ≠ p₂}) {k k' j : ZMod 4}
    (h : faceNext edge₁ (p.1, k) = (p₁, j)) (h' : faceNext edge₂ (p₂, -j) = (q.1, k')) :
    faceNext edge (e (Sum.inl p), k) = (e (Sum.inr q), k') := by
  have he : edge₁ (p.1, k) = (p₁, j + 1) := edge_eq_of_faceNext_eq h
  have he' : edge₂ (p₂, 1 - (j + 1)) = (q.1, k' + 1) := by
    rw [show 1 - (j + 1) = -j by ring]
    exact edge_eq_of_faceNext_eq h'
  rw [faceNext, H.edge_left_right p q k (k' + 1) (j + 1) he he']
  exact Prod.ext rfl (add_sub_cancel_right _ _)

include H h₁ h₂ in
/-- An unmarked corner of the first piece has an unmarked next corner. -/
theorem faceNext_left_notMem (p : {p // p ≠ p₁}) (k : ZMod 4)
    (hd : (e (Sum.inl p), k) ∉ P) : faceNext edge (e (Sum.inl p), k) ∉ P := by
  obtain ⟨hP₁, hmate⟩ := not_or.1 (mt (H.mem_left p k).2 hd)
  have hnext : faceNext edge₁ (p.1, k) ∈ faceOf edge₁ (p.1, k) :=
    (mem_faceOf_iff h₁.edge_edge).2 ⟨1, rfl⟩
  obtain ⟨⟨c, k'⟩, hc⟩ : ∃ c, faceNext edge₁ (p.1, k) = c := ⟨_, rfl⟩
  by_cases hp : c = p₁
  · subst hp
    have hj : (p₂, -k') ∉ P₂ := fun h => hmate ⟨k', hc ▸ hnext, h⟩
    obtain ⟨⟨q, i⟩, hq⟩ : ∃ c, faceNext edge₂ (p₂, -k') = c := ⟨_, rfl⟩
    have hne : q ≠ p₂ := fun h => h₂.faceNext_fst_ne hj (by rw [hq]; exact h)
    have hmem : (q, i) ∈ faceOf edge₂ (p₂, -k') := hq ▸ (mem_faceOf_iff h₂.edge_edge).2 ⟨1, rfl⟩
    rw [H.faceNext_left_right p ⟨q, hne⟩ hc hq, H.mem_right]
    rintro (h | ⟨l, hl, hl'⟩)
    · exact hj ((h₂.mem_iff_of_mem_faceOf hmem).1 h)
    · rw [FloerAnalysis.CodeDarts.faceOf_eq_of_mem h₂.edge_edge hmem] at hl
      rw [h₂.eq_of_mem_faceOf hj hl, neg_neg] at hl'
      exact hP₁ ((h₁.mem_iff_of_mem_faceOf (hc ▸ hnext)).1 hl')
  · rw [H.faceNext_left p ⟨c, hp⟩ hc, H.mem_left]
    rintro (h | ⟨l, hl, hl'⟩)
    · exact hP₁ ((h₁.mem_iff_of_mem_faceOf (hc ▸ hnext)).1 h)
    · rw [FloerAnalysis.CodeDarts.faceOf_eq_of_mem h₁.edge_edge (hc ▸ hnext)] at hl
      exact hmate ⟨l, hl, hl'⟩

include H h₁ h₂ in
/-- **The marked corners of the glued code fill whole faces.** -/
theorem faceNext_mem (d : Fin n × ZMod 4) : faceNext edge d ∈ P ↔ d ∈ P := by
  have hall : ∀ d, d ∉ P → faceNext edge d ∉ P := by
    rintro ⟨r, k⟩ hd
    obtain ⟨p | q, rfl⟩ := e.surjective r
    · exact H.faceNext_left_notMem h₁ h₂ p k hd
    · exact H.symm.faceNext_left_notMem h₂ h₁ q k hd
  refine ⟨fun h => by_contra fun hd => hall d hd h, fun hd => ?_⟩
  by_contra h
  have hper := (faceNext_injective H.edge_edge).mem_periodicPts d
  have hit : ∀ i, (faceNext edge)^[i + 1] d ∉ P := fun i => by
    induction i with
    | zero => exact h
    | succ i ih => rw [iterate_succ_apply']; exact hall _ ih
  have := hit (minimalPeriod (faceNext edge) d - 1)
  rw [Nat.sub_add_cancel (minimalPeriod_pos_of_mem_periodicPts hper),
    isPeriodicPt_minimalPeriod _ d] at this
  exact this hd

end IsGluedCode

end BorderedFloer.CodeGluing
