/-
Groups acting on halfspace systems by their steps.
-/
import Canon.Lemmas.CubeComplex.HalfspaceSystem.Basic
import Mathlib.GroupTheory.GroupAction.Basic

/-!
# Actions on halfspace systems

A group acting on the vertices and hyperplanes that carries steps to steps preserves whether two
vertices are separated by a hyperplane, hence also crossing. Two crossing hyperplanes are next to
a common vertex.
-/

namespace CubeComplex.HalfspaceSystem

variable {V P : Type*} {X : HalfspaceSystem V P} {G : Type*} [Group G] [MulAction G V]
  [MulAction G P]

/-- A group that carries steps to steps carries paths to paths. -/
theorem IsPath.smul
    (hstep : ∀ (g : G) {v p w}, X.Step v p w → X.Step (g • v) (g • p) (g • w)) (g : G)
    {v w : V} {l : List P} (h : X.IsPath v l w) : X.IsPath (g • v) (l.map (g • ·)) (g • w) := by
  induction h with
  | nil => exact IsPath.nil _
  | cons hs _ ih => exact IsPath.cons (hstep g hs) ih

/-- A group that carries steps to steps preserves whether a hyperplane separates two vertices. -/
theorem side_smul_ne_iff
    (hstep : ∀ (g : G) {v p w}, X.Step v p w → X.Step (g • v) (g • p) (g • w)) (g : G) (p : P)
    (v w : V) :
    X.side (g • p) (g • v) ≠ X.side (g • p) (g • w) ↔ X.side p v ≠ X.side p w := by
  classical
  obtain ⟨l, hl, -⟩ := X.exists_geodesic v w
  rw [(hl.smul hstep g).side_ne_iff, hl.side_ne_iff,
    List.count_map_of_injective _ _ (MulAction.injective g)]

/-- A group that carries steps to steps preserves whether two vertices are on one side. -/
theorem side_smul_eq_iff
    (hstep : ∀ (g : G) {v p w}, X.Step v p w → X.Step (g • v) (g • p) (g • w)) (g : G) (p : P)
    (v w : V) :
    X.side (g • p) (g • v) = X.side (g • p) (g • w) ↔ X.side p v = X.side p w :=
  not_iff_not.1 (side_smul_ne_iff hstep g p v w)

/-- A group that carries steps to steps preserves crossing. -/
theorem Crosses.smul
    (hstep : ∀ (g : G) {v p w}, X.Step v p w → X.Step (g • v) (g • p) (g • w)) (g : G)
    {p q : P} (h : X.Crosses p q) : X.Crosses (g • p) (g • q) := by
  intro a b
  obtain ⟨o, hop, hoq⟩ := h true true
  obtain ⟨v, hvp, hvq⟩ :=
    h (decide (X.side (g • p) (g • o) = a)) (decide (X.side (g • q) (g • o) = b))
  have h₁ := side_smul_eq_iff hstep g p v o
  have h₂ := side_smul_eq_iff hstep g q v o
  rw [hvp, hop] at h₁
  rw [hvq, hoq] at h₂
  refine ⟨g • v, ?_, ?_⟩
  · revert h₁
    cases X.side (g • p) (g • v) <;> cases X.side (g • p) (g • o) <;> cases a <;> simp
  · revert h₂
    cases X.side (g • q) (g • v) <;> cases X.side (g • q) (g • o) <;> cases b <;> simp

/-- Crossing of two hyperplanes can be tested after translation. -/
theorem crosses_smul_iff
    (hstep : ∀ (g : G) {v p w}, X.Step v p w → X.Step (g • v) (g • p) (g • w)) (g : G)
    {p q : P} : X.Crosses (g • p) (g • q) ↔ X.Crosses p q :=
  ⟨fun h => by simpa using h.smul hstep g⁻¹, fun h => h.smul hstep g⟩

/-- A step across a hyperplane moves along a path of hyperplanes that cross it. -/
theorem exists_nextTo_of_mem_path {r q : P} {a b : V} {l : List P} (hl : X.IsPath a l b)
    (hcr : ∀ s ∈ l, X.Crosses r s) (ha : ∃ w, X.Step a r w) (hq : q ∈ l) :
    ∃ u, (∃ w, X.Step u q w) ∧ ∃ w, X.Step u r w := by
  induction hl with
  | nil => simp at hq
  | @cons u v w p l hs _ ih =>
    obtain ⟨x, hx⟩ := ha
    rcases List.mem_cons.1 hq with rfl | hq
    · exact ⟨u, ⟨v, hs⟩, x, hx⟩
    · obtain ⟨y, -, hy⟩ := exists_step_square hx.symm hs (hcr p List.mem_cons_self)
      exact ih (fun s hs' => hcr s (List.mem_cons_of_mem _ hs')) ⟨y, hy.symm⟩ hq

/-- Two crossing hyperplanes are next to a common vertex. -/
theorem Crosses.exists_nextTo {q r : P} (h : X.Crosses q r) :
    ∃ u, (∃ w, X.Step u q w) ∧ ∃ w, X.Step u r w := by
  -- an edge across `r` on each side of `q`
  have edge : ∀ a, ∃ v w, X.Step v r w ∧ X.side r v = true ∧ X.side q v = a := by
    intro a
    obtain ⟨c, hcq, hcr⟩ := h a true
    obtain ⟨d, hdq, hdr⟩ := h a false
    obtain ⟨l, hl, hnd⟩ := X.exists_geodesic c d
    have hr : r ∈ l := by
      by_contra hr
      exact Bool.noConfusion ((hcr ▸ hdr ▸ hl.side_eq_of_notMem hr : true = false))
    obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hr
    obtain ⟨v, hv, hv'⟩ := hl.split
    have hr₁ : r ∉ l₁ := fun hr => (List.nodup_append.1 hnd).2.2 r hr r List.mem_cons_self rfl
    have hq : q ∉ l₁ ++ r :: l₂ := fun hq => hl.side_ne_of_mem hnd hq (hcq.trans hdq.symm)
    cases hv' with
    | @cons _ w _ _ _ hs _ =>
      exact ⟨v, w, hs, (hv.side_eq_of_notMem hr₁).symm.trans hcr,
        (hv.side_eq_of_notMem fun hq' => hq (List.mem_append_left _ hq')).symm.trans hcq⟩
  obtain ⟨v, w, hvw, hvr, hvq⟩ := edge true
  obtain ⟨v', w', hvw', hvr', hvq'⟩ := edge false
  obtain ⟨l, hl, hnd⟩ := X.exists_geodesic v v'
  refine exists_nextTo_of_mem_path hl
    (fun s hs => crosses_of_carrier hvw hvw' (hvr.trans hvr'.symm) hl hnd hs) ⟨w, hvw⟩ ?_
  by_contra hq
  exact Bool.noConfusion (hvq ▸ hvq' ▸ hl.side_eq_of_notMem hq : true = false)

end CubeComplex.HalfspaceSystem
