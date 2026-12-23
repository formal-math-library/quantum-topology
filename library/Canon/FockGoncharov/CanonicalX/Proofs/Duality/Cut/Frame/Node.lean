import Canon.FockGoncharov.CanonicalX.Proofs.Duality.Cut.Frame.Moves
import Canon.FockGoncharov.CanonicalX.Proofs.Duality.Cut.HalfTwist.Leaves

/-!
# The nodes of a frame

The children of a node are two edges that are no loops. At them the shear of the node is two and
minus two, and the other parts and the parent have none. Every part is the branch at one of the
ends of a root edge or a child of a node.

## Main results

* `IsFrame.shear_node`, `IsFrame.shear_part_eq_zero`, `IsFrame.shear_parent`: the shears.
* `IsFrame.not_isLoop_fst`, `IsFrame.not_isLoop_snd`: the children are no loops.
* `IsFrame.exists_isParent`: the part above a part.
-/

namespace ConjectureProofs.FGDuality.Cut

open FockGoncharov FockGoncharov.TrivalentRibbonGraph Stable

variable {E : Type*} {L : List (E × E)}

/-- A branch is no child of itself. -/
theorem Branch.ne_node_left (a b : E × Bool) (A B : Branch E) : A ≠ Branch.node a b A B := by
  intro h
  have := congrArg sizeOf h
  simp at this
  omega

/-- A branch is no child of itself. -/
theorem Branch.ne_node_right (a b : E × Bool) (A B : Branch E) : B ≠ Branch.node a b A B := by
  intro h
  have := congrArg sizeOf h
  simp at this

/-- A part of a branch other than the whole is a child of a node of it. -/
theorem Branch.exists_parent {t : Branch E} {d q : E × Bool} {s : Branch E}
    (hs : (q, s) ∈ t.parts d) : (q, s) = (d, t) ∨ ∃ (q' x y : E × Bool) (tx ty : Branch E),
      (q', Branch.node x y tx ty) ∈ t.parts d ∧ (s = tx ∨ s = ty) := by
  induction t generalizing d with
  | loop l => simp [Branch.parts] at hs
  | band a b h => exact Or.inl (by simpa [Branch.parts] using hs)
  | node p₁ p₂ t₁ t₂ ih₁ ih₂ =>
    rw [Branch.parts, List.mem_cons, List.mem_append] at hs
    rcases hs with e | hs | hs
    · exact Or.inl e
    · rcases ih₁ hs with e | ⟨q', x, y, tx, ty, h, hst⟩
      · exact Or.inr ⟨d, p₁, p₂, t₁, t₂, List.mem_cons_self, Or.inl (Prod.ext_iff.1 e).2⟩
      · exact Or.inr ⟨q', x, y, tx, ty, by simp [Branch.parts, h], hst⟩
    · rcases ih₂ hs with e | ⟨q', x, y, tx, ty, h, hst⟩
      · exact Or.inr ⟨d, p₁, p₂, t₁, t₂, List.mem_cons_self, Or.inr (Prod.ext_iff.1 e).2⟩
      · exact Or.inr ⟨q', x, y, tx, ty, by simp [Branch.parts, h], hst⟩

namespace IsFrame

variable [DecidableEq E] {Γ : TrivalentRibbonGraph E} {T : List (Tree E)} {N : (E → ℤ) → Prop}
  (hF : IsFrame Γ L T N) {q a b : E × Bool} {A B : Branch E}
  (hs : (q, Branch.node a b A B) ∈ parts T)

include hF hs in
/-- The children of a node are parts. -/
theorem children_mem_parts : (a, A) ∈ parts T ∧ (b, B) ∈ parts T :=
  mem_parts_children (fun c hc => ⟨(hF.tree c hc).2.2.2.1, (hF.tree c hc).2.2.2.2.1⟩) hs
    (hF.part hs).2.1.2.1 (hF.part hs).2.1.2.2

include hF hs in
/-- The children of a node are different edges. -/
theorem fst_ne : a.1 ≠ b.1 := by
  obtain ⟨c, hc, h⟩ := List.mem_flatMap.1 hs
  obtain ⟨-, hl, hr, hbl, hbr, -⟩ := hF.tree c hc
  have hn := (List.nodup_flatMap.1 hF.nodup).1 c hc
  simp only [Tree.edges, List.nodup_cons, List.nodup_append] at hn
  obtain ⟨-, hn1, hn2, -⟩ := hn
  rcases List.mem_append.1 h with h | h
  · have := hn1.sublist (Branch.part_spec hl hbl h).2.2.1
    simp only [Branch.stems, List.nodup_cons, List.mem_cons, not_or] at this
    exact this.1.1
  · have := hn2.sublist (Branch.part_spec hr hbr h).2.2.1
    simp only [Branch.stems, List.nodup_cons, List.mem_cons, not_or] at this
    exact this.1.1

include hF hs in
/-- The first child is no loop. -/
theorem not_isLoop_fst : ¬ Γ.IsLoop a.1 := by
  obtain ⟨⟨⟨-, e2, -⟩, hA, -⟩, hb, -⟩ := hF.part hs
  have hab := hF.fst_ne hs
  have hA' := (hF.children_mem_parts hs).1
  cases A with
  | loop l => exact hb.2.1.elim
  | band a' b' h =>
    refine not_isLoop_of_rot e2 hA.1 hab.symm fun e => ?_
    exact (hb.1.1 _ hb.2.1).2 e.symm
  | node x y tx ty =>
    refine not_isLoop_of_rot e2 hA.1.1 hab.symm fun e => ?_
    exact Branch.ne_node_left a b _ B
      (Prod.ext_iff.1 (hF.node_unique hA' hs (Or.inl rfl) (Or.inl e))).2

include hF hs in
/-- The second child is no loop. -/
theorem not_isLoop_snd : ¬ Γ.IsLoop b.1 := by
  obtain ⟨⟨⟨e1, -, e3⟩, -, hB⟩, hb, -⟩ := hF.part hs
  have hab := hF.fst_ne hs
  have hB' := (hF.children_mem_parts hs).2
  intro hl
  have hk : (Γ.rot (otherEnd b)).1 = a.1 ∨ (Γ.rot (otherEnd b)).1 = b.1 := by
    rcases (Reversal.isLoop_iff_rot Γ b).1 hl with h | h
    · exact Or.inl (by rw [← e1, ← h, e3])
    · exact Or.inr (by rw [h])
  cases B with
  | loop l => exact hb.2.2.elim
  | band a' b' h' =>
    rw [hB.1] at hk
    rcases hk with h | h
    exacts [(hb.1.1 _ hb.2.2).2 h.symm, (hb.1.2 _ hb.2.2).2 h.symm]
  | node x y tx ty =>
    rw [hB.1.1] at hk
    exact Branch.ne_node_right a b A _
      (Prod.ext_iff.1 (hF.node_unique hB' hs (Or.inl rfl) hk)).2

include hF hs in
/-- Another part has no tie at a child of a node. -/
theorem tie_eq_zero {q' : E × Bool} {s : Branch E} (hs' : (q', s) ∈ parts T)
    (hne : s ≠ Branch.node a b A B) {k : E} (hk : k = a.1 ∨ k = b.1) : tie s k = 0 := by
  obtain ⟨-, hb, -⟩ := hF.part hs'
  obtain ⟨-, ⟨⟨hx, hy⟩, -⟩, -⟩ := hF.part hs
  cases s with
  | loop l => exact hb.elim
  | band a' b' h =>
    have hoff : IsOffBands L k := by rcases hk with rfl | rfl <;> assumption
    obtain ⟨n0, n1⟩ := hoff _ hb
    simp [tie, n0, n1]
  | node x y tx ty =>
    have hk' : k ≠ x.1 ∧ k ≠ y.1 := by
      rw [← not_or]
      exact fun h => hne (Prod.ext_iff.1 (hF.node_unique hs' hs h hk)).2
    simp [tie, hk'.1, hk'.2]

variable [Fintype E]

include hF hs in
/-- Another part has no shear at a child of a node. -/
theorem shear_part_eq_zero {q' : E × Bool} {s : Branch E} (hs' : (q', s) ∈ parts T)
    (hne : s ≠ Branch.node a b A B) {k : E} (hk : k = a.1 ∨ k = b.1) : shear Γ s.vec k = 0 := by
  rw [shear_vec (hF.part hs').1, Pi.smul_apply, hF.tie_eq_zero hs hs' hne hk, smul_zero]

include hF hs in
/-- The shear of a node at its children. -/
theorem shear_node : shear Γ (Branch.node a b A B).vec a.1 = 2 ∧
    shear Γ (Branch.node a b A B).vec b.1 = -2 := by
  rw [shear_vec (hF.part hs).1]
  constructor <;> simp [tie, hF.fst_ne hs, (hF.fst_ne hs).symm]

include hF hs in
/-- Another part has another class. -/
theorem vec_ne {q' : E × Bool} {s : Branch E} (hs' : (q', s) ∈ parts T)
    (hne : s ≠ Branch.node a b A B) : s.vec ≠ (Branch.node a b A B).vec := fun e => by
  have h := hF.shear_part_eq_zero hs hs' hne (Or.inl rfl)
  rw [e, (hF.shear_node hs).1] at h
  omega

include hF hs in
/-- The parent of a node has no shear at its children. -/
theorem shear_parent (hN : ∀ h, N h → shear Γ h = 0) {p : E → ℤ}
    (hp : IsParent T (Branch.node a b A B) p) {k : E} (hk : k = a.1 ∨ k = b.1) :
    shear Γ p k = 0 := by
  rcases hp with ⟨q', x, y, tx, ty, hs', ht, rfl⟩ | ⟨c, hc, -, rfl⟩
  · refine hF.shear_part_eq_zero hs hs' (fun e => ?_) hk
    rcases ht with rfl | rfl
    exacts [Branch.ne_node_left _ _ _ _ e.symm, Branch.ne_node_right _ _ _ _ e.symm]
  · rw [hN _ (hF.tree c hc).2.2.2.2.2, Pi.zero_apply]

omit [Fintype E] in
/-- Every part has a parent: a class other than its own or the vector of an outer face. -/
theorem exists_isParent {q : E × Bool} {s : Branch E} (hs : (q, s) ∈ parts T) :
    ∃ p, IsParent T s p := by
  obtain ⟨c, hc, h⟩ := List.mem_flatMap.1 hs
  rcases List.mem_append.1 h with h | h
  · rcases Branch.exists_parent h with e | ⟨q', x, y, tx, ty, h', hst⟩
    · exact ⟨_, Or.inr ⟨c, hc, Or.inl (Prod.ext_iff.1 e).2, rfl⟩⟩
    · exact ⟨_, Or.inl ⟨q', x, y, tx, ty,
        List.mem_flatMap.2 ⟨c, hc, List.mem_append_left _ h'⟩, hst, rfl⟩⟩
  · rcases Branch.exists_parent h with e | ⟨q', x, y, tx, ty, h', hst⟩
    · exact ⟨_, Or.inr ⟨c, hc, Or.inr (Prod.ext_iff.1 e).2, rfl⟩⟩
    · exact ⟨_, Or.inl ⟨q', x, y, tx, ty,
        List.mem_flatMap.2 ⟨c, hc, List.mem_append_right _ h'⟩, hst, rfl⟩⟩

end IsFrame

end ConjectureProofs.FGDuality.Cut
