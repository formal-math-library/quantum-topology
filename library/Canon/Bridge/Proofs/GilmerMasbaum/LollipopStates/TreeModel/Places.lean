/-
The places of the vertices of two trees above a row of holes.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.TreeShape
import Mathlib.Data.List.OfFn

/-!
# Places in a row

The leaves of the two trees of an edge are numbered from the left.  A subtree then has a place:
the number of leaves before it and its depth.  Every vertex is the upper end of exactly one
subtree; two subtrees have separate leaves unless one is inside the other, and then it is deeper
and the other is no leaf.

## Main definitions

* `Canon.EdgeTree.Upright`: the ends away from the root are in the slot `0`;
* `Canon.EdgeTree.Placed`, `Canon.EdgeTree.InPair`: the subtrees with their places.

## Main results

* `Canon.LollipopIncidence.exists_inPair`, `Canon.LollipopIncidence.inPair_unique`;
* `Canon.EdgeTree.InPair.separated`, `Canon.LollipopIncidence.inPair_leaf`.
-/

noncomputable section

open Relation

namespace Canon

variable {nV nE g : ℕ} {ends : Fin nE → Bool → Fin nV} {loop : Fin g → Fin nE}
  {slot : Fin nE → Bool → Fin 3}

namespace EdgeTree

variable (slot) in
/-- At every vertex the end of the edge towards the root is in the slot `0`. -/
def Upright : EdgeTree nE g → Prop
  | .leaf h _ => slot h.1 h.2 = 0
  | .node h l r => slot h.1 h.2 = 0 ∧ l.Upright ∧ r.Upright

/-- The tree has two children. -/
def IsBranched (T : EdgeTree nE g) : Prop := ∃ h l r, T = .node h l r

/-- `Placed T k d S a b`: when `T` has `k` leaves before it and depth `d`, its subtree `S` has `a`
leaves before it and depth `b`. -/
inductive Placed : EdgeTree nE g → ℕ → ℕ → EdgeTree nE g → ℕ → ℕ → Prop
  | here (T : EdgeTree nE g) (k d : ℕ) : Placed T k d T k d
  | left {h : Fin nE × Bool} {l r S : EdgeTree nE g} {k d a b : ℕ} :
      Placed l k (d + 1) S a b → Placed (.node h l r) k d S a b
  | right {h : Fin nE × Bool} {l r S : EdgeTree nE g} {k d a b : ℕ} :
      Placed r (k + l.leaves.length) (d + 1) S a b → Placed (.node h l r) k d S a b

/-- A tree has a leaf. -/
theorem leaves_length_pos : ∀ T : EdgeTree nE g, 1 ≤ T.leaves.length
  | .leaf _ _ => le_rfl
  | .node _ l r => by
    have := leaves_length_pos l
    simp only [leaves, List.length_append]
    omega

/-- The slot at the upper end of an upright tree. -/
theorem Upright.slot_label : ∀ {T : EdgeTree nE g}, T.Upright slot → slot T.label.1 T.label.2 = 0
  | .leaf _ _, h => h
  | .node _ _ _, h => h.1

variable {T S : EdgeTree nE g} {k d a b : ℕ}

/-- The leaves of a subtree are among those of the tree, and it is no deeper than they allow. -/
theorem Placed.bounds (hS : Placed T k d S a b) :
    k ≤ a ∧ a + S.leaves.length ≤ k + T.leaves.length ∧ d ≤ b ∧
      b + S.leaves.length ≤ d + T.leaves.length ∧ (b = d → S = T ∧ a = k) := by
  induction hS with
  | here => exact ⟨le_rfl, le_rfl, le_rfl, le_rfl, fun _ => ⟨rfl, rfl⟩⟩
  | @left h l r S k d a b _ ih =>
    obtain ⟨h1, h2, h3, h4, -⟩ := ih
    have := leaves_length_pos r
    refine ⟨h1, ?_, by omega, ?_, fun e => absurd e (by omega)⟩ <;>
      simp only [leaves, List.length_append] <;> omega
  | @right h l r S k d a b _ ih =>
    obtain ⟨h1, h2, h3, h4, -⟩ := ih
    have := leaves_length_pos l
    refine ⟨by omega, ?_, by omega, ?_, fun e => absurd e (by omega)⟩ <;>
      simp only [leaves, List.length_append] <;> omega

/-- A child of a placed vertex is placed. -/
theorem Placed.children {h : Fin nE × Bool} {l r : EdgeTree nE g}
    (hS : Placed T k d (.node h l r) a b) :
    Placed T k d l a (b + 1) ∧ Placed T k d r (a + l.leaves.length) (b + 1) := by
  generalize hN : EdgeTree.node h l r = N at hS
  induction hS with
  | here T k d =>
    subst hN
    exact ⟨.left (.here _ _ _), .right (.here _ _ _)⟩
  | left _ ih => exact ⟨.left (ih hN).1, .left (ih hN).2⟩
  | right _ ih => exact ⟨.right (ih hN).1, .right (ih hN).2⟩

/-- A subtree other than the whole is a child. -/
theorem Placed.parent (hS : Placed T k d S a b) :
    (S = T ∧ a = k ∧ b = d) ∨ ∃ h l r a' b', Placed T k d (.node h l r) a' b' ∧ b = b' + 1 ∧
      (S = l ∧ a = a' ∨ S = r ∧ a = a' + l.leaves.length) := by
  induction hS with
  | here => exact .inl ⟨rfl, rfl, rfl⟩
  | @left h l r S k d a b _ ih =>
    rcases ih with ⟨rfl, rfl, rfl⟩ | ⟨h', l', r', a', b', hp, hb, hc⟩
    · exact .inr ⟨h, _, r, a, d, .here _ _ _, rfl, .inl ⟨rfl, rfl⟩⟩
    · exact .inr ⟨h', l', r', a', b', .left hp, hb, hc⟩
  | @right h l r S k d a b _ ih =>
    rcases ih with ⟨rfl, rfl, rfl⟩ | ⟨h', l', r', a', b', hp, hb, hc⟩
    · exact .inr ⟨h, l, _, k, d, .here _ _ _, rfl, .inr ⟨rfl, rfl⟩⟩
    · exact .inr ⟨h', l', r', a', b', .right hp, hb, hc⟩

/-- A subtree of a hanging tree hangs. -/
theorem Placed.hangs (hS : Placed T k d S a b) (hT : T.Hangs ends loop slot) :
    S.Hangs ends loop slot := by
  induction hS with
  | here => exact hT
  | left _ ih => exact ih hT.2.1
  | right _ ih => exact ih hT.2.2.1

/-- A subtree of an upright tree is upright. -/
theorem Placed.upright (hS : Placed T k d S a b) (hT : T.Upright slot) : S.Upright slot := by
  induction hS with
  | here => exact hT
  | left _ ih => exact ih hT.2.1
  | right _ ih => exact ih hT.2.2

/-- The loop of a leaf stands at its place among the leaves. -/
theorem Placed.getElem?_leaf {h : Fin nE × Bool} {i : Fin g}
    (hS : Placed T k d (.leaf h i) a b) : T.leaves[a - k]? = some i := by
  generalize hN : EdgeTree.leaf h i = N at hS
  induction hS with
  | here T k d =>
    subst hN
    simp [leaves]
  | @left h l r S k d a b hS ih =>
    have hb := hS.bounds
    have := leaves_length_pos S
    rw [leaves, List.getElem?_append_left (by omega)]
    exact ih hN
  | @right h l r S k d a b hS ih =>
    have hb := hS.bounds
    rw [leaves, List.getElem?_append_right (by omega), show a - k - l.leaves.length =
      a - (k + l.leaves.length) by omega]
    exact ih hN

/-- Two subtrees are equal, have separate leaves, or are one inside the other. -/
theorem Placed.separated {S' : EdgeTree nE g} {a' b' : ℕ} (hS : Placed T k d S a b)
    (hS' : Placed T k d S' a' b') :
    (S = S' ∧ a = a' ∧ b = b') ∨ a + S.leaves.length ≤ a' ∨ a' + S'.leaves.length ≤ a ∨
      (S.IsBranched ∧ b < b') ∨ (S'.IsBranched ∧ b' < b) := by
  induction hS generalizing S' a' b' with
  | here T k d =>
    rcases T with ⟨h, i⟩ | ⟨h, l, r⟩
    · cases hS'
      exact .inl ⟨rfl, rfl, rfl⟩
    · obtain ⟨-, -, h3, -, h5⟩ := hS'.bounds
      by_cases hb : b' = d
      · obtain ⟨rfl, rfl⟩ := h5 hb
        exact .inl ⟨rfl, rfl, hb.symm⟩
      · exact .inr (.inr (.inr (.inl ⟨⟨h, l, r, rfl⟩, by omega⟩)))
  | @left h l r S k d a b hS ih =>
    obtain ⟨h1, h2, h3, -⟩ := hS.bounds
    cases hS' with
    | here => exact .inr (.inr (.inr (.inr ⟨⟨_, _, _, rfl⟩, by omega⟩)))
    | left hS' => exact ih hS'
    | right hS' =>
      obtain ⟨h1', -⟩ := hS'.bounds
      exact .inr (.inl (by omega))
  | @right h l r S k d a b hS ih =>
    obtain ⟨h1, h2, h3, -⟩ := hS.bounds
    cases hS' with
    | here => exact .inr (.inr (.inr (.inr ⟨⟨_, _, _, rfl⟩, by omega⟩)))
    | left hS' =>
      obtain ⟨-, h2', -⟩ := hS'.bounds
      exact .inr (.inr (.inl (by omega)))
    | right hS' => exact ih hS'

/-- A subtree of one of two trees side by side, with its place. -/
def InPair (L R S : EdgeTree nE g) (a b : ℕ) : Prop :=
  Placed L 0 0 S a b ∨ Placed R L.leaves.length 0 S a b

variable {L R : EdgeTree nE g}

/-- The leaves of a subtree are among all the leaves, and it is no deeper than they allow. -/
theorem InPair.bounds (hS : InPair L R S a b) :
    a + S.leaves.length ≤ (L.leaves ++ R.leaves).length ∧
      b + S.leaves.length ≤ (L.leaves ++ R.leaves).length := by
  rw [List.length_append]
  rcases hS with h | h <;> obtain ⟨-, h2, -, h4, -⟩ := h.bounds <;> constructor <;> omega

/-- A subtree of depth `0` is one of the two trees. -/
theorem InPair.eq_of_depth_zero (hS : InPair L R S a b) (hb : b = 0) :
    (S = L ∧ a = 0) ∨ S = R ∧ a = L.leaves.length :=
  hS.imp (fun h => h.bounds.2.2.2.2 hb) fun h => h.bounds.2.2.2.2 hb

/-- A child of a placed vertex is placed. -/
theorem InPair.children {h : Fin nE × Bool} {l r : EdgeTree nE g}
    (hS : InPair L R (.node h l r) a b) :
    InPair L R l a (b + 1) ∧ InPair L R r (a + l.leaves.length) (b + 1) :=
  hS.elim (fun h => ⟨.inl h.children.1, .inl h.children.2⟩)
    fun h => ⟨.inr h.children.1, .inr h.children.2⟩

/-- A deeper subtree is a child. -/
theorem InPair.parent (hS : InPair L R S a b) (hb : 0 < b) :
    ∃ h l r a' b', InPair L R (.node h l r) a' b' ∧ b = b' + 1 ∧
      (S = l ∧ a = a' ∨ S = r ∧ a = a' + l.leaves.length) := by
  rcases hS with hS | hS
  · rcases hS.parent with ⟨-, -, h⟩ | ⟨h, l, r, a', b', hp, hr⟩
    · omega
    · exact ⟨h, l, r, a', b', .inl hp, hr⟩
  · rcases hS.parent with ⟨-, -, h⟩ | ⟨h, l, r, a', b', hp, hr⟩
    · omega
    · exact ⟨h, l, r, a', b', .inr hp, hr⟩

/-- Two subtrees are equal, have separate leaves, or are one inside the other. -/
theorem InPair.separated {S' : EdgeTree nE g} {a' b' : ℕ} (hS : InPair L R S a b)
    (hS' : InPair L R S' a' b') :
    (S = S' ∧ a = a' ∧ b = b') ∨ a + S.leaves.length ≤ a' ∨ a' + S'.leaves.length ≤ a ∨
      (S.IsBranched ∧ b < b') ∨ (S'.IsBranched ∧ b' < b) := by
  rcases hS with h | h <;> rcases hS' with h' | h'
  · exact h.separated h'
  · exact .inr (.inl (by linarith [h.bounds.2.1, h'.bounds.1]))
  · exact .inr (.inr (.inl (by linarith [h'.bounds.2.1, h.bounds.1])))
  · exact h.separated h'

/-- A subtree of two hanging trees hangs. -/
theorem InPair.hangs (hS : InPair L R S a b) (hL : L.Hangs ends loop slot)
    (hR : R.Hangs ends loop slot) : S.Hangs ends loop slot :=
  hS.elim (fun h => h.hangs hL) fun h => h.hangs hR

/-- A subtree of two upright trees is upright. -/
theorem InPair.upright (hS : InPair L R S a b) (hL : L.Upright slot)
    (hR : R.Upright slot) : S.Upright slot :=
  hS.elim (fun h => h.upright hL) fun h => h.upright hR

/-- The loop of a leaf stands at its place among all the leaves. -/
theorem InPair.getElem?_leaf {h : Fin nE × Bool} {i : Fin g}
    (hS : InPair L R (.leaf h i) a b) : (L.leaves ++ R.leaves)[a]? = some i := by
  rcases hS with hS | hS
  · obtain ⟨-, h2, -⟩ := hS.bounds
    have := hS.getElem?_leaf
    simp only [leaves, List.length_singleton] at h2
    rw [List.getElem?_append_left (by omega)]
    simpa using this
  · rw [List.getElem?_append_right hS.bounds.1]
    exact hS.getElem?_leaf

end EdgeTree

namespace LollipopIncidence

open EdgeTree (Side Placed InPair)

variable (hI : LollipopIncidence ends loop slot)
include hI

/-- The upper end of a subtree is beyond the root edge. -/
theorem side_of_placed {T S : EdgeTree nE g} {k d a b : ℕ} (hS : Placed T k d S a b)
    (hT : T.Hangs ends loop slot) : Side ends loop T.label (ends S.label.1 S.label.2) := by
  induction hS with
  | here => exact .refl
  | left _ ih => exact hI.side_of_node_left hT (ih hT.2.1)
  | right _ ih => exact hI.side_of_node_right hT (ih hT.2.2.1)

/-- Subtrees with one upper end are equal and in one place. -/
theorem placed_unique {T S S' : EdgeTree nE g} {k d a b a' b' : ℕ} (hT : T.Hangs ends loop slot)
    (hS : Placed T k d S a b) (hS' : Placed T k d S' a' b')
    (hv : ends S.label.1 S.label.2 = ends S'.label.1 S'.label.2) :
    S = S' ∧ a = a' ∧ b = b' := by
  induction hS generalizing S' a' b' with
  | here T k d =>
    cases hS' with
    | here => exact ⟨rfl, rfl, rfl⟩
    | @left h l r S k d a b hS' =>
      exact absurd (hv ▸ hI.side_of_placed hS' hT.2.1) fun hs =>
        hI.not_reach hT.2.1.label_notMem l.label.2 (by rw [hT.2.2.2.1]; exact hs)
    | @right h l r S k d a b hS' =>
      exact absurd (hv ▸ hI.side_of_placed hS' hT.2.2.1) fun hs =>
        hI.not_reach hT.2.2.1.label_notMem r.label.2 (by rw [hT.2.2.2.2.1]; exact hs)
  | @left h l r S k d a b hS ih =>
    cases hS' with
    | here =>
      exact absurd (hv ▸ hI.side_of_placed hS hT.2.1) fun hs =>
        hI.not_reach hT.2.1.label_notMem l.label.2 (by rw [hT.2.2.2.1]; exact hs)
    | left hS' => exact ih hT.2.1 hS' hv
    | right hS' =>
      refine absurd (hI.side_of_placed hS' hT.2.2.1) fun hs => ?_
      exact hI.side_disjoint (h := (l.label.1, !l.label.2)) (h' := (r.label.1, !r.label.2))
        hT.2.1.label_notMem hT.2.2.1.label_notMem (hI.node_ne hT).2.2
        (hT.2.2.2.1.trans hT.2.2.2.2.1.symm)
        (by rw [Bool.not_not]; exact hv ▸ hI.side_of_placed hS hT.2.1)
        (by rw [Bool.not_not]; exact hs)
  | @right h l r S k d a b hS ih =>
    cases hS' with
    | here =>
      exact absurd (hv ▸ hI.side_of_placed hS hT.2.2.1) fun hs =>
        hI.not_reach hT.2.2.1.label_notMem r.label.2 (by rw [hT.2.2.2.2.1]; exact hs)
    | left hS' =>
      refine absurd (hI.side_of_placed hS' hT.2.1) fun hs => ?_
      exact hI.side_disjoint (h := (l.label.1, !l.label.2)) (h' := (r.label.1, !r.label.2))
        hT.2.1.label_notMem hT.2.2.1.label_notMem (hI.node_ne hT).2.2
        (hT.2.2.2.1.trans hT.2.2.2.2.1.symm)
        (by rw [Bool.not_not]; exact hs)
        (by rw [Bool.not_not]; exact hv ▸ hI.side_of_placed hS hT.2.2.1)
    | right hS' => exact ih hT.2.2.1 hS' hv

/-- Every vertex beyond the root edge is the upper end of a subtree. -/
theorem exists_placed : ∀ {T : EdgeTree nE g}, T.Hangs ends loop slot → ∀ {x : Fin nV},
    Side ends loop T.label x → ∀ k d,
      ∃ S a b, Placed T k d S a b ∧ ends S.label.1 S.label.2 = x
  | .leaf _ _, hT, _, hx, k, d => ⟨_, k, d, .here _ _ _, (hI.side_leaf hT hx).symm⟩
  | .node _ l r, hT, _, hx, k, d => by
    rcases hI.side_node hT hx with rfl | hl | hr
    · exact ⟨_, k, d, .here _ _ _, rfl⟩
    · obtain ⟨S, a, b, h, e⟩ := exists_placed hT.2.1 hl k (d + 1)
      exact ⟨S, a, b, .left h, e⟩
    · obtain ⟨S, a, b, h, e⟩ := exists_placed hT.2.2.1 hr (k + l.leaves.length) (d + 1)
      exact ⟨S, a, b, .right h, e⟩

variable {L R : EdgeTree nE g} (hL : L.Hangs ends loop slot) (hR : R.Hangs ends loop slot)
  (hLR : R.label = (L.label.1, !L.label.2))
include hL hR hLR

/-- Every vertex is the upper end of a subtree. -/
theorem exists_inPair (x : Fin nV) :
    ∃ S a b, InPair L R S a b ∧ ends S.label.1 S.label.2 = x := by
  rcases hI.side_or hL.label_notMem L.label.2 x with h | h
  · obtain ⟨S, a, b, hp, e⟩ := hI.exists_placed hL h 0 0
    exact ⟨S, a, b, .inl hp, e⟩
  · obtain ⟨S, a, b, hp, e⟩ := hI.exists_placed hR (hLR ▸ h) L.leaves.length 0
    exact ⟨S, a, b, .inr hp, e⟩

/-- Subtrees with one upper end are equal and in one place. -/
theorem inPair_unique {S S' : EdgeTree nE g} {a b a' b' : ℕ} (hS : InPair L R S a b)
    (hS' : InPair L R S' a' b') (hv : ends S.label.1 S.label.2 = ends S'.label.1 S'.label.2) :
    S = S' ∧ a = a' ∧ b = b' := by
  have key : ∀ {S S' : EdgeTree nE g} {a b a' b' : ℕ}, Placed L 0 0 S a b →
      Placed R L.leaves.length 0 S' a' b' →
        ends S.label.1 S.label.2 ≠ ends S'.label.1 S'.label.2 := fun h h' e => by
    have h1 := hI.side_of_placed h hL
    have h2 := hI.side_of_placed h' hR
    rw [hLR, ← e] at h2
    exact hI.not_reach hL.label_notMem L.label.2 (h1.trans (LollipopIncidence.reach_symm h2))
  rcases hS with h | h <;> rcases hS' with h' | h'
  · exact hI.placed_unique hL h h' hv
  · exact absurd hv (key h h')
  · exact absurd hv.symm (key h' h)
  · exact hI.placed_unique hR h h' hv

omit hR in
/-- An edge that is neither a loop nor that of the roots is the lower edge of a subtree. -/
theorem exists_inPair_of_edge {e : Fin nE} (he : e ∉ Set.range loop) (hne : e ≠ L.label.1)
    (hR : R.Hangs ends loop slot) :
    ∃ S a b, InPair L R S a b ∧ S.label.1 = e ∧ 0 < b := by
  have key : ∀ (T : EdgeTree nE g) (k d : ℕ), e ∈ T.edges →
      ∃ S a b, Placed T k d S a b ∧ S.label.1 = e := by
    intro T
    induction T with
    | leaf h i =>
      intro k d hm
      exact ⟨_, k, d, .here _ _ _, (List.mem_singleton.1 hm).symm⟩
    | node h l r ihl ihr =>
      intro k d hm
      rcases List.mem_cons.1 hm with rfl | hm
      · exact ⟨_, k, d, .here _ _ _, rfl⟩
      rcases List.mem_append.1 hm with hm | hm
      · obtain ⟨S, a, b, hp, e'⟩ := ihl k (d + 1) hm
        exact ⟨S, a, b, .left hp, e'⟩
      · obtain ⟨S, a, b, hp, e'⟩ := ihr (k + l.leaves.length) (d + 1) hm
        exact ⟨S, a, b, .right hp, e'⟩
  have fin : ∀ S a b, InPair L R S a b → S.label.1 = e → 0 < b := fun S a b hp hSe => by
    by_contra hb
    rcases hp.eq_of_depth_zero (by omega) with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact hne hSe.symm
    · exact hne (by rw [← hSe, hLR])
  rcases hI.mem_edges_or hL hR hLR he with h | h
  · obtain ⟨S, a, b, hp, hSe⟩ := key L 0 0 h
    exact ⟨S, a, b, .inl hp, hSe, fin S a b (.inl hp) hSe⟩
  · obtain ⟨S, a, b, hp, hSe⟩ := key R L.leaves.length 0 h
    exact ⟨S, a, b, .inr hp, hSe, fin S a b (.inr hp) hSe⟩

variable {π : Fin g ≃ Fin g} (hπ : L.leaves ++ R.leaves = List.ofFn π)
include hπ

omit hI hL hR hLR in
/-- A leaf stands at the number of its loop in the order of the leaves. -/
theorem inPair_leaf {h : Fin nE × Bool} {i : Fin g} {a b : ℕ}
    (hS : InPair L R (.leaf h i) a b) : a = π.symm i := by
  have := hS.getElem?_leaf
  rw [hπ, List.getElem?_ofFn] at this
  split_ifs at this with ha
  rw [← Option.some.inj this, π.symm_apply_apply]

/-- The vertex of a loop is the upper end of its leaf. -/
theorem exists_inPair_leaf (i : Fin g) :
    ∃ h b, InPair L R (.leaf h i) (π.symm i) b ∧ ends h.1 h.2 = ends (loop i) false := by
  obtain ⟨S, a, b, hp, e⟩ := hI.exists_inPair hL hR hLR (ends (loop i) false)
  rcases S with ⟨h, j⟩ | ⟨h, l, r⟩
  · have hT := hp.hangs hL hR
    obtain rfl : j = i := by
      rcases hI.eq_or_loop (h' := (loop i, false)) hT.1 hT.2 e.symm with e' | e'
      · exact absurd ⟨i, congrArg Prod.fst e'⟩ hT.1
      · exact (hI.loop_injective e').symm
    exact ⟨h, b, inPair_leaf hπ hp ▸ hp, e⟩
  · exact absurd e (hI.node_ne_loop (hp.hangs hL hR) i)

end LollipopIncidence

end Canon

end
