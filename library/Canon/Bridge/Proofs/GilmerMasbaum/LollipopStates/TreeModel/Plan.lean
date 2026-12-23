/-
The columns, depths and middles of the vertices of a lollipop tree above a row of holes.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.LollipopStates.TreeModel.Places
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.PetalStrands
import Canon.Bridge.Proofs.GilmerMasbaum.Standardisation.Standard

/-!
# Plans of trees above a row of holes

A plan gives every vertex the column of holes over it, its depth and the middle it is drawn at,
with what a drawing without crossings needs: vertices at one depth have separate columns, a leaf
has one hole and nothing above it, and the two children of a vertex share out its column from
its middle.

## Main definitions

* `Canon.TreePlan`: the plans.

## Main results

* `Canon.LollipopIncidence.exists_treePlan`: the two trees of an edge give one.
-/

noncomputable section

namespace Canon

open BHMVPlanar (petalCentre)

variable {nV nE g : ℕ}

/-- A plan of the vertices above a row of `g` holes, for the root edge `e₀` with its left end
`b₀`. -/
structure TreePlan (ends : Fin nE → Bool → Fin nV) (loop : Fin g → Fin nE)
    (slot : Fin nE → Bool → Fin 3) (π : Fin g ≃ Fin g) (e₀ : Fin nE) (b₀ : Bool) where
  /-- The number of holes before the column. -/
  col : Fin nV → ℕ
  /-- The number of holes in the column. -/
  len : Fin nV → ℕ
  /-- The depth. -/
  depth : Fin nV → ℕ
  /-- The middle. -/
  mid : Fin nV → ℝ
  /-- The column is among the holes. -/
  col_add_len : ∀ v, col v + len v ≤ g
  /-- The depth is less than the number of holes. -/
  depth_lt : ∀ v, depth v < g
  /-- The middle is in the column. -/
  mid_mem : ∀ v, 3 * (col v : ℝ) + 3 ≤ mid v ∧ mid v ≤ 3 * ((col v : ℝ) + len v)
  /-- The vertex of a loop is over its hole. -/
  leaf : ∀ i, col (ends (loop i) false) = π.symm i ∧ len (ends (loop i) false) = 1 ∧
    mid (ends (loop i) false) = petalCentre (π.symm i)
  /-- The ends of a loop are in the two upper slots. -/
  loop_slot : ∀ i b, slot (loop i) b ≠ 0
  /-- Vertices have separate columns unless the lower one is no vertex of a loop. -/
  separated : ∀ v w, v ≠ w → col v + len v ≤ col w ∨ col w + len w ≤ col v ∨
    ((∀ i, ends (loop i) false ≠ v) ∧ depth v < depth w) ∨
    ((∀ i, ends (loop i) false ≠ w) ∧ depth w < depth v)
  /-- An edge leaves the lower vertex on the side of the column of the upper one. -/
  edge : ∀ e ∉ Set.range loop, e ≠ e₀ → ∃ b, slot e b = 0 ∧ slot e (!b) ≠ 0 ∧
    depth (ends e b) = depth (ends e (!b)) + 1 ∧
    (col (ends e (!b)) ≤ col (ends e b) ∧
      col (ends e b) + len (ends e b) ≤ col (ends e (!b)) + len (ends e (!b))) ∧
    (slot e (!b) = 2 → mid (ends e (!b)) = 3 * ((col (ends e b) : ℝ) + len (ends e b)) + 3 / 2) ∧
    (slot e (!b) = 1 → mid (ends e (!b)) = 3 * (col (ends e b) : ℝ) + 3 / 2)
  /-- The roots are side by side at depth `0`. -/
  root : e₀ ∉ Set.range loop ∧ slot e₀ b₀ = 0 ∧ slot e₀ (!b₀) = 0 ∧ depth (ends e₀ b₀) = 0 ∧
    depth (ends e₀ (!b₀)) = 0 ∧
    col (ends e₀ b₀) + len (ends e₀ b₀) ≤ col (ends e₀ (!b₀))

namespace TreePlan

variable {ends : Fin nE → Bool → Fin nV} {loop : Fin g → Fin nE}
  {slot : Fin nE → Bool → Fin 3} {π : Fin g ≃ Fin g} {e₀ : Fin nE} {b₀ : Bool}
  (P : TreePlan ends loop slot π e₀ b₀)
include P

/-- Vertices at one depth have separate columns. -/
theorem columns_of_depth_eq {v w : Fin nV} (h : v ≠ w) (hd : P.depth v = P.depth w) :
    P.col v + P.len v ≤ P.col w ∨ P.col w + P.len w ≤ P.col v := by
  rcases P.separated v w h with h' | h' | h' | h' <;> omega

end TreePlan

namespace LollipopIncidence

open EdgeTree (InPair)

variable {ends : Fin nE → Bool → Fin nV} {loop : Fin g → Fin nE}
  {slot : Fin nE → Bool → Fin 3} (hI : LollipopIncidence ends loop slot)
include hI

/-- **The plan of two trees side by side**, with its values at their subtrees. -/
theorem exists_treePlan {L R : EdgeTree nE g} (hL : L.Hangs ends loop slot)
    (hR : R.Hangs ends loop slot) (hLR : R.label = (L.label.1, !L.label.2))
    (hLu : L.Upright slot) (hRu : R.Upright slot) {π : Fin g ≃ Fin g}
    (hπ : L.leaves ++ R.leaves = List.ofFn π) :
    ∃ P : TreePlan ends loop slot π L.label.1 L.label.2, ∀ S a b, InPair L R S a b →
      P.col (ends S.label.1 S.label.2) = a ∧ P.len (ends S.label.1 S.label.2) = S.leaves.length ∧
      P.depth (ends S.label.1 S.label.2) = b ∧
      match S with
      | .leaf h _ => P.mid (ends h.1 h.2) = 3 * ((a : ℝ) + 1)
      | .node h l _ => P.mid (ends h.1 h.2) = 3 * ((a : ℝ) + l.leaves.length) + 3 / 2 := by
  classical
  choose sub col depth hsub hv using hI.exists_inPair hL hR hLR
  have hval : ∀ S a b, InPair L R S a b →
      sub (ends S.label.1 S.label.2) = S ∧ col (ends S.label.1 S.label.2) = a ∧
        depth (ends S.label.1 S.label.2) = b := fun S a b h =>
    hI.inPair_unique hL hR hLR (hsub _) h (hv _)
  have hlen : (L.leaves ++ R.leaves).length = g := by rw [hπ, List.length_ofFn]
  set mid : Fin nV → ℝ := fun v => match sub v with
    | .leaf _ _ => 3 * ((col v : ℝ) + 1)
    | .node _ l _ => 3 * ((col v : ℝ) + l.leaves.length) + 3 / 2 with hmid
  have hmid' : ∀ S a b, InPair L R S a b → mid (ends S.label.1 S.label.2) =
      match S with
      | .leaf _ _ => 3 * ((a : ℝ) + 1)
      | .node _ l _ => 3 * ((a : ℝ) + l.leaves.length) + 3 / 2 := fun S a b h => by
    obtain ⟨h1, h2, -⟩ := hval S a b h
    simp only [hmid]
    rw [h1, h2]
  have hbr : ∀ v, (sub v).IsBranched → ∀ i, ends (loop i) false ≠ v := fun v ⟨h, l, r, e⟩ i e' => by
    have hN := (hsub v).hangs hL hR
    rw [e] at hN
    refine hI.node_ne_loop hN i ?_
    rw [e', ← hv v, e]
    rfl
  have hlenv : ∀ S a b, InPair L R S a b →
      (sub (ends S.label.1 S.label.2)).leaves.length = S.leaves.length := fun S a b h => by
    rw [(hval S a b h).1]
  have hleaf : ∀ i, col (ends (loop i) false) = π.symm i ∧
      (sub (ends (loop i) false)).leaves.length = 1 ∧
      mid (ends (loop i) false) = petalCentre (π.symm i) := fun i => by
    obtain ⟨h, b, hp, e⟩ := hI.exists_inPair_leaf hL hR hLR hπ i
    rw [← e]
    refine ⟨(hval _ _ _ hp).2.1, (hlenv _ _ _ hp).trans rfl, (hmid' _ _ _ hp).trans ?_⟩
    simp [petalCentre]
  have hloop : ∀ i b, slot (loop i) b ≠ 0 := fun i c h0 => by
    obtain ⟨h, b, hp, e⟩ := hI.exists_inPair_leaf hL hR hLR hπ i
    have heq := hI.slot_injective (loop i, c) h ((hI.ends_loop i c).trans e.symm)
      (h0.trans (hp.upright hLu hRu).slot_label.symm)
    exact (hp.hangs hL hR).label_notMem ⟨i, congrArg Prod.fst heq⟩
  refine ⟨⟨col, fun v => (sub v).leaves.length, depth, mid, fun v => ?_, fun v => ?_, fun v => ?_,
    hleaf, hloop, fun v w hvw => ?_, fun e he hne => ?_, ?_⟩, fun S a b h => ?_⟩
  · simpa only [hlen] using (hsub v).bounds.1
  · have := (hsub v).bounds.2
    have := (sub v).leaves_length_pos
    omega
  · rcases hS : sub v with ⟨h, i⟩ | ⟨h, l, r⟩
    · have : mid v = 3 * ((col v : ℝ) + 1) := by simp only [hmid, hS]
      simp only [this, EdgeTree.leaves, List.length_singleton, Nat.cast_one]
      constructor <;> linarith
    · have : mid v = 3 * ((col v : ℝ) + l.leaves.length) + 3 / 2 := by simp only [hmid, hS]
      have h1 : (1 : ℝ) ≤ l.leaves.length := by exact_mod_cast l.leaves_length_pos
      have h2 : (1 : ℝ) ≤ r.leaves.length := by exact_mod_cast r.leaves_length_pos
      simp only [this, EdgeTree.leaves, List.length_append, Nat.cast_add]
      constructor <;> linarith
  · rcases (hsub v).separated (hsub w) with ⟨e, -, -⟩ | h | h | h | h
    · exact absurd (by rw [← hv v, ← hv w, e]) hvw
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl ⟨hbr v h.1, h.2⟩))
    · exact .inr (.inr (.inr ⟨hbr w h.1, h.2⟩))
  · obtain ⟨S, a, b, hp, rfl, hb⟩ := hI.exists_inPair_of_edge hL hLR he hne hR
    obtain ⟨h, l, r, a', b', hP, hbb, hc⟩ := hp.parent hb
    obtain ⟨-, -, -, hlv, hrv, hls, hrs⟩ := hP.hangs hL hR
    obtain ⟨v1, v2, v3⟩ := hval _ _ _ hp
    obtain ⟨-, -, p3⟩ := hval _ _ _ hP
    have pm := hmid' _ _ _ hP
    have h0 : slot h.1 h.2 = 0 := (hP.upright hLu hRu).slot_label
    refine ⟨S.label.2, (hp.upright hLu hRu).slot_label, ?_⟩
    simp only [h0, zero_add] at hls hrs
    obtain ⟨-, p2, -⟩ := hval _ _ _ hP
    have pl : (sub (ends h.1 h.2)).leaves.length = l.leaves.length + r.leaves.length :=
      (hlenv _ _ _ hP).trans List.length_append
    rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [hlv, hls]
      refine ⟨by decide, by rw [v3, hbb]; exact congrArg (· + 1) p3.symm,
        ⟨by rw [v2]; exact p2.le, by rw [v1, v2, pl]; dsimp only [EdgeTree.label] at p2 ⊢; omega⟩,
        fun _ => ?_,
        fun h' => absurd h' (by decide)⟩
      rw [v2, v1]
      exact pm
    · rw [hrv, hrs]
      refine ⟨by decide, by rw [v3, hbb]; exact congrArg (· + 1) p3.symm,
        ⟨by rw [v2]; dsimp only [EdgeTree.label] at p2 ⊢; omega,
          by rw [v1, v2, pl]; dsimp only [EdgeTree.label] at p2 ⊢; omega⟩,
        fun h' => absurd h' (by decide), fun _ => ?_⟩
      rw [v2]
      push_cast
      exact pm
  · have hL0 : InPair L R L 0 0 := .inl (.here _ _ _)
    have hR0 : InPair L R R L.leaves.length 0 := .inr (.here _ _ _)
    obtain ⟨l1, l2, l3⟩ := hval _ _ _ hL0
    obtain ⟨r1, r2, r3⟩ := hval _ _ _ hR0
    have hR' : slot R.label.1 R.label.2 = 0 := hRu.slot_label
    rw [hLR] at r1 r2 r3 hR'
    refine ⟨hL.label_notMem, hLu.slot_label, hR', l3, r3, ?_⟩
    rw [l2, r2]
    simp [l1]
  · obtain ⟨h1, h2, h3⟩ := hval S a b h
    refine ⟨h2, hlenv S a b h, h3, ?_⟩
    have := hmid' S a b h
    cases S <;> exact this

end LollipopIncidence

end Canon

end
