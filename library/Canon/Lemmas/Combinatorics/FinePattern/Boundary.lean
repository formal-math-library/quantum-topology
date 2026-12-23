/-
The boundary of a fine subdivision.
-/
import Canon.Lemmas.Combinatorics.FinePattern.Subdivision
import Mathlib.GroupTheory.Perm.Basic

/-!
# Boundary lines in fine subdivisions

The boundary of a surface complex is given by a family of vertices `b : X → V` with a
permutation `σ` of `X`, the successor along the boundary: the boundary edges are
`{b x, b (σ x)}`. Lines and circles, and any number of them, are allowed.

Subdividing once makes the boundary induced: two boundary vertices are adjacent only if they are
consecutive. Subdividing twice also makes it convex for paths of two edges: two boundary
vertices that are not adjacent have no common neighbour off the boundary.

## Main definitions and results

* `FinePattern.IsBoundary`, `FinePattern.IsInducedBoundary`, `FinePattern.IsConvexBoundary`.
* `FinePattern.isInducedBoundary_fine`: after one subdivision the boundary is induced.
* `FinePattern.isConvexBoundary_fine`: the subdivision of a graph with induced boundary has
  convex boundary.
-/

universe u w

namespace FinePattern

variable {V : Type u} {X : Type w}

/-- A family of boundary lines and circles of at least three edges in a complex. -/
structure IsBoundary [DecidableEq V] (K : Set (Finset V)) (b : X → V) (σ : Equiv.Perm X) :
    Prop where
  /-- Distinct positions are distinct vertices. -/
  injective : Function.Injective b
  /-- Successors differ. -/
  apply_ne : ∀ x, σ x ≠ x
  /-- No circle has two edges. -/
  apply_apply_ne : ∀ x, σ (σ x) ≠ x
  /-- Consecutive positions span an edge. -/
  edge_mem : ∀ x, ({b x, b (σ x)} : Finset V) ∈ K

/-- A boundary that is an induced subgraph, with no circle of three edges. -/
structure IsInducedBoundary (G : SimpleGraph V) (b : X → V) (σ : Equiv.Perm X) : Prop where
  /-- Distinct positions are distinct vertices. -/
  injective : Function.Injective b
  /-- Successors differ. -/
  apply_ne : ∀ x, σ x ≠ x
  /-- No circle has two edges. -/
  apply_apply_ne : ∀ x, σ (σ x) ≠ x
  /-- No circle has three edges. -/
  apply_apply_apply_ne : ∀ x, σ (σ (σ x)) ≠ x
  /-- Adjacency on the boundary is succession. -/
  adj_iff : ∀ x y, G.Adj (b x) (b y) ↔ y = σ x ∨ x = σ y

/-- An induced boundary with which two-edge paths between nonadjacent boundary vertices run. -/
structure IsConvexBoundary (G : SimpleGraph V) (b : X → V) (σ : Equiv.Perm X) : Prop
    extends IsInducedBoundary G b σ where
  /-- Two nonadjacent boundary vertices have no common neighbour off the boundary. -/
  mem_range : ∀ x y q, x ≠ y → ¬G.Adj (b x) (b y) → G.Adj (b x) q → G.Adj (b y) q →
    q ∈ Set.range b

/-- The successor along a subdivided boundary: from a vertex to the middle of its edge, from the
middle to the end. -/
def doublePerm (σ : Equiv.Perm X) : Equiv.Perm (X × Bool) where
  toFun p := if p.2 then (σ p.1, false) else (p.1, true)
  invFun p := if p.2 then (p.1, false) else (σ.symm p.1, true)
  left_inv := by rintro ⟨x, _ | _⟩ <;> simp
  right_inv := by rintro ⟨x, _ | _⟩ <;> simp

@[simp] theorem doublePerm_false (σ : Equiv.Perm X) (x : X) :
    doublePerm σ (x, false) = (x, true) := rfl

@[simp] theorem doublePerm_true (σ : Equiv.Perm X) (x : X) :
    doublePerm σ (x, true) = (σ x, false) := rfl

theorem doublePerm_apply_ne {σ : Equiv.Perm X} (p : X × Bool) : doublePerm σ p ≠ p := by
  obtain ⟨x, _ | _⟩ := p <;> simp

theorem doublePerm_apply_apply_ne {σ : Equiv.Perm X} (hσ : ∀ x, σ x ≠ x) (p : X × Bool) :
    doublePerm σ (doublePerm σ p) ≠ p := by
  obtain ⟨x, _ | _⟩ := p <;> simp [hσ x]

theorem doublePerm_apply_apply_apply_ne {σ : Equiv.Perm X} (p : X × Bool) :
    doublePerm σ (doublePerm σ (doublePerm σ p)) ≠ p := by
  obtain ⟨x, _ | _⟩ := p <;> simp

variable [DecidableEq V]

/-- The subdivided boundary. -/
def fineBoundary {K : Set (Finset V)} {b : X → V} {σ : Equiv.Perm X} (h : IsBoundary K b σ) :
    X × Bool → FineVertex K
  | (x, false) => ⟨.old (b x), trivial⟩
  | (x, true) => ⟨.mid {b x, b (σ x)}, h.edge_mem x,
      Finset.card_pair fun e => h.apply_ne x (h.injective e).symm⟩

variable {K : Set (Finset V)} {b : X → V} {σ : Equiv.Perm X}

theorem IsBoundary.pair_injective (h : IsBoundary K b σ) {x y : X}
    (e : ({b x, b (σ x)} : Finset V) = {b y, b (σ y)}) : x = y := by
  have h₁ : b x = b y ∨ b x = b (σ y) := by
    simpa using e.subset (by simp : b x ∈ _)
  have h₂ : b (σ x) = b y ∨ b (σ x) = b (σ y) := by
    simpa using e.subset (by simp : b (σ x) ∈ _)
  rcases h₁ with h₁ | h₁
  · exact h.injective h₁
  rcases h₂ with h₂ | h₂
  · have hx := h.injective h₁
    have hy := h.injective h₂
    exact absurd (by rw [← hx]; exact hy) (h.apply_apply_ne y)
  · exact σ.injective (h.injective h₂)

theorem fineBoundary_injective (h : IsBoundary K b σ) :
    Function.Injective (fineBoundary h) := by
  rintro ⟨x, _ | _⟩ ⟨y, _ | _⟩ e <;> have e' := congrArg Subtype.val e <;>
    simp only [fineBoundary, Node.old.injEq, Node.mid.injEq, reduceCtorEq] at e'
  · rw [h.injective e']
  · rw [h.pair_injective e']

/-- A boundary vertex on the edge from `x` is `x` or its successor. -/
theorem IsBoundary.eq_or_eq (h : IsBoundary K b σ) {x y : X}
    (hy : b y ∈ ({b x, b (σ x)} : Finset V)) : y = x ∨ y = σ x := by
  rcases Finset.mem_insert.1 hy with e | e
  · exact .inl (h.injective e)
  · exact .inr (h.injective (Finset.mem_singleton.1 e))

/-- After one subdivision the boundary is induced. -/
theorem isInducedBoundary_fine (h : IsBoundary K b σ) :
    IsInducedBoundary (fineGraph K) (fineBoundary h) (doublePerm σ) where
  injective := fineBoundary_injective h
  apply_ne := doublePerm_apply_ne
  apply_apply_ne := doublePerm_apply_apply_ne h.apply_ne
  apply_apply_apply_ne := doublePerm_apply_apply_apply_ne
  adj_iff := by
    rintro ⟨x, _ | _⟩ ⟨y, _ | _⟩ <;>
      simp only [fineGraph_adj, fineBoundary, Node.Adjacent, doublePerm_false, doublePerm_true,
        Prod.mk.injEq, reduceCtorEq, and_false, or_self, and_true]
    · constructor
      · exact fun hx => (h.eq_or_eq hx).elim (fun e => .inl e.symm) .inr
      · rintro (rfl | rfl) <;> simp
    · constructor
      · exact fun hy => (h.eq_or_eq hy).elim (fun e => .inr e.symm) .inl
      · rintro (rfl | rfl) <;> simp

theorem IsInducedBoundary.toIsBoundary_cliques {G : SimpleGraph V}
    (h : IsInducedBoundary G b σ) : IsBoundary (cliques G) b σ where
  injective := h.injective
  apply_ne := h.apply_ne
  apply_apply_ne := h.apply_apply_ne
  edge_mem _ := pair_mem_cliques ((h.adj_iff _ _).2 (.inl rfl))

/-- The subdivision of a graph with induced boundary has convex boundary. -/
theorem isConvexBoundary_fine {G : SimpleGraph V} (h : IsInducedBoundary G b σ) :
    IsConvexBoundary (fineGraph (cliques G)) (fineBoundary h.toIsBoundary_cliques)
      (doublePerm σ) where
  toIsInducedBoundary := isInducedBoundary_fine _
  mem_range := by
    have hb := h.toIsBoundary_cliques
    rintro ⟨x, _ | _⟩ ⟨y, _ | _⟩ ⟨q, vq⟩ hxy hnadj hxq hyq <;>
      simp only [fineGraph_adj, fineBoundary, ne_eq, Prod.mk.injEq, and_true, reduceCtorEq,
        and_false] at hxy hxq hyq hnadj <;>
      cases q <;> simp only [Node.Adjacent, Node.IsValid] at hxq hyq vq
    · -- two vertices: their common middle is that of a boundary edge
      rename_i e
      have hne : b x ≠ b y := fun e' => hxy (h.injective e')
      have hadj : G.Adj (b x) (b y) := vq.1.2 hxq hyq hne
      rcases (h.adj_iff x y).1 hadj with rfl | rfl
      · exact ⟨(x, true), Subtype.ext (congrArg Node.mid
          (pair_eq_of_mem (Finset.card_pair hne) vq.2 hne (by simp) (by simp) hxq hyq))⟩
      · exact ⟨(y, true), Subtype.ext (congrArg Node.mid
          (pair_eq_of_mem (Finset.card_pair (Ne.symm hne)) vq.2 (Ne.symm hne) (by simp) (by simp)
            hyq hxq))⟩
    · exact absurd (h.injective (hxq.trans hyq.symm)) hxy
    · rename_i t a
      obtain ⟨-, ha⟩ := hyq
      exact absurd (hxq ▸ ha) hnadj
    · rename_i t a
      obtain ⟨-, ha⟩ := hxq
      exact absurd (hyq ▸ ha) hnadj
    · -- two middles: the common corner is their common end
      rename_i a
      have hx' : a = b x ∨ a = b (σ x) := by simpa using hxq
      rcases hx' with rfl | rfl
      · exact ⟨(x, false), rfl⟩
      · exact ⟨(σ x, false), rfl⟩
    · rename_i t a
      obtain ⟨hxt, hxa⟩ := hxq
      obtain ⟨hyt, hya⟩ := hyq
      exfalso
      have hcl : ∀ u ∈ t, ∀ v ∈ t, u ≠ v → G.Adj u v := fun u hu v hv hne => vq.1.2 hu hv hne
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxa hya
      have key : ∀ z, b z ∈ t → b (σ (σ z)) ∈ t → False := fun z hz hz' => by
        have hadj := hcl _ hz _ hz' fun e' => h.apply_apply_ne z (h.injective e').symm
        rcases (h.adj_iff z (σ (σ z))).1 hadj with e' | e'
        · exact h.apply_ne z (σ.injective e')
        · exact h.apply_apply_apply_ne z e'.symm
      have hx1 : b x ∈ t := hxt (by simp)
      have hx2 : b (σ x) ∈ t := hxt (by simp)
      have hy1 : b y ∈ t := hyt (by simp)
      have hy2 : b (σ y) ∈ t := hyt (by simp)
      rcases hxa with rfl | rfl <;> rcases hya with e' | e' <;> have e'' := h.injective e'
      · exact hxy e''
      · exact key y hy1 (e'' ▸ hx2)
      · exact key x hx1 (e'' ▸ hy2)
      · exact hxy (σ.injective e'')

end FinePattern
