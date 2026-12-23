/-
Traces of later surfaces in fine subdivisions, and shifted labels.
-/
import Canon.Lemmas.Combinatorics.FinePattern.Attach

/-!
# Traces in fine subdivisions

A trace is a graph of edges `Γ` of the complex, along which later surfaces will cut. Its vertices
in the subdivision are those of `Γ` and the middles of its edges. They span exactly the subdivided
graph, and after a second subdivision two nonadjacent ones have no common neighbour off it.

Shifted labels: if the boundary of a new surface runs through the old faces `v y`, doubling it and
labelling both halves around the position of `y` by `v y` puts that position inside `v y`, so a
trace that ends there continues in that face only.

## Main results

* `FinePattern.traceVertices`, `FinePattern.adj_traceVertices`.
* `FinePattern.IsConvexSet`, `FinePattern.isConvexSet_trace`.
* `FinePattern.shiftLabel`, `FinePattern.shiftLabel_eq_or_adj`, `FinePattern.touches_centre`.
-/

universe u v w

namespace FinePattern

variable {V : Type u} [DecidableEq V] {K : Set (Finset V)}

/-- The vertices of a trace in the subdivision. -/
def traceVertices (Γ : Set (Finset V)) : Set (FineVertex K) :=
  {x | (∃ a, x.1 = .old a ∧ ∃ e ∈ Γ, a ∈ e) ∨ ∃ e ∈ Γ, x.1 = .mid e}

omit [DecidableEq V] in
/-- Adjacent vertices of a trace are a middle and an end of one of its edges. -/
theorem adj_traceVertices {Γ : Set (Finset V)} {x y : FineVertex K} (hx : x ∈ traceVertices Γ)
    (hy : y ∈ traceVertices Γ) (h : (fineGraph K).Adj x y) :
    ∃ e ∈ Γ, ∃ a ∈ e, (x.1 = .old a ∧ y.1 = .mid e) ∨ (y.1 = .old a ∧ x.1 = .mid e) := by
  rw [fineGraph_adj] at h
  rcases hx with ⟨a, hx, -⟩ | ⟨e, he, hx⟩ <;> rcases hy with ⟨c, hy, -⟩ | ⟨f, hf, hy⟩ <;>
    simp only [hx, hy, Node.Adjacent] at h
  · exact ⟨f, hf, a, h, .inl ⟨hx, hy⟩⟩
  · exact ⟨e, he, c, h, .inr ⟨hy, hx⟩⟩

omit [DecidableEq V] in
/-- No three trace vertices are pairwise adjacent. -/
theorem traceVertices_triangleFree {Γ : Set (Finset V)} {x y z : FineVertex K}
    (hx : x ∈ traceVertices Γ) (hy : y ∈ traceVertices Γ) (hz : z ∈ traceVertices Γ)
    (hxy : (fineGraph K).Adj x y) (hyz : (fineGraph K).Adj y z) (hxz : (fineGraph K).Adj x z) :
    False := by
  obtain ⟨_, _, _, _, h₁⟩ := adj_traceVertices hx hy hxy
  obtain ⟨_, _, _, _, h₂⟩ := adj_traceVertices hy hz hyz
  obtain ⟨_, _, _, _, h₃⟩ := adj_traceVertices hx hz hxz
  grind

/-- A set of vertices with which two-edge paths between two nonadjacent members run. -/
def IsConvexSet {W : Type u} (G : SimpleGraph W) (S : Set W) : Prop :=
  ∀ ⦃x y q⦄, x ∈ S → y ∈ S → x ≠ y → ¬G.Adj x y → G.Adj x q → G.Adj y q → q ∈ S

/-- The edges of a graph inside a set of vertices. -/
def edgesWithin (G : SimpleGraph V) (S : Set V) : Set (Finset V) :=
  {e | ∃ a ∈ S, ∃ c ∈ S, G.Adj a c ∧ e = {a, c}}

/-- After subdividing again a trace whose vertices span no triangle is convex. -/
theorem isConvexSet_trace {G : SimpleGraph V} {S : Set V}
    (hS : ∀ ⦃a c d⦄, a ∈ S → c ∈ S → d ∈ S → G.Adj a c → G.Adj c d → G.Adj a d → False) :
    IsConvexSet (fineGraph (cliques G))
      (traceVertices (K := cliques G) (edgesWithin G S)) := by
  rintro ⟨x, vx⟩ ⟨y, vy⟩ ⟨q, vq⟩ hx hy hxy hn hxq hyq
  simp only [fineGraph_adj, ne_eq, Subtype.mk.injEq] at hxy hn hxq hyq
  simp only [traceVertices, Set.mem_ofPred_eq] at hx hy ⊢
  rcases hx with ⟨a, rfl, e₁, ⟨a₁, ha₁, c₁, hc₁, hac₁, rfl⟩, hae⟩ |
      ⟨e, ⟨a₁, ha₁, c₁, hc₁, hac₁, rfl⟩, rfl⟩ <;>
    rcases hy with ⟨a', rfl, e₂, ⟨a₂, ha₂, c₂, hc₂, hac₂, rfl⟩, hae'⟩ |
      ⟨e', ⟨a₂, ha₂, c₂, hc₂, hac₂, rfl⟩, rfl⟩ <;>
    cases q <;> simp only [Node.Adjacent, Node.IsValid] at hxq hyq vq hn
  case inl.inl.mid =>
    rename_i f
    have hne : a ≠ a' := fun e => hxy (congrArg _ e)
    have hS' : a ∈ S ∧ a' ∈ S := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hae hae'
      constructor <;> grind
    exact .inr ⟨f, ⟨a, hS'.1, a', hS'.2, vq.1.2 hxq hyq hne,
      pair_eq_of_mem vq.2 (Finset.card_pair hne) hne hxq hyq (by simp) (by simp)⟩, rfl⟩
  case inl.inl.inner => exact absurd (congrArg _ (hxq.trans hyq.symm)) hxy
  case inl.inr.inner => exact absurd (hxq ▸ hyq.2) hn
  case inr.inl.inner => exact absurd (hyq ▸ hxq.2) hn
  case inr.inr.old =>
    rename_i a
    exact .inl ⟨a, rfl, _, ⟨a₁, ha₁, c₁, hc₁, hac₁, rfl⟩, hxq⟩
  case inr.inr.inner =>
    exfalso
    have hcl : ∀ {u v}, u ∈ ({a₁, c₁} : Finset V) ∪ {a₂, c₂} →
        v ∈ ({a₁, c₁} : Finset V) ∪ {a₂, c₂} → u ≠ v → G.Adj u v := fun hu hv hne =>
      vq.1.2 (Finset.union_subset hxq.1 hyq.1 hu) (Finset.union_subset hxq.1 hyq.1 hv) hne
    have hsub : ¬({a₂, c₂} : Finset V) ⊆ {a₁, c₁} := fun hsub =>
      hxy (congrArg _ (Finset.eq_of_subset_of_card_le hsub
        (by rw [Finset.card_pair hac₁.ne, Finset.card_pair hac₂.ne])).symm)
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, not_and_or] at hsub
    rcases hsub with h | h <;> simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h
    · exact hS ha₁ hc₁ ha₂ hac₁ (hcl (by simp) (by simp) (Ne.symm h.2))
        (hcl (by simp) (by simp) (Ne.symm h.1))
    · exact hS ha₁ hc₁ hc₂ hac₁ (hcl (by simp) (by simp) (Ne.symm h.2))
        (hcl (by simp) (by simp) (Ne.symm h.1))

variable {T : Type v} {Y : Type w} {R : SimpleGraph T}

/-- Labels around the positions of a boundary running through the faces `v y`. -/
def shiftLabel (τ : Equiv.Perm Y) (v : Y → T) : Y × Bool → T
  | (y, false) => v y
  | (y, true) => v (τ y)

/-- Shifted labels of consecutive edges are equal or adjacent. -/
theorem shiftLabel_eq_or_adj {τ : Equiv.Perm Y} {v : Y → T}
    (hv : ∀ y, v y = v (τ y) ∨ R.Adj (v y) (v (τ y))) (x : Y × Bool) :
    shiftLabel τ v x = shiftLabel τ v (doublePerm τ x) ∨
      R.Adj (shiftLabel τ v x) (shiftLabel τ v (doublePerm τ x)) := by
  obtain ⟨y, _ | _⟩ := x <;> simp [shiftLabel, hv y]

/-- The position of `y` after two more subdivisions touches `v y` alone. -/
theorem touches_centre {τ : Equiv.Perm Y} {v : Y → T} {P : Type u}
    {b : ((Y × Bool) × Bool) × Bool → P} (hb : Function.Injective b) (y : Y) {t : T} :
    Touches b (doublePerm (doublePerm (doublePerm τ))) (fun x => shiftLabel τ v x.1.1)
      (b (((y, false), false), false)) t ↔ t = v y := by
  obtain ⟨x, hx⟩ := (doublePerm (doublePerm (doublePerm τ))).surjective (((y, false), false), false)
  obtain ⟨⟨⟨z, _ | _⟩, _ | _⟩, _ | _⟩ := x <;> simp at hx
  subst hx
  have hz := touches_apply_iff (σ := doublePerm (doublePerm (doublePerm τ)))
    (l := fun x => shiftLabel τ v x.1.1) (t := t) hb (x := (((z, true), true), true))
  simp only [doublePerm_true, shiftLabel, or_self] at hz
  exact hz

end FinePattern
