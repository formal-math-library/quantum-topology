/-
Ribbon graphs as finite graphs with cyclic orders at the vertices.
-/
import Canon.Combinatorics.RibbonGraph
import Canon.Lemmas.Order.CircularSuccessor
import Mathlib.Logic.Equiv.Basic

/-!
# The cyclic orders of a ribbon graph

A ribbon graph is a finite graph with a cyclic order of the half-edges at each vertex.  Here a
cyclic order is a `CircularOrder` of Mathlib, and the half-edge that follows `h` is the one with
no half-edge strictly between `h` and itself.

## Main results

* `Combinatorics.RibbonGraph.existsUnique_of_circularOrder`: a finite graph with cyclic orders is
  one ribbon graph.
* `Combinatorics.RibbonGraph.existsUnique_circularOrder`: a ribbon graph has one family of cyclic
  orders.
-/

namespace Combinatorics.RibbonGraph

variable {V H : Type*} [Finite V] [Finite H]

/-- **A finite graph with a cyclic order of the half-edges at each vertex is a ribbon graph.**
Given are the half-edges of a finite graph, the vertex of each half-edge, the other end of its edge
and a cyclic order at each vertex.  Exactly one ribbon graph has this graph and these orders: no
half-edge at the vertex lies strictly between `h` and `next h`, and these agree only if `h` is the
only half-edge there. -/
theorem existsUnique_of_circularOrder (vert : H → V) (flip : H → H)
    (flip_flip : ∀ h, flip (flip h) = h) (flip_ne : ∀ h, flip h ≠ h)
    [∀ v, CircularOrder {h // vert h = v}] :
    ∃! G : RibbonGraph V H, G.vert = vert ∧ G.flip = flip ∧
      ∀ h, ∃ hn : vert (G.next h) = vert h,
        Set.cIoo (⟨h, rfl⟩ : {h' // vert h' = vert h}) ⟨G.next h, hn⟩ = ∅ ∧
          (G.next h = h → Subsingleton {h' // vert h' = vert h}) := by
  choose σ hσ huniq using fun v => CircularOrder.existsUnique_perm (α := {h // vert h = v})
  let next : Equiv.Perm H :=
    (Equiv.sigmaFiberEquiv vert).permCongr (Equiv.Perm.sigmaCongrRight σ)
  have hnext {v : V} (a : {h // vert h = v}) : next a = (σ v a : H) := by
    obtain ⟨h, rfl⟩ := a
    rfl
  have hpow {v : V} (a : {h // vert h = v}) (n : ℕ) : (next ^ n) a = ((σ v ^ n) a : H) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, ih, hnext, Equiv.Perm.mul_apply]
  have hone (h h' : H) (e : vert h = vert h') : ∃ n : ℕ, (next ^ n) h = h' := by
    obtain ⟨n, hn⟩ := CircularOrder.exists_pow_apply_eq (hσ (vert h')) ⟨h, e⟩ ⟨h', rfl⟩
    exact ⟨n, (hpow ⟨h, e⟩ n).trans (congrArg Subtype.val hn)⟩
  refine ⟨⟨vert, flip, flip_flip, flip_ne, next, fun h => (σ (vert h) ⟨h, rfl⟩).2, hone⟩,
    ⟨rfl, rfl, fun h => ⟨(σ (vert h) ⟨h, rfl⟩).2, (hσ _ ⟨h, rfl⟩).1, fun e =>
      (hσ _ ⟨h, rfl⟩).2 (Subtype.ext e)⟩⟩, ?_⟩
  rintro ⟨vert', flip', _, _, next', hv, _⟩ ⟨e₁, e₂, h⟩
  obtain rfl : vert = vert' := e₁.symm
  obtain rfl : flip = flip' := e₂.symm
  have hσ' (v : V) : next'.subtypePerm (p := (vert · = v)) (fun h => by rw [hv]) = σ v := by
    refine huniq v _ ?_
    rintro ⟨a, rfl⟩
    obtain ⟨_, h₁, h₂⟩ := h a
    exact ⟨h₁, fun e => h₂ (congrArg Subtype.val e)⟩
  obtain rfl : next = next' := Equiv.ext fun a =>
    congrArg Subtype.val (DFunLike.congr_fun (hσ' _).symm (⟨a, rfl⟩ : {h // vert h = vert a}))
  rfl

/-- **Every ribbon graph is a finite graph with a cyclic order of the half-edges at each vertex**:
there is exactly one family of cyclic orders for which `next h` follows `h`, with no half-edge
strictly between them. -/
theorem existsUnique_circularOrder (G : RibbonGraph V H) :
    ∃! c : ∀ v, CircularOrder {h // G.vert h = v},
      ∀ h x, ¬ (c (G.vert h)).sbtw ⟨h, rfl⟩ x ⟨G.next h, G.vert_next h⟩ := by
  let σ (v : V) : Equiv.Perm {h // G.vert h = v} :=
    G.next.subtypePerm fun h => by rw [G.vert_next]
  have hσ (v : V) (a b : {h // G.vert h = v}) : ∃ n : ℕ, (σ v ^ n) a = b := by
    obtain ⟨n, hn⟩ := G.exists_pow_next_eq a b (a.2.trans b.2.symm)
    exact ⟨n, Subtype.ext (by simpa [σ] using hn)⟩
  choose c hc huniq using fun v => CircularOrder.existsUnique_of_perm (hσ v)
  refine ⟨c, fun h => hc _ ⟨h, rfl⟩, fun c' hc' => funext fun v => huniq v _ ?_⟩
  rintro ⟨h, rfl⟩
  exact hc' h

end Combinatorics.RibbonGraph
