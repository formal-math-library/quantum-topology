import Canon.Combinatorics.CiliatedGraph
import Canon.Surface.GluingPattern
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Sum

/-!
# Ciliated graphs with one vertex are gluing patterns

A ciliated graph with one vertex has only loops, and all its half-edges are ordered. Once the loops
are numbered, each half-edge has a name: `i` for the first half-edge of the loop number `i`, and
`i'` for the second. The positions of the names in the order of the half-edges are a gluing pattern,
and every gluing pattern arises in this way.

## Main results

* `Combinatorics.CiliatedGraph.existsUnique_gluingPattern`: the gluing pattern of a ciliated graph
  with one vertex and numbered edges, and the names of its half-edges, exist and are unique.
* `Combinatorics.CiliatedGraph.exists_of_gluingPattern`: every gluing pattern is the pattern of a
  ciliated graph with one vertex.
-/

open Function

namespace Combinatorics.CiliatedGraph

variable {V H : Type*} [Finite V] [Unique V] [Finite H] {n : ℕ}

/-- The order of all half-edges of a ciliated graph with one vertex. -/
@[instance_reducible]
private def flagOrder (G : CiliatedGraph V H) : LinearOrder H :=
  letI := G.order default
  LinearOrder.lift' (fun h => (⟨h, Subsingleton.elim _ _⟩ : {h : H // G.vert h = default}))
    fun _ _ => congrArg Subtype.val

/-- A ciliated graph with one vertex and numbered edges is a gluing pattern: exactly one gluing
pattern and one naming of the half-edges by the symbols `i` and `i'` are such that the edge with
number `i` has the half-edges `i` and `i'` and that the pattern orders the half-edges as the vertex
does. -/
theorem existsUnique_gluingPattern (G : CiliatedGraph V H) (ν : H → Fin n) (hν : Surjective ν)
    (hν' : ∀ a b, ν a = ν b ↔ a = b ∨ a = G.flip b) :
    ∃! p : Surface.GluingPattern n × (Fin n ⊕ Fin n ≃ H),
      (∀ i, ν (p.2 (.inl i)) = i ∧ G.flip (p.2 (.inl i)) = p.2 (.inr i)) ∧
      ∀ s t, p.1.toEquiv s ≤ p.1.toEquiv t ↔
        (G.order default).le ⟨p.2 s, Subsingleton.elim _ _⟩ ⟨p.2 t, Subsingleton.elim _ _⟩ := by
  classical
  let _ : LinearOrder H := G.flagOrder
  have := Fintype.ofFinite H
  have hflip (h : H) : ν (G.flip h) = ν h := (hν' _ _).2 (.inr rfl)
  have hfirst (i : Fin n) : ∃! a : H, ν a = i ∧ a < G.flip a := by
    obtain ⟨a, rfl⟩ := hν i
    rcases lt_or_gt_of_ne (G.flip_ne a).symm with ha | ha
    · refine ⟨a, ⟨rfl, ha⟩, fun b hb => ((hν' b a).1 hb.1).resolve_right fun e => ?_⟩
      exact ha.not_gt (by simpa [e, G.flip_flip] using hb.2)
    · refine ⟨G.flip a, ⟨hflip a, by rwa [G.flip_flip]⟩, fun b hb => ?_⟩
      exact ((hν' b a).1 hb.1).resolve_left fun e => ha.not_gt (by simpa [e] using hb.2)
  choose a ha ha' using hfirst
  have hbij : Bijective (Sum.elim a (G.flip ∘ a)) := by
    constructor
    · have h₁ (i : Fin n) : ν (a i) = i := (ha i).1
      rintro (i | i) (j | j) e
      · exact congrArg _ (by simpa [h₁] using congrArg ν e)
      · have hij : i = j := by simpa [h₁, hflip] using congrArg ν e
        exact absurd (hij ▸ e : a i = G.flip (a i)).symm (G.flip_ne _)
      · have hij : i = j := by simpa [h₁, hflip] using congrArg ν e
        exact absurd (hij ▸ e : G.flip (a i) = a i) (G.flip_ne _)
      · exact congrArg _ (by simpa [h₁, hflip] using congrArg ν e)
    · intro h
      rcases (hν' h (a (ν h))).1 (ha (ν h)).1.symm with e | e
      exacts [⟨.inl (ν h), e.symm⟩, ⟨.inr (ν h), e.symm⟩]
  let φ : Fin n ⊕ Fin n ≃ H := .ofBijective _ hbij
  let r : H ≃o Fin (2 * n) := (Fintype.orderIsoFinOfCardEq H
    (by rw [← Fintype.card_congr φ, Fintype.card_sum, Fintype.card_fin, Nat.two_mul])).symm
  refine ⟨(⟨φ.trans r.toEquiv, fun i => r.lt_iff_lt.2 (ha i).2⟩, φ),
    ⟨fun i => ⟨(ha i).1, rfl⟩, fun s t => r.le_iff_le⟩, ?_⟩
  rintro ⟨P, ψ⟩ ⟨hψ, hP⟩
  have hP' (s t) : P.toEquiv s ≤ P.toEquiv t ↔ ψ s ≤ ψ t := hP s t
  obtain rfl : ψ = φ := by
    have h₁ (i : Fin n) : ψ (.inl i) = a i := by
      refine ha' i _ ⟨(hψ i).1, ?_⟩
      rw [(hψ i).2, ← not_le, ← hP', not_le]
      exact P.lt' i
    ext (i | i)
    · exact h₁ i
    · rw [← (hψ i).2, h₁]
      rfl
  let r' : H ≃o Fin (2 * n) := ⟨φ.symm.trans P.toEquiv, fun {x y} => by simp [hP']⟩
  have hr : r' = r := Subsingleton.elim _ _
  refine Prod.ext (Surface.GluingPattern.ext ?_) rfl
  rw [← hr]
  ext s
  simp [r']

/-- Every gluing pattern is the pattern of a ciliated graph with one vertex: the half-edges are the
symbols `i` and `i'`, in the order of their images under the pattern. -/
theorem exists_of_gluingPattern (P : Surface.GluingPattern n) :
    ∃ G : CiliatedGraph V (Fin n ⊕ Fin n), (∀ s, G.flip s = s.swap) ∧
      ∀ s t, P.toEquiv s ≤ P.toEquiv t ↔
        (G.order default).le ⟨s, Subsingleton.elim _ _⟩ ⟨t, Subsingleton.elim _ _⟩ :=
  ⟨{ vert := default
     flip := Sum.swap
     flip_flip := Sum.swap_swap
     flip_ne := by rintro (i | i) <;> simp
     order := fun _ => LinearOrder.lift' (P.toEquiv ∘ Subtype.val)
      (P.toEquiv.injective.comp Subtype.val_injective) }, fun _ => rfl, fun _ _ => Iff.rfl⟩

end Combinatorics.CiliatedGraph
