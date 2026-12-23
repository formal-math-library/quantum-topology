/-
Brackets of Y-graphs whose leaves are clasped in pairs.
-/
import Canon.Export.FiniteType.InsertionBracket

/-!
# Brackets of matchings

A matching of the `3 v` legs of `v` Y-graphs closes them up to a trivalent graph; cutting every
edge of an embedding of this graph leaves a small pair of Hopf-linked leaves on it. Here such a
pair is a chain of four neighbouring strands of a framed closed braid: ring, leaf, leaf, ring,
each linked with the next by one full twist.

## Main definitions

* `Export.IsMatchingBracket τ x`: `x` is a bracket of the matching `τ`.
-/

open scoped Manifold

noncomputable section

namespace Export

open Braid BraidGroup

variable {v N : ℕ}

/-- A Y-graph brings six strands, so a braid with the strands of one has at least three. -/
theorem IsMatchingBracket.three_le
    (e : (Fin v × Fin 3) ⊕ (Fin v × Fin 3) ≃ Fin N) (i : Fin v) : 3 ≤ N := by
  have h := Fintype.card_congr e
  have := i.pos
  simp at h
  omega

/-- Two strands are neighbours: their positions differ by one. -/
def IsMatchingBracket.Adjacent (a b : Fin N) : Prop :=
  a.val + 1 = b.val ∨ b.val + 1 = a.val

/-- The full twists between the positions `p` and `p + 1` in the chains of a matching: `-1`
between a ring and its leaf, `1` between two paired leaves and `0` otherwise. -/
def IsMatchingBracket.claspTwist (τ : Equiv.Perm (Fin v × Fin 3))
    (e : (Fin v × Fin 3) ⊕ (Fin v × Fin 3) ≃ Fin N) (p : Fin (N - 1)) : ℤ :=
  open scoped Classical in
  if ∃ s, s(p.val, p.val + 1) = s((e (.inr s)).val, (e (.inl s)).val) then -1
  else if ∃ s, s(p.val, p.val + 1) = s((e (.inl s)).val, (e (.inl (τ s))).val) then 1
  else 0

/-- The braid of the chains of a matching: the full twists of neighbouring strands, from the first
position to the last. Its closure is a split union of chains of four trivial circles. -/
def IsMatchingBracket.chainBraid (τ : Equiv.Perm (Fin v × Fin 3))
    (e : (Fin v × Fin 3) ⊕ (Fin v × Fin 3) ≃ Fin N) : BraidGroup N :=
  (List.ofFn fun p => σ p ^ (2 * IsMatchingBracket.claspTwist τ e p)).prod

/-- The element `x` of the rational vector space on classes of oriented integral homology spheres
is a **bracket of the matching `τ`** of the `3 v` legs of `v` Y-graphs: the alternating sum
`[S³, G] = ∑ (-1) ^ |S| W_S` of Y-graphs in braid form, leaves clasped in pairs as `τ` prescribes.

In detail, each leg `s` has two strands, the ring `e (inr s)` and the leaf `e (inl s)`, framed
`0`; each pair `{s, τ s}` is a chain ring, leaf, leaf, ring of neighbours, clasped by full twists,
negative between a ring and its leaf, positive between two leaves, so a ring is a meridian of its
leaf and two leaves a Hopf link. For Y-graph `i` a conjugate `g i · B · (g i)⁻¹` of the Borromean
braid is inserted on the rings of its legs `0, 1, 2`, `g i` carrying its edges. `W_S` is surgery
on the framed closure of the chains followed by the conjugates with `i` in `S`.  One matching has
many brackets, one for each choice of `e` and of the conjugators `g i`.

See more: standard textbooks
See more: garoufalidis-rozansky-loop-expansion-kontsevich p.16
See more: ggp-calculus-clovers-finite p.8
Convention: a relation, as the claspers of one matching differ by embedding: `x = [S³, G]` for some `G` with edges matched by `τ`, cut by a Hopf link per edge into degree 1 claspers in braid form: Hopf chains ring, leaf, leaf, ring and edges `g i`, which may pass through other clasps; legs cyclic in slot 2. -/
def IsMatchingBracket (τ : Equiv.Perm (Fin v × Fin 3))
    (x : Manifold3.HomologySphereClass →₀ ℚ) : Prop :=
  ∃ (N : ℕ) (e : (Fin v × Fin 3) ⊕ (Fin v × Fin 3) ≃ Fin N) (g : Fin v → BraidGroup N),
    (∀ s, IsMatchingBracket.Adjacent (e (.inr s)) (e (.inl s))) ∧
    (∀ s, IsMatchingBracket.Adjacent (e (.inl s)) (e (.inl (τ s)))) ∧
    (∀ (i : Fin v) (k : Fin 3), toPerm N (g i)
        ⟨k, k.2.trans_le (IsMatchingBracket.three_le e i)⟩ = e (.inr (i, k))) ∧
    IsInsertionBracket.IsSum (fun _ => 0) (IsMatchingBracket.chainBraid τ e)
      (fun i => g i * IsInsertionBracket.borromeanBraid (IsMatchingBracket.three_le e i) * (g i)⁻¹)
      x

end Export
