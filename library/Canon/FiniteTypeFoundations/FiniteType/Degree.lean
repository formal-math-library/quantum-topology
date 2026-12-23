/-
Finite type invariants of cobordisms.
-/
import Canon.FiniteTypeFoundations.FiniteType.YSurgery

/-!
# Invariants of finite degree

A map on a class of Lagrangian cobordisms has degree at most `n` when it is killed by the
alternating sums of surgeries along `n + 1` disjoint Y-graphs.

## Main definitions

* `FiniteTypeFoundations.IsDegreeLE S n v`: the map `v` on `S` has degree at most `n`.
-/

open scoped Manifold

noncomputable section

namespace FiniteTypeFoundations

variable {g f : ℕ}

/-- The map `v` on the set `S` of Lagrangian cobordisms has **degree at most `n`**: for every `M`
in `S` and every `n + 1` pairwise disjoint Y-graphs `G i` in `M`, the sum over all sets `P` of
indices of `(-1) ^ |P|` times the value of `v` at the surgery of `M` along the `G i` with `i` in
`P` vanishes.

In full: the Y-graphs lie in one interior piece of `M`, with solid tori `κ i` around their framed
links in pairwise disjoint neighbourhoods `U i`, and `W P` is the class of a result `R P` of the
surgery along the solid tori of the members with index in `P`.

See more: chm-functorial-lmo-invariant p.40 ; chm-functorial-lmo-invariant p.41
Convention: `S` is a Y-equivalence class, where results stay; the source's claspers of i-degree `n + 1` enter through the Y-graphs they split into, with the same alternating sums up to sign; values in any abelian group, the source taking a rational vector space; degree means degree at most `n`. -/
def IsDegreeLE {V : Type*} [AddCommGroup V] (S : Set (LagrangianClass g f)) (n : ℕ)
    (v : S → V) : Prop :=
  ∀ (c : S) (M : Cobordism g f), Quot.mk _ M = c.1.1 →
  ∀ (P : Cobordism.InteriorPiece M)
    (G : Fin (n + 1) → Clasper.GraphClasper P.space.orientation (∅ : Set P.space.carrier))
    (U : Fin (n + 1) → Set P.space.carrier)
    (κ : ∀ i, Fin (G i).numEdges × Bool → ℝ × ℂ → P.space.carrier)
    (R : Finset (Fin (n + 1)) → Cobordism g f) (W : Finset (Fin (n + 1)) → S),
    (∀ i, (G i).IsYGraph ∧ (G i).IsSurgeryTube (U i) (κ i)) →
    Pairwise (fun i j => Disjoint (U i) (U j)) →
    (∀ p : Finset (Fin (n + 1)), Quot.mk _ (R p) = (W p).1.1 ∧
      M.IsSurgeryAlong P (fun x : (Σ i : p, Fin (G i).numEdges × Bool) => κ x.1 x.2) (R p)) →
    ∑ p : Finset (Fin (n + 1)), (-1 : ℤ) ^ p.card • v (W p) = 0

end FiniteTypeFoundations
