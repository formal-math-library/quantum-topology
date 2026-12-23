/-
The degree of an invariant by claspers with several nodes.
-/
import Canon.FiniteTypeFoundations.FiniteType.Degree
import Canon.Lemmas.FurtherTheory.SurgeryBracket.Families
import Canon.Lemmas.FurtherTheory.SurgeryBracket.Proofs.Split

/-!
# Finite degree by claspers

An invariant of a Y-equivalence class has degree at most `n` when it is killed by the alternating
sums of surgeries along the components of the claspers with `n + 1` nodes; the families of `n + 1`
disjoint Y-graphs are enough.

Route: a clasper splits into Y-graphs, one for each node, and a proper part of those of one
component changes nothing.

## Main results

* `Checks.ClasperDegree.isDegreeLE_iff`
-/

open FiniteTypeFoundations FurtherTheory.SurgeryBracket

namespace Checks.ClasperDegree

variable {g f : ℕ} {M₀ : LagrangianClass g f}

/-- **Degree at most `n` by all claspers with `n + 1` nodes**: for disjoint connected claspers with
`n + 1` nodes together, the alternating sum of the values at the surgeries along the subfamilies
vanishes. -/
theorem isDegreeLE_iff {V : Type*} [AddCommGroup V] {n : ℕ} {v : yGraphClass M₀ → V} :
    IsDegreeLE (yGraphClass M₀) n v ↔
      ∀ (c : yGraphClass M₀) (M : Cobordism g f), Quot.mk _ M = c.1.1 →
      ∀ (P : M.InteriorPiece) (m : ℕ)
        (H : Fin m → Clasper.GraphClasper P.space.orientation (∅ : Set P.space.carrier))
        (U : Fin m → Set P.space.carrier)
        (κ : ∀ i, Fin (H i).numEdges × Bool → ℝ × ℂ → P.space.carrier)
        (R : Finset (Fin m) → Cobordism g f) (W : Finset (Fin m) → yGraphClass M₀),
        ∑ i, (H i).numNodes = n + 1 →
        (∀ i, IsConnected (H i).carrier ∧ (H i).IsAllowable ∧ (H i).IsSurgeryTube (U i) (κ i)) →
        Pairwise (fun i j => Disjoint (U i) (U j)) →
        (∀ p : Finset (Fin m), Quot.mk _ (R p) = (W p).1.1 ∧
          M.IsSurgeryAlong P (fun x : (Σ i : p, Fin (H i).numEdges × Bool) => κ x.1 x.2) (R p)) →
        ∑ p : Finset (Fin m), (-1 : ℤ) ^ p.card • v (W p) = 0 := by
  constructor
  · intro h c M hM P m H U κ R W hk hH hU hR
    obtain ⟨S, T, θ, hS, hT, hall⟩ := exists_split (M := M) hH hU
    let e : Fin (n + 1) ≃ Σ i, Fin (H i).numNodes := (finCongr hk.symm).trans finSigmaFinEquiv.symm
    let full : Finset (Σ i, Fin (H i).numNodes) → Finset (Fin m) := fun p =>
      Finset.univ.filter fun i => ∀ a, ⟨i, a⟩ ∈ p
    have hsum := h c M hM P (fun j => S (e j)) (fun j => T (e j)) (fun j => θ (e j))
      (fun p => R (full (p.map e.toEmbedding))) (fun p => W (full (p.map e.toEmbedding)))
      (fun j => hS (e j)) (fun i j hij => hT (e.injective.ne hij))
      fun p => ⟨(hR _).1, (isSurgeryAlong_map_iff e θ p).2 (hall _ _ (hR _).2)⟩
    have : ∀ i, Nonempty (Fin (H i).numNodes) := fun i =>
      ⟨⟨0, (hH i).2.1.numNodes_pos (hH i).1.nonempty⟩⟩
    have key := sum_neg_one_pow_blocks (R := ℤ) (α := fun i => Fin (H i).numNodes)
      fun p => v (W p)
    rw [← e.finsetCongr.sum_comp] at key
    simp only [Equiv.finsetCongr_apply, Finset.card_map] at key
    refine (isUnit_one.neg.pow _).smul_eq_zero.1 (key.symm.trans (Eq.trans ?_ hsum))
    congr!
    ext
    simp [full]
  · intro h c M hM P G U κ R W hG hU hR
    exact h c M hM P (n + 1) G U κ R W (by simp [(hG _).1.1]) (fun i => by
      obtain ⟨⟨h1, -, h3, h4⟩, hκ⟩ := hG i
      exact ⟨h4, (Clasper.GraphClasper.isAllowable_iff_of_isConnected h4).2 ⟨h3, by omega⟩, hκ⟩)
      hU hR

end Checks.ClasperDegree
