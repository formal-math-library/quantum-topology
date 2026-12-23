/-
Lemmas only: the tilde complex of every designed grid against reduced Khovanov homology.
-/
import Canon.Lemmas.Dowlin.DesignedPresents
import Canon.Lemmas.FloerApplications.KhovanovRank.DesignedBound
import Canon.Lemmas.FloerApplications.KhovanovRank.DesignedPoint
import Canon.Lemmas.FloerApplications.KhovanovRank.DesignedVertices

/-!
# The bound on the designed grids

Weigh the arcs of the closure of the changed word in the universal ring.  The homology at every
vertex is free over the points of the circles, so the tilde complex of a designed grid presenting
a knot has at most `2 ^ (n - 1)` times the reduced Khovanov homology over `ZMod 2` of the closure.

## Main results

* `Grid.BraidGrid.exists_finrank_homologyIn_tilde_le`.
-/

open Finset Function MvPolynomial FarFloer.KhovanovRank
open scoped Manifold DirectSum

namespace Grid

namespace BraidGrid

/-- **The bound on the designed grids.** -/
theorem exists_finrank_homologyIn_tilde_le
    (m : ℕ) (w : List (Fin (m - 1) × Bool)) (hm : 0 < m)
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (hK : (diagram w (crossings w)).Presents K) (S : SignAssignment (size w))
    (w₀ : Fin (size w) × Fin (size w) → ZMod 2)
    (hO : ∀ i, w₀ (i, (diagram w (crossings w)).O i) = 0)
    (hX : ∀ i, w₀ (i, (diagram w (crossings w)).X i) = 0)
    (h1 : ∀ q : Fin (size w) × Fin (size w), q.2 ≠ (diagram w (crossings w)).O q.1 →
      q.2 ≠ (diagram w (crossings w)).X q.1 → w₀ q = 1) :
    ∃ p : (Braid.closureDiagram (flipWord w)).Edge,
      Module.finrank (ZMod 2)
          (SubquotientHomology.homologyIn (Grid.weightedBoundary S w₀) ⊤ ⊤) ≤
        2 ^ (size w - 1) * Module.finrank (ZMod 2) (⨁ hq : ℤ × ℤ,
          KhovanovB.reducedHomology (ZMod 2) (Braid.closureDiagram (flipWord w))
            (Braid.closureOrientation (flipWord w)) p hq.1 hq.2) := by
  classical
  obtain ⟨k, hk⟩ := hK.exists_add_two
  let p := arcAtHeight w (⟨0, hm⟩ : Fin m) 0
  refine ⟨p, ?_⟩
  obtain ⟨arcs, hT, hpoint⟩ := exists_pointArcs w p
  have hn : 2 ≤ size w := by omega
  obtain ⟨M, hM, hstates⟩ := exists_hasFreeHomology_states w p hn S
  have hfree : ∀ b : Fin w.length → Bool, ∃ g : Fin M → Equiv.Perm (Fin (size w)) →
      MvPolynomial (Option (Fin (arcRank w p))) (ZMod 2),
      HasFreeHomology (Matrix.vecMulLinear
          (weightedMatrix S (stateWeight w (arcHeight w p) (X none) b) +
            (∑ t, boxSum w (arcHeight w p) (X none) b t) • 1))
        (pointIdeal arcs p (closureState w (flipWord w) (length_flipWord w) b)) g := fun b => by
    let s := closureState w (flipWord w) (length_flipWord w) b
    obtain ⟨ψ, hψT, hψ, hhom, hsurj⟩ := exists_stateMap w p s
    rw [pointIdeal_eq_comap hT hpoint hψT hψ]
    exact hstates s ψ hψT hψ hhom hsurj
  have heps : ∀ c : (Braid.closureDiagram (flipWord w)).Crossing,
      parityBit w p ((Braid.closureDiagram (flipWord w)).edgeOf (c, 0)) ≠
        parityBit w p ((Braid.closureDiagram (flipWord w)).edgeOf (c, 2)) := fun c => by
    obtain ⟨t, rfl⟩ : ∃ t : Fin w.length, t.cast (length_flipWord w).symm = c :=
      ⟨c.cast (length_flipWord w), Fin.ext rfl⟩
    have hA := arcAt_side w (flipWord w) (length_flipWord w) (pos_flipWord w) t
    have h₀ : arcAtHeight w (hi w t) (t.val + 1) = (Braid.closureDiagram (flipWord w)).edgeOf
        (t.cast (length_flipWord w).symm, 0) := (hA true).2
    have h₂ : arcAtHeight w (lo w t) t.val = (Braid.closureDiagram (flipWord w)).edgeOf
        (t.cast (length_flipWord w).symm, 2) := (hA false).1
    have h := (congrArg (parityBit w p) h₀).symm.trans
      (parityBit_hi w p t (d' := t.val) t.isLt t.isLt.le)
    exact fun heq => Bool.not_ne_self _ (h.symm.trans (heq.trans (congrArg _ h₂).symm))
  have hconst : ∀ e, constantCoeff (arcVar w p e) = 0 := fun e => by
    simp [arcVar, map_sum, Algebra.smul_def]
  refine (finrank_homologyIn_tilde_le w (flipWord w) (length_flipWord w) (pos_flipWord w)
    (arcVar w p) arcs hT p (parityBit w p) hpoint heps (heightRelations_arcVar w p) S hfree
    hn hK.comp_eq hO hX h1 (arcVar_self w p) hconst (X_mem_span_pinMap_arcVar w p)
    (Braid.closureOrientation (flipWord w))).trans_eq ?_
  rw [Fintype.card_fin, mul_comm (2 ^ arcRank w p), hM]

end BraidGrid

end Grid
