/-
The torsion order of a knot is finite.
-/
import Canon.KnotFloer.TorsionOrder
import Canon.KnotFloer.Tau.Proofs.LevelBraid
import Canon.Lemmas.KnotFloer.TorsionPower

/-!
# Finiteness of the torsion order

Every knot of the 3-sphere has a grid presentation, and one power of the variable kills the
torsion of its minus homology.

* `KnotFloer.torsionOrder_ne_top`
-/

open scoped Manifold

namespace KnotFloer

/-- **The torsion order of every knot is finite.** -/
theorem torsionOrder_ne_top
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    torsionOrder K ≠ ⊤ := by
  obtain ⟨n, G, start, h⟩ := Grid.Diagram.exists_presentsAt_of_smooth le_rfl K
  obtain ⟨m, hm⟩ := G.exists_pow_smul_eq_zero_of_torsion_marked (F := ZMod 2) (fun _ => 1) start
  have hs : (![start 0] : Fin 1 → Fin n) = start := funext fun i => by
    rw [Subsingleton.elim i 0]; rfl
  rw [← hs] at h hm
  have h1 : torsionOrder K ≤ m := by
    refine (iInf_le_of_le n (iInf_le_of_le G (iInf_le_of_le (start 0) (iInf_le _ h)))).trans ?_
    exact sInf_le ⟨m, hm, rfl⟩
  exact ne_top_of_le_ne_top (ENat.natCast_ne_top m) h1

end KnotFloer
