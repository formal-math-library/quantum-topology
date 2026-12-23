/-
Null type: the loop parts and null claspers of any shape.
-/
import Canon.Kontsevich.LoopExpansion.Proofs.NullType.AlternatingFormula
import Canon.Kontsevich.LoopExpansion.Proofs.NullType.Reduction
import Canon.Kontsevich.LoopExpansion.Proofs.NullType.StateExcess
import Canon.Lemmas.FurtherNotions.NullFission.GroupedSums
import Canon.Lemmas.FurtherNotions.NullFission.Proofs.AllClaspers

/-!
# The loop parts and null claspers of any shape

Disjoint null claspers split into disjoint null Y-graphs.  The values of the links of the states of
the Y-graphs have alternating sums deep in the Euler filtration, and so have the alternating sums
over the groups of Y-graphs into which the claspers split.  Only the states made up of whole groups
need to give the sphere back.

## Main results

* `SkeinStructure.NullType.sum_loopPart_eq_zero_of_isNullClasper`
-/

open scoped Manifold
open Metric Jacobi Clasper
open SkeinStructure.LoopExpansion (eulerFiltration_anti sum_loopPart_openLogIntegral_eq_zero)

noncomputable section

namespace SkeinStructure.NullType

/-- **The loop parts and null claspers of any shape.**  The parts with `n + 1` loops of the
logarithms of the integrals of the knots obtained by surgery on `2 n + 1` disjoint null claspers
have alternating sum zero. -/
theorem sum_loopPart_eq_zero_of_isNullClasper {n : ℕ}
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {G : Fin (2 * n + 1) → GraphClasper (Manifold.sphereOrientation 3) K.carrier}
    (hG : ∀ i, (G i).IsNullClasper K)
    (hd : Pairwise fun i j => Disjoint (G i).carrier (G j).carrier)
    {k : Finset (Fin (2 * n + 1)) →
      Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (hM : ∀ I, (k I).IsMorse)
    (hk : ∀ I, IsNullSurgeryResult K G I (Manifold.sphereOrientation 3) (k I).toSphere) :
    ∑ I : Finset (Fin (2 * n + 1)), (-1 : ℂ) ^ I.card •
      loopPart ℂ (n + 1) (Kontsevich.openLogIntegral (k I)) = 0 := by
  have : PathConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.pathConnectedSpace_sphere 2
  obtain ⟨T⟩ := K.nonempty_tube_of_compactSpace (Manifold.sphereOrientation 3)
  have : PathConnectedSpace K.complement :=
    isPathConnected_iff_pathConnectedSpace.1 (Manifold3.isPathConnected_complement_of_tube T)
  -- the Y-graphs and the links of their states
  obtain ⟨m, C, A, hC, hdC, hA, hdA, hS⟩ := FurtherNotions.NullFission.exists_yGraphs
    (Y := { carrier := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
            orientation := Manifold.sphereOrientation 3 }) hG hd
  obtain ⟨U, node, leaf, twist, f, L, -, hU, hK, hF, hn, -, hT, hL⟩ := exists_stateLinks hC hdC
  have hm₀ : 0 < m := (hA 0).elim fun k _ => k.pos
  obtain ⟨m', hm⟩ : ∃ m', 6 * m + 1 = m' + 2 := ⟨6 * m - 1, by omega⟩
  refine sum_loopPart_openLogIntegral_eq_zero (Fintype.card_fin _) k hM
    (sum_finalFramedIntegral_mem_eulerFiltration hm (L := fun I => L (I.biUnion A)) hM
      (fun N I => ?_) fun N d v hv S q => ?_)
  · obtain ⟨hcore, -, -, hbal, hdet, hoff, hfr, h⟩ := hL (I.biUnion A)
    obtain ⟨g, ν, K₁, hg, hK₁, hiso⟩ := h _ (hS I (hk I))
    exact exists_scalar_isSphereValue hm N hg _ hfr hoff hK₁ hcore hbal hdet (hM I) hiso
  · choose w hw using fun J => exists_isSphereValue (F := seriesValue (keptMap m' N d)) (L J) 0 hm
    have hvw : ∀ I, v I = w (I.biUnion A) := fun I =>
      (hv I).unique (isSymmetricBeside_keptMap m' N d) (hw _)
    simp only [hvw]
    exact FurtherNotions.NullFission.sum_biUnion_mem (v := fun J => w J q)
      (fun _ _ => eulerFiltration_anti) (fun S => sum_stateValues_mem_eulerFiltration hU hK hF hn hT
        hm (fun J => (hL J).1) (fun J => (hL J).2.1) (fun J => (hL J).2.2.1) N d hw S q) hdA S

end SkeinStructure.NullType

end
