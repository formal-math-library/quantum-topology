/-
The alternating sums of the marked values of the states of null claspers.
-/
import Canon.Kontsevich.LoopExpansion.Proofs.NullType.StateFormula
import Canon.Kontsevich.LoopExpansion.Proofs.NullType.StateValues
import Canon.Kontsevich.LoopExpansion.Proofs.NullType.WindowDiagram

/-!
# The marked values of the states of null claspers

The links of the states of null claspers are drawn by tangles that differ only in windows, one at
each node, so the alternating sums of their marked values at the knot over a set of claspers have
at least as many more vertices than legs as it has claspers.

## Main results

* `SkeinStructure.NullType.sum_stateValues_mem_eulerFiltration`.
-/

noncomputable section

open scoped Manifold ContDiff
open Metric Clasper
open Jacobi Jacobi.TangleSpace
open SkeinStructure.LoopExpansion (eulerFiltration)

namespace SkeinStructure.NullType

/-- **The marked values of the states.**  The alternating sums over the states of null claspers of
the marked values at the knot have vertices in excess of legs by at least the number of claspers
switched. -/
theorem sum_stateValues_mem_eulerFiltration {N k : ℕ}
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {U : Fin N → Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    {node : Fin N → ℝ × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    {leaf : Fin N → Fin 3 → ℝ × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    {twist : Fin N → Fin 3 → Bool}
    (hU : Pairwise fun i j => Disjoint (U i) (U j))
    (hK : ∀ i t, K 0 t ∉ U i)
    (hF : ∀ i, IsYFrame (Manifold.sphereOrientation 3) K.carrier (node i) (leaf i) (twist i))
    (hn : ∀ i, node i '' nodeDomain ⊆ U i ∧ ∀ k, leaf i k '' leafDomain ⊆ U i)
    (hT : ∀ J, IsFramedTubes (Manifold.sphereOrientation 3) (stateTubes node leaf J))
    {f : Fin (6 * N) → ℤ} (hm : 6 * N + 1 = k + 2)
    {L : Finset (Fin N) →
      Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (6 * N + 1)}
    (hL : ∀ J, IsCoreLink (stateTubes node leaf J) (stateEnum N) f K (L J))
    (hL0 : ∀ J, (L J).framing 0 = 0)
    (hlk : ∀ J (a : Fin (6 * N)), (L J).toLink.sphereLinkingNumber 0 a.succ = 0)
    (n ε : ℕ) {v : Finset (Fin N) → ℕ → TangleSpace ℂ (fun _ : Unit => SiteKind.circle)}
    (hv : ∀ J, IsSphereValue (seriesValue (keptMap k n ε)) (L J) 0 (v J))
    (S : Finset (Fin N)) (q : ℕ) :
    ∑ J ∈ S.powerset, (-1 : ℂ) ^ J.card • v J q ∈
      eulerFiltration ℂ (fun _ : Unit => SiteKind.circle) S.card := by
  obtain ⟨T, U₀, V₀, W, b₀, core, e, hW, hproj, hpt, hcore, hne, hsep, hiso⟩ :=
    exists_windowTangles hU hK hF hn hT (fun J => (L J).toLink)
      (fun J t => congrFun (hL J).knot t) (fun J => (hL J).core)
  have hframe : ∀ J c, (L J).framing c = (Fin.cases 0 f c : ℤ) := fun J c => by
    refine Fin.cases ?_ (fun a => ?_) c
    · simpa using hL0 J
    · simpa using (hL J).framing a
  have hlk' : ∀ c, c ≠ 0 → (L ∅).toLink.sphereLinkingNumber 0 c = 0 := fun c hc => by
    obtain ⟨a, rfl⟩ := Fin.exists_succ_eq.2 hc
    exact hlk ∅ a
  obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
  obtain rfl : k = 6 * N' + 5 := by omega
  exact sum_isSphereValue_windowTangles_mem_eulerFiltration (k := 6 * N' + 5) T U₀ V₀ W b₀ hW
    (fun b => (hproj b).1) (fun b => (hproj b).2) core hcore hsep hpt e hne hframe rfl hlk' hiso
    hv S q

end SkeinStructure.NullType

end
