/-
Invariance under all changes from four patterns of moves.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Labels.ChangeInvariance
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Labels.MovePatterns
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Theory.MoveEdges

/-!
# Invariance from four patterns of moves

A vertex enters as the last one and leaves when it is the last, and three patterns of moves on two
tetrahedra give all.  So a quantity that these four patterns keep is kept by all changes of
triangulation, order and gauge.

## Main results

* `DefectTQFT.IsRenumberingInvariant.isChangeInvariant`: the invariance.
-/

open Function Set
open scoped Manifold ContDiff

noncomputable section

namespace DefectTQFT

variable {W : Type} [TopologicalSpace W] [T2Space W] [CompactSpace W]
  [ChartedSpace (EuclideanHalfSpace 3) W] [IsManifold (𝓡∂ 3) ∞ W] [IsManifold (𝓡∂ 3) 1 W]
  {G : Type*} [Group G] {α : Sort*} {o : Manifold.Orientation (𝓡∂ 3) W}
  {v : ∀ T : TriangulationB W, (T.Simplex (2 + 1) → ℤˣ) →
    (Fin T.numVertices → Fin T.numVertices → G) → α}

/-- **Four patterns give all changes.** -/
theorem IsRenumberingInvariant.isChangeInvariant (hv : IsRenumberingInvariant o v)
    (h₄ : KeepsPattern o v {4}) (h₀₁ : KeepsPattern o v {0, 1}) (h₁₄ : KeepsPattern o v {1, 4})
    (h₃₄ : KeepsPattern o v {3, 4}) : IsChangeInvariant (d := 2) o v := by
  refine IsMoveInvariant.isChangeInvariant ⟨hv.congr, ?_, hv.homeo⟩
  intro p q A Q ε ε' D D' hex hadm hlast hbd hε hε' hag hD hD' hage
  obtain ⟨e, he, hop, hoq, hQlast, hAlast⟩ := hex.exists_order hadm
  set P := Finset.univ.filter fun i => e i ∈ Q
  have hPQ : P.map e = Q := by
    ext x
    simp only [Finset.mem_map, P, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun ⟨i, hi, h⟩ => h ▸ hi, fun hx => ?_⟩
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 (he ▸ Finset.mem_union_right A hx)
    exact ⟨i, hx, rfl⟩
  have hcard := (hadm 4 rfl).1
  have hQ0 := hex.exchange.nonempty_right.card_pos
  have hA0 := hex.exchange.nonempty_left.card_pos
  suffices hP : KeepsPattern o v P from
    hP p q A Q e ε ε' D D' hex hadm he hPQ hop hoq hlast hbd hε hε' hag hD hD' hage
  by_cases hQ : Q.card = 1
  · rwa [show P = {4} from Finset.map_injective e (by
      obtain ⟨x, hx⟩ := Finset.card_eq_one.1 hQ
      have h4 : e 4 = x := Finset.mem_singleton.1 (show e 4 ∈ ({x} : Finset ℕ) from hx ▸ hQlast hQ)
      rw [hPQ, Finset.map_singleton, hx, h4])]
  by_cases hA : A.card = 1
  · have h4 : (4 : Fin 5) ∉ P := fun h => by
      have h4Q : e 4 ∈ Q := (Finset.mem_filter.1 h).2
      exact Finset.disjoint_left.1 hex.exchange.disjoint (hAlast hA (hlast hA)) h4Q
    have hP4 : P = {4}ᶜ := by
      refine Finset.eq_of_subset_of_card_le (fun i hi => Finset.mem_compl.2 fun h =>
        h4 (Finset.mem_singleton.1 h ▸ hi)) ?_
      rw [Finset.card_compl, Finset.card_singleton, Fintype.card_fin,
        ← Finset.card_map e (s := P), hPQ]
      omega
    rw [hP4]
    exact KeepsPattern.compl (by rwa [compl_compl]) (by decide)
  refine keepsPattern_of_three hv h₄ h₀₁ h₁₄ h₃₄ ?_
  rw [← Finset.card_map e (s := P), hPQ]
  omega

end DefectTQFT

end
