import Canon.Kontsevich.LoopExpansion.Proofs.NullType.RelativeIota
import Canon.Lemmas.SkeinStructure.LoopExpansion.NullMove.EulerDegree
import Canon.Lemmas.SkeinStructure.LoopExpansion.NullType.EulerFiltration
import Canon.Other.Proofs.Lemmas.FiniteType.LMO.IotaDegree

/-!
# Degrees under `ι_n` with one component kept

The forest of a replaced site with `b` legs has `b - 2 n` vertices, and none survives for
`b < 2 n`. So the map keeps the legs at the kept site and does not lower the excess of the
vertices over those legs.

## Main results

* `SkeinStructure.NullType.relativeIota_mem_eulerFiltration`: the Euler filtration.
-/

noncomputable section

open Jacobi Jacobi.TangleSpace Canon.FiniteType Canon.FiniteType.LeggedGraph

namespace SkeinStructure.NullType

variable {R : Type} [CommRing R]

/-- A family with a zero member is zero. -/
theorem familyCls_eq_zero {k : ℕ} (A : Fin k → Type) [∀ i, Fintype (A i)]
    (f : ∀ i, LeggedSpace R (A i)) (i : Fin k) (hi : f i = 0) : familyCls R A f = 0 :=
  (familyCls_sub A f f f i (by rw [hi, sub_zero]) (fun _ _ => rfl) fun _ _ => rfl).trans
    (sub_self _)

variable [Algebra ℚ R] {m : ℕ} {κ : Fin (m + 1) → SiteKind} (x : Fin (m + 1)) (δ : R) (n : ℕ)
  (hκ : ∀ i, κ i = SiteKind.interval ∨ κ i = SiteKind.circle)

/-- A replaced site with fewer than `2 n` legs gives zero. -/
theorem relativeIota_of_eq_zero (D : TangleDiagram (Fin (m + 1))) (i : Fin m)
    (h : D.numLegs (x.succAbove i) < 2 * n) :
    relativeIota R κ x δ n hκ (of R κ D) = 0 := by
  rw [relativeIota_of, relativeValue, removedForests, Canon.FiniteType.LMO.circleForests,
    familyCls_eq_zero _ _ i (Canon.FiniteType.LMO.forest_eq_zero h)]
  simp [glueKeep]

/-- The image of a diagram is spanned by diagrams with the vertices of the diagram and of the
forests, and with the legs of the kept site. -/
theorem relativeIota_of_mem (D : TangleDiagram (Fin (m + 1))) :
    relativeIota R κ x δ n hκ (of R κ D) ∈ Submodule.span R
      {y | ∃ E : TangleDiagram Unit, (Fintype.card E.L = D.numLegs x ∧ Fintype.card E.V =
          Fintype.card D.V + ∑ i, (D.numLegs (x.succAbove i) - 2 * n)) ∧
        y = of R (fun _ : Unit => κ x) E} := by
  classical
  have hF : removedForests R x D n ∈
      vertexPart R {l : D.L // l ∉ D.legs x} (∑ i, (D.numLegs (x.succAbove i) - 2 * n)) :=
    mapLegsCls_mem_vertexPart _ (familyCls_mem_vertexPart _ _ _ fun i =>
      Canon.FiniteType.LMO.forest_mem_vertexPart n _)
  have hG : mapLegsCls R (splitKept x D) (Space.legged R D.L (D.graph.cls R)) ∈
      vertexPart R _ (Fintype.card D.V) := by
    rw [Space.legged_cls, mapLegsCls_cls]
    exact cls_mem_vertexPart _ rfl
  have hP : partialPairCls δ (removedForests R x D n)
      (mapLegsCls R (splitKept x D) (Space.legged R D.L (D.graph.cls R))) ∈
      vertexPart R {l : D.L // l ∈ D.legs x}
        (Fintype.card D.V + ∑ i, (D.numLegs (x.succAbove i) - 2 * n)) := by
    rw [Nat.add_comm (Fintype.card D.V)]
    exact joinLegsCls_mem_vertexPart δ _ _
      (mapLegsCls_mem_vertexPart _ (unionCls_mem_vertexPart hF hG))
  rw [relativeIota_of, relativeValue]
  refine mem_of_mem_vertexPart ((keptPlacing x D).classOn R _ ∘ₗ
    (Space.legged R _).symm.toLinearMap) (fun G => ?_) hP
  rw [LinearMap.comp_apply, LinearEquiv.coe_coe, Space.legged_symm_cls, Placing.classOn_cls]
  split_ifs with h
  · refine Submodule.subset_span ⟨_, ⟨?_, Fintype.card_fin _⟩, rfl⟩
    change Fintype.card {l : D.L // l ∈ D.legs x} = (D.legs x).length
    rw [Fintype.card_of_subtype (D.legs x).toFinset fun _ => List.mem_toFinset,
      List.toFinset_card_of_nodup (D.legs_nodup x)]
  · exact zero_mem _

/-- **The trivalent vertices stay in excess of the kept legs.** -/
theorem relativeIota_mem_eulerFiltration {p : ℕ} {y : TangleSpace R κ}
    (hy : y ∈ eulerSpan R κ {x} p) :
    relativeIota R κ x δ n hκ y ∈
      SkeinStructure.LoopExpansion.eulerFiltration R (fun _ : Unit => κ x) p := by
  refine eulerSpan_le_comap (relativeIota R κ x δ n hκ)
    (N := SkeinStructure.LoopExpansion.eulerFiltration R (fun _ : Unit => κ x) p)
    (fun D hD => ?_) hy
  refine Submodule.span_le.2 ?_ (relativeIota_of_mem x δ n hκ D)
  rintro _ ⟨E, ⟨hEL, hEV⟩, rfl⟩
  refine SkeinStructure.LoopExpansion.of_mem_eulerFiltration ?_
  simp only [ExceedsBy, Finset.sum_singleton] at hD
  omega

end SkeinStructure.NullType

end
