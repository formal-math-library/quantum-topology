/-
The terms of the pairing of wheels of a lens space.
-/
import Canon.Aarhus.LensPairing
import Canon.Lemmas.Jacobi.FullWheels

/-!
# The terms of the pairing of wheels

## Main results

* `Aarhus.component_lensPairing`: the term of each degree of the pairing of wheels: of all pairs
  of terms only that of two terms of this degree contributes.
* `Aarhus.component_scaledWheels`: the term of each degree of the rescaled wheels element.
-/

noncomputable section

namespace Aarhus

open Jacobi GradedCompletion

/-- Graphs with as many legs as vertices pair to zero unless they have equally many, and to
graphs with the vertices of both. -/
theorem innerProduct_wheelsPart {i j : ℕ} {x y : FullOpenSpace ℂ}
    (hx : x ∈ FullOpenSpace.wheelsPart ℂ i) (hy : y ∈ FullOpenSpace.wheelsPart ℂ j) :
    (i ≠ j → FullOpenSpace.innerProduct ℂ x y = 0) ∧
      FullOpenSpace.innerProduct ℂ x y ∈ Space.trivalentPart ℂ Empty (i + j) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨C, -, rfl⟩ := hx
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨D, -, rfl⟩ := hy
      rw [FullOpenSpace.innerProduct, FullOpenSpace.lift_of, FullOpenSpace.lift_of,
        Space.legPairing_apply]
      refine ⟨fun h => ?_, Submodule.sum_mem _ fun φ _ => ?_⟩
      · have : IsEmpty (Fin i ≃ Fin j) := ⟨fun e => h (by simpa using Fintype.card_congr e)⟩
        rw [Finset.univ_eq_empty, Finset.sum_empty]
      · rw [← Diagram.cls_fin i C, ← Diagram.cls_fin j D, Space.union_cls_cls, Space.contract_cls,
          map_smul, Space.relabelLegs_cls,
          show i + j = Fintype.card (Fin i ⊕ Fin j) by simp]
        exact Submodule.smul_mem _ _ (Space.cls_mem_trivalentPart ℂ _)
    | zero => simp
    | add a b _ _ ha hb =>
      exact ⟨fun h => by simp [ha.1 h, hb.1 h], by simpa using Submodule.add_mem _ ha.2 hb.2⟩
    | smul r a _ ha =>
      exact ⟨fun h => by simp [ha.1 h], by simpa using Submodule.smul_mem _ r ha.2⟩
  | zero => simp
  | add a b _ _ ha hb =>
    exact ⟨fun h => by simp [ha.1 h, hb.1 h], by simpa using Submodule.add_mem _ ha.2 hb.2⟩
  | smul r a _ ha =>
    exact ⟨fun h => by simp [ha.1 h], by simpa using Submodule.smul_mem _ r ha.2⟩

/-- The term of degree `n` of the pairing of wheels: the pairing of the two terms of degree
`n`, as every other pair of terms has no gluing or has another number of vertices. -/
theorem component_lensPairing (p n : ℕ) :
    component (Space.degreePart ℂ) n (lensPairing p) =
      Space.vertexProj ℂ Empty (2 * n)
        (FullOpenSpace.innerProduct ℂ
          (component (FullOpenSpace.degreePart ℂ) n (FullOpenSpace.wheels ℂ))
          (component (FullOpenSpace.degreePart ℂ) n
            (GradedCompletion.exp (-FullOpenSpace.wheelSeries ℂ) * scaledWheels p))) := by
  have hX : ∀ e, component (FullOpenSpace.degreePart ℂ) e
      (GradedCompletion.exp (-FullOpenSpace.wheelSeries ℂ) * scaledWheels p) ∈
        FullOpenSpace.wheelsPart ℂ e := fun e => by
    rw [component_mul]
    refine Submodule.sum_mem _ fun q hq => ?_
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hq, scaledWheels, component_mk]
    exact SetLike.GradedMul.mul_mem
      (component_exp_mem (-FullOpenSpace.wheelSeries ℂ) (fun m => by
        rw [map_neg, FullOpenSpace.component_wheelSeries]
        exact Submodule.neg_mem _
          (Submodule.smul_mem _ _ (FullOpenSpace.wheel_mem_wheelsPart ℂ m))) q.1)
      (Submodule.smul_mem _ _ (FullOpenSpace.component_wheels_mem ℂ q.2))
  simp only [lensPairing, component_apply, PowerSeries.coeff_mk]
  refine (finsum_eq_single _ (n, n) fun d hd => ?_).trans rfl
  obtain ⟨h0, h1⟩ := innerProduct_wheelsPart (FullOpenSpace.component_wheels_mem ℂ d.1) (hX d.2)
  simp only [component_apply] at h0 h1
  by_cases h : d.1 = d.2
  · exact Space.vertexProj_of_mem_ne ℂ (fun e => hd (Prod.ext (by omega) (by omega))) h1
  · rw [h0 h, map_zero]

/-- The term of degree `d` of the rescaled wheels element. -/
theorem component_scaledWheels (p d : ℕ) :
    component (FullOpenSpace.degreePart ℂ) d (scaledWheels p) =
      (p : ℂ)⁻¹ ^ d • component (FullOpenSpace.degreePart ℂ) d (FullOpenSpace.wheels ℂ) := by
  rw [scaledWheels, component_mk]

end Aarhus

end
