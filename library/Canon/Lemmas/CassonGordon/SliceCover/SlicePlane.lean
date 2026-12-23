/-
The flat plane of a topologically slice knot.
-/
import Canon.Lemmas.CassonGordon.SliceCover.ExtendedDisc
import Canon.Lemmas.TopManifold.SubmanifoldBoundary
import Canon.TopManifold.SliceKnot

/-!
# The flat plane of a slice disc

A topologically slice knot `K` of the 3-sphere bounds in `ℝ⁴` a closed flat plane which outside
the open unit ball is the cone on `K`.

## Main results

* `CassonGordon.apply_norm_eq_one_iff_of_disc`: a disc meets the sphere in its rim.
* `CassonGordon.exists_plane_of_isTopologicallySliceKnot`.
-/

open Metric Set TopManifold Topology

namespace CassonGordon

/-- A disc that is a proper submanifold of the ball meets the sphere exactly in its rim. -/
theorem apply_norm_eq_one_iff_of_disc {D : Set (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hD : IsProperSubmanifold 4 2 D) (h : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ≃ₜ D)
    (q : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    ‖((h q).1 : EuclideanSpace ℝ (Fin 4))‖ = 1 ↔ ‖(q : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
  have h₁ := hD.mem_boundary_subtype_iff (h q)
  rw [mem_boundary_iff_of_isOpenEmbedding h.isOpenEmbedding q, boundary_closedBall,
    boundary_closedBall] at h₁
  exact h₁.symm

/-- **The plane of a slice knot.**  A topologically slice knot bounds in `ℝ⁴` a closed flat
plane that outside the open unit ball is the cone on the knot. -/
theorem exists_plane_of_isTopologicallySliceKnot
    {K : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (hK : IsTopologicallySliceKnot K) :
    ∃ f : ℝ × ℝ → EuclideanSpace ℝ (Fin 4), IsClosedEmbedding f ∧
      (∀ q, HasFlatChartAt 4 2 (range f) (f q)) ∧
      ∀ x : EuclideanSpace ℝ (Fin 4), 1 ≤ ‖x‖ →
        (x ∈ range f ↔ ∃ y ∈ K, (y : EuclideanSpace ℝ (Fin 4)) = ‖x‖⁻¹ • x) := by
  obtain ⟨D, hD, h, hhK⟩ := hK
  have hs := apply_norm_eq_one_iff_of_disc hD h
  let φ : ℝ × ℝ ≃ₜ EuclideanSpace ℝ (Fin 2) :=
    Complex.equivRealProdCLM.toHomeomorph.symm.trans
      Complex.orthonormalBasisOneI.repr.toHomeomorph
  let ψ := φ.trans (radialExtensionHomeomorph h hs)
  have hrange : range (fun q => (ψ q : EuclideanSpace ℝ (Fin 4))) = radialExtension D := by
    ext x
    exact ⟨fun ⟨q, hq⟩ => hq ▸ (ψ q).2, fun hx => ⟨ψ.symm ⟨x, hx⟩, by simp⟩⟩
  refine ⟨fun q => ψ q, (isClosed_radialExtension hD.2.1).isClosedEmbedding_subtypeVal.comp
    ψ.isClosedEmbedding, fun q => ?_, fun x hx => ?_⟩
  · rw [hrange]
    exact hasFlatChartAt_radialExtension hD (ψ q).2
  · rw [hrange]
    show radialRetract x ∈ D ↔ _
    rw [← coe_radialRetract_of_one_le hx]
    constructor
    · intro hxD
      have hq : ‖(h.symm ⟨radialRetract x, hxD⟩ : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
        rw [← hs, h.apply_symm_apply]
        exact (norm_radialRetract_eq_one_iff x).2 hx
      have := hhK.subset ⟨_, hq, rfl⟩
      simp only [h.apply_symm_apply] at this
      exact this
    · rintro ⟨y, hy, hyx⟩
      obtain ⟨q, -, hq⟩ := hhK.superset (show radialRetract x ∈ _ from ⟨y, hy, hyx⟩)
      exact hq ▸ (h q).2

end CassonGordon
