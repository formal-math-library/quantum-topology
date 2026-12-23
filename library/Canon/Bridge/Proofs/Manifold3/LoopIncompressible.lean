/-
Surfaces which are injective on fundamental groups have no compressing discs.
-/
import Canon.Bridge.Proofs.Manifold.Topological
import Canon.Bridge.Proofs.MullerBasisProof.HalfDisc.Loop
import Canon.Manifold3.Incompressible

/-!
# Injective surfaces have no compressing discs

## Main result

* `Manifold3.isLoopIncompressible_of_isPi1Injective`
-/

open Set Topology Metric

namespace Manifold3

variable {M : Type*} [TopologicalSpace M] {S : Set M}

/-- A surface that is injective on fundamental groups satisfies the loop condition. -/
theorem isLoopIncompressible_of_isPi1Injective (hS : TopManifold.IsTopologicalManifold 2 S)
    (hinj : Canon.IsPi1Injective S) : IsLoopIncompressible S := by
  intro d hd hpre
  let e := (Complex.orthonormalBasisOneI.repr : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
  let c : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ≃ₜ closedBall (0 : ℂ) 1 :=
    e.symm.toHomeomorph.subtype fun v => by simp
  have hc : ∀ v, ‖((c v : closedBall (0 : ℂ) 1) : ℂ)‖ =
      ‖(v : EuclideanSpace ℝ (Fin 2))‖ := fun v => e.symm.norm_map _
  have hno := hinj.not_isCompressingDisc hS.toOther (d ∘ c)
  simp only [Canon.IsCompressingDisc, not_and, not_not] at hno
  obtain ⟨f, hf, hfS, hfb⟩ := hno (hd.comp c.isEmbedding) (by
    rw [preimage_comp, hpre]
    ext v
    simp [hc])
  have hrim : (d ∘ c) '' {v | ‖(v : EuclideanSpace ℝ (Fin 2))‖ = 1} =
      d '' {z : closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1} := by
    rw [image_comp]
    congr 1
    ext z
    exact ⟨fun ⟨v, hv, h⟩ => h ▸ (hc v).trans hv,
      fun hz => ⟨c.symm z, by rw [mem_ofPred_eq, ← hc, c.apply_symm_apply]; exact hz,
        c.apply_symm_apply z⟩⟩
  rw [hrim] at hfb
  let g : closedBall (0 : ℂ) 1 → S := fun z => ⟨f (c.symm z), hfS (mem_range_self _)⟩
  refine ⟨g, (IsEmbedding.subtypeVal.of_comp_iff).1 (hf.comp c.symm.isEmbedding), ?_⟩
  ext x
  rw [mem_preimage, ← hfb]
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨c.symm z, by rw [mem_ofPred_eq, ← hc, c.apply_symm_apply]; exact hz, rfl⟩
  · rintro ⟨v, hv, hvx⟩
    exact ⟨c v, (hc v).trans hv, Subtype.ext (by
      show f (c.symm (c v)) = _; rw [c.symm_apply_apply]; exact hvx)⟩

end Manifold3
