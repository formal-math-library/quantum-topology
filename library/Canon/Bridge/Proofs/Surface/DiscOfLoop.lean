import Canon.Other.Proofs.Lemmas.Manifold.Pi1Injective.Compressing
import Canon.Surface.Curve

/-!
# Null-homotopic simple closed curves of a surface

In a surface an injective closed curve that is null-homotopic bounds a disc.

## Main results

* `Manifold3.boundsDisk_range_of_nullhomotopic`
-/

open Set Metric Topology

namespace Manifold3

/-- In a surface an injective closed curve that is null-homotopic bounds a disc. -/
theorem boundsDisk_range_of_nullhomotopic {T : Type*} [TopologicalSpace T]
    (hT : Canon.IsTopologicalManifoldWithBoundary 2 T) {R : C(Circle, T)}
    (hi : Function.Injective R) (hR : R.Nullhomotopic) : Surface.BoundsDisk (range R) := by
  classical
  obtain ⟨F, hF⟩ := Canon.exists_disc_extension_of_nullhomotopic hR
  -- the disc of `ℂ` as the disc of the Euclidean plane
  let e : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    Complex.orthonormalBasisOneI.repr.toHomeomorph.subtype fun z => by simp
  let G : ℂ → T := fun z => if hz : z ∈ closedBall (0 : ℂ) 1 then F (e ⟨z, hz⟩) else R 1
  have hG (z : closedBall (0 : ℂ) 1) : G z = F (e z) := dif_pos z.2
  have hGz (z : Circle) : G z = R z := (hG ⟨z, sphere_subset_closedBall z.2⟩).trans (hF z _)
  obtain ⟨g, hg, -, hgim⟩ := Canon.boundsDiscIn_univ_of_injOn_sphere hT (F := G)
    (continuousOn_iff_continuous_domRestrict.2 ((F.continuous.comp e.continuous).congr
      fun z => (hG z).symm))
    fun a ha b hb hab => congrArg Subtype.val
      (hi (((hGz ⟨a, ha⟩).symm.trans hab).trans (hGz ⟨b, hb⟩)) : (⟨a, ha⟩ : Circle) = ⟨b, hb⟩)
  have he (z : closedBall (0 : ℂ) 1) : ‖(e z).1‖ = ‖z.1‖ :=
    Complex.orthonormalBasisOneI.repr.norm_map z
  refine ⟨g ∘ e, hg.comp e.isEmbedding, Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨w, hw, h⟩ := hgim.subset ⟨e z, (he z).trans hz, rfl⟩
    exact ⟨⟨w, hw⟩, (hGz ⟨w, hw⟩).symm.trans h⟩
  · rintro _ ⟨z, rfl⟩
    obtain ⟨p, hp, h⟩ := hgim.symm.subset ⟨z, z.2, rfl⟩
    refine ⟨e.symm p, (he _).symm.trans ?_, ?_⟩
    · rwa [e.apply_symm_apply]
    · rw [Function.comp_apply, e.apply_symm_apply, h, hGz]

end Manifold3
