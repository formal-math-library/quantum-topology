/-
An open disc with holes drawn in the plane less finitely many points.
-/
import Canon.Lemmas.Manifold.GluedManifold
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold3.Handlebody
import Canon.Lemmas.PlanarDomain.Orientation
import Canon.Lemmas.Surface.DiscWithHolesType
import Canon.Lemmas.Surface.PlaneCylinderType
import Canon.Lemmas.Surface.PuncturedClassification

/-!
# Drawing a disc with holes in the plane

A smooth oriented surface homeomorphic to an open disc with `g` holes maps by an orientation
preserving embedding onto the plane less `g` points.

## Main results

* `Standardisation.Extraction.exists_planar_embedding`: the embedding.
-/

noncomputable section

open Set Metric
open scoped Manifold ContDiff Topology

namespace Standardisation.Extraction

/-- **Drawing in the plane.**  A smooth oriented surface homeomorphic to an open disc with `g`
holes is carried by an orientation preserving embedding onto the plane less `g` points. -/
theorem exists_planar_embedding {F : Type*} [TopologicalSpace F]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [IsManifold (𝓡 2) ∞ F] {g : ℕ}
    (h : Nonempty (F ≃ₜ interior (Manifold3.discWithHoles g)))
    (o : Manifold.Orientation (𝓡 2) F) :
    ∃ (P : Fin g → ℂ) (e : F → ℂ), Function.Injective P ∧ Function.Injective e ∧
      range e = (range P)ᶜ ∧ IsLocalDiffeomorph (𝓡 2) 𝓘(ℝ, ℂ) ∞ e ∧
      o.Preserves PlanarDomain.planeOrientation e := by
  classical
  obtain ⟨h⟩ := h
  have hF : Surface.IsOfType F 0 0 (g + 1) :=
    (Checks.Handlebody.isOfType_interior_discWithHoles g).of_homeomorph h.symm
  set P : Fin g → ℂ := fun i => ((i : ℕ) : ℂ)
  have hP : Function.Injective P := fun i j hij => Fin.ext (by simpa [P] using hij)
  set U : TopologicalSpace.Opens ℂ := ⟨(range P)ᶜ, (finite_range P).isClosed.isOpen_compl⟩
  have hU : Surface.IsOfType U 0 0 (g + 1) := by
    have h1 := Surface.isOfType_complex.compl_finset (Finset.univ.image P)
    rw [Finset.card_image_of_injective _ hP, Finset.card_univ, Fintype.card_fin,
      Nat.add_comm] at h1
    refine h1.of_homeomorph (Homeomorph.setCongr (s := {z | z ∉ Finset.univ.image P}) ?_)
    ext z
    simp [U]
  obtain ⟨Φ, hΦ⟩ := Surface.exists_diffeomorph_of_isOfType_punctured o
    (PlanarDomain.planeOrientation.restrictOpens U) hF hU
  refine ⟨P, Subtype.val ∘ Φ, hP, Subtype.val_injective.comp Φ.injective, ?_, fun x => ?_, ?_⟩
  · rw [range_comp, show range (Φ : F → U) = univ from Φ.surjective.range_eq, image_univ]
    exact Subtype.range_val
  · exact IsLocalDiffeomorphAt.comp
      (hf := Φ.isLocalDiffeomorph x)
      (hg := (Manifold.isLocalDiffeomorph_subtype_val (I := 𝓘(ℝ, ℂ)) U) (Φ x))
  · exact fun x => Manifold.Orientation.PreservesAt.comp
      (PlanarDomain.planeOrientation.restrictOpens_preserves U (Φ x)) (hΦ x)
      ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
      (Φ.mdifferentiable (by simp) x)

end Standardisation.Extraction
