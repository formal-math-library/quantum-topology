/-
Standard systems of six curves on all surfaces of genus two.
-/
import Canon.DAHA.GenusTwo.Curves
import Canon.Lemmas.DAHA.GenusTwo.StandardCurves
import Canon.Lemmas.Knot.AmbientIsotopic
import Canon.Lemmas.Surface.CrossOnce
import Canon.Lemmas.Surface.CurveSystem
import Canon.Lemmas.Surface.SmoothClassification
import Canon.Lemmas.Surface.SmoothLoop

/-!
# Every surface of genus two has a standard system of six curves

A diffeomorphism carries standard systems to standard systems, and every closed oriented surface of
genus two is diffeomorphic to the standard one, which has such a system.

## Main results

* `Surface.IsPantsDecomposition.image_homeomorph`: homeomorphisms preserve pants decompositions.
* `GenusTwoDAHA.IsStandardLoopSystem.image_diffeomorph`: diffeomorphisms preserve standard systems.
* `GenusTwoDAHA.exists_isStandardLoopSystem`: the systems exist.
-/

open Set
open scoped Manifold ContDiff

namespace Surface

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Homeomorphisms preserve systems of disjoint simple closed curves that are neither contractible
nor isotopic to each other. -/
theorem essentialSystem_image_homeomorph (e : X ≃ₜ Y) {Q : Set (Set X)}
    (h : (∀ c ∈ Q, IsSimpleClosedCurve c ∧ ¬ IsContractibleCurve c) ∧
      Q.Pairwise fun a b => Disjoint a b ∧ ¬ Knot.AmbientIsotopic a b) :
    (∀ c ∈ image e '' Q, IsSimpleClosedCurve c ∧ ¬ IsContractibleCurve c) ∧
      (image e '' Q).Pairwise fun a b => Disjoint a b ∧ ¬ Knot.AmbientIsotopic a b := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨c, hc, rfl⟩
    rw [isSimpleClosedCurve_image_homeomorph,
      CurveSystem.isContractibleCurve_image_homeomorph_iff]
    exact h.1 c hc
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
    have h1 := h.2 ha hb fun h => hab (h ▸ rfl)
    refine ⟨disjoint_image_of_injective e.injective h1.1, fun h => h1.2 ?_⟩
    have h2 := h.image e.symm
    rwa [← image_comp, ← image_comp, e.symm_comp_self, image_id, image_id] at h2

/-- Homeomorphisms preserve pants decompositions. -/
theorem IsPantsDecomposition.image_homeomorph {P : Set (Set X)} (h : IsPantsDecomposition P)
    (e : X ≃ₜ Y) : IsPantsDecomposition (image e '' P) := by
  obtain ⟨⟨g, hg⟩, hP, hmax⟩ := h
  refine ⟨⟨g, hg.of_homeomorph e⟩, essentialSystem_image_homeomorph e hP, fun Q hQ hPQ c hc =>
    ⟨e.symm '' c, hmax (essentialSystem_image_homeomorph e.symm hQ)
      (fun a ha => ⟨e '' a, hPQ ⟨a, ha, rfl⟩, ?_⟩) ⟨c, hc, rfl⟩, ?_⟩⟩
  · rw [← image_comp, e.symm_comp_self, image_id]
  · rw [← image_comp, e.self_comp_symm, image_id]

end Surface

namespace GenusTwoDAHA

variable {S S' : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [TopologicalSpace S'] [T2Space S']
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S'] [IsManifold (𝓡 2) ∞ S']

/-- Diffeomorphisms carry standard systems of six curves to standard systems. -/
theorem IsStandardLoopSystem.image_diffeomorph {Sg : Surface.ClosedOriented S 2}
    {C : Loop → Set S} (h : IsStandardLoopSystem Sg C) (Sg' : Surface.ClosedOriented S' 2)
    (e : S ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S') : IsStandardLoopSystem Sg' fun l => e '' C l where
  isSmoothLoop l := (h.isSmoothLoop l).image_diffeomorph e
  disjointA i j hij := disjoint_image_of_injective e.injective (h.disjointA hij)
  disjointB i j hij := disjoint_image_of_injective e.injective (h.disjointB hij)
  nonseparating k := by
    have h1 := (h.nonseparating k).image e e.continuous.continuousOn
    rwa [image_compl_eq (f := e) e.bijective] at h1
  isPantsDecomposition := by
    have h1 := h.isPantsDecomposition.image_homeomorph e.toHomeomorph
    rwa [← range_comp] at h1
  disjointAB k := disjoint_image_of_injective e.injective (h.disjointAB k)
  crossOnce i k hik := (Surface.crossOnce_image_homeomorph e.toHomeomorph).2 (h.crossOnce i k hik)

/-- **Every closed oriented surface of genus two has a standard system of six curves.** -/
theorem exists_isStandardLoopSystem (Sg : Surface.ClosedOriented S 2) :
    ∃ C : Loop → Set S, IsStandardLoopSystem Sg C := by
  obtain ⟨e, -⟩ := Surface.exists_diffeomorph_standard_of_isOfType Sg.isOfType Sg.orientation
  let Sg₀ : Surface.ClosedOriented (Surface.standard 2) 2 :=
    ⟨Surface.standardOrientation 2, Surface.isOfType_of_homeomorph_standard (.refl _)⟩
  have h : IsStandardLoopSystem Sg₀ StandardSurface.standardLoops :=
    ⟨StandardSurface.isSmoothLoop_standardLoops, StandardSurface.pairwise_disjoint_seam,
      StandardSurface.pairwise_disjoint_oval, StandardSurface.isConnected_compl_seam,
      StandardSurface.isPantsDecomposition_seam, StandardSurface.disjoint_seam_oval,
      StandardSurface.crossOnce_seam_oval⟩
  exact ⟨_, h.image_diffeomorph Sg e.symm⟩

end GenusTwoDAHA
