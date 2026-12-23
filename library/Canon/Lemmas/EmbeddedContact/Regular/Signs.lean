/-
The signs of the counted currents, for regular structures.
-/
import Canon.FloerApplications.TaubesIsomorphism.Homology
import Canon.Lemmas.EmbeddedContact.Adjunction.IndexFamily
import Canon.Lemmas.EmbeddedContact.Adjunction.Inequality
import Canon.Lemmas.EmbeddedContact.Regular.TranslationBorder
import Canon.Lemmas.EmbeddedContact.Translation
import Canon.Lemmas.FloerApplications.Taubes.Regularity.TangentPlanes
import Canon.Lemmas.FloerApplications.Taubes.Signs.CurrentSigns
import Canon.Lemmas.FloerApplications.Taubes.Signs.Translation

/-!
# Signs for regular structures

The currents of index one between admissible orbit sets consist of one embedded curve of index one
and of cylinders over closed orbits. If the structure is regular, orientation data give each of them
one sign, and translates have the same sign.

## Main result

* `EmbeddedContact.IsRegularStructure.hasSigns`
-/

open Filter Manifold3 Set Topology FarFloer.Taubes
open SingularInstanton (Border)
open scoped ContDiff Manifold

noncomputable section

universe u

namespace EmbeddedContact

variable {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
  {v : Parametrisation M}

/-- **Signs**: for a regular structure each counted current has one sign, the same for all its
translates. -/
theorem IsRegularStructure.hasSigns (h : IsRegularStructure α J)
    (hα : IsContactForm o α) (hn : IsNondegenerateReeb α)
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (d : OrientationData α J)
    (Γ : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) : HasSigns d Γ := by
  classical
  have hJ := h.isCompatibleStructure
  rintro p m _ ⟨𝒞, ⟨⟨u, hu⟩, hI⟩, rfl⟩
  obtain ⟨-, -, h1⟩ := ((hI 1).2 rfl).nonneg_and_eq_one hα hn he h.one_le
  obtain ⟨v, hv, hvc, hv1, hvi, -, hv0, hS⟩ := h1 rfl
  let k₀ : ↥𝒞.support := ⟨v.image, by simp [hv1]⟩
  -- the component that is no cylinder is parametrised by `v`
  have hu' := hu.update hα hJ hv (i₀ := k₀) rfl
  have hk₀ : Function.update u k₀ v k₀ = v := Function.update_self ..
  have hcyl (k) (hk : k ≠ k₀) : IsOrbitCylinder α (Function.update u k₀ v k) := by
    obtain ⟨C, hC, hkC, -⟩ := (hS k k.2).resolve_left fun e => hk (Subtype.ext e)
    exact ⟨C, hC, (hu'.image_eq k).trans hkC⟩
  have hne (k) : ∀ z ∈ (Function.update u k₀ v k).interior,
      curveDeriv (Function.update u k₀ v k) z ≠ 0 := by
    obtain rfl | hk := eq_or_ne k k₀
    · rwa [hk₀]
    · obtain ⟨C, hC, hkC⟩ := hcyl k hk
      exact ((hu'.isCurve k).exists_punctures_eq hα hJ hC hkC).1
  have himm (k) (z) (hz : z ∈ (Function.update u k₀ v k).interior) :=
    injective_curveDeriv (J := ⟨J, hJ⟩) hα ((hu'.isCurve k).2.2.2.2.2.1 z hz) (hne k z hz)
  obtain ⟨b, hb⟩ := h.exists_isTranslationBorder hα hn hu'.isCurve himm (k₀ := k₀)
    (by rwa [hk₀]) (by rwa [hk₀]) hcyl
  obtain ⟨σ, hσ, huniq⟩ := existsUnique_hasCurrentSign hα hn hJ d p.2.1 m.2.1 hu' himm hb
  refine ⟨σ, ⟨𝒞, ⟨0, ?_⟩, hσ⟩, ?_⟩
  · refine (congrArg (Finsupp.mapDomain · 𝒞) (funext fun S => ?_)).trans Finsupp.mapDomain_id
    simp
  · rintro τ ⟨_, ⟨c, rfl⟩, hτ⟩
    exact huniq τ ((hasCurrentSign_translate_iff c).1 hτ)

end EmbeddedContact
