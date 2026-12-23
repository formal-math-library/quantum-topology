/-
Mapping classes of diffeomorphisms and of homeomorphisms of a closed surface.
-/
import Canon.Bridge.Proofs.Surface.DehnNielsenBaer.Inner
import Canon.Bridge.Proofs.Surface.InnerTrivial
import Canon.Bridge.Proofs.Surface.ModelOther
import Canon.Bridge.Proofs.Surface.ToHomeoMod

/-!
# Mapping classes of diffeomorphisms and of homeomorphisms

For a closed oriented surface of positive genus the group of orientation-preserving
diffeomorphisms up to smooth isotopy is the group of orientation-preserving homeomorphisms up to
isotopy.

Route: every homeomorphism is isotopic to a diffeomorphism by smoothing, and diffeomorphisms
which are isotopic are homotopic, so smoothly isotopic by Baer's theorem.

## Main results

* `Surface.ClosedOriented.bijective_toHomeoMod`: it is bijective in positive genus.
-/

open scoped Manifold ContDiff unitInterval

noncomputable section

namespace Surface

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S]

variable {g : ℕ}

/-- On a closed oriented surface of positive genus the mapping classes of diffeomorphisms are
those of homeomorphisms. -/
theorem ClosedOriented.bijective_toHomeoMod (Sg : ClosedOriented S g) (hg : 1 ≤ g) :
    Function.Bijective (toHomeoMod Sg.orientation) := by
  have := Sg.isOfType.t2Space
  have := Sg.isOfType.compactSpace
  have := Sg.isOfType.connectedSpace
  refine ⟨(injective_iff_map_eq_one _).2 fun x hx => ?_, fun y => ?_⟩
  · obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective x
    have hom := (HomeoMod.mk_eq_mk_iff (g := 1).1 hx).homotopic
    obtain ⟨T, Φ, hΦ, hT⟩ := Sg.exists_model_other
    apply (modEquivOtherOfDiffeomorph Φ hΦ).injective
    rw [map_one, ← map_one (Canon.MappingClassGroup.mk T.orientation (∅ : Set T.carrier))]
    refine Canon.MappingClassGroup.mk_eq_mk_of_homotopic hg hT ?_
    have h := ((ContinuousMap.Homotopic.refl (Φ.toHomeomorph : C(S, T.carrier))).comp hom).comp
      (ContinuousMap.Homotopic.refl (Φ.toHomeomorph.symm : C(T.carrier, S)))
    convert h using 1
    · exact ContinuousMap.ext fun z => rfl
    · exact ContinuousMap.ext fun z => (Φ.apply_symm_apply z).symm
  · obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective y
    obtain ⟨d, hd, h⟩ := exists_mem_diffeoGroup_isotopicThrough Sg.orientation f.2
    exact ⟨QuotientGroup.mk ⟨d, hd⟩, HomeoMod.mk_eq_mk_iff.2 h.symm⟩

end Surface
