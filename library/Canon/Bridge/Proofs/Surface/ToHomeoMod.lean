/-
The map from mapping classes of diffeomorphisms to those of homeomorphisms.
-/
import Canon.Bridge.Proofs.Surface.MappingClassPresentation.Isotopy
import Canon.Bridge.Proofs.Surface.DiffeomorphIsotopy

/-!
# From diffeomorphisms to homeomorphisms

Every orientation-preserving homeomorphism of a compact connected surface is isotopic to an
orientation-preserving diffeomorphism, and a mapping class of diffeomorphisms is a mapping class
of homeomorphisms.

## Main results

* `Surface.exists_mem_diffeoGroup_isotopicThrough`: smoothing in the orientation-preserving
  groups.
* `Surface.toHomeoMod`: the comparison homomorphism.
-/

open scoped Manifold ContDiff unitInterval

noncomputable section

namespace Surface

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S]

/-- An orientation-preserving homeomorphism of a compact connected surface is isotopic, through
such homeomorphisms, to an orientation-preserving diffeomorphism. -/
theorem exists_mem_diffeoGroup_isotopicThrough (o : Manifold.Orientation (𝓡 2) S) [T2Space S]
    [CompactSpace S] [PreconnectedSpace S] {f : S ≃ₜ S} (hf : f ∈ homeoGroup o (∅ : Set S)) :
    ∃ d ∈ diffeoGroup o (∅ : Set S),
      Homeomorph.IsotopicThrough (homeoGroup o (∅ : Set S)) f d := by
  obtain ⟨Φ, G, hG, h0, h1⟩ := exists_diffeomorph_isotopy f
  have hmem : ∀ t, G t ∈ homeoGroup o (∅ : Set S) := fun t => mem_homeoGroup_empty <| by
    simpa using Manifold.Orientation.homeomorphPreserves_of_family (o := o)
      (F := fun s => G (s * t))
      (hG.comp (((continuous_fst).mul continuous_const).prodMk continuous_snd))
      (by simp [h0]; rfl)
  have hΦ : Φ.toHomeomorph = G 1 * f := Homeomorph.ext fun z => (h1 z).symm
  have hdh : Φ.toHomeomorph ∈ homeoGroup o (∅ : Set S) := hΦ ▸ mul_mem (hmem 1) hf
  have ht := (o.homeomorphPreserves_toOther_iff o Φ.toHomeomorph).2 hdh.1
  have hp : o.Preserves o Φ := (o.preserves_toOther_iff o Φ).1 fun x =>
    ht.preservesOrientation (Φ.mdifferentiable (by simp) x)
      (Φ.mfderivToContinuousLinearEquiv (by simp) x).bijective
  refine ⟨Φ.toHomeomorph, ⟨⟨⟨Φ.contMDiff, Φ.symm.contMDiff, hp⟩, hdh.2.1⟩, hdh.2.2⟩,
    Homeomorph.isotopicThrough_iff.2 ⟨⟨fun q => G q.1 (f q.2),
      hG.comp (continuous_fst.prodMk (f.continuous.comp continuous_snd))⟩, fun z => ?_, h1,
      fun t => ⟨G t * f, mul_mem (hmem t) hf, fun _ => rfl⟩⟩⟩
  show G 0 (f z) = f z
  rw [h0]
  rfl

/-- A mapping class of diffeomorphisms is a mapping class of homeomorphisms. -/
def toHomeoMod (o : Manifold.Orientation (𝓡 2) S) :
    Mod o (∅ : Set S) →* HomeoMod o (∅ : Set S) :=
  QuotientGroup.map (smoothIsotopicToOne o (∅ : Set S))
    (Homeomorph.isotopicToOne (homeoGroup o (∅ : Set S)))
    (Subgroup.inclusion (diffeoGroup_le_homeoGroup ∅)) fun _ hf =>
      Homeomorph.mem_isotopicToOne.2 <| by
        obtain ⟨F, h0, h1, hF⟩ :=
          Homeomorph.isotopicThrough_iff.1 (SmoothIsotopicThrough.isotopicThrough hf)
        exact Homeomorph.isotopicThrough_iff.2 ⟨F, h0, h1, fun t => (hF t).imp fun _ hk =>
          ⟨diffeoGroup_le_homeoGroup ∅ hk.1, hk.2⟩⟩

/-- On representatives the comparison is the inclusion. -/
@[simp] theorem toHomeoMod_mk (o : Manifold.Orientation (𝓡 2) S)
    (f : diffeoGroup o (∅ : Set S)) :
    toHomeoMod o (QuotientGroup.mk f) =
      QuotientGroup.mk (⟨f, diffeoGroup_le_homeoGroup ∅ f.2⟩ : homeoGroup o (∅ : Set S)) :=
  rfl

end Surface
