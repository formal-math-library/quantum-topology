/-
Mapping classes of diffeomorphisms and of homeomorphisms of a punctured surface.
-/
import Canon.Bridge.Proofs.Surface.OpenDiffeomorphIsotopy
import Canon.Bridge.Proofs.Surface.PunctureNormal.Extension
import Canon.Bridge.Proofs.Surface.PunctureNormal.SmoothClass
import Canon.Lemmas.BordismPresentation.ModularFunctor.HomeomorphPreservesAt
import Canon.Surface.NielsenThurstonTypes.Proofs.SmallTypes.StageOrientation
import Canon.Surface.ToHomeoMod

/-!
# Smooth and topological mapping classes of punctured surfaces

On a surface without boundary that need not be compact, every orientation-preserving homeomorphism
is isotopic to an orientation-preserving diffeomorphism.  On a closed surface less finitely many
points, of negative Euler characteristic, the orientation-preserving diffeomorphisms up to smooth
isotopy are the orientation-preserving homeomorphisms up to isotopy.

## Main results

* `Surface.surjective_toHomeoMod_empty`: every mapping class of homeomorphisms is smooth.
* `Surface.IsOfType.bijective_toHomeoMod`: the comparison for punctured surfaces.
-/

open Function
open scoped Manifold ContDiff unitInterval

namespace Surface

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] (o : Manifold.Orientation (𝓡 2) S)

/-- On a connected surface without boundary every orientation-preserving homeomorphism is isotopic
to an orientation-preserving diffeomorphism, so forgetting smoothness is a surjective homomorphism
of mapping class groups. -/
theorem surjective_toHomeoMod_empty [T2Space S] [SecondCountableTopology S] [ConnectedSpace S] :
    Surjective (Mod.toHomeoMod o (∅ : Set S)) := fun c => by
  have := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 2)) S
  obtain ⟨F, rfl⟩ := QuotientGroup.mk_surjective c
  let L := Complex.orthonormalBasisOneI.repr.symm.toContinuousLinearEquiv
  have hS : ∀ x : S, ∃ c : PartialDiffeomorph (𝓡 2) 𝓘(ℝ, ℂ) S ℂ ∞, x ∈ c.source := fun x =>
    ⟨(Manifold.extChartAtSymmPartialDiffeomorph x).symm.trans L.toDiffeomorph.toPartialDiffeomorph,
      ⟨mem_extChartAt_source x, ModelWithCorners.isInteriorPoint_iff.1
        BoundarylessManifold.isInteriorPoint⟩, trivial⟩
  obtain ⟨f, T, hT, hT0, hf⟩ := exists_isotopic_diffeomorph hS hS (F : S ≃ₜ S)
  obtain ⟨hf', h⟩ := exists_mem_homeoGroup_of_isotopic (ψ := f.toHomeomorph) F
    (Homeomorph.isotopicThrough_iff.2 ⟨⟨fun q => (F : S ≃ₜ S) (T q.1 q.2), by fun_prop⟩,
      fun x => congrArg (F : S ≃ₜ S) (hT0 x), fun x => (hf x).symm,
      fun t => ⟨(T t).trans (F : S ≃ₜ S), trivial, fun _ => rfl⟩⟩)
  exact ⟨QuotientGroup.mk ⟨f.toHomeomorph, mem_diffeoGroup_empty f.contMDiff f.symm.contMDiff
    fun x => BordismPresentation.ModularFunctor.preservesAt_of_homeomorphPreserves hf'.1
      BoundarylessManifold.isInteriorPoint (f.mdifferentiable (by simp) x)
      (f.mfderivToContinuousLinearEquiv (by simp) x).injective⟩, h⟩

variable {o} {g n : ℕ}

/-- **The mapping classes of diffeomorphisms of a punctured surface are those of homeomorphisms**:
on a closed surface less finitely many points, of negative Euler characteristic, forgetting
smoothness is an isomorphism from the group of orientation-preserving diffeomorphisms modulo smooth
isotopy onto the group of orientation-preserving homeomorphisms modulo isotopy. -/
theorem IsOfType.bijective_toHomeoMod (hS : IsOfType S g 0 n) (hgn : 2 < 2 * g + n) :
    Bijective (Mod.toHomeoMod o (∅ : Set S)) := by
  have := hS.t2Space
  have := hS.secondCountableTopology
  have := hS.connectedSpace
  refine ⟨fun a b hab => ?_, surjective_toHomeoMod_empty o⟩
  obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective a
  obtain ⟨k, rfl⟩ := QuotientGroup.mk_surjective b
  exact hS.mk_eq_mk_of_homotopic hgn (HomeoMod.mk_eq_mk_iff.1 hab).homotopic

end Surface
