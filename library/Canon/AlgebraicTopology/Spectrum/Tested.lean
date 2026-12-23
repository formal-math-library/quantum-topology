/-
Prespectra whose topology is tested by compact Hausdorff spaces.
-/
import Canon.AlgebraicTopology.Spectrum.Basic

/-!
# Prespectra tested by compact Hausdorff spaces

The spectra of Elmendorf, Kriz, Mandell and May consist of compactly generated spaces. Prespectra
tested by compact Hausdorff spaces take their place among the prespectra of arbitrary spaces.
-/

universe u v

open CoordinateFree

namespace ComplementaryLemmas

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

/-- A prespectrum `Z` is tested by compact Hausdorff spaces when a function from `Z` to a spectrum
that respects base points and structure maps is continuous as soon as it is continuous along all
maps from compact Hausdorff spaces. It is so when the levels of `Z` are compactly generated. -/
def IsTested (Z : Prespectrum.{u, v} (IndexingSet.univ : IndexingSet U)) : Prop :=
  ∀ (Y : Spectrum.{u, v} (IndexingSet.univ : IndexingSet U))
    (φ : ∀ V, Z.space V → Y.obj.space V), (∀ V, φ V (Z.base V) = Y.obj.base V) →
    (∀ V W h z a, φ W (Z.structureMap V W h (z, a)) = Y.obj.structureMap V W h (φ V z, a)) →
    (∀ V (P : Type (max u v)) [TopologicalSpace P] [CompactSpace P] [T2Space P]
      (z : C(P, Z.space V)), Continuous fun p => φ V (z p)) → ∀ V, Continuous (φ V)

end ComplementaryLemmas
