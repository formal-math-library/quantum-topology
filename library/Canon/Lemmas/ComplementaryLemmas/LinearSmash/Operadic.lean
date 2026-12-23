import Canon.Lemmas.ComplementaryLemmas.LinearSmash.ActionPoints
import Canon.Lemmas.ComplementaryLemmas.LinearSmash.Sections
import Canon.Lemmas.ComplementaryLemmas.OperadOverL.GeneratedPower
import Canon.Lemmas.FoundationalLemmas.LinearIsometries.Pullback

/-!
# Being tested by compact Hausdorff spaces
-/

universe u

open CategoryTheory OnePoint Topology CoordinateFree FoundationalLemmas
open CoordinateFree.IndexingSet (mapIsometry imageLevel)
open GeneratedSubspectrum (generated)
open LinearIsometries (spectrumPullbackId spectrumPullbackComp pullbackId_heq pullbackComp_heq)

noncomputable section

namespace ComplementaryLemmas.LinearSmash

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  {𝕃 : LinearIsometriesMonad.{u, u} U} {M N : LSpectrum 𝕃}
  {Y : Spectrum.{u, u} (IndexingSet.univ : IndexingSet U)}

/-- A spectrum is tested by compact Hausdorff spaces if its topology is the finer one that is. -/
theorem isTested_of_section (s : Y.obj ⟶ (FunctionSpectrum.tested Y).obj)
    (h : ∀ V y, (s.map V y).val = y) : IsTested Y.obj := fun Z φ hb hs hc V =>
  ((FunctionSpectrum.isTested_tested Y Z (fun V y => φ V y.val) hb (fun V W h y => hs V W h y.val)
    (fun V P _ _ _ y => hc V P ⟨_, FunctionSpectrum.continuous_val.comp y.continuous⟩) V).comp
      (s.map V).continuous).congr fun y => congrArg (φ V) (h V y)

end ComplementaryLemmas.LinearSmash
