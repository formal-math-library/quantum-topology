/-
Isomorphic homology in a flavour along stabilisations next to the basepoint.
-/
import Canon.Lemmas.FloerAnalysis.Flavours.Proofs.LevelEquivalence
import Canon.Lemmas.FloerAnalysis.Flavours.Proofs.SpinModelInvariance

/-!
# Every flavour under stabilisation

A model of a stabilisation next to the basepoint has the counts of the diagram up to any given
multiplicity, on every set of generators and the set over it.  With the bound of the two strong
domain antichains as this multiplicity the counts agree in all, and the model is diffeomorphic to
the stabilisation.  So a stabilisation next to the basepoint keeps the homology of every flavour
on the sets (Ozsváth and Szabó, Holomorphic disks, Theorem 10.2).

## Main results

* `FloerAnalysis.FlavourLevels.areLevelEquivalentOn_of_isStabilisationMap`: the invariance.
-/

open Set Function HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.FlavourLevels

open PointedDiagram Stab

variable {D D' : PointedDiagram} {p : D.Surface} {g : OpenPartialHomeomorph D.Surface D'.Surface}

/-- **A stabilisation next to the basepoint keeps the homology of every flavour** on a set closed
under classes with a strong domain antichain and the set over it. -/
theorem areLevelEquivalentOn_of_isStabilisationMap (hk : D.k = 1) (hD : D.IsAdmissible)
    (hg : IsStabilisationMap D D' p g) (hw : g '' range D.w = range D'.w)
    (hp : ∃ m, p ∈ connectedComponentIn (⋃ j, range (D.lower j) ∪ range (D.upper j))ᶜ (D.w m))
    {S : Set D.Generator} {S' : Set D'.Generator} (hS : IsClassClosed D S)
    (hS' : IsClassClosed D' S') (hSS' : IsStabilisedSet g S S')
    (hanti : HasStrongDomainAntichain D S) (hanti' : HasStrongDomainAntichain D' S')
    (f : Flavour) : AreLevelEquivalentOn f D S D' S' := by
  obtain ⟨N, hN⟩ := hanti.exists_hasMultiplicityBound
  obtain ⟨N', hN'⟩ := hanti'.exists_hasMultiplicityBound
  obtain ⟨c, hc, hdis, f₁, m, m', A, J, A', K, hJ, hK, hm, hf₁, hw₁, he⟩ :=
    exists_model_setCount_eq hk hD (max N N')
  obtain ⟨Φ, hΦ, himg⟩ := exists_modelDiffeomorph hk hg hw hp ⟨m, hm⟩ hf₁ hw₁
  set S₁ := stabilisedSet (modelDiagram D c hc hdis) f₁ S
  have hS₁ : IsStabilisedSet f₁ S S₁ := isStabilisedSet_stabilisedSet hf₁ S
  have himg₁ := himg S S' hSS' S₁ hS₁
  have hcl₁ := hS'.of_isImageSet hΦ himg₁
  have hanti₁ := hanti'.of_isImageSet hΦ himg₁
  obtain ⟨-, hk₁⟩ := admissible_and_k_of_isStabilisationAt hk hD
    (isStabilisationAt_model hc hdis)
  have hN₁ := hN'.of_isImageSet hΦ himg₁
  have hB : IsBoundedStage (max N N') D S := ⟨hk, hS, hanti, fun x hx y hy φ h hμ hh h0 i =>
    (hN x hx y hy φ h hμ hh h0 i).trans (by exact_mod_cast le_max_left N N')⟩
  have hB₁ : IsBoundedStage (max N N') (modelDiagram D c hc hdis) S₁ :=
    ⟨hk₁, hcl₁, hanti₁, fun x hx y hy φ h hμ hh h0 i =>
      (hN₁ x hx y hy φ h hμ hh h0 i).trans (by exact_mod_cast le_max_right N N')⟩
  obtain ⟨e, -, he⟩ := he S S₁ hS₁
  have hmodel : AreLevelEquivalentOn f D S (modelDiagram D c hc hdis) S₁ :=
    .of_paths (isCountRelation_levelIso f) hJ hK (areLevelEquivalentOn_refl hk hS hanti f)
      (areLevelEquivalentOn_refl hk₁ hcl₁ hanti₁ f)
      (levelIso_setCount_of_eq hB hB₁ hJ hK e m m' he f)
  exact hmodel.trans (isCountRelation_levelIso f) (by omega)
    (areLevelEquivalentOn_of_isPointedDiffeomorphism hk₁ Φ hΦ hcl₁ hS' hanti₁ hanti' himg₁ f)

end FloerAnalysis.FlavourLevels

end
