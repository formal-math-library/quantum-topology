/-
The hat homology of a sphere pair.
-/
import Canon.Lemmas.FloerAnalysis.BP.PolygonDifferential
import Canon.Lemmas.FloerAnalysis.INV.GenusZero
import Canon.Lemmas.FloerAnalysis.INV.SphereBand
import Canon.Lemmas.FloerAnalysis.IND.DiagramIndexFormula
import Canon.Lemmas.FloerAnalysis.ISO.BandPairDiscs
import Canon.Lemmas.FloerAnalysis.NICE.Proofs.Shape
import Canon.Lemmas.FloerAnalysis.TR.DiagramFacts
import Canon.Lemmas.FloerAnalysis.INV.Proofs.SphereHomology.Core

/-!
# The homology of a sphere pair

A sphere pair is a band pair with one band: it is nice and admissible, has two generators and,
where the path counts as in a nice diagram, two bigons that cancel modulo two.  So its hat
homology has dimension two.

## Main results

* `FloerAnalysis.INV.IsSpherePair.isNiceDiagram`, `FloerAnalysis.INV.IsSpherePair.isAdmissible`:
  the diagram.
* `FloerAnalysis.INV.IsSpherePair.hatDifferential_eq_zero`: the differential.
* `FloerAnalysis.INV.holdsForGenericPath_homology_spherePair`: the homology.
-/

open Set HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.INV

variable {D : PointedDiagram}

/-- A sphere pair is nice. -/
theorem IsSpherePair.isNiceDiagram (h : IsSpherePair D) :
    Manifold3.IsNiceDiagram (univ : Set D.Surface) D.lower D.upper (range D.w) :=
  let ⟨_, hG⟩ := h.exists_isBandPair
  let ⟨R, _⟩ := hG.exists_pairRealisation
  R.isNiceDiagram

/-- A sphere pair is admissible. -/
theorem IsSpherePair.isAdmissible (h : IsSpherePair D) : D.IsAdmissible :=
  let ⟨_, hG⟩ := h.exists_isBandPair
  let ⟨R, _⟩ := hG.exists_pairRealisation
  isAdmissible_of_pairRealisation R

/-- The differential of a sphere pair vanishes at a path that counts as in a nice diagram. -/
theorem IsSpherePair.hatDifferential_eq_zero (h : IsSpherePair D)
    {J : ℝ → ∀ p : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p}
    (hJ : BP.CountsAsNice D J) : D.hatDifferential J = 0 := by
  obtain ⟨G, hG⟩ := h.exists_isBandPair
  refine hG.hatDifferential_eq_zero
    (fun x y φ f hf hwf hμ hpos => Cells.isEmptyPolygon_of_index_one h.isNiceDiagram hf hpos
      ((hf.isWFree_iff D.w_notMem).1 hwf) (D.maslovIndex_eq_measures x y hμ hf)) hJ

/-- **The homology of a sphere pair** has dimension two. -/
theorem holdsForGenericPath_homology_spherePair (h : IsSpherePair D) (A : AnalyticData D)
    (hcount : A.HoldsForGenericPath (BP.CountsAsNice D)) :
    A.HoldsForGenericPath fun J =>
      Nonempty (hatFloerHomology (range ∘ D.lower) (range ∘ D.upper) D.w J ≃ₗ[ZMod 2]
        ((Fin 1 → Bool) → ZMod 2)) := by
  obtain ⟨G, hG⟩ := h.exists_isBandPair
  obtain ⟨R, -⟩ := hG.exists_pairRealisation
  obtain ⟨T, hT, hd, hP⟩ := hcount
  refine ⟨T, hT, hd, fun J hJ => ?_⟩
  obtain ⟨e⟩ := nonempty_differentialHomology_zero (h.hatDifferential_eq_zero (hP J hJ))
  let σ : D.Generator ≃ (Fin 1 → Bool) :=
    (Equiv.ofBijective _ R.bijective_generator).symm.trans
      ((finCongr h.d_eq_one).arrowCongr (Equiv.refl Bool))
  exact (congrArg (fun X : ModuleCat (ZMod 2) =>
      Nonempty (X ≃ₗ[ZMod 2] ((Fin 1 → Bool) → ZMod 2)))
    (hatFloerHomology_diagram_eq D J.1)).mpr
      ⟨e.trans ((Finsupp.domLCongr σ).trans (Finsupp.linearEquivFunOnFinite _ _ _))⟩

end FloerAnalysis.INV
