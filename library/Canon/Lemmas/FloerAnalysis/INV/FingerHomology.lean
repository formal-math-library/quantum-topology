/-
The hat homology of a finger model.
-/
import Canon.Lemmas.FloerAnalysis.BP.FingerCopy
import Canon.Lemmas.FloerAnalysis.INV.Chain
import Canon.Lemmas.FloerAnalysis.SURG.ClassSplitting
import Mathlib.LinearAlgebra.TensorProduct.Pi

/-!
# The homology of a finger model

For paths that count discs as in nice diagrams the differential of a finger model over a nice
diagram is one copy of the smaller differential for each of the two new points, so its homology
is that of the smaller diagram tensored with a space of dimension two.

## Main results

* `FloerAnalysis.INV.nonempty_homology_fingerModel`.
-/

open Set HeegaardFloer
open scoped Manifold ContDiff TensorProduct

noncomputable section

namespace FloerAnalysis.INV

open BP (PairData CountsAsNice HasIndexFormula)

/-- **The homology of a finger model** is that of the smaller diagram, twice. -/
theorem nonempty_homology_fingerModel {D : PointedDiagram} {P : PairData D}
    {H V L : Set D.Surface} {j : Fin D.k} {x₀ y₀ : D.Surface}
    (h : P.IsFingerModel H V L j x₀ y₀) (hd2 : 2 ≤ D.d) (hfD : HasIndexFormula D)
    (hfF : HasIndexFormula P.addPair)
    (hnice : Manifold3.IsNiceDiagram (univ : Set D.Surface) D.lower D.upper (range D.w))
    (hbigon : ∀ t : D.Generator, ∀ G ∈ ({H, V} : Set (Set D.Surface)),
      IsPolygonDomain (range ∘ P.addPair.lower) (range ∘ P.addPair.upper) 1
        (appendPoint ((t : SymmetricProductSpace D.Surface D.d), x₀))
        (appendPoint ((t : SymmetricProductSpace D.Surface D.d), y₀)) (G.indicator 1))
    {J : ℝ → ∀ p : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p}
    (hJ : CountsAsNice D J)
    {J' : ℝ → ∀ p : SymmetricProductSpace P.addPair.Surface P.addPair.d,
      TangentSpace 𝓘(ℝ, Fin P.addPair.d → ℂ) p →L[ℝ]
        TangentSpace 𝓘(ℝ, Fin P.addPair.d → ℂ) p}
    (hJ' : CountsAsNice P.addPair J') :
    Nonempty (hatFloerHomology (range ∘ P.addPair.lower) (range ∘ P.addPair.upper) P.addPair.w J'
      ≃ₗ[ZMod 2] hatFloerHomology (range ∘ D.lower) (range ∘ D.upper) D.w J ⊗[ZMod 2]
        ((Fin 1 → Bool) → ZMod 2)) := by
  classical
  rw [hatFloerHomology_diagram_eq, hatFloerHomology_diagram_eq]
  let e : (Σ _ : Fin 1 → Bool, D.Generator) ≃ P.addPair.Generator :=
    (Equiv.sigmaEquivProd _ _).trans <| (Equiv.prodComm _ _).trans <|
      ((Equiv.refl _).prodCongr h.pointEquiv).trans P.generatorEquiv
  let δ := LabelledSum.sum (fun _ : Fin 1 → Bool => D.hatDifferential J)
  let E : ((Σ _ : Fin 1 → Bool, D.Generator) →₀ ZMod 2) ≃ₗ[ZMod 2]
      (P.addPair.Generator →₀ ZMod 2) := Finsupp.domLCongr e
  have he : E.toLinearMap ∘ₗ δ = P.addPair.hatDifferential J' ∘ₗ E.toLinearMap := by
    refine Finsupp.lhom_ext' fun ⟨b, t⟩ => LinearMap.ext_ring (Finsupp.ext fun g => ?_)
    obtain ⟨⟨b', t'⟩, rfl⟩ := e.surjective g
    have hR := h.hatDifferential_apply hd2 hfD hfF hnice hbigon hJ hJ' t t' (h.pointEquiv b)
      (h.pointEquiv b')
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearEquiv.coe_coe, E,
      Finsupp.domLCongr_apply, Finsupp.domCongr_apply, Finsupp.equivMapDomain_single,
      Finsupp.equivMapDomain_apply, Equiv.symm_apply_apply]
    refine Eq.trans ?_ hR.symm
    have hs : δ (Finsupp.single ⟨b, t⟩ 1) =
        LabelledSum.incl (fun _ => D.Generator) b (D.hatDifferential J (Finsupp.single t 1)) := by
      simp [δ, LabelledSum.sum]
    rw [hs]
    by_cases hb : b' = b
    · subst hb
      rw [if_pos rfl]
      exact LabelledSum.incl_apply (α := fun _ => D.Generator) b' _ t'
    · rw [if_neg fun hh => hb (h.pointEquiv.injective hh).symm]
      exact LabelledSum.incl_apply_of_ne (α := fun _ => D.Generator) hb _ t'
  obtain ⟨Φ⟩ := Surgery.nonempty_differentialHomology_sum_equiv
    (fun _ : Fin 1 → Bool => D.hatDifferential J)
  exact ⟨(homologyEquivOfEquiv E he).symm.trans
    (Φ.trans (TensorProduct.piScalarRight (ZMod 2) (ZMod 2) _ (Fin 1 → Bool)).symm)⟩

end FloerAnalysis.INV
