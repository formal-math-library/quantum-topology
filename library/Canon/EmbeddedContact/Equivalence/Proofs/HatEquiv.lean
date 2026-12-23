/-
Embedded contact homology modulo two is the “from” monopole cohomology modulo two.
-/
import Canon.EmbeddedContact.Equivalence.Proofs.Assembly
import Canon.Lemmas.EmbeddedContact.ModTwo
import Canon.Lemmas.GaugeAnalysis.EchUnique
import Canon.Lemmas.MonopoleFloer.BlownUp.Proofs.Groups
import Canon.Lemmas.MonopoleFloer.ModTwo.Cohomology
import Canon.Lemmas.SeibergWitten.VortexSurface.Proofs.CurveHomology
import Canon.Lemmas.EmbeddedContact.Regular.Generic
import Canon.Lemmas.GaugeAnalysis.CompatibleStructure
import Canon.Lemmas.SeibergWitten.VortexSurface.Proofs.CurrentHomology

/-!
# Taubes's isomorphism modulo two

For large perturbations each current of index one has one flow line. Modulo two the signs do not
matter, so embedded contact homology is the “from” monopole cohomology.

## Main results

* `EmbeddedContact.Equivalence.exists_isEmbeddedContactHomologyModTwo`: embedded contact homology
  from the “from” cohomology.
* `EmbeddedContact.Equivalence.hasHatEquiv`
-/

open scoped Manifold ContDiff
open FarFloer.Taubes GaugeAnalysis MonopoleFloer SeibergWitten.VortexSurface SmoothEulerStructure

namespace EmbeddedContact.Equivalence

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
  [SecondCountableTopology Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {o : Manifold.Orientation (𝓡 3) Y}
  {α : (x : Y) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {s₀ t : Manifold.VectorFieldClass (𝓡 3) Y}
  {Γ : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of Y)}

omit [SecondCountableTopology Y] in
/-- **Taubes's isomorphism modulo two**: the “from” cohomology modulo two is embedded contact
homology. -/
theorem exists_isEmbeddedContactHomologyModTwo (hα : Manifold3.IsContactForm o α)
    (hn : Manifold3.IsNondegenerateReeb α) (hs₀ : Manifold3.IsContactSpinClass o α s₀)
    (ht : IsTranslate Γ s₀ t) {W : ModuleCat.{0} ℤ} (hW : IsHatCohomology o t W) :
    ∃ V : ModuleCat.{0} (ZMod 2), IsEmbeddedContactHomologyModTwo α Γ o V ∧
      Nonempty (V ≃+ ModTwo W) := by
  have : Fact (∀ u : (ZMod 2)ˣ, u * u = 1) := ⟨by decide⟩
  have hne : Nonempty {J : HeegaardFloer.EndomorphismField (𝓡 3) Y // IsCompatibleStructure α J} :=
    nonempty_subtype.2 (exists_isCompatibleStructure hα)
  obtain ⟨f⟩ := FurtherProofs.SurgeryFrame.nonempty_orientedFrame o
  obtain ⟨G, hG, hGd, hreg⟩ := EmbeddedContact.exists_isGδ_clauses hα hn f.isFrame
  have key : ∀ J ∈ G, HasFiniteCounts α J.1 Γ ∧
      differential α J.1 Γ ∘ₗ differential α J.1 Γ = 0 ∧
        Nonempty (homology α J.1 Γ ≃+ ModTwo W) := by
    intro J hJ
    obtain ⟨h, ⟨d⟩, hΓ⟩ := hreg J hJ
    obtain ⟨N, K, ⟨e⟩, h2, ⟨e'⟩⟩ :=
      exists_matrixHomology_equiv (hasLineCounts_modTwo (d := d) (Γ := Γ))
        FurtherProofs.MonopoleKnot.SliceDatum.hasOppositeCounts_modTwo hα hn h hs₀ ht hW
    obtain ⟨g⟩ := K.nonempty_totalHomology_map_castRingHom
    obtain ⟨g'⟩ := nonempty_modTwo_congr e.toAddEquiv
    rw [funext₂ ((hΓ Γ).2 d).intCast_integralCount] at h2 e'
    exact ⟨(hΓ Γ).1, h2, ⟨(e'.toAddEquiv.trans g).trans g'⟩⟩
  obtain ⟨J, hJ⟩ := hGd.nonempty
  obtain ⟨-, -, ⟨e⟩⟩ := key J hJ
  refine ⟨_, ⟨inferInstance, inferInstance, hα, hn, hne, G, hG, hGd, fun J' hJ' => ?_⟩, ⟨e⟩⟩
  obtain ⟨hf, h2, ⟨e'⟩⟩ := key J' hJ'
  let g := e'.trans e.symm
  exact ⟨hf, h2, ⟨(g.toLinearEquiv fun c x => ZMod.map_smul g c x).toModuleIso⟩⟩

/-- Embedded contact homology modulo two is isomorphic to the “from” cohomology modulo two. -/
theorem hasHatEquiv (hα : Manifold3.IsContactForm o α) (hn : Manifold3.IsNondegenerateReeb α)
    (hs₀ : Manifold3.IsContactSpinClass o α s₀) (ht : IsTranslate Γ s₀ t) :
    HasHatEquiv o α Γ t := by
  have key {W : ModuleCat.{0} ℤ} (hW : IsHatCohomology o t W) :=
    exists_isEmbeddedContactHomologyModTwo hα hn hs₀ ht hW
  obtain ⟨W, hW⟩ := (exists_isCheckHomology_isHatCohomology o t).2
  refine ⟨(key hW).imp fun _ h => h.1, fun V B hV hB => ?_⟩
  obtain ⟨W, hW, ⟨f⟩⟩ := exists_isHatCohomology_modTwo hB
  obtain ⟨V', hV', ⟨g⟩⟩ := key hW
  obtain ⟨h⟩ := EchUnique.nonempty_iso_modTwo hV hV'
  exact ⟨(h.toAddEquiv.trans g).trans f.symm⟩

end EmbeddedContact.Equivalence
