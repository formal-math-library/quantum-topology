/-
The plus homology modulo two is that of every generic path of every admissible diagram.
-/
import Canon.HeegaardFloer.Invariance.Proofs
import Canon.Lemmas.FloerTheory.GenericPaths.Proofs.Nonempty
import Canon.Lemmas.FloerTheory.Naturality.Proofs.ContinuationEdge
import Canon.Lemmas.HeegaardFloer.Invariance.Proofs.SpinPlusInvariance
import Canon.Lemmas.HeegaardFloer.SphereRationalHomology
import Canon.Lemmas.FurtherProofs.InvolutiveCobordism.Degrees.Proofs.DegreeZero

/-!
# The plus homology modulo two

Any module that is the plus homology with two coefficients is that of any generic path of any
admissible diagram with circles.

## Main result

* `EmbeddedContact.Equivalence.nonempty_linearEquiv_of_mem_genericPaths`
-/

open scoped Manifold ContDiff Polynomial
open HeegaardFloer FloerAnalysis

noncomputable section

namespace EmbeddedContact.Equivalence

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y} {s : Manifold.VectorFieldClass (𝓡 3) Y}
  {A : ModuleCat.{0} (ZMod 2)[X]} {P : ℤ → AddSubgroup A}

/-- The plus homology is that of a diagram with circles. -/
theorem exists_genus_pos_of_isSpinPlusHomology (h : IsSpinPlusHomology o s P) :
    ∃ D : AnalyticDiagram o, 0 < D.genus ∧ D.IsAdmissibleFor .plus s ∧
      D.HoldsForGenericPath fun J =>
        Nonempty (A ≃ₗ[(ZMod 2)[X]] D.homology J .plus (D.spinGenerators s)) := by
  obtain ⟨D, hs, hD⟩ := id h
  by_cases h0 : 0 < D.genus
  · exact ⟨D, h0, hs, AnalyticDiagram.holdsForGenericPath_mono hD fun J ⟨_, φ, _⟩ => ⟨φ⟩⟩
  -- without circles it is the sphere
  have hY : Manifold3.IsRationalHomologySphere (𝓡 3) Y := by
    have h1 := D.isDiagram.complexStructure.isHeegaardSplitting
    rw [Nat.eq_zero_of_not_pos h0] at h1
    obtain ⟨e⟩ := h1.nonempty_homeomorph_sphere
    exact isRationalHomologySphere_of_homeomorph_sphere e
  obtain ⟨D, hd, J, hJ, M, φ, -⟩ := exists_of_isSpinPlusHomology hY h
  exact ⟨D, by omega, RationalGrading.isAdmissibleFor hY D .plus s,
    AnalyticDiagram.holdsForGenericPath_mono (holdsForGenericPath_isRegular_and_sq hY D hd s)
      fun K hK => ⟨φ.trans
        (hasRelativelyGradedEquiv_homologyDegree hY hd hd hJ.1 hK.1 hJ.2 hK.2 M M).choose⟩⟩

/-- **The plus homology modulo two is that of any generic path** of any admissible diagram with
circles. -/
theorem nonempty_linearEquiv_of_mem_genericPaths (hA : IsSpinPlusHomology o s P)
    {D : AnalyticDiagram o} (hg : 0 < D.genus) (hD : D.IsAdmissibleFor .plus s)
    {K : D.StructurePath} (hK : K ∈ GenericPaths D) :
    Nonempty (A ≃ₗ[(ZMod 2)[X]] D.homology K .plus (D.spinGenerators s)) := by
  obtain ⟨D₀, hg₀, h₀, hA⟩ := exists_genus_pos_of_isSpinPlusHomology hA
  obtain ⟨⟨u, hu⟩, rfl⟩ := Quotient.exists_rep s
  obtain ⟨-, hinv⟩ := exists_linearEquiv_homology_of_diffeomorph_proved Y Y o o
    (Diffeomorph.refl (𝓡 3) Y ∞) (Manifold.Orientation.preserves_diffeomorph_refl o) u hu u hu
    (fun q => by simp [mfderiv_id]; rfl) _ rfl _ rfl .plus
  obtain ⟨-, -, Q, hQ, -, hinv⟩ := hinv D₀ hg₀ h₀
  obtain ⟨_, -, Q', hQ', -, hinv⟩ := hinv D hg hD
  obtain ⟨J₀, ⟨f⟩, hJ₀⟩ := AnalyticBridge.exists_of_holdsForGenericPath
    (AnalyticDiagram.holdsForGenericPath_and hA hQ)
  obtain ⟨J, hJ, hJQ⟩ := AnalyticBridge.exists_of_holdsForGenericPath
    (AnalyticDiagram.holdsForGenericPath_and
      (FurtherProofs.InvolutiveCobordism.holdsForGenericPath_mem_genericPaths D (by omega)
        (FloerTheory.GenericPaths.exists_isNeighbourhoodFor D)) hQ')
  obtain ⟨g⟩ := ((hinv J₀ J₀ hJ₀ hJ₀).2 J hJQ).1
  obtain ⟨m, -, hm⟩ := FloerTheory.ContinuationEdge.exists_bijective_of_mem_genericPaths hD hJ hK
  exact ⟨(f.trans g).trans (.ofBijective m hm)⟩

end EmbeddedContact.Equivalence
