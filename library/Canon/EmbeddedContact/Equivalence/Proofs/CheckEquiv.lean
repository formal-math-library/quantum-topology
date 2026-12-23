/-
The plus homology modulo two is the “to” monopole homology.
-/
import Canon.EmbeddedContact.Equivalence.Proofs.Assembly
import Canon.Lemmas.FloerTheory.ContactClass.Proofs.SubordinateReduction
import Canon.Lemmas.FloerTheory.GenericPaths.Proofs.Regular
import Canon.Lemmas.FloerTheory.GenericPaths.Proofs.VertexComplex
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Assembly.Diagram
import Canon.Lemmas.HeegaardFloer.Invariance.Proofs.PositiveGenus
import Canon.Lemmas.HeegaardFloer.SphereRationalHomology
import Canon.Lemmas.MonopoleFloer.BlownUp.Proofs.Groups
import Canon.Lemmas.MonopoleFloer.ModTwo.Complex
import Canon.Lemmas.MonopoleFloer.Unique
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.HomologyModTwo
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.MatchedGeneric

/-!
# The plus homology modulo two is the “to” monopole homology

The plus homology modulo two is that of some generic diagram.  The monopole complexes of the plugs
of the diagram show its numbers of discs modulo two (Kutluhan, Lee and Taubes).

## Main results

* `EmbeddedContact.Equivalence.exists_isGenericDiagram_addEquiv`: the generic diagram.
* `EmbeddedContact.Equivalence.hasCheckEquiv`: the equivalence.
-/

open FloerAnalysis HeegaardFloer MonopoleFloer SeibergWitten.HeegaardPlug
open FloerAnalysis.AnalyticBridge (pointed data IsRegular)
open scoped ContDiff ENNReal Manifold Polynomial

noncomputable section

namespace EmbeddedContact.Equivalence

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y} {s : Manifold.VectorFieldClass (𝓡 3) Y}

/-- Regular paths of one diagram give the same plus homology. -/
private theorem nonempty_homology_equiv {D : AnalyticDiagram o} {hd : 0 < D.genus + 1 - 1}
    (hs : D.IsAdmissibleFor .plus s) {J J' : D.StructurePath} (hJ : IsRegular D hd J)
    (hJ' : IsRegular D hd J') :
    Nonempty (D.homology J .plus (D.spinGenerators s) ≃ₗ[(ZMod 2)[X]]
      D.homology J' .plus (D.spinGenerators s)) :=
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  (data D hd).nonempty_levelHomology_equiv_of_antichain (by norm_num) ENNReal.ofNat_ne_top rfl
    (0 : Fin 1) hJ.1 hJ.2 hJ'.1 hJ'.2
    (FloerTheory.GenericPaths.hasDomainAntichain_of_isAdmissibleFor hd hs)
    (isClassClosed_spinGenerators hd s) (show BddBelow Flavour.plus.levels from bddBelow_Ici)

variable [ConnectedSpace Y]

/-- The plus homology is that of a diagram with circles, at a regular path. -/
private theorem exists_isRegular {A : ModuleCat.{0} (ZMod 2)[X]} {P : ℤ → AddSubgroup A}
    (hA : IsSpinPlusHomology o s P) :
    ∃ (D : AnalyticDiagram o) (hd : 0 < D.genus + 1 - 1) (J : D.StructurePath),
      D.IsAdmissibleFor .plus s ∧ IsRegular D hd J ∧
        Nonempty (A ≃ₗ[(ZMod 2)[X]] D.homology J .plus (D.spinGenerators s)) := by
  obtain ⟨D, hs, hP⟩ := id hA
  rcases Nat.eq_zero_or_pos D.genus with h0 | hD
  · have hY : Manifold3.IsRationalHomologySphere (𝓡 3) Y := by
      have h := D.isDiagram.complexStructure.isHeegaardSplitting
      rw [h0] at h
      exact isRationalHomologySphere_of_homeomorph_sphere h.nonempty_homeomorph_sphere.some
    obtain ⟨E, hd, J, ⟨hJ, -⟩, M, φ, -⟩ := exists_of_isSpinPlusHomology hY hA
    exact ⟨E, hd, J, RationalGrading.isAdmissibleFor hY E .plus s, hJ, ⟨φ⟩⟩
  · obtain ⟨J, hJ, M, φ, -⟩ := FlavourLevels.exists_path D (AnalyticDiagram.holdsForGenericPath_and
      (AnalyticBridge.holdsForGenericPath_isRegular D hD) hP)
    exact ⟨D, hD, J, hs, hJ, ⟨φ⟩⟩

/-- **The plus homology modulo two** is that of a generic diagram, with the signed numbers of discs
modulo two. -/
theorem exists_isGenericDiagram_addEquiv {A : ModuleCat.{0} (ZMod 2)[X]} {P : ℤ → AddSubgroup A}
    (hA : IsSpinPlusHomology o s P) :
    ∃ E : AnalyticDiagram o, IsGenericDiagram E ∧ ∀ or : E.Orientations, Nonempty (A ≃+
      levelHomology (fun x y n => (discCount or s x y n : ZMod 2)) Flavour.plus.levels) := by
  obtain ⟨D, hd, J, hs, hJ, ⟨φ⟩⟩ := exists_isRegular hA
  obtain ⟨E, hE, _, -, h⟩ := exists_isGenericDiagram_haveMatchedHomologies hd hs
  obtain ⟨J₁, hJ₁, h⟩ := FlavourLevels.exists_path D (AnalyticDiagram.holdsForGenericPath_and
    (AnalyticBridge.holdsForGenericPath_isRegular D hd) h)
  obtain ⟨K, hK, ⟨f⟩, -⟩ := FlavourLevels.exists_path E (AnalyticDiagram.holdsForGenericPath_and
    (AnalyticBridge.holdsForGenericPath_isRegular E hE.genus_pos) h)
  have hs' : E.IsAdmissibleFor .plus s := ⟨fun h => absurd (show (0 : ℤ) ≤ -1 from h) (by norm_num),
    fun _ => AnalyticAdmissible.isWeaklyAdmissible_of_isAdmissible hE.isAdmissible s⟩
  have hK' := FloerTheory.GenericPaths.isRegular_of_mem hE.genus_pos hE.mem_genericPaths
  obtain ⟨g⟩ := nonempty_homology_equiv hs hJ hJ₁
  obtain ⟨k⟩ := nonempty_homology_equiv hs' hK hK'
  refine ⟨E, hE, fun or => ?_⟩
  rw [show (fun x y n => (discCount or s x y n : ZMod 2)) = _ from funext fun x => funext fun y =>
    funext <| FloerTheory.ContactClass.countsReduce_of_isRegular hK'
      (FloerTheory.GenericPaths.hasDomainAntichain_of_isAdmissibleFor hE.genus_pos hs') or x y]
  exact ⟨(((φ.trans g).trans f).trans k).toAddEquiv⟩

/-- **The plus homology modulo two is the “to” homology.** -/
theorem hasCheckEquiv (o : Manifold.Orientation (𝓡 3) Y) (s : Manifold.VectorFieldClass (𝓡 3) Y) :
    HasCheckEquiv o s := by
  obtain ⟨V, hV⟩ := (exists_isCheckHomology_isHatCohomology o s).1
  refine ⟨?_, fun A B P hA hB => ?_⟩
  · obtain ⟨_, e, he, u, q, hq, -, p, σ, -⟩ := hV
    borelize Y
    exact ⟨_, inferInstance, e, he, u, q, hq, p, σ.1, σ.2, ⟨LinearEquiv.refl _ _⟩⟩
  · obtain ⟨E, hE, f⟩ := exists_isGenericDiagram_addEquiv hA
    obtain ⟨or⟩ := E.nonempty_orientations
    obtain ⟨f⟩ := f or
    obtain ⟨V', hV', ⟨g⟩⟩ := exists_isCheckHomology_modTwo hB
    obtain ⟨k⟩ := hE.nonempty_addEquiv_modTwo or hV'
    exact ⟨(f.trans k).trans g.symm⟩

end EmbeddedContact.Equivalence
