/-
The total plus homology is the sum of the plus homologies of the spin-c structures.
-/
import Canon.Lemmas.Checks.Proofs.SpinClassSum
import Canon.Lemmas.GaugeAnalysis.Proofs.PlusHomologyExists

/-!
# The total plus homology as a sum

Any module that is the total plus homology of a closed oriented three-manifold is the
direct sum, over all spin-c structures, of modules that are the plus homologies of the structures.

## Main results

* `EmbeddedContact.Equivalence.exists_equiv_directSum_isSpinPlusHomology`: the sum.
-/

open scoped Manifold ContDiff Polynomial DirectSum
open Set HeegaardFloer FloerAnalysis GaugeAnalysis

noncomputable section

namespace EmbeddedContact.Equivalence

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y}

/-- An admissible diagram has paths at which the generators of every structure give its plus
homology; any generic property can be asked of the path. -/
theorem exists_path_isSpinPlusHomology {D : AnalyticDiagram o} (hA : D.IsAdmissible)
    {p : D.StructurePath → Prop} (hp : D.HoldsForGenericPath p) :
    ∃ J, p J ∧ ∀ s, ∃ P : ℤ → AddSubgroup (D.homology J .plus (D.spinGenerators s)),
      IsSpinPlusHomology o s P := by
  have hs (s) : D.IsAdmissibleFor .plus s :=
    ⟨fun h => absurd (show (0 : ℤ) ≤ -1 from h) (by norm_num),
      fun _ => AnalyticAdmissible.isWeaklyAdmissible_of_isAdmissible hA s⟩
  rcases Nat.eq_zero_or_pos (D.genus + 1 - 1) with hd | hd
  · have hg : D.genus = 0 := by omega
    obtain ⟨J, hJ⟩ := FlavourLevels.exists_path D hp
    exact ⟨J, hJ, fun s => ⟨D.homologyDegree J .plus (D.spinGenerators s)
      ⟨_, isRelativeGrading_zero_of_genus_eq_zero hg _⟩, D, hs s, univ, isOpen_univ, mem_univ _,
      univ, IsGδ.univ, dense_univ, fun K _ => ⟨_, hasRelativelyGradedEquiv_of_eq
        (levelCount_eq_of_genus_eq_zero hg _ J K.1) _ _⟩⟩⟩
  · obtain ⟨J, hJ, hr⟩ := FlavourLevels.exists_path D (FlavourLevels.holdsForGenericPath_and D hp
      (AnalyticBridge.holdsForGenericPath_isRegular D hd))
    obtain ⟨U, hUo, hU, G, hG, hGd, hGP⟩ := AnalyticBridge.holdsForGenericPath_isRegular D hd
    refine ⟨J, hJ, fun s => ?_⟩
    obtain ⟨M, hM⟩ := exists_isRelativeGrading D s
    exact ⟨D.homologyDegree J .plus (D.spinGenerators s) ⟨M, hM⟩, D, hs s, U, hUo, hU, G, hG, hGd,
      fun K hK => ⟨⟨M, hM⟩, hasRelativelyGradedEquiv_paths hA hd s hr (hGP K hK) _⟩⟩

/-- **The total plus homology is the sum of the plus homologies of all spin-c structures.** -/
theorem exists_equiv_directSum_isSpinPlusHomology {A : ModuleCat.{0} (ZMod 2)[X]}
    (h : IsTotalPlusHomology o A) :
    ∃ (V : Manifold.VectorFieldClass (𝓡 3) Y → ModuleCat.{0} (ZMod 2)[X])
      (P : ∀ s, ℤ → AddSubgroup (V s)), (∀ s, IsSpinPlusHomology o s (P s)) ∧
        Nonempty ((⨁ s, V s) ≃ₗ[(ZMod 2)[X]] A) := by
  obtain ⟨D, hA, hD⟩ := h
  obtain ⟨J, ⟨f⟩, hJ⟩ := exists_path_isSpinPlusHomology hA hD
  choose P hP using hJ
  obtain ⟨g⟩ := Checks.nonempty_homology_univ_equiv_directSum D J .plus
  exact ⟨_, P, hP, ⟨g.symm.trans f⟩⟩

end EmbeddedContact.Equivalence
