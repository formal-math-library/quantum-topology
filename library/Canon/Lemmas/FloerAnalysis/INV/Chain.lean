/-
The hat homology along a chain of admissible moves.
-/
import Canon.FloerAnalysis.MoveSequence
import Canon.Lemmas.FloerAnalysis.ALG.HatPartners
import Canon.Lemmas.FloerAnalysis.BP.MoveChain
import Canon.Lemmas.FloerAnalysis.Diag.AnalyticDataExists
import Canon.Lemmas.FloerAnalysis.HAT.Differential
import Canon.Lemmas.FloerAnalysis.TR.PathSpace.Taming

/-!
# The homology along moves

Equivalent hat complexes have isomorphic homology, so a vector space which is the homology of
one admissible diagram for a generic path is the homology of every admissible diagram that is
joined to it by admissible moves, for every choice of data and a generic path.  The invariance
theorems enter as the hypothesis `BP.MoveInputs`.

## Main results

* `FloerAnalysis.INV.holdsForGenericPath_homology_of_equivalent`: the transfer along one
  equivalence.
* `FloerAnalysis.INV.exists_homology`: a vector space which is the homology for a generic path.
* `FloerAnalysis.INV.holdsForGenericPath_homology_of_joined`: the transfer along a chain.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.INV

open HeegaardFloer

variable {D D' : PointedDiagram}

/-- The hat homology of a diagram is that of its differential. -/
theorem hatFloerHomology_diagram_eq (D : PointedDiagram)
    (J : ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x) :
    hatFloerHomology (range ∘ D.lower) (range ∘ D.upper) D.w J =
      differentialHomology (D.hatDifferential J) :=
  HatDifferential.hatFloerHomology_eq _ _ _ J

/-- Two generic properties of paths hold for some path together. -/
theorem exists_and (A : NearlySymmetricData D)
    {P Q : (ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x) → Prop}
    (hP : A.HoldsForGenericPath P) (hQ : A.HoldsForGenericPath Q) : ∃ J, P J ∧ Q J := by
  have h := A.holdsForGenericPath_forall (P := fun i : Bool => cond i P Q)
    (Bool.forall_bool.2 ⟨hQ, hP⟩)
  obtain ⟨J, -, -, hJ⟩ := A.exists_generic_near_complexStructure h Filter.univ_mem
  exact ⟨J, hJ true, hJ false⟩

/-- Equivalent hat complexes have isomorphic homology. -/
theorem nonempty_homology_equiv {J : ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}
    {J' : ℝ → ∀ x : SymmetricProductSpace D'.Surface D'.d,
      TangentSpace 𝓘(ℝ, Fin D'.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D'.d → ℂ) x}
    {z : Finset D.Surface} {z' : Finset D'.Surface} (h : AreHatEquivalent D J z D' J' z') :
    Nonempty (hatFloerHomology (range ∘ D.lower) (range ∘ D.upper) D.w J ≃ₗ[ZMod 2]
      hatFloerHomology (range ∘ D'.lower) (range ∘ D'.upper) D'.w J') := by
  rw [hatFloerHomology_diagram_eq, hatFloerHomology_diagram_eq]
  exact h.1.nonempty_homologyEquiv

/-- A vector space that is the homology of one of two equivalent hat complexes for a generic
path is that of the other. -/
theorem holdsForGenericPath_homology_of_equivalent {A : AnalyticData D} {A' : AnalyticData D'}
    {z : Finset D.Surface} {z' : Finset D'.Surface} (h : AreHatEquivalentForGenericPaths A z A' z')
    {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (hV : A'.HoldsForGenericPath fun J =>
      Nonempty (hatFloerHomology (range ∘ D'.lower) (range ∘ D'.upper) D'.w J ≃ₗ[ZMod 2] V)) :
    A.HoldsForGenericPath fun J =>
      Nonempty (hatFloerHomology (range ∘ D.lower) (range ∘ D.upper) D.w J ≃ₗ[ZMod 2] V) := by
  obtain ⟨P, P', hP, hP', he⟩ := h
  obtain ⟨J', hJ', ⟨e'⟩⟩ := exists_and A'.toNearlySymmetricData hP' hV
  obtain ⟨G, hG, hd, hGP⟩ := hP
  refine ⟨G, hG, hd, fun J hJ => ?_⟩
  obtain ⟨e⟩ := nonempty_homology_equiv (he _ _ (hGP J hJ) hJ')
  exact ⟨e.trans e'⟩

/-- An admissible diagram has, for given data, a vector space which is its hat homology for a
generic path. -/
theorem exists_homology (I : BP.MoveInputs) (hD : D.IsAdmissible) (A : AnalyticData D) :
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module (ZMod 2) V),
      A.HoldsForGenericPath fun J =>
        Nonempty (hatFloerHomology (range ∘ D.lower) (range ∘ D.upper) D.w J ≃ₗ[ZMod 2] V) := by
  obtain ⟨P, P', hP, hP', he⟩ :=
    BP.areEquivalentForAllData_refl I (P := ⟨D, ∅⟩) ⟨hD, fun Q _ => by simp⟩ A A
  obtain ⟨J', -, -, hJ'⟩ := A.exists_generic_near_complexStructure hP' Filter.univ_mem
  obtain ⟨G, hG, hd, hGP⟩ := hP
  exact ⟨hatFloerHomology (range ∘ D.lower) (range ∘ D.upper) D.w J', inferInstance,
    inferInstance, G, hG, hd, fun J hJ => nonempty_homology_equiv (he _ _ (hGP J hJ) hJ')⟩

/-- Without further points an admissible diagram is filtered. -/
theorem isFiltered_empty (hD : D.IsAdmissible) : BP.IsFiltered ⟨D, ∅⟩ :=
  ⟨hD, fun Q _ => by simp⟩

/-- Along admissible moves without further points the diagrams stay without them. -/
theorem reflTransGen_filteredStep (P : Σ E : PointedDiagram, Set E.Surface)
    (hP : P.2 = ∅) {Q : Σ E : PointedDiagram, Set E.Surface}
    (h : Relation.ReflTransGen
      (fun P Q : Σ E : PointedDiagram, Set E.Surface =>
        PointedDiagram.IsMove P.1 P.2 Q.1 Q.2 ∧ Q.1.IsAdmissible) P Q) :
    Q.2 = ∅ ∧ Relation.ReflTransGen BP.FilteredStep ⟨P.1, ∅⟩ ⟨Q.1, ∅⟩ := by
  induction h with
  | refl => exact ⟨hP, .refl⟩
  | @tail R Q _ hstep ih =>
    obtain ⟨hm, hQ⟩ := hstep
    rw [ih.1] at hm
    have hQ0 : Q.2 = ∅ := by
      rcases hm with ⟨e, -, hz⟩ | ⟨e, -, hz, -⟩ | ⟨e, -, hz, -⟩ |
        ⟨p, a, b, c, f, -, -, -, -, -, -, -, -, -, -, hz⟩ |
        ⟨p, a, b, c, f, -, -, -, -, -, -, -, -, -, -, hz⟩
      · rw [← hz, image_empty]
      · rw [← hz, image_empty]
      · rw [← hz, image_empty]
      · rw [← hz, image_empty]
      · exact image_eq_empty.1 hz
    rw [hQ0] at hm
    exact ⟨hQ0, ih.2.tail ⟨by simpa using hm, isFiltered_empty hQ⟩⟩

/-- **The homology along a chain of admissible moves.** -/
theorem holdsForGenericPath_homology_of_joined (I : BP.MoveInputs)
    (h : D.AreJoinedByAdmissibleMoves ∅ D' ∅) (A : AnalyticData D) (A' : AnalyticData D')
    {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (hV : A'.HoldsForGenericPath fun J =>
      Nonempty (hatFloerHomology (range ∘ D'.lower) (range ∘ D'.upper) D'.w J ≃ₗ[ZMod 2] V)) :
    A.HoldsForGenericPath fun J =>
      Nonempty (hatFloerHomology (range ∘ D.lower) (range ∘ D.upper) D.w J ≃ₗ[ZMod 2] V) :=
  holdsForGenericPath_homology_of_equivalent
    ((BP.areEquivalentForAllData_of_joined I (isFiltered_empty h.1)
      (reflTransGen_filteredStep ⟨D, ∅⟩ rfl h.2).2).2 A A') hV

end FloerAnalysis.INV
