/-
The non-vanishing of the contact class of a Stein fillable structure: proof.
-/
import Canon.HeegaardFloer.ContactClass.SteinFillable.Statements
import Canon.Lemmas.FurtherProofs.ContactClass.HalfTwist.Proofs.ConnectedBinding
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Comparison.Proofs.FrameClass
import Canon.Lemmas.FurtherProofs.ContactClass.TwistStep.Proofs.PositiveBook

/-!
# The contact class of a Stein fillable structure, proved

The distinguished generators of the contact diagrams of a Stein fillable structure are not
null-homologous.  For an open book with connected binding, one triple of the surgery on the binding
then has a product on the canonical structure that is not zero, so each triple has a value that is
not zero.

## Main result

* `HeegaardFloer.contactClass_ne_zero_of_isSteinFillable_proved`
-/

open scoped Manifold ContDiff Polynomial ENNReal

-- The complex numbers are a normed ring through their field structure, as in the statement.
attribute [local instance 10] CommCStarAlgebra.toNormedCommRing

namespace HeegaardFloer

open FloerAnalysis FurtherProofs.ContactClass

/-- **Non-vanishing of the contact class of a Stein fillable contact structure.**

Route: Ozsváth and Szabó, *Heegaard Floer homologies and contact structures*, Theorem 1.5.  They
cite Giroux for an open book whose monodromy is a product of right-handed twists
(`exists_hasPositiveMonodromy_of_isSteinFillable`), take the twists away by the naturality of the
class (`IsTwistSurface.hasNonzeroClass`) and know it for the identity
(`IsContactPair.hasNonzeroClass_of_graphs`).  That it depends on the structure alone is
`hasOneClass`.  They also describe the class by the surgery on the binding: as it is not zero, one
triple of the turned two-handle has a product on the canonical structure that is not zero
(`HasNonzeroClass.hasNonzeroTriple`), and then each triple has one
(`IsTurnedTriple.hasNonzeroProducts`).  The plus group of the fibred manifold, which they cite, is
`BookFrame.hasCyclicPlusGroup`.

Departures: the class is that of the distinguished generator of Honda, Kazez and Matić, not that of
a fibred knot.  A twist is taken away on one surface with three sets of circles, not by the map of a
cobordism and an exact sequence.  For the identity the diagram of the book has no differential,
where they cancel handles and use the unknot.  Moves of Heegaard diagrams compare the books of one
structure, so the theorem of Giroux on common stabilisations is not used.  Products are counted
modulo two, and an integral class is not zero as its reduction is not.  Books with connected binding
and pages of high genus come from `HalfTwist.exists_supportingOpenBook_connected`. -/
theorem contactClass_ne_zero_of_isSteinFillable_proved
    (Y : BasedThreeManifold)
    (α : (x : Y.carrier) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ)
    (hα : Manifold3.IsSteinFillable Y.orientation α) :
    (∃ (K : Knot.Link (𝓡 3) Y.carrier 1) (π : Y.carrier → ℂ) (g : ℕ),
      Manifold3.IsSupportingOpenBook Y.orientation α K π ∧ 2 ≤ g ∧
        Surface.IsOfType ↥({q | π q = 1} \ Set.range (K 0)) g 0 1) ∧
    ∀ (K : Knot.Link (𝓡 3) Y.carrier 1) (π : Y.carrier → ℂ) (g : ℕ),
      Manifold3.IsSupportingOpenBook Y.orientation α K π → 2 ≤ g →
      Surface.IsOfType ↥({q | π q = 1} \ Set.range (K 0)) g 0 1 →
      Y.basepoint ∉ Set.range (K 0) →
      Nonempty (BindingSurgery Y K π) ∧
      ∀ S : BindingSurgery Y K π,
        Surface.IsOfType ↥{q | S.fibration q = 1} g 0 0 ∧
        (∃ (D₀ : AnalyticDiagram (-S.result.orientation)) (D : AnalyticDiagram (-Y.orientation)),
          letI := SymmetricProductSpace.holomorphicStructure D₀.Surface (D₀.genus + 1 - 1)
          letI := SymmetricProductSpace.holomorphicStructure D.Surface (D.genus + 1 - 1)
          D₀.HoldsForGenericPath fun (J₀ : ℝ →
              ∀ x : SymmetricProductSpace D₀.Surface (D₀.genus + 1 - 1),
                TangentSpace 𝓘(ℝ, Fin (D₀.genus + 1 - 1) → ℂ) x →L[ℝ]
                  TangentSpace 𝓘(ℝ, Fin (D₀.genus + 1 - 1) → ℂ) x) =>
            D.HoldsForGenericPath fun (J : ℝ →
                ∀ x : SymmetricProductSpace D.Surface (D.genus + 1 - 1),
                  TangentSpace 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) x →L[ℝ]
                    TangentSpace 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) x) =>
              Nonempty (TurnedTwoHandleTriple S.isTwoHandle D₀ J₀ D J)) ∧
        ∀ (D₀ : AnalyticDiagram (-S.result.orientation)) (D : AnalyticDiagram (-Y.orientation)),
          letI := SymmetricProductSpace.holomorphicStructure D₀.Surface (D₀.genus + 1 - 1)
          letI := SymmetricProductSpace.holomorphicStructure D.Surface (D.genus + 1 - 1)
          D₀.HoldsForGenericPath fun (J₀ : ℝ →
              ∀ x : SymmetricProductSpace D₀.Surface (D₀.genus + 1 - 1),
                TangentSpace 𝓘(ℝ, Fin (D₀.genus + 1 - 1) → ℂ) x →L[ℝ]
                  TangentSpace 𝓘(ℝ, Fin (D₀.genus + 1 - 1) → ℂ) x) =>
            D.HoldsForGenericPath fun (J : ℝ →
                ∀ x : SymmetricProductSpace D.Surface (D.genus + 1 - 1),
                  TangentSpace 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) x →L[ℝ]
                    TangentSpace 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) x) =>
              ∀ σ : TurnedTwoHandleTriple S.isTwoHandle D₀ J₀ D J,
                (∀ or₀ : D₀.Orientations,
                  Nonempty (D₀.integralHomology or₀ J₀ ⟨Set.Ici 0, Or.inr (Or.inl rfl)⟩
                      (D₀.spinGenerators S.canonicalClass) ≃+ ℤ) ∧
                  (∃ a : D₀.integralHomology or₀ J₀ ⟨{0}, Or.inl rfl⟩
                      (D₀.spinGenerators S.canonicalClass),
                    D₀.IsHomogeneousGenerator or₀ J₀ (D₀.spinGenerators S.canonicalClass) a) ∧
                  ∀ a b : D₀.integralHomology or₀ J₀ ⟨{0}, Or.inl rfl⟩
                      (D₀.spinGenerators S.canonicalClass),
                    D₀.IsHomogeneousGenerator or₀ J₀ (D₀.spinGenerators S.canonicalClass) a →
                    D₀.IsHomogeneousGenerator or₀ J₀ (D₀.spinGenerators S.canonicalClass) b →
                      a = b ∨ a = -b) ∧
                (∀ or₀ : D₀.Orientations,
                  ∃ (or : D.Orientations)
                    (c : D.integralHomology or J ⟨{0}, Or.inl rfl⟩
                      (Set.univ :
                        Set ↥(torus (Set.range ∘ D.lower) ∩ torus (Set.range ∘ D.upper))))
                    (e : D.homology J ⟨{0}, Or.inl rfl⟩
                      (Set.univ :
                        Set ↥(torus (Set.range ∘ D.lower) ∩ torus (Set.range ∘ D.upper)))),
                    IsCobordismClass α σ or₀ e ∧ AnalyticDiagram.ReducesModTwo c e) ∧
                ∀ (or₀ : D₀.Orientations)
                  (e : D.homology J ⟨{0}, Or.inl rfl⟩
                    (Set.univ : Set ↥(torus (Set.range ∘ D.lower) ∩ torus (Set.range ∘ D.upper)))),
                  IsCobordismClass α σ or₀ e → e ≠ 0 ∧
                    ∀ (or : D.Orientations)
                      (c : D.integralHomology or J ⟨{0}, Or.inl rfl⟩ (Set.univ :
                        Set ↥(torus (Set.range ∘ D.lower) ∩ torus (Set.range ∘ D.upper)))),
                      AnalyticDiagram.ReducesModTwo c e → c ≠ 0 := by
  refine ⟨HalfTwist.exists_supportingOpenBook_connected hα.1, fun K π g hK hg hP hw =>
    ⟨nonempty_bindingSurgery hK.2.1 hw, fun S => ?_⟩⟩
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  have hS := isOfType_fibration hK.2.1 hP S
  obtain ⟨hF, E, D, U, e, hD, hE, hU, hX, hs, hc, hQ⟩ := (hasNonzeroClass_of_isSteinFillable
    hα).hasNonzeroTriple hK S ⟨g, hg, hS⟩
  refine ⟨hS, ?_, forall_class_of_parts hK ⟨g, hg, hS⟩ hF
    (hD.hasNonzeroProducts hE hU hX hs hc hQ)⟩
  obtain ⟨D₀, D₁, -, -, h⟩ := hD.exists_turnedTwoHandleTriple S.isTwoHandle hE hU hX hs hc
  exact ⟨D₀, D₁, h⟩

end HeegaardFloer
