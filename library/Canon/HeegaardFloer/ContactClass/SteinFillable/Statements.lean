/-
The non-vanishing of the contact class of a Stein fillable structure: statement.
-/
import Canon.Geometry.Manifold.SymmetricProduct.HolomorphicStructure
import Canon.HeegaardFloer.ContactClass.Cobordism
import Canon.Manifold3.SteinFillable
import Canon.Surface.Basic

/-!
# The contact class of a Stein fillable structure

For an open book with connected binding and pages of genus at least two, surgery on the binding
framed by the page gives a manifold `Y₀` fibred over the circle, and the image in `ĤF(-Y)` of the
canonical class of `-Y₀` under the two-handle turned around is the contact class.

## Main statement

* `HeegaardFloer.contactClass_ne_zero_of_isSteinFillable`: it is not zero for a Stein fillable
  structure, over the field with two elements and so over the integers, whatever open book of
  this kind supports it.
-/

open scoped Manifold ContDiff Polynomial

namespace HeegaardFloer

open FloerAnalysis

/-- **Non-vanishing of the contact class of a Stein fillable structure.**  Let `α` define a Stein
fillable contact structure on the closed connected oriented three-manifold `Y`.  Some open
book with connected binding and pages of genus at least two supports it, and for each such book
whose binding misses the base point of `Y` the page-framed surgery on the binding exists, with the
fibration of its result `Y₀` that continues the book, whose fibre is closed of the genus of the
page.  For each of them let `k` be the canonical structure of that fibration.  Diagrams with a
triple for the turned cobordism exist, and for generic paths and every triple the group
`HF⁺(-Y₀, k)` over `ℤ` is infinite cyclic, a homogeneous class going to a generator exists and
is unique up to sign, for every system of orientations of the group of `c₀` the class `F_W(c₀)`
modulo two in `ĤF(-Y)` exists and is not zero, some class over `ℤ` reduces to it, and every such
class, `± F_W(c₀)` among them, is not zero.

Catalogue: qt-thm-w-non-vanishing-of-the-ozsvathszabo-contact-class
Convention: the claim is of the class over F₂ and each integral class reducing to it, the text's ±F_W(c₀) among them, so it implies the text's over ℤ; objects the text takes as given are shown to exist, for all choices; Y has a base point, any off the binding; k is the class of the positive normal to the fibres.
First proved or stated (we believe): Ozsváth–Szabó (2002), Heegaard Floer homologies and contact structures. -/
theorem contactClass_ne_zero_of_isSteinFillable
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
                      AnalyticDiagram.ReducesModTwo c e → c ≠ 0 :=
  sorry

end HeegaardFloer
