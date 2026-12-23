import Canon.Bordism.Higher.Structured
import Canon.CobordismLurie.Completion
import Canon.CobordismProgram.InfiniteLoop
import Canon.CobordismProgram.MadsenTillmann
import Canon.CobordismProgram.NaturalWeakEquivalence
import Canon.CobordismProgram.Realisation
import Canon.CobordismProgram.TangentialStructure
import Canon.HigherCat.GammaComplete

/-!
# The groupoid completion of the bordism category with a tangential structure

For a tangential structure `θ : X → BO(d)`, the realisation of the fully extended
`(∞, d)`-category of bordisms with a `θ`-structure is, as an `E∞`-space, the infinite loop space
of the `d`-fold suspension of the Madsen–Tillmann spectrum of `θ`.
-/

open CategoryTheory HigherCat HigherBord
open CobordismLurie (IsCompletionOfGamma)

namespace CobordismProgram

/-- **The groupoid completion of the fully extended bordism category** (Schommer-Pries). Let
`d ≥ 1` and let `θ : X → BO(d)` be a tangential structure, with the pullback `θ^*γ_d` of the
tautological bundle. The `Γ`-space `⟨m⟩ ↦ |Bord_d^θ⟨m⟩|` of the realisations of the `d`-uple
simplicial spaces of `θ`-structured bordisms, extended down to points, with disjoint union, is
weakly equivalent as a `Γ`-space to the infinite loop space `Ω^{∞-d} MTθ(d)` with its standard
infinite loop space structure. The bordisms have completions to complete `d`-fold Segal
spaces, value by value, in the sense of `CobordismLurie.IsCompletionOfGamma`; each completion `B`
is a symmetric monoidal `(∞, d)`-category, the model of `Bord_d^θ`, and the same weak equivalence
holds for `⟨m⟩ ↦ |B⟨m⟩|`.

The source takes a fibration `θ`; a `θ`-structure here is a map of bundles into `θ^*γ_d`, which
for a fibration amounts to a lift of the classifying map, and with it no fibration is needed.

Catalogue: qt-thm-w-groupoid-completion-of-the-fully-extended-struct

First proved or stated (we believe): Bökstedt, Madsen (2014), The cobordism category and Waldhausen's K-theory; Schommer-Pries (2017), Invertible topological field theories.
See more: schommer-pries-invertible-tft p.12

Convention: θ any map, structures bundle maps into θ^*γ_d; k-morphisms are d-manifolds in the cut directions, tangents stabilised by d - k lines; realisation and groupoid completion: the diagonal simplicial set; E∞-spaces: Γ-spaces up to zigzags of levelwise weak equivalences; Bord as Calaque–Scheimbauer. -/
theorem realisation_bordism_areWeaklyEquivalent_infiniteLoopGamma {d : ℕ} (hd : 1 ≤ d)
    {X : Type} [TopologicalSpace X] (θ : C(X, TopCat.infiniteGrassmannian d)) :
    let Bord := PBordStrGamma (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) d d
    let loops := infiniteLoopGamma (spectrumShift (madsenTillmann θ) d)
    AreWeaklyEquivalent (Bord ⋙ realisation d) loops ∧
      (∃ (B : SegalGamma ⥤ NUpleSimplicialSpace.{0} d) (k : Bord ⟶ B), IsCompletionOfGamma k) ∧
      ∀ (B : SegalGamma ⥤ NUpleSimplicialSpace.{0} d) (k : Bord ⟶ B), IsCompletionOfGamma k →
        IsSymmetricMonoidalComplete B ∧ AreWeaklyEquivalent (B ⋙ realisation d) loops :=
  sorry

end CobordismProgram
