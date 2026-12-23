import Canon.FoamCategories.Webster.Proofs.CrossingClasses.Corners
import Canon.FoamCategories.Webster.Proofs.CrossingClasses.Inputs
import Canon.Lemmas.FloerLinks.Webster.Proofs.ClassPairing
import Canon.Lemmas.FloerLinks.Webster.Proofs.ProjectiveSpan

/-!
# Every positive crossing maps classes

The classes separate and the vectors of triples span, so the functor of every positive crossing maps
classes by the map of the crossing as soon as the blocks have upper resolutions.

## Main results

* `FloerLinks.Webster.mapsClasses_positive_of_resolutions`
-/

universe u v

open CategoryTheory

noncomputable section

namespace FloerLinks.Webster

open FoamCat.Webster KLR KLR.CupCap QuantumGroup

variable {I : Type u} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {D : ℕ} [Fact (IsParameterPolynomials C Q)] [NeZero D]
  {w : List I} {hC : C.IsFiniteType} {hN : C.IsNormalized} {S : STData C hC hN w}
  {col : Colouring C hC hN S.q w}

/-- **Every positive crossing maps classes by its map**, given resolutions. -/
theorem mapsClasses_positive_of_resolutions (hD : (D : ℤ) = C.index)
    (hres : ∀ {l : ℕ} (ls : Fin l → I → ℕ) (ν : Multiset I), HasUpperResolutions C Q D ls ν)
    {n : ℕ} (r : Fin n → (I → ℕ) × Bool) (i : Fin (n - 1))
    (Φ : Cat C Q D (labels C w r) ⥤ Cat C Q D (labels C w (r ∘ ⇑(crossingPerm i)⁻¹)))
    (hΦ : IsPositiveCrossing C D Q (labels C w r) i Φ) :
    MapsClasses Q D col (.positive r i (.nil _)) Φ :=
  mapsClasses_positive_of_corners hD r i (hres _) (fun _ => hasProjectiveSpan)
    (vectorsSeparated Q col hD r) (gramCompatible Q col hD _)
    (span_projectiveVector_eq_top col _) (hasCrossingCorners _ i) Φ hΦ

end FloerLinks.Webster
