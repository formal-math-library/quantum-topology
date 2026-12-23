/-
Bridge data laid out in disjoint strips, one for each crossing.
-/
import Canon.Lemmas.BranchedCover.BridgeModel.Proofs.LinkSet
import Canon.Lemmas.FloerAnalysis.BDC.CubeDiagram.StripModel

/-!
# Layouts in strips

Bridge data in which every lower arc lies in one of finitely many disjoint strips, each the image
of a standard strip under a homeomorphism of the plane, with the standard short upper arcs; the
other upper arcs enter the strips only in the standard stems.  A picture of a code gives such
data, with one strip for each crossing along the diagonal from the crossing to infinity.

## Main definitions

* `FloerAnalysis.BDC.StripLayout`.
-/

open Set BranchedCover.BridgeModel

noncomputable section

namespace FloerAnalysis.BDC

open StripModel

/-- Bridge data in strips indexed by `X`. -/
structure StripLayout (g : ℕ) (X : Type) where
  /-- The arcs. -/
  data : BridgeData (g + 1)
  /-- The diagonal along which a strip runs. -/
  turn : X → ℤˣ
  /-- The number of levels of a strip. -/
  num : X → ℕ
  /-- The coordinates of a strip. -/
  place : X → (ℂ ≃ₜ ℂ)
  disjoint_strip : Pairwise fun x y =>
    Disjoint (place x '' strip (turn x) (num x)) (place y '' strip (turn y) (num y))
  /-- The numbers of the lower arcs. -/
  lowerIdx : (Σ x, LowerRole (num x)) ≃ Fin (g + 1)
  /-- The numbers of the short upper arcs. -/
  upperIdx : (Σ x, UpperRole (num x)) ↪ Fin (g + 1)
  /-- The long upper arc which enters at a stem. -/
  outerIdx : (Σ x, OuterRole (num x)) → Fin (g + 1)
  lower_eq : ∀ x r, data.lower (lowerIdx ⟨x, r⟩) = place x '' lowerArc (turn x) r
  upper_eq : ∀ x r, data.upper (upperIdx ⟨x, r⟩) = place x '' upperArc (turn x) r
  outerIdx_notMem : ∀ a, outerIdx a ∉ range upperIdx
  stem_subset : ∀ x r, place x '' stem (turn x) r ⊆ data.upper (outerIdx ⟨x, r⟩)
  upper_inter : ∀ x, place x ⁻¹' (⋃ i, data.upper i) ∩ strip (turn x) (num x) =
    upperSet (turn x) (num x)

end FloerAnalysis.BDC
