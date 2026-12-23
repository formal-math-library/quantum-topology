/-
Connectivity of the elementary moves from the three kinds of places of moves.
-/
import Canon.Lemmas.BordismPresentation.Markings.Lego.Reduction
import Canon.Lemmas.BordismPresentation.Markings.Proofs.Lego.OneHoled

/-!
# Connectivity from the places of moves

A place of a move is a pair of pants, a four-holed sphere or a one-holed torus.  So standard
markings are all joined once those which differ in one pair of pants or one four-holed sphere are,
and twists about two curves crossing once act transitively on the curves of a one-holed torus.

## Main results

* `BordismPresentation.Markings.isJoined_of_pieces`
-/

open scoped Manifold ContDiff
open Set Surface

noncomputable section

namespace BordismPresentation.Markings

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]
  {X : ESurface I S}

/-- **Connectivity from the pieces.**  If standard markings agreeing outside a pair of pants or
a four-holed sphere are joined and twists move any curve of a one-holed torus to any other, then
all standard markings are joined. -/
theorem isJoined_of_pieces {g n : ℕ} (hS : IsOfType S g n 0) (hnerve : HasNerve X)
    (hpants : IsLocallyJoined X fun U => IsOfType ↥U 0 0 3)
    (hfour : IsLocallyJoined X fun U => IsOfType ↥U 0 0 4)
    (horb : ∀ U c b : Set S, IsOpen U → Disjoint U (I.boundary S) → IsOfType ↥U 1 0 1 →
      IsSimpleClosedCurve c → IsSimpleClosedCurve b → c ⊆ U → b ⊆ U → CrossOnce c b →
      ∃ tc tb : homeoGroup X.orientation (∅ : Set S),
        IsLeftDehnTwist X.orientation c (HomeoMod.mk tc) ∧
        IsLeftDehnTwist X.orientation b (HomeoMod.mk tb) ∧
        (∀ x ∉ U, (tc : S ≃ₜ S) x = x) ∧ (∀ x ∉ U, (tb : S ≃ₜ S) x = x) ∧
        ∀ d ⊆ U, IsEssentialCurve (Subtype.val ⁻¹' d : Set ↥U) →
          ∃ k w : homeoGroup X.orientation (∅ : Set S),
            w ∈ Subgroup.closure {tc, tb} ∧ IsIsotopy k ∧ (∀ x ∉ U, (k : S ≃ₜ S) x = x) ∧
              ((k * w : homeoGroup X.orientation (∅ : Set S)) : S ≃ₜ S) '' c = d)
    {M N : Marking X} (hM : M.IsStandard) (hN : N.IsStandard) : IsJoined M N := by
  refine isJoined_of_local hS hnerve (fun U A B hU hA hB hAB => ?_) hM hN
  rcases hU with h | h | h
  · exact hpants U A B h hA hB hAB
  · exact hfour U A B h hA hB hAB
  · exact isLocallyJoined_oneHoled_of_orbit
      (fun A' B' hA' hB' hc hp => isJoined_of_curves_points_eq hS hpants
        (fun _ hP => hP.isOfType) hA' hB' hc.symm hp.symm) horb U A B h hA hB hAB

end BordismPresentation.Markings
