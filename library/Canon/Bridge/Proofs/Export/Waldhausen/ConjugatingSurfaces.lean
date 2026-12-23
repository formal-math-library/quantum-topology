/-
Closed surfaces carrying one fundamental group in the two parts of the library.
-/
import Canon.Bridge.Proofs.Export.Manifold.SurfaceOrientable
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.BoundarySeparation

/-!
# Closed surfaces carrying one fundamental group

The theorem of the older part of the library on surfaces that carry the group of one space is read over closed
manifolds with orientations in local homology.

## Main results

* `Export.exists_homeomorph_conjugating_of_closedSurfaces`: such surfaces are related by a
  homeomorphism that commutes with the maps on fundamental groups.
-/

open Path.Homotopic (Quotient)

noncomputable section

namespace Export

/-- Closed orientable surfaces carrying the group of one space are related by a homeomorphism. -/
theorem exists_homeomorph_conjugating_of_closedSurfaces {A C M : Type} [TopologicalSpace A]
    [TopologicalSpace C] [TopologicalSpace M] [ConnectedSpace A] [ConnectedSpace C]
    (hA : TopManifold.IsClosedManifold 2 A) (hC : TopManifold.IsClosedManifold 2 C)
    (hAo : Nonempty (TopManifold.Orientation 2 A))
    (hCo : Nonempty (TopManifold.Orientation 2 C)) {a : A} {c : C}
    (ha : Nontrivial (FundamentalGroup A a)) {jA : C(A, M)} {jC : C(C, M)}
    (hjA : Function.Bijective (FundamentalGroup.map jA a))
    (hjC : Function.Bijective (FundamentalGroup.map jC c))
    (hγ : Joined (jA a) (jC c)) :
    ∃ (g : A ≃ₜ C) (w : Quotient (jA a) (jC (g a))), ∀ β : Quotient a a,
      β.map jA = w.trans ((β.map (jC.comp (g : C(A, C)))).trans w.symm) :=
  have := ha
  Canon.exists_homeomorph_conjugating hA.toOther hC.toOther
    (isOrientableManifold_two_of_orientation hA hAo) (isOrientableManifold_two_of_orientation hC hCo)
    hjA hjC (Path.Homotopic.Quotient.mk hγ.somePath)

end Export

end
