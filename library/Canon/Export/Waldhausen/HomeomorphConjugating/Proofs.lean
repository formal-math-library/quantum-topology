/-
Surfaces carrying one fundamental group: proof.
-/
import Canon.Export.Waldhausen.HomeomorphConjugating.Statements
import Canon.Bridge.Proofs.Export.Waldhausen.ConjugatingSurfaces

/-!
# Proof that surfaces carrying one fundamental group are related by a homeomorphism
-/

open Path.Homotopic (Quotient)

namespace Export

/-- Two closed connected orientable surfaces mapped by isomorphisms of fundamental groups into one
space, with joined base points, are related by a homeomorphism that commutes with the maps on
fundamental groups along a path class.

Route: the Dehn–Nielsen–Baer theorem, with the classification of surfaces, enters through the
lemma `Canon.exists_homeomorph_conjugating` of the older part of the library, translated by
`Export.exists_homeomorph_conjugating_of_closedSurfaces`; the translation of orientations is
`Export.isOrientableManifold_two_of_orientation`. No departure. -/
theorem exists_homeomorph_conjugating_proved {A C M : Type} [TopologicalSpace A]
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
  exists_homeomorph_conjugating_of_closedSurfaces hA hC hAo hCo ha hjA hjC hγ

end Export
