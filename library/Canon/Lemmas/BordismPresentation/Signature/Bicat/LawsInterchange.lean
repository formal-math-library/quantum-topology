/-
The interchange law of the operations by chosen gluings.
-/
import Canon.Lemmas.BordismPresentation.Signature.Bicat.Composites
import Canon.Lemmas.BordismPresentation.Signature.Laws.Interchange

/-!
# Interchange of the compositions

Where signatures are local and determine the classes, horizontal composition by chosen gluings
preserves vertical composition.

## Main results

* `BordismPresentation.Signature.GluingData.hcomp_vcomp`.
-/

open scoped Manifold ContDiff
open Set Function

noncomputable section

namespace BordismPresentation.Signature

open BordismB BordismB.CSig BordismB.TwoBordism

namespace GluingData

/-- **Interchange** of the two compositions. -/
theorem hcomp_vcomp (G : GluingData) (hL : IsLocal) {A B C : Obj} {f f' f'' : CSig.Hom A B}
    {g g' g'' : CSig.Hom B C} (a : TwoClass f f') (a' : TwoClass f' f'') (b : TwoClass g g')
    (b' : TwoClass g' g'') :
    G.operations.hcomp (G.operations.vcomp a a') (G.operations.vcomp b b') =
      G.operations.vcomp (G.operations.hcomp a b) (G.operations.hcomp a' b') := by
  obtain ⟨x, rfl⟩ : ∃ x, TwoClass.mk x = a := Quot.exists_rep a
  obtain ⟨x', rfl⟩ : ∃ x, TwoClass.mk x = a' := Quot.exists_rep a'
  obtain ⟨y, rfl⟩ : ∃ y, TwoClass.mk y = b := Quot.exists_rep b
  obtain ⟨y', rfl⟩ : ∃ y, TwoClass.mk y = b' := Quot.exists_rep b'
  obtain ⟨P, _, _, _, _, hP⟩ := G.exists_stacked x x'
  obtain ⟨Q, _, _, _, _, hQ⟩ := G.exists_stacked y y'
  obtain ⟨S, _, _, _, _, hS⟩ := G.exists_horizontal x y
  obtain ⟨T, _, _, _, _, hT⟩ := G.exists_horizontal x' y'
  obtain ⟨L, _, _, _, _, hPQ⟩ := G.exists_horizontal P Q
  obtain ⟨R, _, _, _, _, hST⟩ := G.exists_stacked S T
  rw [G.vcomp_mk hL hP, G.vcomp_mk hL hQ, G.hcomp_mk hL hPQ, G.hcomp_mk hL hS, G.hcomp_mk hL hT]
  exact (stacked_interchange hP hQ hS hT hPQ hST (hL.determine A C)).trans
    (G.vcomp_mk hL hST).symm

end GluingData

end BordismPresentation.Signature

end
