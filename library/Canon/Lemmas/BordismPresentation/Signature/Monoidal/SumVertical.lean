/-
Disjoint union and vertical composition of the operations by chosen gluings.
-/
import Canon.Lemmas.BordismPresentation.Signature.Bicat.Composites
import Canon.Lemmas.BordismPresentation.Signature.Monoidal.SumGluing

/-!
# Disjoint union commutes with vertical composition

Where signatures are local and determine the classes, disjoint union of 2-morphisms commutes
with vertical composition by chosen gluings.

## Main results

* `BordismPresentation.Signature.GluingData.sum_vcomp`.
-/

open scoped Manifold ContDiff
open Set Function

noncomputable section

namespace BordismPresentation.Signature

open BordismB BordismB.CSig BordismB.TwoBordism

namespace GluingData

/-- **Disjoint union commutes with vertical composition.** -/
theorem sum_vcomp (G : GluingData) (hL : IsLocal) {A B A' B' : Obj} {f g h : CSig.Hom A B}
    {f' g' h' : CSig.Hom A' B'} (a : TwoClass f g) (b : TwoClass g h) (a' : TwoClass f' g')
    (b' : TwoClass g' h') :
    classSum (G.operations.vcomp a b) (G.operations.vcomp a' b') =
      G.operations.vcomp (classSum a a') (classSum b b') := by
  obtain ⟨x, rfl⟩ : ∃ x, TwoClass.mk x = a := Quot.exists_rep a
  obtain ⟨y, rfl⟩ : ∃ y, TwoClass.mk y = b := Quot.exists_rep b
  obtain ⟨x', rfl⟩ : ∃ x, TwoClass.mk x = a' := Quot.exists_rep a'
  obtain ⟨y', rfl⟩ : ∃ y, TwoClass.mk y = b' := Quot.exists_rep b'
  obtain ⟨z, _, _, _, _, hz⟩ := G.exists_stacked x y
  obtain ⟨z', _, _, _, _, hz'⟩ := G.exists_stacked x' y'
  rw [G.vcomp_mk hL hz, G.vcomp_mk hL hz', classSum_mk (hL.determine _ _),
    classSum_mk (hL.determine _ _), classSum_mk (hL.determine _ _)]
  exact (G.vcomp_mk hL (hz.sum hz')).symm

end GluingData

end BordismPresentation.Signature

end
