/-
Existence of gluing data and locality of signature weights.
-/
import Canon.Lemmas.BordismPresentation.Signature.Bicat.Existence
import Canon.Lemmas.BordismPresentation.Signature.Locality.Horizontal
import Canon.Lemmas.BordismPresentation.Signature.Locality.Vertical
import Canon.Lemmas.BordismPresentation.Signature.PieceGluing.HomGluing
import Canon.Lemmas.BordismPresentation.Signature.Proofs.HorizontalGluing
import Canon.Lemmas.BordismPresentation.Signature.Proofs.VerticalGluing
import Canon.Lemmas.BordismPresentation.Signature.Proofs.ZeroLift

/-!
# Existence of gluing data

Collared composites over glued surfaces, 2-morphisms of weight zero, stacked gluings and collared
horizontal gluings exist, so gluing data exist.  Signatures of both gluings are local, so weights
are local as soon as they determine the classes.

## Main results

* `BordismPresentation.Signature.exists_gluingData`, `isLocal_of_weightsDetermine`.
-/

open scoped Manifold ContDiff
open Set Function

noncomputable section

namespace BordismPresentation.Signature

open BordismB BordismB.CSig

/-- **Composites exist**: over a glued surface there are bounding data of a collared gluing. -/
theorem exists_compData {A B C : Obj} (f : CSig.Hom A B) (g : CSig.Hom B C) :
    ∃ (d : HomOver A C (glue f.bordism g.bordism))
      (k₁ : f.bounding.carrier → d.bounding.carrier)
      (k₂ : g.bounding.carrier → d.bounding.carrier),
      f.IsCollaredGluing g d.toHom (glueL f.bordism g.bordism) (glueR f.bordism g.bordism)
        k₁ k₂ := by
  obtain ⟨K, iI, iS, iO, hK, V, hV, k₁, k₂, h⟩ :=
    exists_hom_isCollaredGluing f g (isGluing_glueL_glueR f.bordism g.bordism)
  exact ⟨⟨K, iI, iS, iO, hK, V, hV⟩, k₁, k₂, h⟩

/-- **Gluing data exist.** -/
theorem exists_gluingData : Nonempty GluingData :=
  nonempty_gluingData exists_compData exists_hasZeroSignature exists_isStackedGluing
    fun hh hh' x y => exists_isCollaredHGluing hh hh' x y

/-- Signature weights are local when they determine the classes. -/
theorem isLocal_of_weightsDetermine (hdet : ∀ A B : Obj, WeightsDetermine A B) : IsLocal :=
  ⟨hdet, stackedLocality, horizontalLocality⟩

end BordismPresentation.Signature

end
