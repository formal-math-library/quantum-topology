/-
Gluing data from the existence of gluings.
-/
import Canon.Lemmas.BordismPresentation.Signature.Bicat.Composites
import Canon.Lemmas.BordismPresentation.Signature.Bicat.Identity

/-!
# Gluing data from the existence of gluings

Identities exist; so gluing data exist as soon as collared composites, 2-morphisms of weight
zero, stacked gluings and horizontal gluings over collared composites do.

## Main results

* `BordismPresentation.Signature.nonempty_gluingData`: the data.
-/

open scoped Manifold ContDiff
open Set Function

noncomputable section

namespace BordismPresentation.Signature

open BordismB BordismB.CSig BordismB.TwoBordism

/-- Gluing data exist when collared composites over glued surfaces, 2-morphisms of weight zero
over every class, stacked gluings and collared horizontal gluings exist. -/
theorem nonempty_gluingData
    (hcomp : ∀ {A B C : Obj} (f : CSig.Hom A B) (g : CSig.Hom B C),
      ∃ (d : HomOver A C (glue f.bordism g.bordism))
        (k₁ : f.bounding.carrier → d.bounding.carrier)
        (k₂ : g.bounding.carrier → d.bounding.carrier),
        f.IsCollaredGluing g d.toHom (glueL f.bordism g.bordism) (glueR f.bordism g.bordism) k₁ k₂)
    (hlift : ∀ {A B : Obj} (f g : CSig.Hom A B) (K : TwoBordism.Class f.bordism g.bordism),
      ∃ c : TwoClass f g, c.bordismClass = K ∧ c.HasZeroSignature)
    (hstack : ∀ {A B : Obj} {f g h : CSig.Hom A B} (x : TwoHom f g) (y : TwoHom g h),
      ∃ (z : TwoHom f h) (j₁ : x.bordism.carrier → z.bordism.carrier)
        (j₂ : y.bordism.carrier → z.bordism.carrier)
        (i₁ : x.bounding.carrier → z.bounding.carrier)
        (i₂ : y.bounding.carrier → z.bounding.carrier), IsStackedGluing x y z j₁ j₂ i₁ i₂)
    (hhor : ∀ {A B C : Obj} {f f' : CSig.Hom A B} {g g' : CSig.Hom B C} {h h' : CSig.Hom A C}
      {a₁ : f.bordism.carrier → h.bordism.carrier} {a₂ : g.bordism.carrier → h.bordism.carrier}
      {b₁ : f'.bordism.carrier → h'.bordism.carrier}
      {b₂ : g'.bordism.carrier → h'.bordism.carrier}
      {k₁ : f.bounding.carrier → h.bounding.carrier}
      {k₂ : g.bounding.carrier → h.bounding.carrier}
      {l₁ : f'.bounding.carrier → h'.bounding.carrier}
      {l₂ : g'.bounding.carrier → h'.bounding.carrier}
      (_ : f.IsCollaredGluing g h a₁ a₂ k₁ k₂) (_ : f'.IsCollaredGluing g' h' b₁ b₂ l₁ l₂)
      (x : TwoHom f f') (y : TwoHom g g'),
      ∃ (z : TwoHom h h') (j : x.bordism.carrier → z.bordism.carrier)
        (j' : y.bordism.carrier → z.bordism.carrier)
        (i : x.bounding.carrier → z.bounding.carrier)
        (i' : y.bounding.carrier → z.bounding.carrier),
        IsCollaredHGluing a₁ a₂ b₁ b₂ k₁ k₂ l₁ l₂ x y z j j' i i') :
    Nonempty GluingData := by
  choose dI hI using exists_idData
  choose dC dk₁ dk₂ hC using @hcomp
  exact ⟨{
    idData := dI
    isProductOver_idData := hI
    compData := fun f g => dC f g
    boundInl := fun f g => dk₁ f g
    boundInr := fun f g => dk₂ f g
    isCollaredGluing := fun f g => hC f g
    exists_hasZeroSignature := hlift
    exists_stacked := hstack
    exists_horizontal := fun x y => hhor (hC _ _) (hC _ _) x y }⟩

end BordismPresentation.Signature

end
