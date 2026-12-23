import Canon.Lemmas.Algebra.Homology.DerivedCategory.Descend
import Mathlib.CategoryTheory.Localization.Bifunctor

/-!
# Bifunctors on complexes that descend to derived categories

A bifunctor of cochain complexes that preserves quasi-isomorphisms in each variable induces a
bifunctor of derived categories.  With one variable fixed at a complex it is the functor induced by
the partial functor, so it is triangulated there when that functor carries cone triangles to cone
triangles.

## Main definitions

* `CochainComplex.descend₂`, with `descend₂ObjIso`, `descend₂FlipObjIso`.
* `CochainComplex.descend₂NatIso`: isomorphic bifunctors induce isomorphic bifunctors.
-/

universe w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory Limits

noncomputable section

namespace CochainComplex

variable {C : Type u₁} [Category.{v₁} C] [Abelian C] {C' : Type u₂} [Category.{v₂} C'] [Abelian C']
  {D : Type u₃} [Category.{v₃} D] [Abelian D]
  [HasDerivedCategory.{w₁} C] [HasDerivedCategory.{w₂} C'] [HasDerivedCategory.{w₃} D]
  (F : CochainComplex C ℤ ⥤ CochainComplex C' ℤ ⥤ CochainComplex D ℤ)
  [∀ P, MapsQuasiIsos (F.obj P)] [∀ A, MapsQuasiIsos (F.flip.obj A)]

omit [HasDerivedCategory.{w₁} C] [HasDerivedCategory.{w₂} C'] in
lemma inverts₂_comp_Q :
    MorphismProperty.IsInvertedBy₂ (HomologicalComplex.quasiIso C (ComplexShape.up ℤ))
      (HomologicalComplex.quasiIso C' (ComplexShape.up ℤ))
      (F ⋙ (Functor.whiskeringRight _ _ _).obj DerivedCategory.Q) := by
  rintro ⟨P, A⟩ ⟨P', A'⟩ ⟨f, g⟩ ⟨hf, hg⟩
  have : IsIso (((F ⋙ (Functor.whiskeringRight _ _ _).obj DerivedCategory.Q).map f).app A) :=
    inverts_comp_Q (F.flip.obj A) f hf
  have : IsIso (((F ⋙ (Functor.whiskeringRight _ _ _).obj DerivedCategory.Q).obj P').map g) :=
    inverts_comp_Q (F.obj P') g hg
  change IsIso (_ ≫ _)
  infer_instance

/-- **The bifunctor between derived categories induced by a bifunctor of complexes.** -/
def descend₂ : DerivedCategory C ⥤ DerivedCategory C' ⥤ DerivedCategory D :=
  Localization.lift₂ (F ⋙ (Functor.whiskeringRight _ _ _).obj DerivedCategory.Q) (inverts₂_comp_Q F)
    DerivedCategory.Q DerivedCategory.Q

instance : Localization.Lifting₂ DerivedCategory.Q DerivedCategory.Q
    (HomologicalComplex.quasiIso C (ComplexShape.up ℤ))
    (HomologicalComplex.quasiIso C' (ComplexShape.up ℤ))
    (F ⋙ (Functor.whiskeringRight _ _ _).obj DerivedCategory.Q) (descend₂ F) :=
  inferInstanceAs (Localization.Lifting₂ DerivedCategory.Q DerivedCategory.Q _ _ _
    (Localization.lift₂ _ (inverts₂_comp_Q F) DerivedCategory.Q DerivedCategory.Q))

/-- At a complex in the first variable, the induced bifunctor is the induced functor. -/
def descend₂ObjIso (P : CochainComplex C ℤ) :
    (descend₂ F).obj (DerivedCategory.Q.obj P) ≅ descend (F.obj P) :=
  have := Localization.Lifting₂.fst DerivedCategory.Q DerivedCategory.Q
    (HomologicalComplex.quasiIso C (ComplexShape.up ℤ))
    (HomologicalComplex.quasiIso C' (ComplexShape.up ℤ))
    (F ⋙ (Functor.whiskeringRight _ _ _).obj DerivedCategory.Q) (descend₂ F) P
  Localization.liftNatIso DerivedCategory.Q (HomologicalComplex.quasiIso C' (ComplexShape.up ℤ))
    ((F ⋙ (Functor.whiskeringRight _ _ _).obj DerivedCategory.Q).obj P)
    (F.obj P ⋙ DerivedCategory.Q) _ _ (Iso.refl _)

/-- At a complex in the second variable, the induced bifunctor is the induced functor. -/
def descend₂FlipObjIso (A : CochainComplex C' ℤ) :
    (descend₂ F).flip.obj (DerivedCategory.Q.obj A) ≅ descend (F.flip.obj A) :=
  have := Localization.Lifting₂.snd DerivedCategory.Q DerivedCategory.Q
    (HomologicalComplex.quasiIso C (ComplexShape.up ℤ))
    (HomologicalComplex.quasiIso C' (ComplexShape.up ℤ))
    (F ⋙ (Functor.whiskeringRight _ _ _).obj DerivedCategory.Q) (descend₂ F) A
  Localization.liftNatIso DerivedCategory.Q (HomologicalComplex.quasiIso C (ComplexShape.up ℤ))
    ((F ⋙ (Functor.whiskeringRight _ _ _).obj DerivedCategory.Q).flip.obj A)
    (F.flip.obj A ⋙ DerivedCategory.Q) _ _ (Iso.refl _)

variable {F} in
/-- Isomorphic bifunctors of complexes induce isomorphic bifunctors of derived categories. -/
def descend₂NatIso {G : CochainComplex C ℤ ⥤ CochainComplex C' ℤ ⥤ CochainComplex D ℤ}
    [∀ P, MapsQuasiIsos (G.obj P)] [∀ A, MapsQuasiIsos (G.flip.obj A)] (e : F ≅ G) :
    descend₂ F ≅ descend₂ G :=
  Localization.lift₂NatIso DerivedCategory.Q DerivedCategory.Q
    (HomologicalComplex.quasiIso C (ComplexShape.up ℤ))
    (HomologicalComplex.quasiIso C' (ComplexShape.up ℤ))
    (F ⋙ (Functor.whiskeringRight _ _ _).obj DerivedCategory.Q)
    (G ⋙ (Functor.whiskeringRight _ _ _).obj DerivedCategory.Q) _ _
    (Functor.isoWhiskerRight e _)

end CochainComplex
