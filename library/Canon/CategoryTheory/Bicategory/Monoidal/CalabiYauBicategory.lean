/-
The bigroupoid of Calabi–Yau objects of a symmetric monoidal bicategory.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.CalabiYauObject
import Canon.Lemmas.Bicategory.CalabiYauHom

/-!
# The bigroupoid of Calabi–Yau objects

The Calabi–Yau objects `(X, λ)` of a symmetric monoidal bicategory `C`, fully dualizable objects
with a trivialisation `λ : S_X ⇒ 1_X` of the Serre automorphism, form a bigroupoid `CY(C)`.  A
1-cell `(X, λ) → (Y, λ')` is an equivalence `f : X → Y`, the 1-cell of an adjoint equivalence,
that is compatible with the trivialisations: `λ' * f` and `(f * λ) ∘ s_f` agree, where
`s_f : S_Y ∘ f ⇒ f ∘ S_X` is the 2-cell of the naturality of the Serre automorphisms.  The
2-cells are the invertible 2-cells of `C`.  Compositions, identities and coherence cells are
those of `C`; identities and composites of 1-cells are 1-cells again because equivalences are
closed under them and the 2-cells `s_f` are compatible with identities and composition.

## Main definitions

* `SymMonBicat.calabiYauBicategory C`: the bigroupoid `CY(C)`, as a bicategory structure on the
  Calabi–Yau objects of `C`.
-/

universe w v u

open CategoryTheory Bicategory

namespace CategoryTheory.Bicategory.SymMonBicat

variable (C : SymMonBicat.{w, v, u})

variable {C} in
/-- The category of 1-cells of the bigroupoid of Calabi–Yau objects from `(X, λ)` to `(Y, λ')`:
its objects are the equivalences `f : X → Y` that are compatible with the trivialisations, and
its morphisms from `f` to `g` are the invertible 2-cells `f ⇒ g` of `C`, with the identities
and the vertical composition of `C`. -/
@[instance_reducible]
def calabiYauHomCategory (X Y : C.CalabiYauObject) :
    Category.{w} {f : X.dual.pair.left ⟶ Y.dual.pair.left //
      (∃ e : X.dual.pair.left ≌ Y.dual.pair.left, e.hom = f) ∧ X.IsCompatible Y f} where
  Hom f g := f.1 ≅ g.1
  id f := Iso.refl f.1
  comp η θ := η ≪≫ θ
  id_comp _ := Iso.ext (Category.id_comp _)
  comp_id _ := Iso.ext (Category.comp_id _)
  assoc _ _ _ := Iso.ext (Category.assoc _ _ _)

/-- The *bigroupoid of Calabi–Yau objects* `CY(C)` of a symmetric monoidal bicategory `C`, as
a bicategory structure on the type of Calabi–Yau objects `(X, λ)`.  A 1-cell
`(X, λ) → (Y, λ')` is an equivalence `f : X → Y` of `C`, the 1-cell of an adjoint equivalence,
that is compatible with the trivialisations: `λ' * f` and `(f * λ) ∘ s_f` agree.  A 2-cell
between two such 1-cells is an invertible 2-cell of `C`.  Compositions of 1-cells and of
2-cells, identities, whiskerings, associators and unitors are those of `C`.

See more: standard textbooks
Convention: a Calabi–Yau object carries its duality data, and the 2-cell `s_f` is formed with a transport of these data along `f`; an equivalence is taken as the 1-cell of an adjoint equivalence; composition is written in diagrammatic order. -/
instance calabiYauBicategory : Bicategory.{w, v} C.CalabiYauObject where
  Hom X Y := {f : X.dual.pair.left ⟶ Y.dual.pair.left //
    (∃ e : X.dual.pair.left ≌ Y.dual.pair.left, e.hom = f) ∧ X.IsCompatible Y f}
  id X := ⟨𝟙 X.dual.pair.left, ⟨Equivalence.id _, rfl⟩, CalabiYauObject.IsCompatible.id X⟩
  comp f g := ⟨f.1 ≫ g.1, exists_equivalence_hom_eq_comp f.2.1 g.2.1, f.2.2.comp g.2.2⟩
  homCategory := calabiYauHomCategory
  whiskerLeft f _ _ η := whiskerLeftIso f.1 η
  whiskerRight η g := whiskerRightIso η g.1
  associator f g k := @Iso.mk _ (calabiYauHomCategory _ _) _ _ (α_ f.1 g.1 k.1)
    (α_ f.1 g.1 k.1).symm (Iso.ext (Iso.hom_inv_id _)) (Iso.ext (Iso.inv_hom_id _))
  leftUnitor f := @Iso.mk _ (calabiYauHomCategory _ _) _ _ (λ_ f.1) (λ_ f.1).symm
    (Iso.ext (Iso.hom_inv_id _)) (Iso.ext (Iso.inv_hom_id _))
  rightUnitor f := @Iso.mk _ (calabiYauHomCategory _ _) _ _ (ρ_ f.1) (ρ_ f.1).symm
    (Iso.ext (Iso.hom_inv_id _)) (Iso.ext (Iso.inv_hom_id _))
  whiskerLeft_id := by intros; exact Iso.ext (Bicategory.whiskerLeft_id _ _)
  whiskerLeft_comp := by intros; exact Iso.ext (Bicategory.whiskerLeft_comp _ _ _)
  id_whiskerLeft := by intros; exact Iso.ext (Bicategory.id_whiskerLeft _)
  comp_whiskerLeft := by intros; exact Iso.ext (Bicategory.comp_whiskerLeft _ _ _)
  id_whiskerRight := by intros; exact Iso.ext (Bicategory.id_whiskerRight _ _)
  comp_whiskerRight := by intros; exact Iso.ext (Bicategory.comp_whiskerRight _ _ _)
  whiskerRight_id := by intros; exact Iso.ext (Bicategory.whiskerRight_id _)
  whiskerRight_comp := by intros; exact Iso.ext (Bicategory.whiskerRight_comp _ _ _)
  whisker_assoc := by intros; exact Iso.ext (Bicategory.whisker_assoc _ _ _)
  whisker_exchange := by intros; exact Iso.ext (Bicategory.whisker_exchange _ _)
  pentagon := by intros; exact Iso.ext (Bicategory.pentagon _ _ _ _)
  triangle := by intros; exact Iso.ext (Bicategory.triangle _ _)

end CategoryTheory.Bicategory.SymMonBicat
