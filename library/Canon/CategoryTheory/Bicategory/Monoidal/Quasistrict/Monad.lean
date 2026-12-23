import Canon.CategoryTheory.Bicategory.Monoidal.Quasistrict
import Canon.CategoryTheory.Bicategory.Monoidal.Semistrict
import Canon.CategoryTheory.Bicategory.Monoidal.Symmetric
import Canon.CategoryTheory.Bicategory.Monoidal.Presentation
import Canon.CategoryTheory.Globular.Basic


universe w v u

open CategoryTheory Bicategory Limits
open scoped CategoryTheory.Prod

namespace CategoryTheory.Bicategory

variable {M : Type u} [Bicategory.{w, v} M]

/-- A Crans semistrict symmetric monoidal 2-category is **quasistrict** when, moreover,

* (QS.1) the two hexagonators `R`, `S` and the syllepsis are identity modifications;
* (QS.2) the naturality 2-cell `β_{(f, g)}` of the braiding is an identity whenever `f` or `g` is
  an identity 1-cell;
* (QS.3) the composition 2-cell `φ⊗_{(f, f'), (g, g')}` of the tensor, from
  `(f ⊗ f') ∘ (g ⊗ g')` to `(f ∘ g) ⊗ (f' ∘ g')`, is an identity whenever `f` or `g'` is a
  component `β_{a, b}` of the braiding.

A 2-cell "is an identity" when its source and target are the same 1-cell and it is the identity
of that 1-cell (`eqToIso`).

See more: schommer-pries-thesis-2d-extended-tqft p.145
See more: schommer-pries-thesis-2d-extended-tqft p.145
See more: schommer-pries-thesis-2d-extended-tqft p.118
Convention: the source's `σ` is the 2-cell `1 ⇒ β ∘ β` (Schommer-Pries p.118); the structure stores a syllepsis cell `β ⇒ β•` for a chosen adjoint inverse `β•` of `β`, and `σ` is its full twist `β ∘ β ≅ 1` (`fullTwistIso`): (QS.1) asks that the full twist be an identity, the stored cell need not be one. -/
structure IsQuasistrict [Bicategory.Strict M] {S : TensorAssociator M} {π : Pentagonator S}
    {hπ : π.Associahedron} {U : TensorUnit S} {ν : TwoUnitors U}
    (Sm : SymmetricMonoidalBicategory S π hπ U ν) : Prop extends IsCransSemistrict Sm where
  /-- (QS.1) The hexagonator `R` is an identity. -/
  hexR_eq (A B C : M) : ∃ e, Sm.hexagonators.hexR A B C = eqToIso e
  /-- (QS.1) The hexagonator `S` is an identity. -/
  hexS_eq (A B C : M) : ∃ e, Sm.hexagonators.hexS A B C = eqToIso e
  /-- (QS.1) The syllepsis `σ`, the full twist `β_{B,A} ∘ β_{A,B} ≅ 1`, is an identity. -/
  fullTwist_eq (A B : M) : ∃ e, Sm.syllepsis.fullTwistIso A B = eqToIso e
  /-- (QS.2) The braiding cell at `(1, g)` is an identity. -/
  bNat_id_left (A : M) {B B' : M} (g : B ⟶ B') : ∃ e, Sm.braiding.bNat (𝟙 A) g = eqToIso e
  /-- (QS.2) The braiding cell at `(f, 1)` is an identity. -/
  bNat_id_right {A A' : M} (f : A ⟶ A') (B : M) : ∃ e, Sm.braiding.bNat f (𝟙 B) = eqToIso e
  /-- (QS.3) The composition cell of `⊗` at `(g, g')` then `(β_{a,b}, f')` is an identity. -/
  mapComp_bApp_fst {a b X X' Y' Z' : M} (g : X ⟶ S.tensorObj a b) (g' : X' ⟶ Y') (f' : Y' ⟶ Z') :
    ∃ e, S.tensor.mapComp (g ×ₘ g') (Sm.braiding.bApp a b ×ₘ f') = eqToIso e
  /-- (QS.3) The composition cell of `⊗` at `(g, β_{a,b})` then `(f, f')` is an identity. -/
  mapComp_bApp_snd {a b X Y Z Z' : M} (g : X ⟶ Y) (f : Y ⟶ Z) (f' : S.tensorObj b a ⟶ Z') :
    ∃ e, S.tensor.mapComp (g ×ₘ Sm.braiding.bApp a b) (f ×ₘ f') = eqToIso e

/-- A quasistrict symmetric monoidal 2-category, bundled: a type of objects with a
bicategory structure that is a strict 2-category, a symmetric monoidal structure on it, and the
property that this structure is quasistrict.

See more: schommer-pries-thesis-2d-extended-tqft p.145
See more: schommer-pries-thesis-2d-extended-tqft p.145 -/
structure QuasistrictSymmetricMonoidalBicat extends SymmetricMonoidalBicat.{w, v, u} where
  /-- The underlying bicategory is a strict 2-category. -/
  [strict : Bicategory.Strict carrier]
  /-- The symmetric monoidal structure is quasistrict. -/
  isQuasistrict : IsQuasistrict str

attribute [instance] QuasistrictSymmetricMonoidalBicat.strict

def interchangor [Bicategory.Strict M] (S : TensorAssociator M) {A A' B B' : M} (f : A ⟶ A')
    (g : B ⟶ B') :
    S.tensorHom (𝟙 A) g ≫ S.tensorHom f (𝟙 B') ⟶ S.tensorHom f (𝟙 B) ≫ S.tensorHom (𝟙 A') g :=
  (S.tensor.mapComp (𝟙 A ×ₘ g) (f ×ₘ 𝟙 B')).inv ≫
    eqToHom (congrArg S.tensor.map (Prod.hom_ext
      ((Strict.id_comp f).trans (Strict.comp_id f).symm)
      ((Strict.comp_id g).trans (Strict.id_comp g).symm) :
        (𝟙 A ×ₘ g) ≫ (f ×ₘ 𝟙 B') = (f ×ₘ 𝟙 B) ≫ (𝟙 A' ×ₘ g))) ≫
    (S.tensor.mapComp (f ×ₘ 𝟙 B) (𝟙 A' ×ₘ g)).hom

namespace QuasistrictComputad₁

variable {G : QuasistrictComputad₁.{u}}

def associatorSource (X : G.gen₀) (m : G.gen₁ [X, X] [X]) : G.Path [X, X, X] [X] :=
  .cons (u := [X]) (s := [X, X]) (t := [X]) (WordPerm.braid [X, X] [X]) m
    (.cons (u := []) (s := [X, X]) (t := [X]) (WordPerm.braid [X] [X]) m (.nil (.id [X])))

def associatorTarget (X : G.gen₀) (m : G.gen₁ [X, X] [X]) : G.Path [X, X, X] [X] :=
  .cons (u := [X]) (s := [X, X]) (t := [X]) (WordPerm.id [X, X, X]) m
    (.cons (u := []) (s := [X, X]) (t := [X]) (WordPerm.id [X, X]) m (.nil (.id [X])))

end QuasistrictComputad₁

namespace QuasistrictComputad₂

def AssociatorGenerator (P : QuasistrictComputad₂.{u}) (X : P.gen₀) (m : P.gen₁ [X, X] [X]) :
    Type u :=
  P.gen₂ (QuasistrictComputad₁.associatorSource (G := P.toQuasistrictComputad₁) X m)
    (QuasistrictComputad₁.associatorTarget X m)

def interchangorGenerator (P : QuasistrictComputad₂.{u}) {a a' b b' : List P.gen₀}
    (f : P.gen₁ a a') (g : P.gen₁ b b') :
    Cell₂ P (Quot.mk _ (P.interchangerSrc [] f g)) (Quot.mk _ (P.interchangerTgt [] f g)) :=
  .interchanger [] f g

def Cell₂.IsInterchangorComposite {P : QuasistrictComputad₂.{u}} :
    {a b : List P.gen₀} → {f g : P.Hom₁ a b} → Cell₂ P f g → Prop
  | _, _, _, _, .id _ => True
  | _, _, _, _, .vcomp η θ => η.IsInterchangorComposite ∧ θ.IsInterchangorComposite
  | _, _, _, _, .whiskerLeft _ η => η.IsInterchangorComposite
  | _, _, _, _, .whiskerRight η _ => η.IsInterchangorComposite
  | _, _, _, _, .interchanger .. => True
  | _, _, _, _, .gen .. => False

end QuasistrictComputad₂

end CategoryTheory.Bicategory
