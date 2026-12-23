/-
The category `F^{G₀,G₁}(C)` of symmetric monoidal functors with chosen images of generating
morphisms.
-/
import Canon.CategoryTheory.Monoidal.Free.StrongBraidedFunctor

/-!
# The category `F^{G₀,G₁}(C)`

Let `F₀` be a braided monoidal category (in the source: a free symmetric monoidal category
`F(G₀)` on a set `G₀`) and let `s, t : G₁ → F₀` give a source and a target to each element of a
type `G₁` of generating morphisms.  For a braided monoidal category `C`, the category
`F^{G₀,G₁}(C)` has as objects the pairs `(Φ, H)` of a strong braided monoidal functor
`Φ : F₀ ⥤ C` and a family of morphisms `H f : Φ (s f) ⟶ Φ (t f)`, and as morphisms the monoidal
natural transformations that commute with the `H f`.  Free symmetric monoidal categories on
generating objects and morphisms are defined through it in
`Canon.CategoryTheory.Monoidal.Free.Presentation`.

## Main definitions

* `CategoryTheory.GraphModel s t C`: the objects `(Φ, H)`.
* `CategoryTheory.GraphModel.Hom P Q`: the morphisms.
* `CategoryTheory.GraphModel.category`: the category `F^{G₀,G₁}(C)`.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal

namespace CategoryTheory

universe w₁ v₀ u₀ v' u'

variable {F₀ : Type u₀} [Category.{v₀} F₀] [MonoidalCategory F₀] [BraidedCategory F₀]
  {G₁ : Type w₁} (s t : G₁ → F₀) (C : Type u') [Category.{v'} C] [MonoidalCategory C]
  [BraidedCategory C]

/-- An object `(Φ, H)` of the category `F^{G₀,G₁}(C)`, for maps `s, t : G₁ → F₀` into a braided
monoidal category `F₀` (in the source `F₀ = F(G₀)`, a free symmetric monoidal category on a set
`G₀`, and `C` is symmetric): a strong braided monoidal functor `Φ : F₀ ⥤ C` and, for every
generating morphism `f : G₁`, a morphism `H f : Φ (s f) ⟶ Φ (t f)` of `C`.

See more: carqueville-runkel-introductory-lectures-tqft p.24
See more: carqueville-runkel-introductory-lectures-tqft p.22; carqueville-runkel-introductory-lectures-tqft p.24 -/
structure GraphModel where
  /-- The symmetric monoidal functor `Φ`. -/
  fn : StrongBraidedFunctor F₀ C
  /-- The images `H f : Φ (s f) ⟶ Φ (t f)` of the generating morphisms. -/
  gen (f : G₁) : fn.obj.obj (s f) ⟶ fn.obj.obj (t f)

variable {s t C}

/-- A morphism `(Φ, H) ⟶ (Φ', H')` of `F^{G₀,G₁}(C)`: a monoidal natural transformation
`φ : Φ ⟶ Φ'` with `φ_{t f} ∘ H f = H' f ∘ φ_{s f}` for every generating morphism `f`.

See more: carqueville-runkel-introductory-lectures-tqft p.24
See more: carqueville-runkel-introductory-lectures-tqft p.22; carqueville-runkel-introductory-lectures-tqft p.24 -/
@[ext]
structure GraphModel.Hom (P Q : GraphModel s t C) where
  /-- The monoidal natural transformation `φ`. -/
  nat : P.fn ⟶ Q.fn
  /-- `φ` commutes with the images of the generating morphisms; `nat.hom.hom.hom` is the natural
  transformation under `nat`. -/
  comm (f : G₁) : P.gen f ≫ nat.hom.hom.hom.app (t f) = nat.hom.hom.hom.app (s f) ≫ Q.gen f

/-- The condition `GraphModel.Hom.comm` in terms of `StrongBraidedFunctor.toNatTrans`. -/
theorem GraphModel.Hom.natTrans_comm {P Q : GraphModel s t C} (φ : GraphModel.Hom P Q) (f : G₁) :
    P.gen f ≫ (StrongBraidedFunctor.toNatTrans φ.nat).app (t f) =
      (StrongBraidedFunctor.toNatTrans φ.nat).app (s f) ≫ Q.gen f :=
  φ.comm f

/-- The category `F^{G₀,G₁}(C)`: identities and composition are those of monoidal natural
transformations. -/
instance GraphModel.category : Category (GraphModel s t C) where
  Hom := GraphModel.Hom
  id P := GraphModel.Hom.mk (𝟙 P.fn) fun f => by
    change P.gen f ≫ 𝟙 _ = 𝟙 _ ≫ P.gen f; rw [Category.comp_id, Category.id_comp]
  comp φ ψ := GraphModel.Hom.mk (φ.nat ≫ ψ.nat) fun f => by
    have key : ∀ {A A' B B' D D' : C} {a : A ⟶ A'} {b : B ⟶ B'} {c : D ⟶ D'} {x : A' ⟶ B'}
        {y : A ⟶ B} {x' : B' ⟶ D'} {y' : B ⟶ D}, a ≫ x = y ≫ b → b ≫ x' = y' ≫ c →
        a ≫ x ≫ x' = (y ≫ y') ≫ c := fun h₁ h₂ => by
      rw [reassoc_of% h₁, h₂, Category.assoc]
    exact key (φ.comm f) (ψ.comm f)
  id_comp φ := GraphModel.Hom.ext (Category.id_comp φ.nat)
  comp_id φ := GraphModel.Hom.ext (Category.comp_id φ.nat)
  assoc φ ψ χ := GraphModel.Hom.ext (Category.assoc φ.nat ψ.nat χ.nat)

end CategoryTheory
