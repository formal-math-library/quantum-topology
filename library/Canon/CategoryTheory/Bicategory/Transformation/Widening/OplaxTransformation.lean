import Canon.CategoryTheory.Bicategory.Transformation
import Mathlib.CategoryTheory.Bicategory.Monad.Basic
import Mathlib.CategoryTheory.Category.Cat
import Mathlib.Order.Fin.Basic

namespace OplaxTransformationWidening

open CategoryTheory Bicategory

/-- Under the source's standing hypotheses (`F`, `G` homomorphisms, i.e. pseudofunctors, between
bicategories `A`, `B`), the library's oplax transformations `F ⟶ G` are exactly the printed
data: 1-morphisms `σ_a : F a → G a` and 2-morphisms `σ_f : F f ≫ σ_b ⟶ σ_a ≫ G f`, the printed
`σ_f : Gf ∘ σ_a → σ_b ∘ Ff` reversed and not assumed invertible, subject to the diagrams of
Figure A.1 with `σ_f` reversed (naturality in `f`, the unit and the composition axioms), written
with the structure 2-morphisms of `F` and `G` in the library's directions.
See more: Schommer-Pries, Def. A.6, p. 250 and Rem. A.7, p. 251. -/
theorem agreement {A B : Type*} [Bicategory A] [Bicategory B] (F G : Pseudofunctor A B) :
    Nonempty (Oplax.OplaxTrans F.toOplax G.toOplax ≃
      {σ : (Σ' app : ∀ a : A, F.obj a ⟶ G.obj a,
          ∀ (a b : A) (f : a ⟶ b), F.map f ≫ app b ⟶ app a ≫ G.map f) //
        (∀ (a b : A) (f g : a ⟶ b) (η : f ⟶ g),
          F.map₂ η ▷ σ.1 b ≫ σ.2 a b g = σ.2 a b f ≫ σ.1 a ◁ G.map₂ η) ∧
        (∀ a : A, σ.2 a a (𝟙 a) ≫ σ.1 a ◁ (G.mapId a).hom =
          (F.mapId a).hom ▷ σ.1 a ≫ (λ_ (σ.1 a)).hom ≫ (ρ_ (σ.1 a)).inv) ∧
        (∀ (a b c : A) (f : a ⟶ b) (g : b ⟶ c),
          σ.2 a c (f ≫ g) ≫ σ.1 a ◁ (G.mapComp f g).hom =
            (F.mapComp f g).hom ▷ σ.1 c ≫ (α_ _ _ _).hom ≫ F.map f ◁ σ.2 b c g ≫
              (α_ _ _ _).inv ≫ σ.2 a b f ▷ G.map g ≫ (α_ _ _ _).hom)}) :=
  ⟨{ toFun := fun σ => ⟨⟨σ.app, fun _ _ f => σ.naturality f⟩,
        fun _ _ _ _ η => σ.naturality_naturality η, σ.naturality_id,
        fun _ _ _ f g => σ.naturality_comp f g⟩
     invFun := fun σ =>
      { app := σ.1.1
        naturality := fun {a b} f => σ.1.2 a b f
        naturality_naturality := fun {a b f g} η => σ.2.1 a b f g η
        naturality_id := σ.2.2.1
        naturality_comp := fun {a b c} f g => σ.2.2.2 a b c f g }
     left_inv := fun _ => rfl
     right_inv := fun _ => rfl }⟩

/-- The category `0 → 1` of the order `Fin 2`, as an object of the bicategory of categories. -/
abbrev arrowCat : Cat.{0, 0} := Cat.of (Fin 2)

/-- The constant endofunctor at `0` of `0 → 1`. -/
abbrev constZero : arrowCat ⟶ arrowCat := ((Functor.const (Fin 2)).obj (0 : Fin 2)).toCatHom

/-- The comonad structure on the constant endofunctor at `0`: the counit has components the maps
`0 ⟶ x`, the comultiplication is the identity. The laws hold since `Fin 2` is thin. -/
@[instance_reducible]
def constZeroComonad : Comonad constZero where
  counit := NatTrans.toCatHom₂
    { app := fun x => homOfLE (Fin.zero_le x)
      naturality := fun _ _ _ => Subsingleton.elim _ _ }
  comul := NatTrans.toCatHom₂
    { app := fun _ => 𝟙 (0 : Fin 2)
      naturality := fun _ _ _ => Subsingleton.elim _ _ }
  counit_comul := by ext; exact Subsingleton.elim (α := ((_ : Fin 2) ⟶ (_ : Fin 2))) _ _
  comul_counit := by ext; exact Subsingleton.elim (α := ((_ : Fin 2) ⟶ (_ : Fin 2))) _ _
  comul_assoc := by ext; exact Subsingleton.elim (α := ((_ : Fin 2) ⟶ (_ : Fin 2))) _ _

/-- An instance outside the source's case: the oplax functor from the trivial bicategory to the
bicategory of categories given by the comonad `constZero` carries an oplax transformation (its
identity); yet its unit 2-morphism `F(𝟙) ⟶ 𝟙` is not invertible (its component at `1` would be
an inverse of `0 ⟶ 1`), so it is not a homomorphism of bicategories.
See more: Schommer-Pries, Def. A.6, p. 250 and Rem. A.7, p. 251. -/
theorem instance_outside :
    Nonempty (Oplax.OplaxTrans (@Comonad.toOplax _ _ _ constZero constZeroComonad)
      (@Comonad.toOplax _ _ _ constZero constZeroComonad)) ∧
    ¬ IsIso ((@Comonad.toOplax _ _ _ constZero constZeroComonad).mapId ⟨⟨Unit.unit⟩⟩) := by
  refine ⟨⟨Oplax.OplaxTrans.id _⟩, fun h => ?_⟩
  have hinv : (1 : Fin 2) ≤ 0 :=
    leOfHom ((inv ((@Comonad.toOplax _ _ _ constZero constZeroComonad).mapId
      ⟨⟨Unit.unit⟩⟩)).toNatTrans.app (1 : Fin 2))
  exact absurd hinv (by decide)

end OplaxTransformationWidening
