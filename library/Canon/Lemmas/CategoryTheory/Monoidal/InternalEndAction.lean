import Canon.CategoryTheory.Monoidal.Module.InternalEnd
import Mathlib.CategoryTheory.Monoidal.Closed.Types
import Mathlib.CategoryTheory.Monoidal.Internal.Types.Basic
import Mathlib.CategoryTheory.Monoidal.Mod

/-!
# Right actions of an algebra on an object of a module category

Let `F` be an algebra in a monoidal category `A` and `P` an object of a right module category over
`A` that has an algebra of internal endomorphisms.  A right action of `F` on `P` is the same as a
map of algebras from `F` to the internal endomorphisms of `P`.

## Main results

* `existsUnique_ev`: maps into an object of internal morphisms are determined by the evaluation.
* `one_act`, `mul_act`: the laws of the action through a map of algebras.
* `existsUnique_hom`: every right action comes from exactly one map of algebras.
* `exists_hom_type`: the right action of a monoid on a set.

## Main definitions

* `characterModule`: the unit object with the action of an algebra through a character.
* `trivialModule`: a set with the trivial left action of a monoid.
-/

namespace InternalEndAction

open CategoryTheory MonoidalCategory MonoidalRightAction MonObj

universe v u u'

variable {A : Type u} [Category.{v} A] [MonoidalCategory A] {M : Type u'} [Category.{v} M]
  [MonoidalRightAction A M] {F : Mon A} {P : M}

section

variable {E : Mon A} {e : P ⊙ᵣ E.X ⟶ P}

/-- Two maps of an object of `A` to `E`, one after the other, act on `P` as their product. -/
theorem tensorHom_comp {a b : A} (h : P ⊴ᵣ μ[E.X] ≫ e = (αᵣ P E.X E.X).hom ≫ e ⊵ᵣ E.X ≫ e)
    (f : a ⟶ E.X) (g : b ⟶ E.X) : P ⊴ᵣ ((f ⊗ₘ g) ≫ μ[E.X]) ≫ e =
      (αᵣ P a b).hom ≫ (P ⊴ᵣ f ≫ e) ⊵ᵣ b ≫ P ⊴ᵣ g ≫ e := by
  rw [actionHomRight_comp, Category.assoc, h, tensorHom_def, actionHomRight_comp,
    actionHomRight_whiskerRight, whiskerRight_actionHomLeft]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, comp_actionHomLeft]
  rw [action_exchange_assoc]

/-- If every map `P ⊙ a ⟶ P` comes from exactly one map to the algebra `E` through its action, then
every right action comes from exactly one map of algebras to `E`. -/
theorem existsUnique_hom_of_existsUnique (h₁ : P ⊴ᵣ η[E.X] ≫ e = (ρᵣ P).hom)
    (h₂ : P ⊴ᵣ μ[E.X] ≫ e = (αᵣ P E.X E.X).hom ≫ e ⊵ᵣ E.X ≫ e)
    (he : ∀ {a : A} (g : P ⊙ᵣ a ⟶ P), ∃! f : a ⟶ E.X, P ⊴ᵣ f ≫ e = g) (p : P ⊙ᵣ F.X ⟶ P)
    (hp₁ : P ⊴ᵣ η[F.X] ≫ p = (ρᵣ P).hom)
    (hp₂ : P ⊴ᵣ μ[F.X] ≫ p = (αᵣ P F.X F.X).hom ≫ p ⊵ᵣ F.X ≫ p) :
    ∃! φ : F ⟶ E, P ⊴ᵣ φ.hom ≫ e = p := by
  obtain ⟨t, rfl, ht⟩ := he p
  have : IsMonHom t := by
    refine ⟨(he _).unique ?_ h₁, (he _).unique ?_ (tensorHom_comp h₂ t t)⟩
    · rwa [actionHomRight_comp, Category.assoc]
    · rwa [actionHomRight_comp, Category.assoc]
  exact ⟨⟨t⟩, rfl, fun φ hφ => Mon.Hom.ext (ht _ hφ)⟩

end

variable [(actionLeft A P).IsLeftAdjoint]

/-- The map that the adjunction gives to a map `P ⊙ a ⟶ Q`, followed by the evaluation. -/
theorem homEquiv_ev {a : A} {Q : M} (g : P ⊙ᵣ a ⟶ Q) :
    P ⊴ᵣ (Adjunction.ofIsLeftAdjoint (actionLeft A P)).homEquiv a Q g ≫ internalHomEv P Q = g :=
  ((Adjunction.ofIsLeftAdjoint (actionLeft A P)).homEquiv_counit a Q _).symm.trans
    (((Adjunction.ofIsLeftAdjoint (actionLeft A P)).homEquiv a Q).symm_apply_apply g)

/-- Every map `P ⊙ a ⟶ Q` is the evaluation after exactly one map from `a` to the object of internal
morphisms. -/
theorem existsUnique_ev {a : A} {Q : M} (g : P ⊙ᵣ a ⟶ Q) :
    ∃! f : a ⟶ internalHom P Q, P ⊴ᵣ f ≫ internalHomEv P Q = g :=
  ⟨_, homEquiv_ev g, fun f hf => (((Adjunction.ofIsLeftAdjoint (actionLeft A P)).homEquiv a
    Q).symm_apply_eq).1 (((Adjunction.ofIsLeftAdjoint (actionLeft A P)).homEquiv_counit a Q
      f).trans hf)⟩

/-- The unit of the internal endomorphisms acts trivially. -/
theorem one_ev : P ⊴ᵣ η[(internalEnd (A := A) P).X] ≫ internalHomEv P P = (ρᵣ P).hom :=
  homEquiv_ev _

/-- The product of the internal endomorphisms acts one factor after the other. -/
theorem mul_ev : P ⊴ᵣ μ[(internalEnd (A := A) P).X] ≫ internalHomEv P P =
    (αᵣ P (internalEnd (A := A) P).X (internalEnd (A := A) P).X).hom ≫
      internalHomEv P P ⊵ᵣ (internalEnd (A := A) P).X ≫ internalHomEv P P :=
  homEquiv_ev _

/-- Under the action through a map of algebras the unit acts trivially. -/
theorem one_act (ρ : F ⟶ internalEnd P) :
    P ⊴ᵣ η[F.X] ≫ P ⊴ᵣ ρ.hom ≫ internalHomEv P P = (ρᵣ P).hom := by
  refine Eq.trans ?_ one_ev
  exact (actionHomRight_comp_assoc _ _ _ _).symm.trans
    (congrArg (fun f => P ⊴ᵣ f ≫ internalHomEv P P) (IsMonHom.one_hom ρ.hom))

/-- Under the action through a map of algebras the product acts one factor after the other. -/
theorem mul_act (ρ : F ⟶ internalEnd P) :
    P ⊴ᵣ μ[F.X] ≫ P ⊴ᵣ ρ.hom ≫ internalHomEv P P =
      (αᵣ P F.X F.X).hom ≫ (P ⊴ᵣ ρ.hom ≫ internalHomEv P P) ⊵ᵣ F.X ≫
        P ⊴ᵣ ρ.hom ≫ internalHomEv P P := by
  refine Eq.trans ?_ (tensorHom_comp (E := internalEnd P) mul_ev ρ.hom ρ.hom)
  exact (actionHomRight_comp_assoc _ _ _ _).symm.trans
    (congrArg (fun f => P ⊴ᵣ f ≫ internalHomEv P P) (IsMonHom.mul_hom ρ.hom))

/-- A right action of an algebra on an object comes from exactly one map of algebras to the internal
endomorphisms of the object. -/
theorem existsUnique_hom (p : P ⊙ᵣ F.X ⟶ P) (h₁ : P ⊴ᵣ η[F.X] ≫ p = (ρᵣ P).hom)
    (h₂ : P ⊴ᵣ μ[F.X] ≫ p = (αᵣ P F.X F.X).hom ≫ p ⊵ᵣ F.X ≫ p) :
    ∃! ρ : F ⟶ internalEnd P, P ⊴ᵣ ρ.hom ≫ internalHomEv P P = p :=
  existsUnique_hom_of_existsUnique (E := internalEnd P) one_ev mul_ev existsUnique_ev p h₁ h₂

/-- The unit object as a left module over an algebra with a character. -/
@[instance_reducible]
def characterModule (ε : F ⟶ Mon.trivial A) : ModObj F.X (𝟙_ A) :=
  letI : ModObj (Mon.trivial A).X (𝟙_ A) := inferInstanceAs (ModObj (𝟙_ A) (𝟙_ A))
  Mod.scalarRestriction ε.hom (𝟙_ A)

section Sets

/-- A set as a left module over a monoid that acts trivially. -/
@[instance_reducible]
def trivialModule (G Y : Type) [Monoid G] :
    ModObj (MonTypeEquivalenceMon.inverse.obj (MonCat.of G)).X Y where
  smul := ↾fun x : G × Y => x.2

/-- Sets have internal morphisms. -/
theorem isLeftAdjoint_type (X : Type) : (actionLeft Type X).IsLeftAdjoint :=
  (ihom.adjunction X).isLeftAdjoint

attribute [local instance] isLeftAdjoint_type

/-- The right action of a monoid on a set as a map of algebras in the category of sets. -/
theorem exists_hom_type (G X : Type) [Monoid G] [MulAction Gᵐᵒᵖ X] :
    ∃ ρ : MonTypeEquivalenceMon.inverse.obj (MonCat.of G) ⟶ internalEnd (A := Type) X,
      X ⊴ᵣ ρ.hom ≫ internalHomEv (A := Type) X X = ↾fun x : X × G => MulOpposite.op x.2 • x.1 := by
  refine (existsUnique_hom (A := Type) (M := Type) _ ?_ ?_).exists
  · ext ⟨x, _⟩
    exact one_smul Gᵐᵒᵖ x
  · ext ⟨x, g, h⟩
    exact mul_smul (α := Gᵐᵒᵖ) (.op h) (.op g) x

end Sets

end InternalEndAction
