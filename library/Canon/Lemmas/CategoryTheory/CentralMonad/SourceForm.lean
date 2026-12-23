/-
Centralizers and their central Hopf monads in terms of natural families.
-/
import Canon.CategoryTheory.Monad.CentralHopfMonad.Monad

/-!
# Centralizers by natural families

A centralizer in the sense of Bruguières and Virelizier has a universal natural family
`∂_{V,X} : V ⊗ X ⟶ X ⊗ Z(V)`: every natural family `V ⊗ X ⟶ X ⊗ W` is `∂` followed by
`X ⊗ h` for exactly one `h : Z(V) ⟶ W`. For the coends of a centralizer `∂` is the transpose of
the legs, natural in both variables.  The equations on this family that define the product, the
unit and the comonoidal structure of a centralizer characterise those of the central Hopf monad.

* `CategoryTheory.Centralizer.existsUnique_natural_factor`: the universal property.
* `CategoryTheory.Centralizer.Structure.eq_toMonad_μ_app_iff`,
  `CategoryTheory.Centralizer.Structure.toMonad_η_app`: the monad.
* `CategoryTheory.Centralizer.Structure.eq_oplaxMonoidal_iff`: the opmonoidal structure.
-/

universe v u

namespace CategoryTheory.Centralizer

open MonoidalCategory CentralMonad

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  (Z : Centralizer C)

/-- Every natural family `V ⊗ X ⟶ X ⊗ W` factors through the transposed legs in exactly one
way. -/
theorem existsUnique_natural_factor (V W : C) (g : ∀ X : C, V ⊗ X ⟶ X ⊗ W)
    (hg : ∀ {X Y : C} (f : X ⟶ Y), V ◁ f ≫ g Y = g X ≫ f ▷ W) :
    ∃! h : (Z.cowedge V).pt ⟶ W, ∀ X : C, bend (Z.leg V) X ≫ X ◁ h = g X :=
  ⟨(Z.conjCoend V).desc₀ g fun f => hg f, fun X => (Z.conjCoend V).u_desc₀ g (fun f => hg f) X,
    fun _ hk => (Z.conjCoend V).hom_ext₀ _ _ fun X =>
      (hk X).trans ((Z.conjCoend V).u_desc₀ g (fun f => hg f) X).symm⟩

/-- The transposed legs are natural in both variables. -/
theorem natural_transposed_leg {V V' X X' : C} (f : V ⟶ V') (g : X ⟶ X') :
    (f ⊗ₘ g) ≫ bend (Z.leg V') X' = bend (Z.leg V) X ≫ (g ⊗ₘ Z.map f) := by
  rw [MonoidalCategory.tensorHom_def', Category.assoc, ← Z.u_map_leg f X',
    ← Category.assoc, bend_natural (Z.isDinatural_leg V) g, Category.assoc,
    MonoidalCategory.tensorHom_def]

namespace Structure

variable {Z} (s : Z.Structure)

/-- The multiplication of the central Hopf monad is the only morphism `μ_V : Z(Z(V)) ⟶ Z(V)` that
takes the families `∂_{V,X}` and `∂_{Z(V),Y}`, one after the other, to `∂_{V,X⊗Y}`. -/
theorem eq_toMonad_μ_app_iff (V : C) (g : Z.functor.obj (Z.functor.obj V) ⟶ Z.functor.obj V) :
    g = s.toMonad.μ.app V ↔ ∀ X Y : C,
      bend (Z.leg V) X ▷ Y ≫ (α_ X (Z.functor.obj V) Y).hom ≫
          X ◁ (bend (Z.leg (Z.functor.obj V)) Y ≫ Y ◁ g) =
        (α_ V X Y).hom ≫ bend (Z.leg V) (X ⊗ Y) ≫ (α_ X Y (Z.functor.obj V)).hom := by
  have h : s.toMonad.μ.app V = mu Z.conjCoend V := s.μ_app V
  rw [h]
  refine ⟨fun hg X Y => hg ▸ u_u_mu Z.conjCoend V X Y, fun hg => ?_⟩
  exact u_u_hom_ext Z.conjCoend _ _ fun X Y => (hg X Y).trans (u_u_mu Z.conjCoend V X Y).symm

/-- The unit of the central Hopf monad is `∂_{V,𝟙}`. -/
theorem toMonad_η_app (V : C) :
    s.toMonad.η.app V =
      (ρ_ V).inv ≫ bend (Z.leg V) (𝟙_ C) ≫ (λ_ (Z.functor.obj V)).hom :=
  s.η_app V

/-- The opmonoidal structure `(Z₂, Z₀)` of the central Hopf monad is the only one for which
`∂_{V⊗W,X}` followed by `Z₂` is `∂_{W,X}` followed by `∂_{V,X}`, and `∂_{𝟙,X}` followed by `Z₀` is
the identity of `X`. -/
theorem eq_oplaxMonoidal_iff (P : s.toMonad.toFunctor.OplaxMonoidal) :
    P = s.oplaxMonoidal ↔
      (∀ V W X : C, bend (Z.leg (V ⊗ W)) X ≫ X ◁ P.δ V W =
        (α_ V W X).hom ≫ V ◁ bend (Z.leg W) X ≫ (α_ V X (Z.functor.obj W)).inv ≫
          bend (Z.leg V) X ▷ Z.functor.obj W ≫
            (α_ X (Z.functor.obj V) (Z.functor.obj W)).hom) ∧
      ∀ X : C, bend (Z.leg (𝟙_ C)) X ≫ X ◁ P.η = (λ_ X).hom ≫ (ρ_ X).inv := by
  refine ⟨fun hP => hP ▸ ⟨s.u_δ, s.u_ε⟩, fun h => ?_⟩
  have hδ : ∀ V W, P.δ V W = s.δ V W := fun V W => (Z.conjCoend (V ⊗ W)).hom_ext₀ _ _ fun X =>
    (h.1 V W X).trans (s.u_δ V W X).symm
  have hε : P.η = s.ε := (Z.conjCoend (𝟙_ C)).hom_ext₀ _ _ fun X =>
    (h.2 X).trans (s.u_ε X).symm
  obtain ⟨η, δ, _, _, _, _, _⟩ := P
  obtain rfl : η = s.ε := hε
  obtain rfl : δ = s.δ := funext fun V => funext (hδ V)
  rfl

end Structure

end CategoryTheory.Centralizer
