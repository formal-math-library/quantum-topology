/-
The identity functor of vector spaces as a module functor for a group, by a character.
-/
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.CategoryTheory.Monoidal.Action.LinearFunctor
import Mathlib.CategoryTheory.Monoidal.Discrete

/-!
# Characters as module functors

A group, as a discrete monoidal category, acts on the category of vector spaces by leaving every
space where it is.  Each character of the group makes the identity functor a module functor, whose
lineator at a group element is the multiplication by the value of the character.

## Main definitions

* `ComplementaryLemmas.CharacterFunctor.trivialRightAction`: the action.
* `ComplementaryLemmas.CharacterFunctor.rightLinear χ`: the module structure of the identity functor by the
  character `χ`.

## Main results

* `ComplementaryLemmas.CharacterFunctor.eq_of_comp_eq_id`: an isomorphism of the line that carries the
  structure of one character to that of another shows that they are equal.
-/

open CategoryTheory MonoidalCategory

universe u v

namespace ComplementaryLemmas.CharacterFunctor

variable (G : Type u) [Group G] (k : Type v) [Field k]

/-- The right action of a group, as a discrete monoidal category, that leaves every vector space
where it is. -/
@[reducible]
def trivialRightAction : MonoidalRightAction (Discrete G) (ModuleCat.{v} k) where
  actionObj V _ := V
  actionHomRight V _ _ _ := 𝟙 V
  actionHomLeft f _ := f
  actionAssocIso V _ _ := Iso.refl V
  actionUnitIso V := Iso.refl V

attribute [local instance] trivialRightAction

variable {G k}

/-- The module structure of the identity functor by a character `χ`: the lineator at `g` is the
multiplication by `χ g`. -/
@[reducible]
def rightLinear (χ : G →* kˣ) : (𝟭 (ModuleCat.{v} k)).RightLinear (Discrete G) where
  μᵣ V g := (χ g.as : k) • 𝟙 V
  δᵣ V g := ((χ g.as)⁻¹ : kˣ).1 • 𝟙 V
  μᵣ_naturality_right V g g' f := by
    show 𝟙 V ≫ ((χ g'.as : k) • 𝟙 V) = ((χ g.as : k) • 𝟙 V) ≫ 𝟙 V
    rw [Discrete.eq_of_hom f, Category.id_comp, Category.comp_id]
  μᵣ_naturality_left {V W} f g := by
    show f ≫ ((χ g.as : k) • 𝟙 W) = ((χ g.as : k) • 𝟙 V) ≫ f
    simp
  μᵣ_associativity V g h := by
    show ((χ (g.as * h.as) : k) • 𝟙 V) ≫ 𝟙 V =
      𝟙 V ≫ ((χ g.as : k) • 𝟙 V) ≫ ((χ h.as : k) • 𝟙 V)
    simp [smul_smul, mul_comm]
  μᵣ_unitality V := by
    show 𝟙 V = ((χ 1 : k) • 𝟙 V) ≫ 𝟙 V
    simp
  δᵣ_naturality_right V g g' f := by
    show 𝟙 V ≫ (((χ g'.as)⁻¹ : kˣ).1 • 𝟙 V) = (((χ g.as)⁻¹ : kˣ).1 • 𝟙 V) ≫ 𝟙 V
    rw [Discrete.eq_of_hom f, Category.id_comp, Category.comp_id]
  δᵣ_naturality_left {V W} f g := by
    show f ≫ (((χ g.as)⁻¹ : kˣ).1 • 𝟙 W) = (((χ g.as)⁻¹ : kˣ).1 • 𝟙 V) ≫ f
    simp
  δᵣ_associativity V g h := by
    show (((χ (g.as * h.as))⁻¹ : kˣ).1 • 𝟙 V) ≫ 𝟙 V =
      𝟙 V ≫ (((χ h.as)⁻¹ : kˣ).1 • 𝟙 V) ≫ (((χ g.as)⁻¹ : kˣ).1 • 𝟙 V)
    simp [smul_smul, mul_comm]
  δᵣ_unitality_inv V := by
    show 𝟙 V = 𝟙 V ≫ (((χ 1)⁻¹ : kˣ).1 • 𝟙 V)
    simp
  μᵣ_comp_δᵣ V g := by
    show ((χ g.as : k) • 𝟙 V) ≫ (((χ g.as)⁻¹ : kˣ).1 • 𝟙 V) = 𝟙 V
    simp [smul_smul]
  δᵣ_comp_μᵣ V g := by
    show (((χ g.as)⁻¹ : kˣ).1 • 𝟙 V) ≫ ((χ g.as : k) • 𝟙 V) = 𝟙 V
    simp [smul_smul]

/-- Two characters are equal if an invertible map of the line exchanges the multiplications by their
values. -/
theorem eq_of_comp_eq_id {χ χ' : G →* kˣ} {t s : ModuleCat.of k k ⟶ ModuleCat.of k k}
    (hs : t ≫ s = 𝟙 _)
    (ht : ∀ g, t ≫ ((χ' g : k) • 𝟙 (ModuleCat.of k k)) =
      ((χ g : k) • 𝟙 (ModuleCat.of k k)) ≫ t) : χ = χ' := by
  refine MonoidHom.ext fun g => Units.ext ?_
  have h := congrArg (fun f => (f ≫ s).hom (1 : k)) (ht g)
  simp only [Linear.comp_smul, Category.comp_id, Linear.smul_comp, Category.id_comp, hs] at h
  simpa using h.symm

end ComplementaryLemmas.CharacterFunctor
