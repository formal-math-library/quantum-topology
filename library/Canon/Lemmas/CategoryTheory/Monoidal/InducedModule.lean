/-
Induced modules in a module category as coequalizers.
-/
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Equalizers
import Mathlib.CategoryTheory.Monoidal.Mod

/-!
# Induced modules

Let a monoidal category act on a category `D` from the left, `φ : R ⟶ B` be a map of algebras and
`N` a module over `R` in `D`.  The relative tensor product `B ⊗_R N` is the coequalizer of the two
maps from `B ⊙ R ⊙ N` to `B ⊙ N` in which `R` acts on `N` and on `B`.  If acting preserves it, it is
a module over `B`, and the maps of `B`-modules from it to `Q` are the maps of `R`-modules from `N`
to `Q`.

## Main results

* `CategoryTheory.Mod.exists_induced`: the relative tensor product is the induced module.
-/

universe v u v' u'

namespace CategoryTheory.Mod

open Limits MonoidalCategory MonoidalLeftAction
open scoped MonObj

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {D : Type u'} [Category.{v'} D]
  [MonoidalLeftAction C D] {R B : C} [MonObj B] (φ : R ⟶ B) (N : D)

/-- The map `b ⊗ r ⊗ n ↦ b φ(r) ⊗ n`. -/
def actMiddle : B ⊙ₗ (R ⊙ₗ N) ⟶ B ⊙ₗ N :=
  (αₗ B R N).inv ≫ (B ◁ φ ≫ μ[B]) ⊵ₗ N

/-- The map `b ⊗ r ⊗ n ↦ b φ(r) ⊗ n` is linear over `B`. -/
theorem actionHomRight_actMiddle : B ⊴ₗ actMiddle φ N ≫ (αₗ B B N).inv ≫ μ[B] ⊵ₗ N =
    (αₗ B B _).inv ≫ μ[B] ⊵ₗ _ ≫ actMiddle φ N := by
  have h₁ : B ◁ (B ◁ φ ≫ μ[B]) ≫ μ[B] = (α_ B B R).inv ≫ μ[B] ▷ R ≫ B ◁ φ ≫ μ[B] := by
    rw [← whisker_exchange_assoc]
    simp
  have h₂ : B ⊴ₗ (αₗ B R N).inv ≫ (αₗ B (B ⊗ R) N).inv ≫ (α_ B B R).inv ⊵ₗ N =
      (αₗ B B (R ⊙ₗ N)).inv ≫ (αₗ (B ⊗ B) R N).inv := by
    rw [← cancel_epi (αₗ B B (R ⊙ₗ N)).hom, ← cancel_epi (αₗ (B ⊗ B) R N).hom,
      ← associator_actionHom_assoc]
    simp
  have h₃ {X Y : C} (f : X ⟶ Y) :
      B ⊴ₗ (f ⊵ₗ N) ≫ (αₗ B Y N).inv = (αₗ B X N).inv ≫ (B ◁ f) ⊵ₗ N := by
    simp
  rw [actMiddle, actionHomRight_comp, Category.assoc, reassoc_of% h₃, ← comp_actionHomLeft, h₁,
    comp_actionHomLeft, reassoc_of% h₂, comp_actionHomLeft, actionHomLeft_action]
  simp

/-- The map `b ⊗ r ⊗ n ↦ b φ(r) ⊗ n` at the unit of `B`. -/
theorem one_actMiddle :
    (λₗ (R ⊙ₗ N)).inv ≫ η[B] ⊵ₗ (R ⊙ₗ N) ≫ actMiddle φ N = φ ⊵ₗ N := by
  have h : (λ_ R).inv ≫ η[B] ▷ R ≫ B ◁ φ ≫ μ[B] = φ := by
    rw [← whisker_exchange_assoc, MonObj.one_mul, leftUnitor_naturality, Iso.inv_hom_id_assoc]
  have h' : (λₗ (R ⊙ₗ N)).inv ≫ (αₗ (𝟙_ C) R N).inv = (λ_ R).inv ⊵ₗ N := by
    rw [← cancel_epi ((λ_ R).hom ⊵ₗ N), hom_inv_actionHomLeft]
    simp
  rw [actMiddle, actionHomLeft_action, Category.assoc, Category.assoc, Iso.hom_inv_id_assoc,
    reassoc_of% h', ← comp_actionHomLeft, ← comp_actionHomLeft, h]

variable {φ N} [MonObj R] [ModObj R N]

/-- If acting preserves the relative tensor product, it is a module over `B`. -/
theorem exists_modObj {X : D} {π : B ⊙ₗ N ⟶ X} (w : B ⊴ₗ γ[R, N] ≫ π = actMiddle φ N ≫ π)
    (h : IsColimit (Cofork.ofπ π w))
    [∀ a : C, PreservesColimit (parallelPair (B ⊴ₗ γ[R, N]) (actMiddle φ N)) (actionLeft D a)] :
    ∃ m : ModObj B X, B ⊴ₗ π ≫ m.smul = (αₗ B B N).inv ≫ μ[B] ⊵ₗ N ≫ π := by
  have hepi (a : C) : Epi (a ⊴ₗ π) :=
    epi_of_isColimit_cofork (isColimitCoforkMapOfIsColimit (actionLeft D a) w h)
  have h₁ : B ⊴ₗ B ⊴ₗ γ[R, N] ≫ (αₗ B B N).inv ≫ μ[B] ⊵ₗ N =
      (αₗ B B _).inv ≫ μ[B] ⊵ₗ _ ≫ B ⊴ₗ γ[R, N] := by
    rw [← action_exchange]
    simp
  have h₂ : B ⊴ₗ B ⊴ₗ γ[R, N] ≫ (αₗ B B N).inv ≫ μ[B] ⊵ₗ N ≫ π =
      B ⊴ₗ actMiddle φ N ≫ (αₗ B B N).inv ≫ μ[B] ⊵ₗ N ≫ π := by
    rw [reassoc_of% h₁, reassoc_of% actionHomRight_actMiddle, w]
  obtain ⟨s, hs⟩ : ∃ s : B ⊙ₗ X ⟶ X, B ⊴ₗ π ≫ s = (αₗ B B N).inv ≫ μ[B] ⊵ₗ N ≫ π :=
    (Cofork.IsColimit.existsUnique (isColimitCoforkMapOfIsColimit (actionLeft D B) w h) _ h₂).exists
  refine ⟨⟨s, ?_, ?_⟩, hs⟩
  · have h₃ : (η[B] ▷ B) ⊵ₗ N ≫ μ[B] ⊵ₗ N = (λ_ B).hom ⊵ₗ N := by
      rw [← comp_actionHomLeft, MonObj.one_mul]
    rw [← cancel_epi (𝟙_ C ⊴ₗ π), action_exchange_assoc, hs, ← actionUnitIso_hom_naturality]
    simp [reassoc_of% h₃]
  · have h₃ := actionHomRight_actMiddle (𝟙 B) N
    rw [actMiddle, whiskerLeft_id, Category.id_comp] at h₃
    have h₄ : B ⊴ₗ B ⊴ₗ π ≫ B ⊴ₗ s ≫ s =
        B ⊴ₗ ((αₗ B B N).inv ≫ μ[B] ⊵ₗ N) ≫ (αₗ B B N).inv ≫ μ[B] ⊵ₗ N ≫ π := by
      rw [← actionHomRight_comp_assoc, hs, ← Category.assoc, actionHomRight_comp, Category.assoc,
        hs, Category.assoc]
    rw [← cancel_epi ((B ⊗ B) ⊴ₗ π), action_exchange_assoc, hs, tensor_actionHomRight,
      Category.assoc, Category.assoc, Iso.inv_hom_id_assoc, h₄, reassoc_of% h₃,
      Iso.hom_inv_id_assoc]

variable {P : Mod D B} {π : B ⊙ₗ N ⟶ P.X}

omit [MonObj R] [ModObj R N] in
/-- A linear map `π` out of `B ⊙ N` is `b ⊗ n ↦ b π(1 ⊗ n)`. -/
theorem smul_unit (hπ : B ⊴ₗ π ≫ γ[B, P.X] = (αₗ B B N).inv ≫ μ[B] ⊵ₗ N ≫ π) :
    B ⊴ₗ ((λₗ N).inv ≫ η[B] ⊵ₗ N ≫ π) ≫ γ[B, P.X] = π := by
  have h₁ : (B ◁ η[B]) ⊵ₗ N ≫ μ[B] ⊵ₗ N = (ρ_ B).hom ⊵ₗ N := by
    rw [← comp_actionHomLeft, MonObj.mul_one]
  have h₂ : B ⊴ₗ η[B] ⊵ₗ N ≫ (αₗ B B N).inv = (αₗ B _ N).inv ≫ (B ◁ η[B]) ⊵ₗ N := by
    simp
  rw [actionHomRight_comp, actionHomRight_comp, Category.assoc, Category.assoc, hπ,
    reassoc_of% h₂, reassoc_of% h₁]
  simp

/-- Maps out of the relative tensor product. -/
theorem existsUnique_hom (w : B ⊴ₗ γ[R, N] ≫ π = actMiddle φ N ≫ π)
    (h : IsColimit (Cofork.ofπ π w))
    (hπ : B ⊴ₗ π ≫ γ[B, P.X] = (αₗ B B N).inv ≫ μ[B] ⊵ₗ N ≫ π) [Epi (B ⊴ₗ π)] {Q : Mod D B}
    (v : N ⟶ Q.X) (hv : γ[R, N] ≫ v = R ⊴ₗ v ≫ φ ⊵ₗ Q.X ≫ γ[B, Q.X]) :
    ∃! g : P ⟶ Q, ((λₗ N).inv ≫ η[B] ⊵ₗ N ≫ π) ≫ g.hom = v := by
  have hw : B ⊴ₗ γ[R, N] ≫ B ⊴ₗ v ≫ γ[B, Q.X] = actMiddle φ N ≫ B ⊴ₗ v ≫ γ[B, Q.X] := by
    rw [← actionHomRight_comp_assoc, hv, actMiddle, comp_actionHomLeft, Category.assoc,
      Category.assoc, ← action_exchange_assoc μ[B] v]
    simp [action_exchange_assoc]
  obtain ⟨g, hg, hg'⟩ := Cofork.IsColimit.existsUnique h _ hw
  replace hg : π ≫ g = B ⊴ₗ v ≫ γ[B, Q.X] := hg
  have hl : γ[B, P.X] ≫ g = B ⊴ₗ g ≫ γ[B, Q.X] := by
    rw [← cancel_epi (B ⊴ₗ π), reassoc_of% hπ, hg, ← actionHomRight_comp_assoc, hg,
      ← action_exchange_assoc]
    simp
  refine ⟨Hom.mk' g hl, ?_, fun g' h' => Mod.hom_ext _ _ (hg' _ ?_)⟩
  · change ((λₗ N).inv ≫ η[B] ⊵ₗ N ≫ π) ≫ g = v
    rw [Category.assoc, Category.assoc, hg, ← action_exchange_assoc]
    simp
  · change π ≫ g'.hom = B ⊴ₗ v ≫ γ[B, Q.X]
    rw [← h', actionHomRight_comp, Category.assoc, ← IsModHom.smul_hom, reassoc_of% smul_unit hπ]

/-- **Induced modules.**  Let the coequalizer `π : B ⊙ N ⟶ B ⊗_R N` of the two actions of `R` be
preserved by the functors `a ⊙ -`.  It is a module over `B`, and every `R`-linear map from `N` to a
`B`-module factors uniquely through `n ↦ 1 ⊗ n`. -/
theorem exists_induced [IsMonHom φ] {X : D} {π : B ⊙ₗ N ⟶ X}
    (w : B ⊴ₗ γ[R, N] ≫ π = actMiddle φ N ≫ π) (h : IsColimit (Cofork.ofπ π w))
    [∀ a : C, PreservesColimit (parallelPair (B ⊴ₗ γ[R, N]) (actMiddle φ N)) (actionLeft D a)] :
    ∃ m : ModObj B X, B ⊴ₗ π ≫ m.smul = (αₗ B B N).inv ≫ μ[B] ⊵ₗ N ≫ π ∧
      ∃ u : (⟨N⟩ : Mod D R) ⟶ (comap φ).obj ⟨X⟩, u.hom = (λₗ N).inv ≫ η[B] ⊵ₗ N ≫ π ∧
        ∀ (Q : Mod D B) (f : (⟨N⟩ : Mod D R) ⟶ (comap φ).obj Q),
          ∃! g : ⟨X⟩ ⟶ Q, u ≫ (comap φ).map g = f := by
  obtain ⟨m, hπ⟩ := exists_modObj w h
  have : Epi (B ⊴ₗ π) :=
    epi_of_isColimit_cofork (isColimitCoforkMapOfIsColimit (actionLeft D B) w h)
  have hl : γ[R, N] ≫ (λₗ N).inv ≫ η[B] ⊵ₗ N ≫ π =
      R ⊴ₗ ((λₗ N).inv ≫ η[B] ⊵ₗ N ≫ π) ≫ φ ⊵ₗ X ≫ γ[B, X] := by
    rw [← actionUnitIso_inv_naturality_assoc, action_exchange_assoc, w, reassoc_of% one_actMiddle,
      action_exchange_assoc, smul_unit (P := ⟨X⟩) hπ]
  refine ⟨m, hπ, Hom.mk' _ hl, rfl, fun Q f => ?_⟩
  obtain ⟨g, hg, hg'⟩ := existsUnique_hom (P := ⟨X⟩) w h hπ f.hom f.isModHom.smul_hom
  exact ⟨g, Mod.hom_ext _ _ hg, fun g' h' => hg' g' (congrArg Hom.hom h')⟩

end CategoryTheory.Mod
