import Canon.Lemmas.CategoryTheory.Monoidal.StrictPullback
import Canon.Lemmas.CategoryTheory.UniversalArrowActions

/-!
# Base change for strict pullbacks

Let an arrow `θ` to a pullback stay universal after base change along a square.  If the pullbacks to
the corner of the square are full, then morphisms that split after composition with `θ` split after
base change.  If they are equivalences, then the base change of `θ` is an isomorphism.

## Main results

* `CategoryTheory.Functor.IsUniversalArrowTo.isSplitMono`: split morphisms from a universal object.
* `CategoryTheory.TensorPullback.IsStrict.isSplitMono_map`: the same after base change.
* `CategoryTheory.TensorPullback.IsStrict.isIso_map`: base change along an equivalence.
-/

universe v₁ v₂ u₁ u₂

noncomputable section

namespace CategoryTheory

namespace Functor.IsUniversalArrowTo

variable {C D : Type*} [Category* C] [Category* D] {P : C ⥤ D} {M : D} {U V : C} {θ : M ⟶ P.obj U}

/-- A morphism from a universal object splits if its transpose does and all morphisms lift. -/
theorem isSplitMono [P.Full] (hθ : P.IsUniversalArrowTo θ) (φ : U ⟶ V)
    [IsSplitMono (θ ≫ P.map φ)] : IsSplitMono φ := by
  obtain ⟨τ, hτ⟩ := P.map_surjective (retraction (θ ≫ P.map φ) ≫ θ)
  refine .mk' ⟨τ, (hθ _).1 ?_⟩
  change θ ≫ P.map (φ ≫ τ) = θ ≫ P.map (𝟙 U)
  rw [P.map_comp, hτ, ← Category.assoc, ← Category.assoc, IsSplitMono.id, P.map_id,
    Category.id_comp, Category.comp_id]

end Functor.IsUniversalArrowTo

namespace TensorPullback

variable {S : Type u₁} [Category.{v₁} S] {𝒜 : S → Type u₂} [∀ A, Category.{v₂} (𝒜 A)]
  [∀ A, MonoidalCategory (𝒜 A)] [∀ A, SymmetricCategory (𝒜 A)] {F : TensorPullback 𝒜}
  {A B C D : S} {f : A ⟶ B} {g : A ⟶ C} {h : B ⟶ D} {l : C ⟶ D} {M : 𝒜 B} {R : 𝒜 D}
  {θ : M ⟶ (F.map h).obj R}

/-- **Morphisms that split after base change.** -/
theorem IsStrict.isSplitMono_map (hF : F.IsStrict) (w : g ≫ l = f ≫ h) [(F.map g).Full]
    (hθ : ∀ e : (F.map f).obj ((F.map h).obj R) = (F.map g).obj ((F.map l).obj R),
      (F.map g).IsUniversalArrowTo ((F.map f).map θ ≫ eqToHom e)) {N : 𝒜 D} {φ : R ⟶ N}
    (hφ : IsSplitMono (θ ≫ (F.map h).map φ)) : IsSplitMono ((F.map l).map φ) := by
  obtain ⟨e, he⟩ := hF.exists_square w R
  have h₁ := (F.comp (f := f) (g := h) rfl).hom.naturality φ
  have h₂ := (F.comp w).inv.naturality φ
  dsimp only [Functor.comp_obj, Functor.comp_map] at h₁ h₂
  have h₃ : ((F.map f).map θ ≫ eqToHom e) ≫ (F.map g).map ((F.map l).map φ) =
      (F.map f).map (θ ≫ (F.map h).map φ) ≫ (F.comp rfl).hom.app N ≫ (F.comp w).inv.app N := by
    rw [← he, Functor.map_comp, Category.assoc, Category.assoc, Category.assoc, reassoc_of% h₁, h₂]
  have : IsSplitMono (((F.map f).map θ ≫ eqToHom e) ≫ (F.map g).map ((F.map l).map φ)) := by
    rw [h₃]
    infer_instance
  exact (hθ e).isSplitMono _

/-- **Base change along an equivalence.** -/
theorem IsStrict.isIso_map (hF : F.IsStrict) (w : g ≫ l = f ≫ h) [(F.map g).IsEquivalence]
    (hθ : ∀ e : (F.map f).obj ((F.map h).obj R) = (F.map g).obj ((F.map l).obj R),
      (F.map g).IsUniversalArrowTo ((F.map f).map θ ≫ eqToHom e)) : IsIso ((F.map f).map θ) := by
  obtain ⟨e, -⟩ := hF.exists_square w R
  have := (hθ e).isIso
  exact .of_isIso_comp_right _ (eqToHom e)

end TensorPullback

end CategoryTheory

end
