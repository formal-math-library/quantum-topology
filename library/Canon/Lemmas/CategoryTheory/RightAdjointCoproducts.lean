/-
When does the right adjoint of a functor between triangulated categories preserve coproducts?
-/
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Adjunction.Additive
import Mathlib.CategoryTheory.Limits.Preserves.Basic
import Mathlib.CategoryTheory.Triangulated.Pretriangulated
import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic
import Mathlib.Algebra.Category.Grp.Abelian

/-!
# Right adjoints of functors that preserve compactness

A functor into a category preserves a colimit as soon as its composites with a jointly
conservative family of functors do and the family preserves the colimits in question. Applied to
the functors represented by a shift-stable generating family of a pretriangulated category, this
shows that the right adjoint of a functor sending compact generators to compact objects preserves
coproducts. This is how one sees that the right adjoint of spectral localisation is continuous.

## Main results

* `CategoryTheory.preservesColimit_of_jointlyReflects`: the criterion for a functor.
* `CategoryTheory.Pretriangulated.isIso_of_bijective_on_generators`: maps which a generating
  family cannot distinguish from isomorphisms are isomorphisms.
* `CategoryTheory.Adjunction.preservesColimit_rightAdjoint_of_compact_generators`: the
  continuity of the right adjoint.
-/

namespace CategoryTheory

open Category Limits Opposite

/-- A functor preserves a colimit if a jointly conservative family of functors preserves it after
the composition and preserves the colimit of the composed diagram, which exists. -/
theorem preservesColimit_of_jointlyReflects {A B : Type*} [Category* A] [Category* B]
    {ι : Type*} {E : ι → Type*} [∀ i, Category (E i)] (H : ∀ i, B ⥤ E i)
    (hH : ∀ ⦃X Y : B⦄ (f : X ⟶ Y), (∀ i, IsIso ((H i).map f)) → IsIso f)
    {J : Type*} [Category* J] (K : J ⥤ A) (G : A ⥤ B) [HasColimit (K ⋙ G)]
    [∀ i, PreservesColimit (K ⋙ G) (H i)] [∀ i, PreservesColimit K (G ⋙ H i)] :
    PreservesColimit K G := by
  refine ⟨fun {c} hc => ?_⟩
  let φ := colimit.desc (K ⋙ G) (G.mapCocone c)
  have : IsIso φ := hH φ fun i => by
    let h₁ : IsColimit ((H i).mapCocone (colimit.cocone (K ⋙ G))) :=
      isColimitOfPreserves (H i) (colimit.isColimit _)
    let h₂ : IsColimit ((H i).mapCocone (G.mapCocone c)) :=
      isColimitOfPreserves (G ⋙ H i) hc
    have : (H i).map φ = (h₁.coconePointUniqueUpToIso h₂).hom := h₁.hom_ext fun j => by
      rw [IsColimit.comp_coconePointUniqueUpToIso_hom]
      simp [φ, ← Functor.map_comp]
    rw [this]
    infer_instance
  have : IsIso ((colimit.isColimit (K ⋙ G)).desc (G.mapCocone c)) := this
  exact ⟨IsColimit.ofPointIso (colimit.isColimit _)⟩

namespace Pretriangulated

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- In a pretriangulated category, a map inducing bijections on the maps out of a shift-stable
family of objects which detects zero objects is an isomorphism. -/
theorem isIso_of_bijective_on_generators (S : ObjectProperty C)
    (hshift : ∀ (X : C) (n : ℤ), S X → S (X⟦n⟧))
    (hgen : ∀ Z : C, (∀ X, S X → ∀ f : X ⟶ Z, f = 0) → IsZero Z)
    {A B : C} (φ : A ⟶ B) (hφ : ∀ X, S X → Function.Bijective fun f : X ⟶ A => f ≫ φ) :
    IsIso φ := by
  obtain ⟨Z, p, δ, hT⟩ := distinguished_cocone_triangle φ
  refine (Triangle.isZero₃_iff_isIso₁ _ hT).1 (hgen Z fun X hX f => ?_)
  have hδ : f ≫ δ = 0 := by
    let e : (X⟦(-1 : ℤ)⟧)⟦(1 : ℤ)⟧ ≅ X := (shiftEquiv C (1 : ℤ)).counitIso.app X
    obtain ⟨g, hg⟩ := (shiftFunctor C (1 : ℤ)).map_surjective (e.hom ≫ f ≫ δ)
    have hgφ : g ≫ φ = 0 := by
      apply (shiftFunctor C (1 : ℤ)).map_injective
      rw [Functor.map_comp, hg, Functor.map_zero, assoc, assoc]
      have : δ ≫ φ⟦(1 : ℤ)⟧' = 0 := comp_distTriang_mor_zero₃₁ _ hT
      rw [this, comp_zero, comp_zero]
    have hg0 : g = 0 := (hφ _ (hshift X (-1) hX)).1 (by simp [hgφ])
    rw [hg0, Functor.map_zero] at hg
    exact (cancel_epi e.hom).1 (by rw [comp_zero]; exact hg.symm)
  obtain ⟨g, hg⟩ := Triangle.coyoneda_exact₃ _ hT f hδ
  obtain ⟨h, rfl⟩ := (hφ X hX).2 g
  have : φ ≫ p = 0 := comp_distTriang_mor_zero₁₂ _ hT
  exact hg.trans ((assoc h φ p).trans (by rw [this]; exact comp_zero))

end Pretriangulated

namespace Adjunction

universe v

variable {C D : Type*} [Category.{v} C] [Category.{v} D] [Preadditive C] [HasZeroObject C]
  [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G)

include adj in
/-- If a functor between triangulated categories sends a shift-stable family of compact
generators to compact objects, compactness meaning that the represented functor to abelian groups
preserves the coproducts in question, then its right adjoint preserves these coproducts. -/
theorem preservesColimit_rightAdjoint_of_compact_generators
    {J : Type*} [Category* J] (K : J ⥤ D) [HasColimit (K ⋙ G)]
    (S : ObjectProperty C) (hshift : ∀ (X : C) (n : ℤ), S X → S (X⟦n⟧))
    (hgen : ∀ Z : C, (∀ X, S X → ∀ f : X ⟶ Z, f = 0) → IsZero Z)
    [Preadditive D] [F.Additive]
    (hC : ∀ X, S X → PreservesColimit (K ⋙ G) (preadditiveCoyoneda.obj (op X)))
    (hD : ∀ X, S X → PreservesColimit K (preadditiveCoyoneda.obj (op (F.obj X)))) :
    PreservesColimit K G := by
  have : G.Additive := adj.right_adjoint_additive
  let H : {X // S X} → C ⥤ AddCommGrpCat := fun X => preadditiveCoyoneda.obj (op X.1)
  have : ∀ X, PreservesColimit (K ⋙ G) (H X) := fun X => hC X.1 X.2
  have : ∀ X, PreservesColimit K (G ⋙ H X) := fun X =>
    have := hD X.1 X.2
    preservesColimit_of_natIso K (F := preadditiveCoyoneda.obj (op (F.obj X.1)))
      (NatIso.ofComponents (fun Y => (adj.homAddEquiv X.1 Y).toAddCommGrpIso) fun {Y Y'} g => by
        ext f
        exact adj.homEquiv_naturality_right f g)
  refine preservesColimit_of_jointlyReflects H (fun A B φ hφ => ?_) K G
  refine Pretriangulated.isIso_of_bijective_on_generators S hshift hgen φ fun X hX => ?_
  have := hφ ⟨X, hX⟩
  exact ConcreteCategory.bijective_of_isIso ((H ⟨X, hX⟩).map φ)

end Adjunction

end CategoryTheory
