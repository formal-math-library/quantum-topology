import Canon.Lemmas.PrTensor.EilenbergWatts
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation
import Mathlib.CategoryTheory.Monoidal.Preadditive

/-!
# Monoidal linear functors out of vector spaces

Monoidal linear functors out of the vector spaces over a field that preserve coproducts are
determined up to monoidal isomorphism, provided tensoring on the right preserves coproducts.

* `BraidedDualizability.exists_monoidal_natIso_of_moduleCat`
-/

universe u v w

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace BraidedDualizability

variable {k : Type u} [Field k] {D : Type w} [Category.{v} D] [MonoidalCategory D]
  [Preadditive D] [Linear k D] [∀ (x : D) (ι : Type u), PreservesColimitsOfShape (Discrete ι) (tensorRight x)]
  (G G' : ModuleCat.{u} k ⥤ D) [G.Additive] [G.Linear k] [G'.Additive] [G'.Linear k]
  [G.Monoidal] [G'.Monoidal] [∀ ι : Type u, PreservesColimitsOfShape (Discrete ι) G]
  [∀ ι : Type u, PreservesColimitsOfShape (Discrete ι) G']

/-- Two monoidal linear coproduct-preserving functors out of vector spaces are isomorphic by a
monoidal isomorphism. -/
theorem exists_monoidal_natIso_of_moduleCat :
    ∃ e : G ≅ G', NatTrans.IsMonoidal e.hom := by
  obtain ⟨α, hα⟩ := PrTensorLemmas.exists_natTrans_app_unit G G' (η G ≫ ε G')
  obtain ⟨β, hβ⟩ := PrTensorLemmas.exists_natTrans_app_unit G' G (η G' ≫ ε G)
  have hα' : α.app (𝟙_ (ModuleCat.{u} k)) = η G ≫ ε G' := hα
  have hβ' : β.app (𝟙_ (ModuleCat.{u} k)) = η G' ≫ ε G := hβ
  refine ⟨⟨α, β, PrTensorLemmas.natTrans_ext_of_app_unit (show α.app (𝟙_ (ModuleCat.{u} k)) ≫ β.app _ = 𝟙 _ by simp [hα', hβ']),
    PrTensorLemmas.natTrans_ext_of_app_unit (show β.app (𝟙_ (ModuleCat.{u} k)) ≫ α.app _ = 𝟙 _ by simp [hα', hβ'])⟩, ?_, ?_⟩
  · change ε G ≫ α.app (𝟙_ _) = ε G'
    simp [hα']
  · intro V W
    let L : G ⋙ tensorRight (G.obj W) ⟶ tensorRight W ⋙ G' :=
      { app := fun V => μ G V W ≫ α.app (V ⊗ W)
        naturality := fun V V' f => by
          change G.map f ▷ G.obj W ≫ _ ≫ _ = (_ ≫ _) ≫ G'.map (f ▷ W)
          rw [μ_natural_left_assoc, α.naturality, Category.assoc] }
    let R : G ⋙ tensorRight (G.obj W) ⟶ tensorRight W ⋙ G' :=
      { app := fun V => (α.app V ⊗ₘ α.app W) ≫ μ G' V W
        naturality := fun V V' f => by
          change G.map f ▷ G.obj W ≫ _ ≫ _ = (_ ≫ _) ≫ G'.map (f ▷ W)
          rw [Category.assoc, ← μ_natural_left, ← tensorHom_id, tensorHom_comp_tensorHom_assoc,
            ← tensorHom_id, tensorHom_comp_tensorHom_assoc, α.naturality, Category.id_comp,
            Category.comp_id] }
    have h : L = R := PrTensorLemmas.natTrans_ext_of_app_unit (by
      change μ G (𝟙_ (ModuleCat.{u} k)) W ≫ α.app (𝟙_ _ ⊗ W) =
        (α.app (𝟙_ _) ⊗ₘ α.app W) ≫ μ G' (𝟙_ _) W
      rw [← cancel_epi (ε G ▷ G.obj W), ← cancel_mono (G'.map (λ_ W).hom)]
      simp only [Category.assoc]
      rw [← α.naturality (λ_ W).hom, ← Functor.LaxMonoidal.left_unitality_assoc G W, hα',
        tensorHom_def, Category.assoc, ← comp_whiskerRight_assoc, Functor.Monoidal.ε_η_assoc,
        ← whisker_exchange_assoc, ← Functor.LaxMonoidal.left_unitality G' W,
        leftUnitor_naturality])
    exact congr_app h V

end BraidedDualizability
