import Mathlib.CategoryTheory.Monoidal.Closed.Enrichment
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# Copowers in a closed monoidal category

A closed monoidal category `C` is enriched over itself. A copower of `v` and `y` in `C` is then the
tensor product `y ⊗ v`, and for an object `x` with a dual the internal hom `[x, z]` is the tensor
product of the dual of `x` and `z`.
-/

open CategoryTheory MonoidalCategory

namespace ComplementaryLemmas.Copower

variable {C : Type*} [Category C] [MonoidalCategory C] [MonoidalClosed C]

open MonoidalClosed

/-- The map from the internal hom `[x, z]` to the tensor product of the dual of `x` and `z`. -/
def toDualTensor (x z : C) [HasLeftDual x] : (ihom x).obj z ⟶ (ᘁx) ⊗ z :=
  tensorLeftHomEquiv _ (ᘁx) x _ (uncurry (𝟙 ((ihom x).obj z)))

/-- The map from `[x, z]` corresponds to the evaluation. -/
theorem tensorLeftHomEquiv_symm_toDualTensor (x z : C) [HasLeftDual x] :
    (tensorLeftHomEquiv _ (ᘁx) x _).symm (toDualTensor x z) = uncurry (𝟙 ((ihom x).obj z)) :=
  Equiv.symm_apply_apply _ _

/-- The evaluation after a map to `[x, z]` is the map out of the tensor product. -/
theorem whiskerLeft_uncurry_id {x a z : C} (f : a ⟶ (ihom x).obj z) :
    x ◁ f ≫ uncurry (𝟙 ((ihom x).obj z)) = uncurry f := by
  rw [← uncurry_natural_left, Category.comp_id]

instance (x z : C) [HasLeftDual x] : IsIso (toDualTensor x z) := by
  refine ⟨curry ((tensorLeftHomEquiv _ (ᘁx) x z).symm (𝟙 _)), ?_, ?_⟩
  · refine uncurry_injective ?_
    rw [uncurry_natural_left, uncurry_curry, ← tensorLeftHomEquiv_symm_naturality,
      Category.comp_id, tensorLeftHomEquiv_symm_toDualTensor]
  · refine (tensorLeftHomEquiv _ (ᘁx) x _).symm.injective ?_
    rw [tensorLeftHomEquiv_symm_naturality, tensorLeftHomEquiv_symm_toDualTensor,
      whiskerLeft_uncurry_id, uncurry_curry]

/-- In a closed monoidal category, enriched over itself, a copower of `v` and `y` is the tensor
product `y ⊗ v`. -/
theorem isIso_uncurry {v y t : C} (e : v ⟶ EnrichedCategory.Hom (V := C) y t)
    (ht : ∀ (A n : C) (μ : v ⊗ A ⟶ EnrichedCategory.Hom (V := C) y n),
      ∃! g : A ⟶ EnrichedCategory.Hom (V := C) t n, (e ⊗ₘ g) ≫ eComp C y t n = μ) :
    IsIso (uncurry e : y ⊗ v ⟶ t) := by
  rw [isIso_iff_coyoneda_map_bijective]
  intro n
  have key (f : t ⟶ n) : (e ⊗ₘ eHomEquiv C f) ≫ eComp C y t n =
      (ρ_ v).hom ≫ curry (uncurry e ≫ f) := by
    have h : EnrichedCategory.Hom (V := C) y t ◁ eHomEquiv C f ≫ eComp C y t n =
        (ρ_ (EnrichedCategory.Hom (V := C) y t)).hom ≫ (ihom y).map f := by
      rw [← enrichedOrdinaryCategorySelf_eHomWhiskerLeft, eHomWhiskerLeft, Iso.hom_inv_id_assoc]
    rw [tensorHom_def, Category.assoc, h, rightUnitor_naturality_assoc, curry_natural_right,
      curry_uncurry]
  refine ⟨fun f f' h => (eHomEquiv C).injective ((ht _ _ _).unique (key f) ?_), fun u => ?_⟩
  · rw [key f']
    exact congrArg (fun z => (ρ_ v).hom ≫ curry z) h.symm
  · obtain ⟨g, hg, -⟩ := ht _ _ ((ρ_ v).hom ≫ curry u)
    obtain ⟨f, rfl⟩ := (eHomEquiv C).surjective g
    exact ⟨f, curry_injective ((cancel_epi (ρ_ v).hom).1 ((key f).symm.trans hg))⟩

end ComplementaryLemmas.Copower
