import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-!
# Inverses of braided equivalences

## Main results

* `ComplementaryLemmas.GentleTannakian.exists_monoidal_of_comp`: a functor that is inverse to a braided
  equivalence is braided.
-/

universe v₁ v₂ u₁ u₂

open CategoryTheory MonoidalCategory Functor.LaxMonoidal

namespace ComplementaryLemmas.GentleTannakian

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [BraidedCategory D]

/-- The inverse functor of a monoidal equivalence is braided if the functor is. -/
theorem braided_inverse (e : C ≌ D) [e.functor.Braided] [e.inverse.Monoidal] [e.IsMonoidal]
    (X Y : D) : μ e.inverse X Y ≫ e.inverse.map (β_ X Y).hom =
      (β_ (e.inverse.obj X) (e.inverse.obj Y)).hom ≫ μ e.inverse Y X := by
  apply e.functor.map_injective
  rw [← cancel_mono (e.counitIso.hom.app (Y ⊗ X)), Functor.map_comp, Functor.map_comp,
    Category.assoc, Category.assoc, e.functor_map_μ_inverse_comp_counitIso_hom_app_tensor]
  have h := e.counitIso.hom.naturality (β_ X Y).hom
  dsimp at h
  rw [h, e.functor_map_μ_inverse_comp_counitIso_hom_app_tensor_assoc]
  simp

set_option backward.isDefEq.respectTransparency false in
/-- **A functor that is inverse to a braided equivalence is braided.** -/
theorem exists_monoidal_of_comp (e : C ≌ D) [e.functor.Braided] (G : D ⥤ C)
    (i : e.functor ⋙ G ≅ 𝟭 C) : ∃ _ : G.Monoidal, ∀ X Y, μ G X Y ≫ G.map (β_ X Y).hom =
      (β_ (G.obj X) (G.obj Y)).hom ≫ μ G Y X := by
  let := e.inverseMonoidal
  let : e.inverse.LaxBraided := ⟨fun X Y => braided_inverse e X Y⟩
  let j : e.inverse ≅ G := (Functor.rightUnitor _).symm ≪≫ Functor.isoWhiskerLeft _ i.symm ≪≫
    e.invFunIdAssoc G
  let := Functor.Monoidal.transport j
  have := Functor.Monoidal.natTransIsMonoidal_of_transport j
  exact ⟨inferInstance, (Functor.LaxBraided.ofNatIso j).braided⟩

end ComplementaryLemmas.GentleTannakian
