import Canon.CategoryTheory.Internal.Category
import Canon.CategoryTheory.Internal.Category.Sanity
import Mathlib.CategoryTheory.Category.Preorder

universe u

open CategoryTheory Limits CategoryTheory.InternalCategory.Sanity

namespace HT.Witnesses.CategoryTheory.Internal.Category

/-- A small category `D` as an internal category in `Type u`: object of objects `D`, object of
morphisms the type `Σ a b, a ⟶ b` of all arrows, source, target and identity maps those of `D`,
and composition `(f, g) ↦ f ≫ g` on the pullback of composable pairs. -/
noncomputable def ofSmallCategory (D : Type u) [SmallCategory D] :
    InternalCategory (Type u) := by
  have lf : ∀ {W : Type u} (a b : W ⟶ Arrows D) (w : a ≫ tgtMap D = b ≫ srcMap D) (x : W),
      pullback.fst (tgtMap D) (srcMap D) (pullback.lift a b w x) = a x := fun a b w x => by
    simpa using ConcreteCategory.congr_hom (pullback.lift_fst a b w) x
  have ls : ∀ {W : Type u} (a b : W ⟶ Arrows D) (w : a ≫ tgtMap D = b ≫ srcMap D) (x : W),
      pullback.snd (tgtMap D) (srcMap D) (pullback.lift a b w x) = b x := fun a b w x => by
    simpa using ConcreteCategory.congr_hom (pullback.lift_snd a b w) x
  have assocD : ∀ (f g k : Arrows D) (h₁ : f.2.1 = g.1) (h₂ : g.2.1 = k.1)
      (h₃ : (arrowsComp f g h₁).2.1 = k.1) (h₄ : f.2.1 = (arrowsComp g k h₂).1),
      arrowsComp (arrowsComp f g h₁) k h₃ = arrowsComp f (arrowsComp g k h₂) h₄ := by
    rintro ⟨a, b, f⟩ ⟨b', c, g⟩ ⟨c', d, k⟩ h₁ h₂ h₃ h₄
    obtain rfl : b = b' := h₁
    obtain rfl : c = c' := h₂
    simp [arrowsComp]
  have idr : ∀ (a b : D) (f : a ⟶ b)
      (h : (⟨a, b, f⟩ : Arrows D).2.1 = (⟨b, b, 𝟙 b⟩ : Arrows D).1),
      arrowsComp ⟨a, b, f⟩ ⟨b, b, 𝟙 b⟩ h = ⟨a, b, f⟩ := by
    intro a b f h
    simp [arrowsComp]
  exact
    { obj := D, mor := Arrows D, src := srcMap D, tgt := tgtMap D, ident := identMap D
      comp := compMap D
      ident_src := ConcreteCategory.hom_ext _ _ fun _ => rfl
      ident_tgt := ConcreteCategory.hom_ext _ _ fun _ => rfl
      comp_src := ConcreteCategory.hom_ext _ _ fun _ => rfl
      comp_tgt := ConcreteCategory.hom_ext _ _ fun _ => rfl
      id_comp := by
        refine ConcreteCategory.hom_ext _ _ fun f => ?_
        simp only [types_comp_apply, types_id_apply, compMap, TypeCat.ofHom_apply, lf, ls]
        rcases f with ⟨a, b, f⟩
        simp [arrowsComp, identMap, srcMap]
      comp_id := by
        refine ConcreteCategory.hom_ext _ _ fun f => ?_
        simp only [types_comp_apply, types_id_apply, compMap, TypeCat.ofHom_apply, lf, ls]
        rcases f with ⟨a, b, f⟩
        exact idr a b f _
      assoc := by
        refine ConcreteCategory.hom_ext _ _ fun x => ?_
        simp only [types_comp_apply, compMap, TypeCat.ofHom_apply, lf, ls]
        exact assocD _ _ _ _ _ _ _ }

/-- The walking arrow `0 ⟶ 1` (the poset `Fin 2` as a category) as an internal category in
`Type`: two objects, three arrows (two identities and `0 ⟶ 1`). -/
noncomputable def fin2Cat : InternalCategory (Type) := ofSmallCategory (Fin 2)

/-- `fin2Cat` is not discrete: it has an arrow `0 ⟶ 1` whose source and target differ. -/
theorem fin2Cat_nondiscrete : ∃ f : fin2Cat.mor, fin2Cat.src f ≠ fin2Cat.tgt f :=
  ⟨⟨0, 1, homOfLE (by decide)⟩, show (0 : Fin 2) ≠ 1 by decide⟩

end HT.Witnesses.CategoryTheory.Internal.Category

