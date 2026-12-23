/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.DModule.ExtensionImage
import Canon.Lemmas.ClassicalLanglands.DModule.OpenDirectImage

/-!
# Uniqueness of extension maps

Let `W` avoid the boundary of an immersed subscheme and let the sections of `N` be those over the
intersection with `W`, as for `j_* L`. Two extension maps `M ⟶ N` differ by a unique automorphism
of `N`, so the natural map `j_! L ⟶ j_* L` is determined up to one.

## Main results

* `ClassicalLanglands.IsExtensionMap.existsUnique_iso_comp_eq`
-/

universe u

noncomputable section

namespace ClassicalLanglands

open AlgebraicGeometry CategoryTheory DerivedGeometry Opposite

/-- Two maps that a functor makes invertible differ by a unique automorphism of their target, if the
functor is bijective on the maps into it. -/
private theorem existsUnique_iso_comp_eq_of_bijective {C D : Type*} [Category C] [Category D]
    (F : C ⥤ D) {M N : C} {φ ψ : M ⟶ N} (hφ : IsIso (F.map φ)) (hψ : IsIso (F.map ψ))
    (hN : ∀ K, Function.Bijective fun g : K ⟶ N => F.map g) : ∃! e : N ≅ N, φ ≫ e.hom = ψ := by
  have hinj {K : C} {g h : K ⟶ N} (e : F.map g = F.map h) : g = h := (hN K).1 e
  obtain ⟨a, ha⟩ := (hN N).2 (inv (F.map φ) ≫ F.map ψ)
  obtain ⟨b, hb⟩ := (hN N).2 (inv (F.map ψ) ≫ F.map φ)
  dsimp only at ha hb
  let i : N ≅ N :=
    { hom := a
      inv := b
      hom_inv_id := hinj (by simp [ha, hb])
      inv_hom_id := hinj (by simp [ha, hb]) }
  refine ⟨i, hinj (by simp [i, ha]), fun e he => Iso.ext (hinj ?_)⟩
  rw [← cancel_epi (F.map φ), ← Functor.map_comp, he]
  simp [i, ha]

variable {k : Type u} [Field k] {X Z : Over (Spec (CommRingCat.of k))} {f : Z ⟶ X}
  {M N : SheafOfModules.{u} (differentialOperatorSheaf X)} {φ ψ : M ⟶ N} {W : X.left.Opens}

/-- Two extension maps into a module determined on `W` differ by a unique automorphism of it. -/
theorem IsExtensionMap.existsUnique_iso_comp_eq (hφ : IsExtensionMap f φ) (hψ : IsExtensionMap f ψ)
    (hW : Disjoint (W : Set X.left) (closure (Set.range f.left) \ Set.range f.left))
    (hN : ∀ V : X.left.Opens, Function.Bijective
      (N.val.map (homOfLE (inf_le_left : V ⊓ W ≤ V)).op)) :
    ∃! e : N ≅ N, φ ≫ e.hom = ψ :=
  existsUnique_iso_comp_eq_of_bijective (SheafOfModules.overFunctor (differentialOperatorSheaf X) W)
    (hφ.isIso_over hW) (hψ.isIso_over hW) fun _ => SheafOfModules.bijective_overFunctor_map hN

end ClassicalLanglands
