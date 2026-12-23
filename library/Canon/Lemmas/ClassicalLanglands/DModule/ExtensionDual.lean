/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.DModule.DualityVanishing
import Canon.Lemmas.ClassicalLanglands.SixOperations.HolonomicClosure
import Mathlib.Algebra.Homology.DerivedCategory.TStructure

/-!
# Quotients of `j_! L` on the boundary

Assume duality concentrated in degree zero and faithful on holonomic modules. If the dual of a
holonomic module `A` has sections determined on an open `W`, as for `A = j_! L = D j_* D L`, then
every quotient of `A` vanishing on `W` is zero.

## Main results

* `DerivedCategory.singleFunctor_map_eq_zero_of_natTrans`
* `DerivedCategory.eq_zero_of_homologyFunctor_map_eq_zero`
* `ClassicalLanglands.eq_zero_of_isZero_over_of_duality`
-/

noncomputable section

universe w v u

open CategoryTheory Limits Opposite AlgebraicGeometry DerivedGeometry TopologicalSpace

namespace DerivedCategory

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

/-- A map of objects concentrated in degree zero is zero if it is zero on cohomology there. -/
theorem eq_zero_of_homologyFunctor_map_eq_zero {X Y : DerivedCategory C} [X.IsGE 0] [X.IsLE 0]
    [Y.IsGE 0] [Y.IsLE 0] (f : X ⟶ Y) (h : (homologyFunctor C 0).map f = 0) : f = 0 := by
  obtain ⟨A, ⟨a⟩⟩ := exists_iso_singleFunctor_obj_of_isGE_of_isLE X 0
  obtain ⟨B, ⟨b⟩⟩ := exists_iso_singleFunctor_obj_of_isGE_of_isLE Y 0
  obtain ⟨g, hg⟩ := (singleFunctor C 0).map_surjective (a.inv ≫ f ≫ b.hom)
  have hg0 : g = 0 := by
    have h1 : (singleFunctor C 0 ⋙ homologyFunctor C 0).map g = 0 := by
      rw [Functor.comp_map, hg]
      simp [h]
    have h2 := (singleFunctorCompHomologyFunctorIso C 0).hom.naturality g
    rw [h1, zero_comp] at h2
    rw [← cancel_epi ((singleFunctorCompHomologyFunctorIso C 0).hom.app A)]
    simpa using h2.symm
  rw [hg0, Functor.map_zero] at hg
  rw [← cancel_epi a.inv, ← cancel_mono b.hom]
  simpa using hg.symm

/-- If a functor on the derived category comes with a natural map from the identity to its square
that is invertible on a module, it kills no non-zero map out of that module. -/
theorem singleFunctor_map_eq_zero_of_natTrans {S : (DerivedCategory C)ᵒᵖ ⥤ DerivedCategory C}
    [S.PreservesZeroMorphisms] (ε : 𝟭 _ ⟶ S.rightOp ⋙ S) {M N : C} (g : M ⟶ N)
    [IsIso (ε.app ((singleFunctor C 0).obj N))]
    (h : S.map ((singleFunctor C 0).map g).op = 0) : g = 0 := by
  refine (singleFunctor C 0).map_injective ?_
  have hn := ε.naturality ((singleFunctor C 0).map g)
  rw [Functor.comp_map, Functor.rightOp_map, h, op_zero, S.map_zero, comp_zero, Functor.id_map]
    at hn
  rw [Functor.map_zero, ← cancel_mono (ε.app ((singleFunctor C 0).obj N)), hn, zero_comp]

end DerivedCategory

namespace ClassicalLanglands

attribute [local instance] sectionsAlgebra operatorsRing

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
  [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]

/-- **Quotients of `j_! L` on the boundary vanish.** -/
theorem eq_zero_of_isZero_over_of_duality
    (hdeg : ∀ M : SheafOfModules.{u} (differentialOperatorSheaf X), IsHolonomicDModule M →
      ∀ n : ℤ, n ≠ 0 → IsZero ((DerivedCategory.homologyFunctor _ n).obj
        ((duality X).obj (op ((DerivedCategory.singleFunctor _ 0).obj M)))))
    (hfaith : ∀ {M N : SheafOfModules.{u} (differentialOperatorSheaf X)} (g : M ⟶ N),
      IsHolonomicDModule M → IsHolonomicDModule N →
        (duality X).map ((DerivedCategory.singleFunctor _ 0).map g).op = 0 → g = 0)
    {A : DModule X} (hA : IsHolonomicDModule A.obj)
    {B : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (e : (DerivedCategory.homologyFunctor _ 0).obj
      ((duality X).obj (op ((DerivedCategory.singleFunctor _ 0).obj A.obj))) ≅ B)
    {W : X.left.Opens} (hB : ∀ V : X.left.Opens, Function.Injective
      (B.val.map (homOfLE (inf_le_left : V ⊓ W ≤ V)).op))
    (K : DModule X) (g : A ⟶ K) [Epi g] (hK : IsZero (K.obj.over W)) : g = 0 := by
  have : Epi g.hom := inferInstanceAs (Epi ((isQuasicoherentDModule X).ι.map g))
  have hKh : IsHolonomicDModule K.obj := hA.of_epi g.hom K.property
  refine ObjectProperty.hom_ext _ (hfaith g.hom hA hKh ?_)
  have hconc : ∀ M : SheafOfModules.{u} (differentialOperatorSheaf X), IsHolonomicDModule M →
      ((duality X).obj (op ((DerivedCategory.singleFunctor _ 0).obj M))).IsGE 0 ∧
        ((duality X).obj (op ((DerivedCategory.singleFunctor _ 0).obj M))).IsLE 0 := fun M hM =>
    ⟨(DerivedCategory.isGE_iff _ 0).2 fun i hi => hdeg M hM i hi.ne,
      (DerivedCategory.isLE_iff _ 0).2 fun i hi => hdeg M hM i hi.ne'⟩
  obtain ⟨_, _⟩ := hconc A.obj hA
  obtain ⟨_, _⟩ := hconc K.obj hKh
  refine DerivedCategory.eq_zero_of_homologyFunctor_map_eq_zero _ ?_
  rw [← cancel_mono e.hom, zero_comp]
  exact SheafOfModules.eq_zero_of_isZero_over hB (isZero_over_homology_duality_single X hK 0 0) _

end ClassicalLanglands

end
