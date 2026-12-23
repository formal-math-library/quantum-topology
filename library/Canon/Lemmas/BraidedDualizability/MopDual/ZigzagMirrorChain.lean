/-
The chain functor of the second zigzag is cocontinuous linear in each of its four variables.
-/
import Canon.Lemmas.BraidedDualizability.MopDual.Mop
import Canon.Lemmas.PrTensor.DeligneKellyGenerators
import Canon.Lemmas.PrTensor.Tensor
import Canon.Lemmas.TensorCat.Dual.ZigzagChainMirror

/-!
# The chain functor of the second zigzag in the presentable setting

For a category `C` with a cocontinuous bilinear tensor product, the chain functor
`((y, z), (z', u)) ↦ (z' ⊗ y) ⊗ (u ⊗ z)` of the second zigzag
(`TensorCat.chainMirrorFunctor C`) is cocontinuous linear in each variable, and so is the
restriction to the section `d ↦ (𝟙, d)` of a cocontinuous bilinear functor.
-/

namespace BraidedDualizability.TensDual

open CategoryTheory MonoidalCategory MonoidalOpposite PrTensor TensorCat

universe u

variable {k : Type u} [Field k] (C : Type (u + 1)) [Category.{u} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C]

attribute [local instance] mopPreadditiveStructure mopLinearStructure

/-- The chain functor of the second zigzag at a fixed object of the first variable,
`(z', u) ↦ (z' ⊗ y) ⊗ (u ⊗ z)`, is cocontinuous linear in each of `z'` and `u` when the tensor
product of `C` is. -/
theorem isCocontinuousBilinear_curry_chainMirrorFunctor_obj
    (h : IsCocontinuousBilinear k (curriedTensor C)) (x : C × Cᴹᵒᵖ) :
    IsCocontinuousBilinear k (Functor.curry.obj ((chainMirrorFunctor C).obj x)) := by
  have hm := isCocontinuousLinear_mopFunctor (k := k) C
  have hu := isCocontinuousLinear_unmopFunctor (k := k) C
  refine ⟨fun b => ?_, fun u => ?_⟩
  · refine IsCocontinuousLinear.of_iso
      (F := (curriedTensor C).flip.obj x.2.unmop ⋙ (curriedTensor C).obj (b.unmop ⊗ x.1) ⋙
        mopFunctor C)
      (NatIso.ofComponents (fun u => Iso.refl _) ?_) ((h.2 _).comp k ((h.1 _).comp k hm))
    intro u u' g
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    change ((b.unmop ⊗ x.1) ◁ (g ▷ x.2.unmop)).mop =
      ((𝟙 b.unmop ⊗ₘ 𝟙 x.1) ⊗ₘ (g ⊗ₘ 𝟙 x.2.unmop)).mop
    simp
  · refine IsCocontinuousLinear.of_iso
      (F := unmopFunctor C ⋙ (curriedTensor C).flip.obj x.1 ⋙
        (curriedTensor C).flip.obj (u ⊗ x.2.unmop) ⋙ mopFunctor C)
      (NatIso.ofComponents (fun b => Iso.refl _) ?_)
      (hu.comp k ((h.2 _).comp k ((h.2 _).comp k hm)))
    intro b b' g
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    change ((g.unmop ▷ x.1) ▷ (u ⊗ x.2.unmop)).mop =
      ((g.unmop ⊗ₘ 𝟙 x.1) ⊗ₘ (𝟙 u ⊗ₘ 𝟙 x.2.unmop)).mop
    simp

/-- The chain functor of the second zigzag at a fixed object of the second variable,
`(y, z) ↦ (z' ⊗ y) ⊗ (u ⊗ z)`, is cocontinuous linear in each of `y` and `z` when the tensor
product of `C` is. -/
theorem isCocontinuousBilinear_curry_chainMirrorFunctor_flip_obj
    (h : IsCocontinuousBilinear k (curriedTensor C)) (x : Cᴹᵒᵖ × C) :
    IsCocontinuousBilinear k (Functor.curry.obj ((chainMirrorFunctor C).flip.obj x)) := by
  have hm := isCocontinuousLinear_mopFunctor (k := k) C
  have hu := isCocontinuousLinear_unmopFunctor (k := k) C
  refine ⟨fun y => ?_, fun z => ?_⟩
  · refine IsCocontinuousLinear.of_iso
      (F := unmopFunctor C ⋙ (curriedTensor C).obj x.2 ⋙
        (curriedTensor C).obj (x.1.unmop ⊗ y) ⋙ mopFunctor C)
      (NatIso.ofComponents (fun z => Iso.refl _) ?_)
      (hu.comp k ((h.1 _).comp k ((h.1 _).comp k hm)))
    intro z z' g
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    change ((x.1.unmop ⊗ y) ◁ (x.2 ◁ g.unmop)).mop =
      ((𝟙 x.1.unmop ⊗ₘ 𝟙 y) ⊗ₘ (𝟙 x.2 ⊗ₘ g.unmop)).mop
    simp
  · refine IsCocontinuousLinear.of_iso
      (F := (curriedTensor C).obj x.1.unmop ⋙
        (curriedTensor C).flip.obj (x.2 ⊗ z.unmop) ⋙ mopFunctor C)
      (NatIso.ofComponents (fun y => Iso.refl _) ?_) ((h.1 _).comp k ((h.2 _).comp k hm))
    intro y y' g
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    change ((x.1.unmop ◁ g) ▷ (x.2 ⊗ z.unmop)).mop =
      ((𝟙 x.1.unmop ⊗ₘ g) ⊗ₘ (𝟙 x.2 ⊗ₘ 𝟙 z.unmop)).mop
    simp

/-- A functor on `Cᴹᵒᵖ × C` that is cocontinuous linear in each variable is cocontinuous
linear on the objects `(𝟙, d)`, as a functor of the object `d` of `Cᴹᵒᵖ`. -/
theorem isCocontinuousLinear_chainMirrorSection_comp_uncurry {D : Type (u + 1)}
    [Category.{u} D] [Preadditive D] [Linear k D] {F : Cᴹᵒᵖ ⥤ C ⥤ D}
    (hF : IsCocontinuousBilinear k F) :
    IsCocontinuousLinear k (chainMirrorSection C ⋙ Functor.uncurry.obj F) :=
  IsCocontinuousLinear.of_iso (F := unmopFunctor C ⋙ F.obj (𝟙_ Cᴹᵒᵖ))
    (NatIso.ofComponents (fun d => Iso.refl _) (fun {d d'} g => by
      change (F.obj (𝟙_ Cᴹᵒᵖ)).map g.unmop ≫ 𝟙 _ =
        𝟙 _ ≫ (F.map (𝟙 (𝟙_ Cᴹᵒᵖ))).app d.unmop ≫ (F.obj (𝟙_ Cᴹᵒᵖ)).map g.unmop
      rw [Category.comp_id, Category.id_comp, CategoryTheory.Functor.map_id, NatTrans.id_app,
        Category.id_comp]))
    ((isCocontinuousLinear_unmopFunctor C).comp k (hF.1 _))

end BraidedDualizability.TensDual
