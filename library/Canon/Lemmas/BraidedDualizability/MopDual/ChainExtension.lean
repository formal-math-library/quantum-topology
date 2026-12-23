/-
The chain functor of the first zigzag extends to a bifunctor on Deligne–Kelly products.
-/
import Canon.Lemmas.BraidedDualizability.MopDual.Extension
import Canon.PrTensor.Cells
import Canon.Lemmas.PrTensor.Tensor
import Canon.Lemmas.TensorCat.Dual.ZigzagChain

/-!
# The chain functor of the first zigzag on Deligne–Kelly products

For a tensor category `C` in the presentable setting, the chain functor
`((x, y), (u, v)) ↦ (x ⊗ u) ⊗ (y ⊗ v)` of the first zigzag is cocontinuous linear in each of
its four variables, so it is the restriction of a bifunctor on any two Deligne–Kelly products
of `C` with itself.

* `BraidedDualizability.TensDual.exists_chainExtension`: that bifunctor.
* `BraidedDualizability.TensDual.isCocontinuousLinear_sectL_comp_uncurry`: a cocontinuous
  bilinear functor is cocontinuous linear on the objects `(a, b)` with `b` fixed.
-/

namespace BraidedDualizability.TensDual

open CategoryTheory MonoidalCategory PrTensor

universe u

variable {k : Type u} [Field k]

/-- A cocontinuous bilinear functor, as a functor on the product category, is cocontinuous
linear on the objects `(a, b)` with `b` fixed. -/
theorem isCocontinuousLinear_sectL_comp_uncurry {A B D : Type (u + 1)}
    [Category.{u} A] [Preadditive A] [Linear k A] [Category.{u} B] [Preadditive B] [Linear k B]
    [Category.{u} D] [Preadditive D] [Linear k D] {F : A ⥤ B ⥤ D}
    (hF : IsCocontinuousBilinear k F) (b : B) :
    IsCocontinuousLinear k (Prod.sectL A b ⋙ Functor.uncurry.obj F) :=
  IsCocontinuousLinear.of_iso (F := F.flip.obj b)
    (NatIso.ofComponents (fun c => Iso.refl _) (fun {c c'} g => by
      change (F.map g).app b ≫ 𝟙 _ = 𝟙 _ ≫ (F.map g).app b ≫ (F.obj c').map (𝟙 b)
      rw [Category.comp_id, Category.id_comp, CategoryTheory.Functor.map_id, Category.comp_id]))
    (hF.2 b)

section General

variable (C : Type (u + 1)) [Category.{u} C] [Preadditive C] [Linear k C] [MonoidalCategory C]

/-- The chain functor of the first zigzag at a fixed pair `(x, y)` is cocontinuous linear in
each of `u` and `v` when the tensor product is so in each variable. -/
theorem isCocontinuousBilinear_curry_chainFunctor_obj
    (h : IsCocontinuousBilinear k (curriedTensor C)) (x : C × C) :
    IsCocontinuousBilinear k (Functor.curry.obj ((TensorCat.chainFunctor C).obj x)) := by
  refine ⟨fun a => ?_, fun b => ?_⟩
  · refine IsCocontinuousLinear.of_iso
      (F := (curriedTensor C).obj x.2 ⋙ (curriedTensor C).obj (x.1 ⊗ a))
      (NatIso.ofComponents (fun _ => Iso.refl _) ?_) ((h.1 x.2).comp k (h.1 _))
    intro b b' g
    simp [TensorCat.chainFunctor_obj_map]
  · refine IsCocontinuousLinear.of_iso
      (F := (curriedTensor C).obj x.1 ⋙ (curriedTensor C).flip.obj (x.2 ⊗ b))
      (NatIso.ofComponents (fun _ => Iso.refl _) ?_) ((h.1 x.1).comp k (h.2 _))
    intro a a' g
    simp [TensorCat.chainFunctor_obj_map]

/-- The chain functor of the first zigzag at a fixed pair `(u, v)` is cocontinuous linear in
each of `x` and `y` when the tensor product is so in each variable. -/
theorem isCocontinuousBilinear_curry_chainFunctor_flip_obj
    (h : IsCocontinuousBilinear k (curriedTensor C)) (x : C × C) :
    IsCocontinuousBilinear k (Functor.curry.obj ((TensorCat.chainFunctor C).flip.obj x)) := by
  refine ⟨fun a => ?_, fun b => ?_⟩
  · refine IsCocontinuousLinear.of_iso
      (F := (curriedTensor C).flip.obj x.2 ⋙ (curriedTensor C).obj (a ⊗ x.1))
      (NatIso.ofComponents (fun _ => Iso.refl _) ?_) ((h.2 x.2).comp k (h.1 _))
    intro b b' g
    simp [TensorCat.chainFunctor_map_app]
  · refine IsCocontinuousLinear.of_iso
      (F := (curriedTensor C).flip.obj x.1 ⋙ (curriedTensor C).flip.obj (b ⊗ x.2))
      (NatIso.ofComponents (fun _ => Iso.refl _) ?_) ((h.2 x.1).comp k (h.2 _))
    intro a a' g
    simp [TensorCat.chainFunctor_map_app]

end General

section Extension

variable {P : Type (u + 1)} [Category.{u} P] [Preadditive P] [Linear k P]
  {P' : Type (u + 1)} [Category.{u} P'] [Preadditive P'] [Linear k P']

/-- The chain functor `((x, y), (u, v)) ↦ (x ⊗ u) ⊗ (y ⊗ v)` of the first zigzag is the
restriction to the objects `x ⊠ y` and `u ⊠ v` of a cocontinuous bilinear functor on any two
Deligne–Kelly products of `C` with itself. -/
theorem exists_chainExtension (C : TensCat k) {T : C.carrier ⥤ C.carrier ⥤ P}
    (hT : IsDeligneKellyProduct k T) {T' : C.carrier ⥤ C.carrier ⥤ P'}
    (hT' : IsDeligneKellyProduct k T') :
    ∃ F : P ⥤ P' ⥤ C.carrier, IsCocontinuousBilinear k F ∧
      Nonempty (Functor.uncurry.obj T ⋙ F ⋙
        (Functor.whiskeringLeft (C.carrier × C.carrier) P' C.carrier).obj
          (Functor.uncurry.obj T') ≅ TensorCat.chainFunctor C.carrier) :=
  haveI := C.isPrTensor.locallyPresentable
  exists_bifunctor_iso hT hT' (TensorCat.chainFunctor C.carrier)
    (isCocontinuousBilinear_curry_chainFunctor_obj C.carrier
      C.isPrTensor.isCocontinuousBilinear_curriedTensor)
    (isCocontinuousBilinear_curry_chainFunctor_flip_obj C.carrier
      C.isPrTensor.isCocontinuousBilinear_curriedTensor)

end Extension

end BraidedDualizability.TensDual
