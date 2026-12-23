/-
The tensor product of morphisms as a map from the external product of two representable linear
presheaves to the presheaf represented by the tensor product.
-/
import Canon.Lemmas.CategoryTheory.Linear.DayConvolutionExtension

/-!
# The tensor product of morphisms on representable linear presheaves

Let `A` be a small linear monoidal category. The tensor product of morphisms is a map from the
external product of the presheaves represented by `X` and `Y` to the presheaf represented by
`X ⊗ Y`, and it exhibits the latter as a Day convolution of the former two. It is natural in `X`
and `Y` and compatible with the associators, the unitors and the braidings of `A` and of the
modules.

* `CategoryTheory.Linear.yonedaModule_hom_ext`: two morphisms out of a representable linear
  presheaf that agree on the identity are equal.
* `CategoryTheory.Linear.yonedaTensor`: the tensor product of morphisms on representable
  presheaves; `CategoryTheory.Linear.yonedaDayConvolution`: it is a universal map of Day
  convolution.
* `CategoryTheory.Linear.DayConvolution.unit_iso_hom`: the isomorphism between two Day
  convolutions respects the universal maps.
* `CategoryTheory.Linear.yonedaUnit`: the identity of the unit as an element of the presheaf
  that the unit represents.
-/

universe w

namespace CategoryTheory.Linear

open Opposite MonoidalCategory
open scoped ExternalProduct

variable {k : Type w} [CommRing k] {A : Type w} [SmallCategory A] [Preadditive A] [Linear k A]

/-- Two morphisms out of a representable linear presheaf are equal when they agree on the
identity. -/
theorem yonedaModule_hom_ext {X : A} {F : LeftModule k A} {φ ψ : (yonedaModule k A).obj X ⟶ F}
    (h : (φ.hom.app (op X)).hom (𝟙 X) = (ψ.hom.app (op X)).hom (𝟙 X)) : φ = ψ := by
  refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun a => ?_))
  refine ModuleCat.hom_ext (LinearMap.ext fun (f : a.unop ⟶ X) => ?_)
  have h1 := congrArg (fun γ => γ.hom (𝟙 X)) (φ.hom.naturality f.op)
  have h2 := congrArg (fun γ => γ.hom (𝟙 X)) (ψ.hom.naturality f.op)
  have e : ((((yonedaModule k A).obj X).obj.map f.op).hom (𝟙 X) : a.unop ⟶ X) = f :=
    Category.comp_id f
  change (φ.hom.app a).hom ((((yonedaModule k A).obj X).obj.map f.op).hom (𝟙 X)) = _ at h1
  change (ψ.hom.app a).hom ((((yonedaModule k A).obj X).obj.map f.op).hom (𝟙 X)) = _ at h2
  rw [e] at h1 h2
  rw [h1, h2]
  exact congrArg _ h

variable [MonoidalCategory A] [MonoidalPreadditive A] [MonoidalLinear k A]

/-- The tensor product of morphisms as a bilinear map. -/
def tensorHomLinear (a b X Y : A) : (a ⟶ X) →ₗ[k] (b ⟶ Y) →ₗ[k] (a ⊗ b ⟶ X ⊗ Y) :=
  LinearMap.mk₂ k (fun f g => f ⊗ₘ g) (fun f f' g => MonoidalPreadditive.add_tensor f f' g)
    (fun r f g => by
      rw [tensorHom_def, MonoidalLinear.smul_whiskerRight, Linear.smul_comp, ← tensorHom_def])
    (fun f g g' => MonoidalPreadditive.tensor_add f g g')
    (fun r f g => by
      rw [tensorHom_def, MonoidalLinear.whiskerLeft_smul, Linear.comp_smul, ← tensorHom_def])

/-- The map from the external product of the presheaves represented by `X` and `Y` to the
presheaf represented by `X ⊗ Y`: the tensor product of morphisms. -/
def yonedaTensor (X Y : A) :
    ((yonedaModule k A).obj X).obj ⊠ ((yonedaModule k A).obj Y).obj ⟶
      tensor Aᵒᵖ ⋙ ((yonedaModule k A).obj (X ⊗ Y)).obj where
  app x := ModuleCat.ofHom (TensorProduct.lift (tensorHomLinear x.1.unop x.2.unop X Y))
  naturality x y f := by
    refine ModuleCat.MonoidalCategory.tensor_ext fun (g : x.1.unop ⟶ X) (g' : x.2.unop ⟶ Y) => ?_
    change (f.1.unop ≫ g) ⊗ₘ (f.2.unop ≫ g') = (f.1.unop ⊗ₘ f.2.unop) ≫ (g ⊗ₘ g')
    rw [tensorHom_comp_tensorHom]

/-- The map `yonedaTensor X Y` sends the pure tensor of two morphisms to their tensor product. -/
theorem yonedaTensor_app_tmul (X Y : A) {a b : A} (f : a ⟶ X) (g : b ⟶ Y) :
    ((yonedaTensor (k := k) X Y).app (op a, op b)).hom (f ⊗ₜ[k] g) = f ⊗ₘ g :=
  rfl

/-- The presheaf represented by `X ⊗ Y` is a Day convolution of the presheaves represented by
`X` and `Y`, with the tensor product of morphisms as universal map. -/
def yonedaDayConvolution (X Y : A) :
    DayConvolution k ((yonedaModule k A).obj X) ((yonedaModule k A).obj Y) where
  obj := (yonedaModule k A).obj (X ⊗ Y)
  unit := yonedaTensor X Y
  existsUnique_desc H α := by
    refine ⟨yonedaModuleDesc H ((α.app (op X, op Y)).hom (𝟙 X ⊗ₜ[k] 𝟙 Y)), ?_, fun β hβ => ?_⟩
    · refine NatTrans.ext (funext fun x => ?_)
      refine ModuleCat.MonoidalCategory.tensor_ext
        fun (f : x.1.unop ⟶ X) (g : x.2.unop ⟶ Y) => ?_
      have h := congrArg (fun γ => γ.hom (𝟙 X ⊗ₜ[k] 𝟙 Y))
        (α.naturality (X := (op X, op Y)) (Y := x) (f.op, g.op))
      have e : ((((yonedaModule k A).obj X).obj ⊠ ((yonedaModule k A).obj Y).obj).map
          (X := (op X, op Y)) (Y := x) (f.op, g.op)).hom (𝟙 X ⊗ₜ[k] 𝟙 Y) = f ⊗ₜ[k] g := by
        change (f ≫ 𝟙 X) ⊗ₜ[k] (g ≫ 𝟙 Y) = f ⊗ₜ[k] g
        rw [Category.comp_id, Category.comp_id]
      change (α.app x).hom (((((yonedaModule k A).obj X).obj ⊠
        ((yonedaModule k A).obj Y).obj).map (X := (op X, op Y)) (Y := x)
          (f.op, g.op)).hom (𝟙 X ⊗ₜ[k] 𝟙 Y)) = _ at h
      rw [e] at h
      exact h.symm
    · refine yonedaModule_hom_ext ?_
      rw [yonedaModuleDesc_app_id]
      have h := congrArg (fun γ => (γ.app (op X, op Y)).hom (𝟙 X ⊗ₜ[k] 𝟙 Y)) hβ
      refine Eq.trans ?_ h
      change (β.hom.app (op (X ⊗ Y))).hom (𝟙 (X ⊗ Y)) =
        (β.hom.app (op (X ⊗ Y))).hom (𝟙 X ⊗ₘ 𝟙 Y)
      rw [id_tensorHom_id]

omit [MonoidalPreadditive A] [MonoidalLinear k A] in
/-- The isomorphism between two Day convolutions carries the universal map of the first to that
of the second. -/
theorem DayConvolution.unit_iso_hom {F G : LeftModule k A} (d d' : DayConvolution k F G) :
    d.unit ≫ Functor.whiskerLeft (tensor Aᵒᵖ) (d.iso d').hom.hom = d'.unit :=
  (d.existsUnique_desc d'.obj d'.unit).exists.choose_spec

/-- The tensor product of morphisms on representable presheaves is natural in the represented
objects. -/
theorem yonedaTensor_natural {X X' Y Y' : A} (f : X ⟶ X') (g : Y ⟶ Y') (a b : A) :
    (((yonedaModule k A).map f).hom.app (op a) ⊗ₘ ((yonedaModule k A).map g).hom.app (op b)) ≫
        (yonedaTensor X' Y').app (op a, op b) =
      (yonedaTensor X Y).app (op a, op b) ≫
        ((yonedaModule k A).map (f ⊗ₘ g)).hom.app (op (a ⊗ b)) := by
  refine ModuleCat.MonoidalCategory.tensor_ext fun (u : a ⟶ X) (v : b ⟶ Y) => ?_
  change (u ≫ f) ⊗ₘ (v ≫ g) = (u ⊗ₘ v) ≫ (f ⊗ₘ g)
  rw [tensorHom_comp_tensorHom]

/-- The tensor product of morphisms on representable presheaves is compatible with the
associators. -/
theorem yonedaTensor_associator (X Y Z a b c : A) :
    (yonedaTensor (k := k) X Y).app (op a, op b) ▷ ((yonedaModule k A).obj Z).obj.obj (op c) ≫
        (yonedaTensor (X ⊗ Y) Z).app (op (a ⊗ b), op c) ≫
        ((yonedaModule k A).map (α_ X Y Z).hom).hom.app (op ((a ⊗ b) ⊗ c)) =
      (α_ _ _ _).hom ≫
        ((yonedaModule k A).obj X).obj.obj (op a) ◁ (yonedaTensor Y Z).app (op b, op c) ≫
        (yonedaTensor X (Y ⊗ Z)).app (op a, op (b ⊗ c)) ≫
        ((yonedaModule k A).obj (X ⊗ Y ⊗ Z)).obj.map (α_ a b c).hom.op := by
  refine ModuleCat.MonoidalCategory.tensor_ext₃' fun (u : a ⟶ X) (v : b ⟶ Y) (w : c ⟶ Z) => ?_
  change ((u ⊗ₘ v) ⊗ₘ w) ≫ (α_ X Y Z).hom = (α_ a b c).hom ≫ (u ⊗ₘ (v ⊗ₘ w))
  rw [associator_naturality]

/-- The tensor product of morphisms on representable presheaves is compatible with the
braidings. -/
theorem yonedaTensor_braiding [BraidedCategory A] (X Y a b : A) :
    (yonedaTensor (k := k) X Y).app (op a, op b) ≫
        ((yonedaModule k A).map (β_ X Y).hom).hom.app (op (a ⊗ b)) =
      (β_ _ _).hom ≫ (yonedaTensor Y X).app (op b, op a) ≫
        ((yonedaModule k A).obj (Y ⊗ X)).obj.map (β_ a b).hom.op := by
  refine ModuleCat.MonoidalCategory.tensor_ext fun (u : a ⟶ X) (v : b ⟶ Y) => ?_
  change (u ⊗ₘ v) ≫ (β_ X Y).hom = (β_ a b).hom ≫ (v ⊗ₘ u)
  rw [BraidedCategory.braiding_naturality]

/-- The universal element of the presheaf represented by the unit: the identity. -/
def yonedaUnit :
    𝟙_ (ModuleCat.{w} k) ⟶ ((yonedaModule k A).obj (𝟙_ A)).obj.obj (op (𝟙_ A)) :=
  ModuleCat.ofHom (LinearMap.toSpanSingleton k (𝟙_ A ⟶ 𝟙_ A) (𝟙 (𝟙_ A)))

omit [MonoidalPreadditive A] [MonoidalLinear k A] in
/-- The map `yonedaUnit` sends a scalar to the corresponding multiple of the identity of the
unit. -/
theorem yonedaUnit_apply (r : k) :
    (yonedaUnit (k := k) (A := A)).hom r = r • 𝟙 (𝟙_ A) :=
  rfl

/-- The tensor product of morphisms on representable presheaves is compatible with the left
unitors. -/
theorem yonedaTensor_leftUnitor (X a : A) :
    yonedaUnit ▷ ((yonedaModule k A).obj X).obj.obj (op a) ≫
        (yonedaTensor (𝟙_ A) X).app (op (𝟙_ A), op a) ≫
        ((yonedaModule k A).map (λ_ X).hom).hom.app (op (𝟙_ A ⊗ a)) =
      (λ_ _).hom ≫ ((yonedaModule k A).obj X).obj.map (λ_ a).hom.op := by
  refine ModuleCat.MonoidalCategory.tensor_ext fun (r : k) (u : a ⟶ X) => ?_
  change ((r • 𝟙 (𝟙_ A)) ⊗ₘ u) ≫ (λ_ X).hom = (λ_ a).hom ≫ (r • u)
  rw [tensorHom_def, MonoidalLinear.smul_whiskerRight, id_whiskerRight, Linear.smul_comp,
    Category.id_comp, Linear.smul_comp, Linear.comp_smul, leftUnitor_naturality]

/-- The tensor product of morphisms on representable presheaves is compatible with the right
unitors. -/
theorem yonedaTensor_rightUnitor (X a : A) :
    ((yonedaModule k A).obj X).obj.obj (op a) ◁ yonedaUnit ≫
        (yonedaTensor X (𝟙_ A)).app (op a, op (𝟙_ A)) ≫
        ((yonedaModule k A).map (ρ_ X).hom).hom.app (op (a ⊗ 𝟙_ A)) =
      (ρ_ _).hom ≫ ((yonedaModule k A).obj X).obj.map (ρ_ a).hom.op := by
  refine ModuleCat.MonoidalCategory.tensor_ext fun (u : a ⟶ X) (r : k) => ?_
  change (u ⊗ₘ (r • 𝟙 (𝟙_ A))) ≫ (ρ_ X).hom = (ρ_ a).hom ≫ (r • u)
  rw [tensorHom_def', MonoidalLinear.whiskerLeft_smul, whiskerLeft_id, Linear.smul_comp,
    Category.id_comp, Linear.smul_comp, Linear.comp_smul, rightUnitor_naturality]

end CategoryTheory.Linear
