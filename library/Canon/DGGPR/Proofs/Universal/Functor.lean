import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Universal.Functor
import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Finite-dimensional functors from universal constructions

A multiplicative function on the endomorphisms of the unit of a symmetric monoidal category has
spaces of vectors.  When these are finite-dimensional and products of vectors span, the spaces in
coordinates are a braided monoidal functor to finite-dimensional vector spaces, whose value on an
endomorphism of the unit is the function.

## Main definitions

* `DGGPR.Universal.functor`: the functor.

## Main results

* `DGGPR.Universal.functor_braided`: it is symmetric monoidal for `DGGPR.Universal.coreMonoidal`.
* `DGGPR.Universal.functor_value`: it extends the function.
* `DGGPR.Universal.functor_span`, `DGGPR.Universal.functor_separates`: morphisms from the unit
  span and morphisms to the unit separate.
-/

noncomputable section

open CategoryTheory MonoidalCategory Module Canon.SpinTQFT Canon.SpinTQFT.Space
open scoped TensorProduct

namespace DGGPR.Universal

universe w v u

variable {𝒞 : Type u} [Category.{v} 𝒞] [MonoidalCategory 𝒞] {k : Type w} [Field k]
  {τ : (𝟙_ 𝒞 ⟶ 𝟙_ 𝒞) → k} (hfin : ∀ X : 𝒞, Module.Finite k (Space τ X))

/-- The space of an object in coordinates. -/
def coordinates (X : 𝒞) : Space τ X ≃ₗ[k] (Fin (finrank k (Space τ X)) → k) :=
  have := hfin X
  (finBasis k (Space τ X)).equivFun

/-- The functor of the spaces in coordinates. -/
@[simps]
def functor : 𝒞 ⥤ FGModuleCat.{w} k where
  obj X := FGModuleCat.of k (Fin (finrank k (Space τ X)) → k)
  map {X Y} f := FGModuleCat.ofHom
    ((coordinates hfin Y).toLinearMap ∘ₗ Space.map f ∘ₗ (coordinates hfin X).symm.toLinearMap)
  map_id X := FGModuleCat.hom_ext <| LinearMap.ext fun x => by
    change coordinates hfin X (Space.map (𝟙 X) ((coordinates hfin X).symm x)) = x
    rw [Space.map_id, LinearMap.id_apply, LinearEquiv.apply_symm_apply]
  map_comp {X Y Z} f g := FGModuleCat.hom_ext <| LinearMap.ext fun x => by
    change coordinates hfin Z (Space.map (f ≫ g) ((coordinates hfin X).symm x)) =
      coordinates hfin Z (Space.map g ((coordinates hfin Y).symm
        (coordinates hfin Y (Space.map f ((coordinates hfin X).symm x)))))
    rw [LinearEquiv.symm_apply_apply, Space.map_map]

theorem functor_map_apply {X Y : 𝒞} (f : X ⟶ Y) (x : (functor hfin).obj X) :
    ((functor hfin).map f).hom.hom x =
      coordinates hfin Y (Space.map f ((coordinates hfin X).symm x)) :=
  rfl

variable (hmul : ∀ f g : 𝟙_ 𝒞 ⟶ 𝟙_ 𝒞, τ (f ≫ g) = τ f * τ g) (hone : τ (𝟙 _) = 1)
  (hspan : ∀ X Y : 𝒞, Function.Surjective (TensorProduct.lift (join (τ := τ) (X := X) (Y := Y))))

include hmul hspan in
/-- The product of vectors as a linear equivalence. -/
def joinEquiv (X Y : 𝒞) : Space τ X ⊗[k] Space τ Y ≃ₗ[k] Space τ (X ⊗ Y) :=
  LinearEquiv.ofBijective _ ⟨injective_lift_join hmul, hspan X Y⟩

include hmul hspan in
/-- The product of vectors in coordinates. -/
def productIso (X Y : 𝒞) :
    (functor hfin).obj X ⊗ (functor hfin).obj Y ≅ (functor hfin).obj (X ⊗ Y) :=
  ((TensorProduct.congr (coordinates hfin X).symm (coordinates hfin Y).symm).trans
    ((joinEquiv hmul hspan X Y).trans (coordinates hfin (X ⊗ Y)))).toFGModuleCatIso

theorem productIso_hom_apply (X Y : 𝒞) (x : (functor hfin).obj X) (y : (functor hfin).obj Y) :
    (productIso hfin hmul hspan X Y).hom.hom.hom (x ⊗ₜ[k] y) =
      coordinates hfin (X ⊗ Y)
        (join ((coordinates hfin X).symm x) ((coordinates hfin Y).symm y)) :=
  rfl

include hmul hone in
/-- The scalars as the space of the unit in coordinates. -/
def unitIso : 𝟙_ (FGModuleCat.{w} k) ≅ (functor hfin).obj (𝟙_ 𝒞) :=
  ((unitEquiv hmul hone).symm.trans (coordinates hfin (𝟙_ 𝒞))).toFGModuleCatIso

/-- Products of vectors make the functor monoidal. -/
def coreMonoidal : (functor hfin).CoreMonoidal where
  εIso := unitIso hfin hmul hone
  μIso := productIso hfin hmul hspan
  μIso_hom_natural_left {X Y} f X' := by
    refine FGModuleCat.hom_ext (TensorProduct.ext' fun (x : (functor hfin).obj X)
      (y : (functor hfin).obj X') => ?_)
    show coordinates hfin _ (join ((coordinates hfin Y).symm (coordinates hfin Y _)) _) =
      coordinates hfin _ (Space.map _ ((coordinates hfin _).symm (coordinates hfin _ _)))
    simp only [LinearEquiv.symm_apply_apply]
    exact congrArg (coordinates hfin _) (map_whiskerRight_join f _ _).symm
  μIso_hom_natural_right {X Y} X' f := by
    refine FGModuleCat.hom_ext (TensorProduct.ext' fun (x : (functor hfin).obj X')
      (y : (functor hfin).obj X) => ?_)
    show coordinates hfin _ (join _ ((coordinates hfin Y).symm (coordinates hfin Y _))) =
      coordinates hfin _ (Space.map _ ((coordinates hfin _).symm (coordinates hfin _ _)))
    simp only [LinearEquiv.symm_apply_apply]
    exact congrArg (coordinates hfin _) (map_whiskerLeft_join f _ _).symm
  associativity X Y Z := by
    refine FGModuleCat.hom_ext (TensorProduct.ext_threefold fun (x : (functor hfin).obj X)
      (y : (functor hfin).obj Y) (z : (functor hfin).obj Z) => ?_)
    show coordinates hfin _ (Space.map _ ((coordinates hfin _).symm (coordinates hfin _
      (join ((coordinates hfin _).symm (coordinates hfin _ _)) _)))) =
      coordinates hfin _ (join _ ((coordinates hfin _).symm (coordinates hfin _ _)))
    simp only [LinearEquiv.symm_apply_apply]
    exact congrArg (coordinates hfin _) (map_associator_join _ _ _)
  left_unitality X := by
    refine FGModuleCat.hom_ext (TensorProduct.ext' fun (c : k)
      (x : (functor hfin).obj X) => ?_)
    show c • x = coordinates hfin _ (Space.map _ ((coordinates hfin _).symm (coordinates hfin _
      (join ((coordinates hfin _).symm (coordinates hfin _ ((unitEquiv hmul hone).symm c)))
        ((coordinates hfin _).symm x)))))
    simp only [LinearEquiv.symm_apply_apply, map_leftUnitor_join hmul hone,
      LinearEquiv.apply_symm_apply, map_smul]
    exact congrArg (c • ·) ((coordinates hfin X).apply_symm_apply x).symm
  right_unitality X := by
    refine FGModuleCat.hom_ext (TensorProduct.ext' fun (x : (functor hfin).obj X)
      (c : k) => ?_)
    show c • x = coordinates hfin _ (Space.map _ ((coordinates hfin _).symm (coordinates hfin _
      (join ((coordinates hfin _).symm x)
        ((coordinates hfin _).symm (coordinates hfin _ ((unitEquiv hmul hone).symm c)))))))
    simp only [LinearEquiv.symm_apply_apply, map_rightUnitor_join hmul hone,
      LinearEquiv.apply_symm_apply, map_smul]
    exact congrArg (c • ·) ((coordinates hfin X).apply_symm_apply x).symm

/-- Products of vectors commute along the braiding. -/
theorem functor_braided [BraidedCategory 𝒞] (X Y : 𝒞) :
    (productIso hfin hmul hspan X Y).hom ≫ (functor hfin).map (β_ X Y).hom =
      (β_ ((functor hfin).obj X) ((functor hfin).obj Y)).hom ≫
        (productIso hfin hmul hspan Y X).hom := by
  refine FGModuleCat.hom_ext (TensorProduct.ext' fun (x : (functor hfin).obj X)
    (y : (functor hfin).obj Y) => ?_)
  show coordinates hfin _ (Space.map _ ((coordinates hfin _).symm (coordinates hfin _
    (join _ _)))) = coordinates hfin _ (join _ _)
  simp only [LinearEquiv.symm_apply_apply, LinearEquiv.coe_coe, map_braiding_join]

/-- The images of `1` under the endpoints from the unit span the space of an object. -/
theorem functor_span (X : 𝒞) :
    Submodule.span k (Set.range fun f : 𝟙_ 𝒞 ⟶ X =>
      ((unitIso hfin hmul hone).hom ≫ (functor hfin).map f) (1 : k)) = ⊤ := by
  have h : (⊤ : Submodule k (Space τ X)) ≤ (Submodule.span k (Set.range fun f : 𝟙_ 𝒞 ⟶ X =>
      ((unitIso hfin hmul hone).hom ≫ (functor hfin).map f) (1 : k))).comap
        (coordinates hfin X).toLinearMap := by
    rw [← Canon.universalSpace.span_vector, Submodule.span_le]
    intro v hv
    obtain ⟨f, rfl⟩ : ∃ f, vector τ f = v := hv
    refine Submodule.subset_span ⟨f, ?_⟩
    show coordinates hfin X (Space.map f ((coordinates hfin _).symm (coordinates hfin _
      ((unitEquiv hmul hone).symm 1)))) = coordinates hfin X (vector τ f)
    rw [LinearEquiv.symm_apply_apply, unitEquiv_symm_one, map_vector, Category.id_comp]
  exact eq_top_iff.2 fun x _ => (coordinates hfin X).apply_symm_apply x ▸
    h (x := (coordinates hfin X).symm x) trivial

/-- A vector killed by every morphism to the unit is zero. -/
theorem functor_separates (X : 𝒞) (x : (functor hfin).obj X)
    (h : ∀ g : X ⟶ 𝟙_ 𝒞, (functor hfin).map g x = 0) : x = 0 := by
  refine (coordinates hfin X).symm.map_eq_zero_iff.1 (ext_evaluate fun g => ?_)
  have e : Space.map g ((coordinates hfin X).symm x) = 0 :=
    (coordinates hfin _).map_eq_zero_iff.1 (h g)
  have e' := congrArg (evaluate (τ := τ) (𝟙 (𝟙_ 𝒞))) e
  rw [evaluate_map, Category.comp_id, map_zero] at e'
  rw [e', map_zero]

/-- The functor extends `τ`. -/
theorem functor_value (f : 𝟙_ 𝒞 ⟶ 𝟙_ 𝒞) :
    (unitIso hfin hmul hone).hom ≫ (functor hfin).map f ≫ (unitIso hfin hmul hone).inv =
      τ f • 𝟙 (𝟙_ (FGModuleCat.{w} k)) := by
  refine FGModuleCat.hom_ext (LinearMap.ext_ring ?_)
  show unitEquiv hmul hone ((coordinates hfin _).symm (coordinates hfin _ (Space.map f
    ((coordinates hfin _).symm (coordinates hfin _ ((unitEquiv hmul hone).symm 1)))))) = τ f • 1
  rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply, unitEquiv_symm_one, map_vector,
    Category.id_comp, unitEquiv_vector, smul_eq_mul, mul_one]

end DGGPR.Universal

end
