/-
Theories on a monoidal category from a kernel on combinations of morphisms from the unit.
-/
import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Theories from a kernel on fillings

A fillings kernel on a monoidal category gives to each object a subspace of the combinations of
the morphisms from the unit to it, stable under composition.  The quotients are a functor with
products of classes.  When they are finite-dimensional, the products are isomorphisms and the
quotient at the unit is the line through a multiplicative value, the quotients in coordinates are
a braided monoidal functor to finite-dimensional vector spaces that extends the value.

## Main definitions

* `Canon.FillingKernel`, with `classOf`, `map` and `join`.
* `Canon.FillingKernel.functor` and `Canon.FillingKernel.coreMonoidal`.

## Main results

* `Canon.FillingKernel.functor_braided`, `functor_value`, `functor_span`.
-/

noncomputable section

open CategoryTheory MonoidalCategory Module
open scoped TensorProduct

namespace Canon

universe w v u

/-- For each object a subspace of the combinations of morphisms from the unit, stable under
composition. -/
structure FillingKernel (𝒞 : Type u) [Category.{v} 𝒞] [MonoidalCategory 𝒞] (k : Type w)
    [Field k] where
  /-- The subspace at an object. -/
  carrier : ∀ X : 𝒞, Submodule k ((𝟙_ 𝒞 ⟶ X) →₀ k)
  comp_mem : ∀ {X Y : 𝒞} (f : X ⟶ Y) {v : (𝟙_ 𝒞 ⟶ X) →₀ k}, v ∈ carrier X →
    Finsupp.lmapDomain k k (· ≫ f) v ∈ carrier Y

namespace FillingKernel

variable {𝒞 : Type u} [Category.{v} 𝒞] [MonoidalCategory 𝒞] {k : Type w} [Field k]
  {K : FillingKernel 𝒞 k} {X Y Z X' Y' : 𝒞}

/-- The space of an object: the combinations of morphisms from the unit modulo the kernel. -/
abbrev Space (K : FillingKernel 𝒞 k) (X : 𝒞) : Type (max w v) :=
  ((𝟙_ 𝒞 ⟶ X) →₀ k) ⧸ K.carrier X

variable (K) in
/-- The class of a morphism from the unit. -/
def classOf (x : 𝟙_ 𝒞 ⟶ X) : K.Space X :=
  Submodule.Quotient.mk (Finsupp.single x 1)

theorem span_classOf : Submodule.span k (Set.range (K.classOf (X := X))) = ⊤ := by
  have h := congrArg (Submodule.map (K.carrier X).mkQ)
    (Finsupp.basisSingleOne (R := k) (ι := (𝟙_ 𝒞 ⟶ X))).span_eq
  rw [Submodule.map_span, Submodule.map_top, Submodule.range_mkQ, ← Set.range_comp] at h
  refine (congrArg (fun f => Submodule.span k (Set.range f)) ?_).trans h
  funext x
  simp [classOf]

/-- Two linear maps that agree on classes are equal. -/
theorem hom_ext {W : Type*} [AddCommGroup W] [Module k W] {f g : K.Space X →ₗ[k] W}
    (h : ∀ x, f (K.classOf x) = g (K.classOf x)) : f = g :=
  LinearMap.ext_on_range span_classOf h

/-- The linear map of a morphism. -/
def map (f : X ⟶ Y) : K.Space X →ₗ[k] K.Space Y :=
  Submodule.mapQ _ _ (Finsupp.lmapDomain k k (· ≫ f)) fun _ hv => K.comp_mem f hv

@[simp]
theorem map_classOf (f : X ⟶ Y) (x : 𝟙_ 𝒞 ⟶ X) :
    map f (K.classOf x) = K.classOf (x ≫ f) := by
  simp [map, classOf, Submodule.mapQ_apply]

@[simp]
theorem map_id (X : 𝒞) : map (K := K) (𝟙 X) = LinearMap.id :=
  hom_ext fun x => by simp

theorem map_map (f : X ⟶ Y) (g : Y ⟶ Z) (v : K.Space X) : map g (map f v) = map (f ≫ g) v :=
  LinearMap.congr_fun (hom_ext (f := map g ∘ₗ map f) fun x => by simp [Category.assoc]) v

/-- Two morphisms from the unit side by side. -/
def beside (x : 𝟙_ 𝒞 ⟶ X) (y : 𝟙_ 𝒞 ⟶ Y) : 𝟙_ 𝒞 ⟶ X ⊗ Y :=
  (λ_ (𝟙_ 𝒞)).inv ≫ (x ⊗ₘ y)

theorem beside_eq_left (x : 𝟙_ 𝒞 ⟶ X) (y : 𝟙_ 𝒞 ⟶ Y) :
    beside x y = y ≫ (λ_ Y).inv ≫ x ▷ Y := by
  rw [beside, tensorHom_def', leftUnitor_inv_naturality_assoc]

theorem beside_eq_right (x : 𝟙_ 𝒞 ⟶ X) (y : 𝟙_ 𝒞 ⟶ Y) :
    beside x y = x ≫ (ρ_ X).inv ≫ X ◁ y := by
  rw [beside, tensorHom_def, unitors_inv_equal, rightUnitor_inv_naturality_assoc]

private theorem exists_join (X Y : 𝒞) : ∃ F : K.Space X →ₗ[k] K.Space Y →ₗ[k] K.Space (X ⊗ Y),
    ∀ x y, F (K.classOf x) (K.classOf y) = K.classOf (beside x y) := by
  let g : (𝟙_ 𝒞 ⟶ X) → K.Space Y →ₗ[k] K.Space (X ⊗ Y) := fun x => map ((λ_ Y).inv ≫ x ▷ Y)
  have hg : ∀ x y, g x (K.classOf y) = map ((ρ_ X).inv ≫ X ◁ y) (K.classOf x) := fun x y => by
    simp only [g, map_classOf, ← beside_eq_left, ← beside_eq_right]
  refine ⟨Submodule.liftQ _ (Finsupp.linearCombination k g) fun z hz => hom_ext fun y => ?_,
    fun x y => ?_⟩
  · have h : LinearMap.applyₗ (K.classOf y) ∘ₗ Finsupp.linearCombination k g =
        map ((ρ_ X).inv ≫ X ◁ y) ∘ₗ (K.carrier X).mkQ :=
      Finsupp.lhom_ext fun x r => by
        have hs : (Finsupp.single x r : (𝟙_ 𝒞 ⟶ X) →₀ k) = r • Finsupp.single x 1 := by simp
        rw [hs, _root_.map_smul, _root_.map_smul]
        refine congrArg (r • ·) ?_
        show Finsupp.linearCombination k g (Finsupp.single x 1) (K.classOf y) = _
        rw [Finsupp.linearCombination_single, one_smul]
        exact hg x y
    refine (LinearMap.congr_fun h z).trans ?_
    simp [(Submodule.Quotient.mk_eq_zero _).2 hz]
  · show Finsupp.linearCombination k g (Finsupp.single x 1) (K.classOf y) = _
    rw [Finsupp.linearCombination_single, one_smul]
    exact (map_classOf _ y).trans (congrArg K.classOf (beside_eq_left x y).symm)

/-- The product of classes: morphisms from the unit side by side. -/
def join : K.Space X →ₗ[k] K.Space Y →ₗ[k] K.Space (X ⊗ Y) :=
  (exists_join X Y).choose

@[simp]
theorem join_classOf (x : 𝟙_ 𝒞 ⟶ X) (y : 𝟙_ 𝒞 ⟶ Y) :
    join (K.classOf x) (K.classOf y) = K.classOf (beside x y) :=
  (exists_join X Y).choose_spec x y

/-- Products are natural. -/
theorem map_tensorHom_join (f : X ⟶ X') (g : Y ⟶ Y') (v : K.Space X) (w : K.Space Y) :
    map (f ⊗ₘ g) (join v w) = join (map f v) (map g w) := by
  have h : (join (K := K)).compr₂ (map (f ⊗ₘ g)) = join.compl₁₂ (map f) (map g) :=
    hom_ext fun x => hom_ext fun y => by simp [beside, tensorHom_comp_tensorHom]
  exact LinearMap.congr_fun (LinearMap.congr_fun h v) w

/-- Products are associative. -/
theorem map_associator_join (u : K.Space X) (v : K.Space Y) (w : K.Space Z) :
    map (α_ X Y Z).hom (join (join u v) w) = join u (join v w) := by
  have h₁ : ∀ x y (w : K.Space Z),
      map (α_ X Y Z).hom (join (join (K.classOf x) (K.classOf y)) w) =
      join (K.classOf x) (join (K.classOf y) w) := fun x y w =>
    LinearMap.congr_fun (hom_ext
      (f := map (α_ X Y Z).hom ∘ₗ join (join (K.classOf x) (K.classOf y)))
      (g := join (K.classOf x) ∘ₗ join (K.classOf y)) fun z => by
        simp only [LinearMap.comp_apply, join_classOf, map_classOf]
        congr 1
        simp only [beside, tensorHom_def]
        monoidal) w
  have h₂ : ∀ x (v : K.Space Y) (w : K.Space Z),
      map (α_ X Y Z).hom (join (join (K.classOf x) v) w) =
      join (K.classOf x) (join v w) := fun x v w =>
    LinearMap.congr_fun (hom_ext (f := map (α_ X Y Z).hom ∘ₗ join.flip w ∘ₗ join (K.classOf x))
      (g := join (K.classOf x) ∘ₗ join.flip w) fun y => h₁ x y w) v
  exact LinearMap.congr_fun (hom_ext (f := map (α_ X Y Z).hom ∘ₗ join.flip w ∘ₗ join.flip v)
    (g := join.flip (join v w)) fun x => h₂ x v w) u

/-- Products are commutative along the braiding. -/
theorem map_braiding_join [BraidedCategory 𝒞] (v : K.Space X) (w : K.Space Y) :
    map (β_ X Y).hom (join v w) = join w v := by
  have h : (join (K := K)).compr₂ (map (β_ X Y).hom) = (join (X := Y) (Y := X)).flip :=
    hom_ext fun x => hom_ext fun y => by
      simp only [LinearMap.compr₂_apply, LinearMap.flip_apply, join_classOf, map_classOf, beside,
        Category.assoc, BraidedCategory.braiding_naturality]
      rw [← Category.assoc, leftUnitor_inv_braiding, unitors_inv_equal]
  exact LinearMap.congr_fun (LinearMap.congr_fun h v) w

section Unit

variable {τ : (𝟙_ 𝒞 ⟶ 𝟙_ 𝒞) → k}
  (hunit : K.carrier (𝟙_ 𝒞) = LinearMap.ker (Finsupp.linearCombination k τ))
  (hone : τ (𝟙 _) = 1)

include hunit hone in
theorem bijective_value :
    Function.Bijective ((K.carrier (𝟙_ 𝒞)).liftQ (Finsupp.linearCombination k τ) hunit.le) := by
  refine ⟨LinearMap.ker_eq_bot.1 (Submodule.ker_liftQ_eq_bot _ _ _ hunit.ge), fun c => ?_⟩
  exact ⟨c • K.classOf (𝟙 _), by simp [classOf, Submodule.liftQ_apply, hone]⟩

include hunit hone in
/-- The space of the unit as the scalars, through the value. -/
def unitEquiv : K.Space (𝟙_ 𝒞) ≃ₗ[k] k :=
  LinearEquiv.ofBijective _ (bijective_value hunit hone)

@[simp]
theorem unitEquiv_classOf (f : 𝟙_ 𝒞 ⟶ 𝟙_ 𝒞) : unitEquiv hunit hone (K.classOf f) = τ f := by
  simp [unitEquiv, classOf, Submodule.liftQ_apply]

theorem unitEquiv_symm_one : (unitEquiv hunit hone).symm 1 = K.classOf (𝟙 _) :=
  (unitEquiv hunit hone).symm_apply_eq.2 (by rw [unitEquiv_classOf, hone])

include hunit hone in
theorem eq_smul_classOf_id (v : K.Space (𝟙_ 𝒞)) :
    v = unitEquiv hunit hone v • K.classOf (𝟙 _) :=
  (unitEquiv hunit hone).injective (by simp [hone])

/-- The unit is a left unit for products. -/
theorem map_leftUnitor_join (v : K.Space (𝟙_ 𝒞)) (w : K.Space X) :
    map (λ_ X).hom (join v w) = unitEquiv hunit hone v • w := by
  conv_lhs =>
    rw [eq_smul_classOf_id hunit hone v, _root_.map_smul, LinearMap.smul_apply, _root_.map_smul]
  refine congrArg (_ • ·) ?_
  exact LinearMap.congr_fun (hom_ext (f := map (λ_ X).hom ∘ₗ join (K.classOf (𝟙 (𝟙_ 𝒞))))
    (g := LinearMap.id) fun x => by simp [beside_eq_left]) w

/-- The unit is a right unit for products. -/
theorem map_rightUnitor_join (w : K.Space X) (v : K.Space (𝟙_ 𝒞)) :
    map (ρ_ X).hom (join w v) = unitEquiv hunit hone v • w := by
  conv_lhs => rw [eq_smul_classOf_id hunit hone v, _root_.map_smul, _root_.map_smul]
  refine congrArg (_ • ·) ?_
  exact LinearMap.congr_fun (hom_ext (f := map (ρ_ X).hom ∘ₗ join.flip (K.classOf (𝟙 (𝟙_ 𝒞))))
    (g := LinearMap.id) fun x => by simp [beside_eq_right]) w

end Unit

section Functor

variable (hfin : ∀ X : 𝒞, Module.Finite k (K.Space X))

/-- The space of an object in coordinates. -/
def coordinates (X : 𝒞) : K.Space X ≃ₗ[k] (Fin (finrank k (K.Space X)) → k) :=
  have := hfin X
  (finBasis k (K.Space X)).equivFun

/-- The functor of the spaces in coordinates. -/
@[simps]
def functor : 𝒞 ⥤ FGModuleCat.{w} k where
  obj X := FGModuleCat.of k (Fin (finrank k (K.Space X)) → k)
  map {X Y} f := FGModuleCat.ofHom
    ((coordinates hfin Y).toLinearMap ∘ₗ map f ∘ₗ (coordinates hfin X).symm.toLinearMap)
  map_id X := FGModuleCat.hom_ext <| LinearMap.ext fun x => by
    change coordinates hfin X (map (𝟙 X) ((coordinates hfin X).symm x)) = x
    rw [FillingKernel.map_id, LinearMap.id_apply, LinearEquiv.apply_symm_apply]
  map_comp {X Y Z} f g := FGModuleCat.hom_ext <| LinearMap.ext fun x => by
    change coordinates hfin Z (map (f ≫ g) ((coordinates hfin X).symm x)) =
      coordinates hfin Z (map g ((coordinates hfin Y).symm
        (coordinates hfin Y (map f ((coordinates hfin X).symm x)))))
    rw [LinearEquiv.symm_apply_apply, map_map]

variable {τ : (𝟙_ 𝒞 ⟶ 𝟙_ 𝒞) → k}
  (hunit : K.carrier (𝟙_ 𝒞) = LinearMap.ker (Finsupp.linearCombination k τ))
  (hone : τ (𝟙 _) = 1)
  (hjoin : ∀ X Y : 𝒞, Function.Bijective (TensorProduct.lift (join (K := K) (X := X) (Y := Y))))

/-- The product of classes in coordinates. -/
def productIso (X Y : 𝒞) :
    (functor hfin).obj X ⊗ (functor hfin).obj Y ≅ (functor hfin).obj (X ⊗ Y) :=
  ((TensorProduct.congr (coordinates hfin X).symm (coordinates hfin Y).symm).trans
    ((LinearEquiv.ofBijective _ (hjoin X Y)).trans (coordinates hfin (X ⊗ Y)))).toFGModuleCatIso

include hunit hone in
/-- The scalars as the space of the unit in coordinates. -/
def unitIso : 𝟙_ (FGModuleCat.{w} k) ≅ (functor hfin).obj (𝟙_ 𝒞) :=
  ((unitEquiv hunit hone).symm.trans (coordinates hfin (𝟙_ 𝒞))).toFGModuleCatIso

/-- Products of classes make the functor monoidal. -/
def coreMonoidal : (functor hfin).CoreMonoidal where
  εIso := unitIso hfin hunit hone
  μIso := productIso hfin hjoin
  μIso_hom_natural_left {X Y} f X' := by
    refine FGModuleCat.hom_ext (TensorProduct.ext' fun (x : (functor hfin).obj X)
      (y : (functor hfin).obj X') => ?_)
    show coordinates hfin _ (join ((coordinates hfin Y).symm (coordinates hfin Y _)) _) =
      coordinates hfin _ (map _ ((coordinates hfin _).symm (coordinates hfin _ _)))
    simp only [LinearEquiv.symm_apply_apply, ← tensorHom_id]
    refine congrArg (coordinates hfin _) (Eq.symm ?_)
    exact (map_tensorHom_join f (𝟙 X') _ _).trans (by simp; rfl)
  μIso_hom_natural_right {X Y} X' f := by
    refine FGModuleCat.hom_ext (TensorProduct.ext' fun (x : (functor hfin).obj X')
      (y : (functor hfin).obj X) => ?_)
    show coordinates hfin _ (join _ ((coordinates hfin Y).symm (coordinates hfin Y _))) =
      coordinates hfin _ (map _ ((coordinates hfin _).symm (coordinates hfin _ _)))
    simp only [LinearEquiv.symm_apply_apply, ← id_tensorHom]
    refine congrArg (coordinates hfin _) (Eq.symm ?_)
    exact (map_tensorHom_join (𝟙 X') f _ _).trans (by simp; rfl)
  associativity X Y Z := by
    refine FGModuleCat.hom_ext (TensorProduct.ext_threefold fun (x : (functor hfin).obj X)
      (y : (functor hfin).obj Y) (z : (functor hfin).obj Z) => ?_)
    show coordinates hfin _ (map _ ((coordinates hfin _).symm (coordinates hfin _
      (join ((coordinates hfin _).symm (coordinates hfin _ _)) _)))) =
      coordinates hfin _ (join _ ((coordinates hfin _).symm (coordinates hfin _ _)))
    simp only [LinearEquiv.symm_apply_apply]
    exact congrArg (coordinates hfin _) (map_associator_join _ _ _)
  left_unitality X := by
    refine FGModuleCat.hom_ext (TensorProduct.ext' fun (c : k)
      (x : (functor hfin).obj X) => ?_)
    show c • x = coordinates hfin _ (map _ ((coordinates hfin _).symm (coordinates hfin _
      (join ((coordinates hfin _).symm (coordinates hfin _ ((unitEquiv hunit hone).symm c)))
        ((coordinates hfin _).symm x)))))
    simp only [LinearEquiv.symm_apply_apply, map_leftUnitor_join hunit hone,
      LinearEquiv.apply_symm_apply, _root_.map_smul]
    exact congrArg (c • ·) ((coordinates hfin X).apply_symm_apply x).symm
  right_unitality X := by
    refine FGModuleCat.hom_ext (TensorProduct.ext' fun (x : (functor hfin).obj X)
      (c : k) => ?_)
    show c • x = coordinates hfin _ (map _ ((coordinates hfin _).symm (coordinates hfin _
      (join ((coordinates hfin _).symm x)
        ((coordinates hfin _).symm (coordinates hfin _ ((unitEquiv hunit hone).symm c)))))))
    simp only [LinearEquiv.symm_apply_apply, map_rightUnitor_join hunit hone,
      LinearEquiv.apply_symm_apply, _root_.map_smul]
    exact congrArg (c • ·) ((coordinates hfin X).apply_symm_apply x).symm

/-- Products of classes commute along the braiding. -/
theorem functor_braided [BraidedCategory 𝒞] (X Y : 𝒞) :
    (productIso hfin hjoin X Y).hom ≫ (functor hfin).map (β_ X Y).hom =
      (β_ ((functor hfin).obj X) ((functor hfin).obj Y)).hom ≫
        (productIso hfin hjoin Y X).hom := by
  refine FGModuleCat.hom_ext (TensorProduct.ext' fun (x : (functor hfin).obj X)
    (y : (functor hfin).obj Y) => ?_)
  show coordinates hfin _ (map _ ((coordinates hfin _).symm (coordinates hfin _
    (join _ _)))) = coordinates hfin _ (join _ _)
  simp only [LinearEquiv.symm_apply_apply, LinearEquiv.coe_coe, map_braiding_join]

/-- The images of `1` under the morphisms from the unit span the space of an object. -/
theorem functor_span (X : 𝒞) :
    Submodule.span k (Set.range fun f : 𝟙_ 𝒞 ⟶ X =>
      ((unitIso hfin hunit hone).hom ≫ (functor hfin).map f) (1 : k)) = ⊤ := by
  have h : (⊤ : Submodule k (K.Space X)) ≤ (Submodule.span k (Set.range fun f : 𝟙_ 𝒞 ⟶ X =>
      ((unitIso hfin hunit hone).hom ≫ (functor hfin).map f) (1 : k))).comap
        (coordinates hfin X).toLinearMap := by
    rw [← span_classOf, Submodule.span_le]
    rintro _ ⟨f, rfl⟩
    refine Submodule.subset_span ⟨f, ?_⟩
    show coordinates hfin X (map f ((coordinates hfin _).symm (coordinates hfin _
      ((unitEquiv hunit hone).symm 1)))) = coordinates hfin X (K.classOf f)
    rw [LinearEquiv.symm_apply_apply, unitEquiv_symm_one, map_classOf, Category.id_comp]
  exact eq_top_iff.2 fun x _ => (coordinates hfin X).apply_symm_apply x ▸
    h (x := (coordinates hfin X).symm x) trivial

/-- The functor extends the value. -/
theorem functor_value (f : 𝟙_ 𝒞 ⟶ 𝟙_ 𝒞) :
    (unitIso hfin hunit hone).hom ≫ (functor hfin).map f ≫ (unitIso hfin hunit hone).inv =
      τ f • 𝟙 (𝟙_ (FGModuleCat.{w} k)) := by
  refine FGModuleCat.hom_ext (LinearMap.ext_ring ?_)
  show unitEquiv hunit hone ((coordinates hfin _).symm (coordinates hfin _ (map f
    ((coordinates hfin _).symm (coordinates hfin _ ((unitEquiv hunit hone).symm 1)))))) = τ f • 1
  rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply, unitEquiv_symm_one, map_classOf,
    Category.id_comp, unitEquiv_classOf, smul_eq_mul, mul_one]

end Functor

end FillingKernel

end Canon

end
