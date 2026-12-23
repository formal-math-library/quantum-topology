import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Tactic.CategoryTheory.Monoidal.PureCoherence
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Vector spaces in a linear tensor category

Let `C` be a monoidal category that is linear over a field and has finite direct sums. A
finite-dimensional vector space gives the sum of copies of the unit object, one for each vector of a
basis. Vectors are maps from the unit object to this sum. This is a linear functor that respects
tensor products.

## Main results

* `ComplementaryLemmas.UnitCopies.functor`: the functor.
* `ComplementaryLemmas.UnitCopies.monoidal_functor`: it respects tensor products.
* `ComplementaryLemmas.UnitCopies.braided_functor`: it respects the exchange of factors.
* `ComplementaryLemmas.UnitCopies.faithful_functor`: it is faithful if the unit object is not zero.
-/

open CategoryTheory Limits MonoidalCategory
open scoped TensorProduct

universe w v u

noncomputable section

namespace ComplementaryLemmas.UnitCopies

section Object

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]
  [HasFiniteBiproducts C] [MonoidalCategory C] (V : Type w) [AddCommGroup V] [Module k V]
  [Module.Finite k V]

/-- The sum of `dim V` copies of the unit object. -/
def copies : C := ⨁ fun _ : Fin (Module.finrank k V) => 𝟙_ C

/-- A vector of `V` as a map from the unit object to the sum of copies. -/
def vec : V →ₗ[k] (𝟙_ C ⟶ copies k C V) :=
  (Module.finBasis k V).constr k fun i => biproduct.ι (fun _ => 𝟙_ C) i

/-- The coordinates of the sum of copies. -/
def coord (i : Fin (Module.finrank k V)) : copies k C V ⟶ 𝟙_ C :=
  biproduct.π (fun _ => 𝟙_ C) i

variable {k C V}

/-- The vectors of the basis are the inclusions of the copies. -/
theorem vec_basis (i : Fin (Module.finrank k V)) :
    vec k C V (Module.finBasis k V i) = biproduct.ι (fun _ => 𝟙_ C) i :=
  Module.Basis.constr_basis _ _ _ _

/-- The coordinates of a vector. -/
@[reassoc]
theorem vec_coord (v : V) (i : Fin (Module.finrank k V)) :
    vec k C V v ≫ coord k C V i = (Module.finBasis k V).repr v i • 𝟙 _ := by
  have hι (j : Fin (Module.finrank k V)) :
      vec k C V (Module.finBasis k V j) ≫ coord k C V i = if j = i then 𝟙 _ else 0 := by
    rw [vec_basis]
    obtain rfl | hij := eq_or_ne j i
    · rw [if_pos rfl]
      exact biproduct.ι_π_self _ _
    · rw [if_neg hij]
      exact biproduct.ι_π_ne _ hij
  have h : Linear.rightComp k _ (coord k C V i) ∘ₗ vec k C V =
      ((Module.finBasis k V).coord i).smulRight (𝟙 (𝟙_ C)) :=
    (Module.finBasis k V).ext fun j => (hι j).trans (by simp [Finsupp.single_apply, ite_smul])
  exact LinearMap.congr_fun h v

variable (k C V) in
/-- The sum of copies is the sum of the lines of the vectors of a basis. -/
theorem sum_coord_vec : ∑ i, coord k C V i ≫ vec k C V (Module.finBasis k V i) = 𝟙 _ := by
  simp_rw [vec_basis]
  exact biproduct.total

/-- Different vectors are different maps if the unit object is not zero. -/
theorem vec_injective (h : 𝟙 (𝟙_ C) ≠ 0) : Function.Injective (vec k C V) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv => (Module.finBasis k V).ext_elem fun i => ?_
  have hi := vec_coord (C := C) v i
  rw [hv, zero_comp] at hi
  simpa using (smul_eq_zero.1 hi.symm).resolve_right h

/-- A map out of the sum of copies is determined by its values on vectors. -/
theorem hom_ext {Y : C} {f g : copies k C V ⟶ Y} (h : ∀ v, vec k C V v ≫ f = vec k C V v ≫ g) :
    f = g := by
  rw [← Category.id_comp f, ← Category.id_comp g, ← sum_coord_vec k C V, Preadditive.sum_comp,
    Preadditive.sum_comp]
  simp_rw [Category.assoc, h]

variable {Y : C}

/-- The map out of the sum of copies that a linear map on `V` gives. -/
def desc (φ : V →ₗ[k] (𝟙_ C ⟶ Y)) : copies k C V ⟶ Y :=
  ∑ i, coord k C V i ≫ φ (Module.finBasis k V i)

/-- The map that a linear map gives has its values on vectors. -/
@[reassoc (attr := simp)]
theorem vec_desc (φ : V →ₗ[k] (𝟙_ C ⟶ Y)) (v : V) : vec k C V v ≫ desc φ = φ v := by
  rw [desc, Preadditive.comp_sum]
  simp_rw [vec_coord_assoc, Linear.smul_comp, Category.id_comp, ← map_smul]
  rw [← map_sum, (Module.finBasis k V).sum_repr]

variable {W : Type w} [AddCommGroup W] [Module k W] [Module.Finite k W]

variable (C) in
/-- The map of the sums of copies that a linear map gives. -/
def map (a : V →ₗ[k] W) : copies k C V ⟶ copies k C W :=
  desc (vec k C W ∘ₗ a)

/-- The map of the sums of copies sends a vector to its image. -/
@[reassoc (attr := simp)]
theorem vec_map (a : V →ₗ[k] W) (v : V) : vec k C V v ≫ map C a = vec k C W (a v) :=
  vec_desc _ _

/-- The identity gives the identity. -/
theorem map_id : map C (LinearMap.id : V →ₗ[k] V) = 𝟙 _ :=
  hom_ext fun v => by rw [vec_map, LinearMap.id_apply, Category.comp_id]

/-- A composite gives the composite. -/
theorem map_comp {U : Type w} [AddCommGroup U] [Module k U] [Module.Finite k U] (a : U →ₗ[k] V)
    (b : V →ₗ[k] W) : map C (b ∘ₗ a) = map C a ≫ map C b :=
  hom_ext fun u => by rw [vec_map, vec_map_assoc, vec_map, LinearMap.comp_apply]

end Object

section Tensor

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [HasFiniteBiproducts C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  {V W : Type w} [AddCommGroup V] [Module k V] [Module.Finite k V] [AddCommGroup W] [Module k W]
  [Module.Finite k W]

variable (k C V W) in
/-- The tensor product of two vectors, as a map from the unit object. -/
def pair : V →ₗ[k] W →ₗ[k] (𝟙_ C ⟶ copies k C V ⊗ copies k C W) :=
  LinearMap.mk₂ k (fun v w => (λ_ (𝟙_ C)).inv ≫ (vec k C V v ⊗ₘ vec k C W w))
    (fun v v' w => by rw [map_add, MonoidalPreadditive.add_tensor, Preadditive.comp_add])
    (fun a v w => by
      rw [map_smul, tensorHom_def, MonoidalLinear.smul_whiskerRight, Linear.smul_comp,
        Linear.comp_smul, ← tensorHom_def])
    (fun v w w' => by rw [map_add, MonoidalPreadditive.tensor_add, Preadditive.comp_add])
    (fun a v w => by
      rw [map_smul, tensorHom_def, MonoidalLinear.whiskerLeft_smul, Linear.comp_smul,
        Linear.comp_smul, ← tensorHom_def])

variable (k C V W) in
/-- The comparison map from the sum of copies of a tensor product to the tensor product of the
sums. -/
def split : copies k C (V ⊗[k] W) ⟶ copies k C V ⊗ copies k C W :=
  desc (TensorProduct.lift (pair k C V W))

/-- The comparison map on a product of vectors. -/
@[reassoc (attr := simp)]
theorem vec_split (v : V) (w : W) : vec k C (V ⊗[k] W) (v ⊗ₜ w) ≫ split k C V W =
    (λ_ (𝟙_ C)).inv ≫ (vec k C V v ⊗ₘ vec k C W w) := by
  rw [split, vec_desc, TensorProduct.lift.tmul]
  rfl

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- Maps out of the sum of copies of a tensor product are determined on products of vectors. -/
theorem tensor_hom_ext {Y : C} {f g : copies k C (V ⊗[k] W) ⟶ Y}
    (h : ∀ v w, vec k C (V ⊗[k] W) (v ⊗ₜ w) ≫ f = vec k C (V ⊗[k] W) (v ⊗ₜ w) ≫ g) : f = g := by
  refine hom_ext fun t => ?_
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul v w => exact h v w
  | add s t hs ht => rw [map_add, Preadditive.add_comp, Preadditive.add_comp, hs, ht]

/-- The sum of copies of a tensor product is the tensor product of the sums. -/
instance isIso_split : IsIso (split k C V W) := by
  let b := Module.finBasis k V
  let c := Module.finBasis k W
  let g : copies k C V ⊗ copies k C W ⟶ copies k C (V ⊗[k] W) :=
    ∑ i, ∑ j, (coord k C V i ⊗ₘ coord k C W j) ≫ (λ_ (𝟙_ C)).hom ≫ vec k C _ (b i ⊗ₜ c j)
  refine ⟨g, tensor_hom_ext fun v w => ?_, ?_⟩
  · have h i j : (vec k C V v ⊗ₘ vec k C W w) ≫ (coord k C V i ⊗ₘ coord k C W j) =
        (b.repr v i * c.repr w j) • 𝟙 _ := by
      rw [tensorHom_comp_tensorHom, vec_coord, vec_coord, tensorHom_def,
        MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul, id_whiskerRight,
        whiskerLeft_id, Linear.smul_comp, Category.id_comp, smul_smul]
    simp only [vec_split_assoc, g, Preadditive.comp_sum, reassoc_of% h, Linear.smul_comp,
      Category.id_comp, Linear.comp_smul, Iso.inv_hom_id_assoc, Category.comp_id, ← map_smul,
      ← map_sum]
    congr 1
    conv_rhs => rw [← b.sum_repr v, ← c.sum_repr w, TensorProduct.sum_tmul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [TensorProduct.tmul_sum]
    exact Finset.sum_congr rfl fun j _ => (TensorProduct.smul_tmul_smul _ _ _ _).symm
  · simp only [g, Preadditive.sum_comp, Category.assoc, vec_split, Iso.hom_inv_id_assoc,
      tensorHom_comp_tensorHom, ← tensor_sum, ← sum_tensor]
    rw [sum_coord_vec, sum_coord_vec, id_tensorHom_id]

end Tensor

section Structure

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [HasFiniteBiproducts C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  {U V W : Type w} [AddCommGroup U] [Module k U] [Module.Finite k U] [AddCommGroup V] [Module k V]
  [Module.Finite k V] [AddCommGroup W] [Module k W] [Module.Finite k W]

/-- The comparison map is natural in the first factor. -/
theorem split_natural_left (a : U →ₗ[k] V) :
    split k C U W ≫ map C a ▷ copies k C W = map C (a.rTensor W) ≫ split k C V W :=
  tensor_hom_ext fun u w => by
    rw [vec_split_assoc, ← tensorHom_id, tensorHom_comp_tensorHom, vec_map, Category.comp_id,
      vec_map_assoc, LinearMap.rTensor_tmul, vec_split]

/-- The comparison map is natural in the second factor. -/
theorem split_natural_right (a : V →ₗ[k] W) :
    split k C U V ≫ copies k C U ◁ map C a = map C (a.lTensor U) ≫ split k C U W :=
  tensor_hom_ext fun u v => by
    rw [vec_split_assoc, ← id_tensorHom, tensorHom_comp_tensorHom, vec_map, Category.comp_id,
      vec_map_assoc, LinearMap.lTensor_tmul, vec_split]

variable (U V W) in
/-- The comparison map respects the two ways to multiply three factors. -/
theorem split_assoc : split k C (U ⊗[k] V) W ≫ split k C U V ▷ copies k C W ≫ (α_ _ _ _).hom =
    map C (TensorProduct.assoc k U V W).toLinearMap ≫ split k C U (V ⊗[k] W) ≫
      copies k C U ◁ split k C V W := by
  refine tensor_hom_ext fun t w => ?_
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add s t hs ht => rw [TensorProduct.add_tmul, map_add, Preadditive.add_comp, hs, ht,
      Preadditive.add_comp]
  | tmul u v =>
    rw [vec_split_assoc, ← tensorHom_id, tensorHom_comp_tensorHom_assoc, vec_split,
      Category.comp_id, vec_map_assoc, LinearEquiv.coe_toLinearMap, TensorProduct.assoc_tmul,
      vec_split_assoc, ← id_tensorHom, tensorHom_comp_tensorHom, vec_split, Category.comp_id]
    monoidal

variable (k C) in
/-- The sum of one copy is the unit object. -/
def toUnit : copies k C k ⟶ 𝟙_ C :=
  desc (LinearMap.toSpanSingleton k _ (𝟙 (𝟙_ C)))

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- A scalar as a vector is the scalar on the unit object. -/
@[reassoc (attr := simp)]
theorem vec_toUnit (r : k) : vec k C k r ≫ toUnit k C = r • 𝟙 _ :=
  vec_desc _ _

/-- One copy of the unit object is the unit object. -/
instance isIso_toUnit : IsIso (toUnit k C) :=
  ⟨vec k C k 1, hom_ext fun r => by
    rw [vec_toUnit_assoc, Linear.smul_comp, Category.id_comp, Category.comp_id, ← map_smul,
      smul_eq_mul, mul_one], by rw [vec_toUnit, one_smul]⟩

variable (C V) in
/-- The comparison map with the unit object as first factor. -/
theorem split_toUnit_left : (λ_ (copies k C V)).inv =
    map C (TensorProduct.lid k V).symm.toLinearMap ≫ split k C k V ≫ toUnit k C ▷ copies k C V :=
  hom_ext fun v => by
    rw [vec_map_assoc, LinearEquiv.coe_toLinearMap, TensorProduct.lid_symm_apply, vec_split_assoc,
      ← tensorHom_id, tensorHom_comp_tensorHom, vec_toUnit, one_smul, Category.comp_id]
    simp

variable (C V) in
/-- The comparison map with the unit object as second factor. -/
theorem split_toUnit_right : (ρ_ (copies k C V)).inv =
    map C (TensorProduct.rid k V).symm.toLinearMap ≫ split k C V k ≫ copies k C V ◁ toUnit k C :=
  hom_ext fun v => by
    rw [vec_map_assoc, LinearEquiv.coe_toLinearMap, TensorProduct.rid_symm_apply, vec_split_assoc,
      ← id_tensorHom, tensorHom_comp_tensorHom, vec_toUnit, one_smul, Category.comp_id]
    monoidal

variable (V W) in
/-- The comparison map respects the exchange of factors. -/
theorem split_braiding [BraidedCategory C] :
    split k C V W ≫ (β_ (copies k C V) (copies k C W)).hom =
      map C (TensorProduct.comm k V W).toLinearMap ≫ split k C W V :=
  tensor_hom_ext fun v w => by
    rw [vec_split_assoc, BraidedCategory.braiding_naturality, vec_map_assoc,
      LinearEquiv.coe_toLinearMap, TensorProduct.comm_tmul, vec_split]
    simp [unitors_inv_equal]

end Structure

section Functor

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]
  [HasFiniteBiproducts C] [MonoidalCategory C]

/-- The sum of `dim V` copies of the unit object, as a functor of the space `V`. -/
def functor : FGModuleCat.{w} k ⥤ C where
  obj V := copies k C V
  map a := map C a.hom.hom
  map_id _ := map_id
  map_comp a b := map_comp a.hom.hom b.hom.hom

variable {k C}

/-- The functor is additive. -/
instance additive_functor : (functor k C).Additive where
  map_add {V W a b} := hom_ext (V := V) fun v => by
    refine (vec_map _ v).trans (Eq.trans ?_ (Preadditive.comp_add _ _ _ _ _ _).symm)
    exact (map_add (vec k C W) _ _).trans (congrArg₂ (· + ·) (vec_map _ v).symm (vec_map _ v).symm)

/-- The functor is linear. -/
instance linear_functor : (functor k C).Linear k where
  map_smul {V W} a r := hom_ext (V := V) fun v => by
    refine (vec_map _ v).trans (Eq.trans ?_ (Linear.comp_smul _ _ _ _ _ _).symm)
    exact (map_smul (vec k C W) _ _).trans (congrArg (r • ·) (vec_map _ v).symm)

/-- The functor is faithful if the unit object is not zero. -/
theorem faithful_functor (h : 𝟙 (𝟙_ C) ≠ 0) : (functor k C).Faithful where
  map_injective {V W a b} hab := by
    ext v
    refine vec_injective (k := k) (V := W) h ?_
    exact (vec_map a.hom.hom v).symm.trans ((congrArg (vec k C V v ≫ ·) hab).trans
      (vec_map b.hom.hom v))

variable [MonoidalPreadditive C] [MonoidalLinear k C]

/-- The sum of copies of the unit object respects tensor products. -/
instance monoidal_functor : (functor k C).Monoidal :=
  let : (functor k C).OplaxMonoidal :=
    { η := toUnit k C
      δ V W := split k C V W
      δ_natural_left a _ := split_natural_left a.hom.hom
      δ_natural_right _ a := split_natural_right a.hom.hom
      oplax_associativity U V W := split_assoc U V W
      oplax_left_unitality V := split_toUnit_left C V
      oplax_right_unitality V := split_toUnit_right C V }
  have : IsIso (Functor.OplaxMonoidal.η (functor k C)) := isIso_toUnit
  have (V W : FGModuleCat.{w} k) : IsIso (Functor.OplaxMonoidal.δ (functor k C) V W) := isIso_split
  .ofOplaxMonoidal _

/-- The sum of copies of the unit object respects the exchange of factors. -/
instance braided_functor [BraidedCategory C] : (functor k C).Braided where
  braided V W := by
    rw [← cancel_epi (Functor.OplaxMonoidal.δ (functor k C) V W), Functor.Monoidal.δ_μ_assoc]
    have h : Functor.OplaxMonoidal.δ (functor k C) V W ≫ (β_ _ _).hom =
        (functor k C).map (β_ V W).hom ≫ Functor.OplaxMonoidal.δ (functor k C) W V :=
      split_braiding V W
    rw [reassoc_of% h, Functor.Monoidal.δ_μ, Category.comp_id]

end Functor

end ComplementaryLemmas.UnitCopies
