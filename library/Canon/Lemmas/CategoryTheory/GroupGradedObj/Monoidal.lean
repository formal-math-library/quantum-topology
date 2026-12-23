import Canon.Lemmas.CategoryTheory.GroupGradedObj.Basic
import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.CategoryTheory.Monoidal.Transport
import Mathlib.Tactic.Group

/-!
# The tensor product of objects graded by a finite group

For a monoidal preadditive category `V` and a finite group `G`, the graded objects of
`Canon.Lemmas.CategoryTheory.GroupGradedObj.Basic` form a monoidal category: `X ⊗ Y` is the tensor product of
`V` with the projections `p_n = ∑_{i j = n} p_i ⊗ p_j` (the part of degree `n` is the sum of the
`X_i ⊗ Y_j` with `i j = n`), and the unit is the unit of `V` in degree `1`. The constraints are
those of `V`, and the forgetful functor to `V` is faithful and strict, which proves the axioms.
-/

universe w v u

namespace CategoryTheory

open MonoidalCategory MonoidalPreadditive Limits

namespace GroupGradedObj

variable {G : Type w} [Group G] [Fintype G] [DecidableEq G] {V : Type u} [Category.{v} V]
  [Preadditive V] [MonoidalCategory V] [MonoidalPreadditive V]

/-- The projection of degree `n` of a tensor product: the sum of the `p_i ⊗ p_j` with
`i j = n`. -/
def tensorProj (X Y : GroupGradedObj G V) (n : G) : X.obj ⊗ Y.obj ⟶ X.obj ⊗ Y.obj :=
  ∑ i, X.proj i ⊗ₘ Y.proj (i⁻¹ * n)

/-- The projections of a tensor product are orthogonal idempotents. -/
theorem tensorProj_comp (X Y : GroupGradedObj G V) (n m : G) :
    tensorProj X Y n ≫ tensorProj X Y m = if n = m then tensorProj X Y n else 0 := by
  unfold tensorProj
  rw [Preadditive.sum_comp]
  by_cases hnm : n = m
  · subst hnm
    rw [if_pos rfl]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Preadditive.comp_sum, Finset.sum_eq_single i]
    · rw [tensorHom_comp_tensorHom, X.proj_comp_self, Y.proj_comp_self]
    · intro j _ hji
      rw [tensorHom_comp_tensorHom, X.proj_comp_of_ne (Ne.symm hji), zero_tensor]
    · intro h
      exact absurd (Finset.mem_univ i) h
  · rw [if_neg hnm]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Preadditive.comp_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [tensorHom_comp_tensorHom]
    by_cases hij : i = j
    · subst hij
      rw [Y.proj_comp_of_ne fun h => hnm (mul_left_cancel h), tensor_zero]
    · rw [X.proj_comp_of_ne hij, zero_tensor]

/-- The projections of a tensor product sum to the identity. -/
theorem sum_tensorProj (X Y : GroupGradedObj G V) :
    ∑ n, tensorProj X Y n = 𝟙 (X.obj ⊗ Y.obj) := by
  unfold tensorProj
  rw [Finset.sum_comm]
  have h : ∀ i : G, ∑ n, X.proj i ⊗ₘ Y.proj (i⁻¹ * n) = X.proj i ⊗ₘ 𝟙 Y.obj := fun i => by
    rw [← tensor_sum, Fintype.sum_equiv (Equiv.mulLeft i⁻¹) (fun n => Y.proj (i⁻¹ * n)) Y.proj
      fun _ => rfl, Y.sum_proj]
  rw [Finset.sum_congr rfl fun i _ => h i, ← sum_tensor, X.sum_proj, tensorHom_id,
    id_whiskerRight]

/-- If `X` lies in degree `g`, the projections of `X ⊗ Y` are those of `Y`, shifted by `g`. -/
theorem tensorProj_of_left {X : GroupGradedObj G V} {g : G} (hX : X.proj g = 𝟙 X.obj)
    (Y : GroupGradedObj G V) (n : G) : tensorProj X Y n = X.obj ◁ Y.proj (g⁻¹ * n) := by
  unfold tensorProj
  rw [Finset.sum_eq_single g]
  · rw [hX, id_tensorHom]
  · intro i _ hig
    rw [proj_eq_zero_of_ne hX hig, zero_tensor]
  · intro h
    exact absurd (Finset.mem_univ g) h

/-- If `Y` lies in degree `g`, the projections of `X ⊗ Y` are those of `X`, shifted by `g`. -/
theorem tensorProj_of_right (X : GroupGradedObj G V) {Y : GroupGradedObj G V} {g : G}
    (hY : Y.proj g = 𝟙 Y.obj) (n : G) : tensorProj X Y n = X.proj (n * g⁻¹) ▷ Y.obj := by
  unfold tensorProj
  rw [Finset.sum_eq_single (n * g⁻¹)]
  · rw [show (n * g⁻¹)⁻¹ * n = g by group, hY, tensorHom_id]
  · intro i _ hi
    rw [proj_eq_zero_of_ne hY fun h => hi (by rw [← h]; group), tensor_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The tensor product of two graded objects. -/
abbrev tensorObj (X Y : GroupGradedObj G V) : GroupGradedObj G V where
  obj := X.obj ⊗ Y.obj
  proj := tensorProj X Y
  proj_comp := tensorProj_comp X Y
  sum_proj := sum_tensorProj X Y

omit [MonoidalPreadditive V] in
/-- Tensoring on the left with an object commutes with the projections. -/
theorem tensorProj_comp_whiskerLeft (X : GroupGradedObj G V) {Y Y' : GroupGradedObj G V}
    (f : Y ⟶ Y') (n : G) :
    tensorProj X Y n ≫ X.obj ◁ f.val = X.obj ◁ f.val ≫ tensorProj X Y' n := by
  unfold tensorProj
  rw [Preadditive.sum_comp, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, Category.comp_id,
    Category.id_comp, f.comm]

omit [MonoidalPreadditive V] in
/-- Tensoring on the right with an object commutes with the projections. -/
theorem tensorProj_comp_whiskerRight {X X' : GroupGradedObj G V} (f : X ⟶ X')
    (Y : GroupGradedObj G V) (n : G) :
    tensorProj X Y n ≫ f.val ▷ Y.obj = f.val ▷ Y.obj ≫ tensorProj X' Y n := by
  unfold tensorProj
  rw [Preadditive.sum_comp, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← tensorHom_id, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, Category.comp_id,
    Category.id_comp, f.comm]

/-- The associator of `V` commutes with the projections of the iterated tensor products. -/
theorem tensorProj_comp_associator (X Y Z : GroupGradedObj G V) (n : G) :
    tensorProj (tensorObj X Y) Z n ≫ (α_ X.obj Y.obj Z.obj).hom =
      (α_ X.obj Y.obj Z.obj).hom ≫ tensorProj X (tensorObj Y Z) n := by
  unfold tensorProj
  simp only [tensorProj, sum_tensor, tensor_sum, Preadditive.sum_comp, Preadditive.comp_sum,
    associator_naturality]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Fintype.sum_equiv (Equiv.mulLeft i⁻¹) _ _ fun a => ?_
  rw [Equiv.coe_mulLeft, show (i⁻¹ * a)⁻¹ * (i⁻¹ * n) = a⁻¹ * n by group]

/-- The left unitor of `V` commutes with the projections. -/
theorem tensorProj_comp_leftUnitor (X : GroupGradedObj G V) (n : G) :
    tensorProj (single 1 (𝟙_ V)) X n ≫ (λ_ X.obj).hom = (λ_ X.obj).hom ≫ X.proj n := by
  rw [tensorProj_of_left (single_proj_self 1 (𝟙_ V)) X n, inv_one, one_mul]
  exact leftUnitor_naturality (X.proj n)

/-- The right unitor of `V` commutes with the projections. -/
theorem tensorProj_comp_rightUnitor (X : GroupGradedObj G V) (n : G) :
    tensorProj X (single 1 (𝟙_ V)) n ≫ (ρ_ X.obj).hom = (ρ_ X.obj).hom ≫ X.proj n := by
  rw [tensorProj_of_right X (single_proj_self 1 (𝟙_ V)) n, inv_one, mul_one]
  exact rightUnitor_naturality (X.proj n)

instance : MonoidalCategoryStruct (GroupGradedObj G V) where
  tensorObj := tensorObj
  whiskerLeft X _ _ f := homMk (X.obj ◁ f.val) (tensorProj_comp_whiskerLeft X f)
  whiskerRight f Y := homMk (f.val ▷ Y.obj) (tensorProj_comp_whiskerRight f Y)
  tensorUnit := single 1 (𝟙_ V)
  associator X Y Z := isoMk (α_ X.obj Y.obj Z.obj) (tensorProj_comp_associator X Y Z)
  leftUnitor X := isoMk (λ_ X.obj) (tensorProj_comp_leftUnitor X)
  rightUnitor X := isoMk (ρ_ X.obj) (tensorProj_comp_rightUnitor X)

@[simp]
theorem tensor_obj (X Y : GroupGradedObj G V) : (X ⊗ Y).obj = X.obj ⊗ Y.obj := rfl

@[simp]
theorem tensorUnit_obj : (𝟙_ (GroupGradedObj G V)).obj = 𝟙_ V := rfl

@[simp]
theorem whiskerLeft_val (X : GroupGradedObj G V) {Y Y' : GroupGradedObj G V} (f : Y ⟶ Y') :
    (X ◁ f).val = X.obj ◁ f.val := rfl

@[simp]
theorem whiskerRight_val {X X' : GroupGradedObj G V} (f : X ⟶ X') (Y : GroupGradedObj G V) :
    (f ▷ Y).val = f.val ▷ Y.obj := rfl

@[simp]
theorem tensorHom_val {X X' Y Y' : GroupGradedObj G V} (f : X ⟶ X') (g : Y ⟶ Y') :
    (f ⊗ₘ g).val = f.val ⊗ₘ g.val :=
  (tensorHom_def f.val g.val).symm

@[simp]
theorem associator_hom_val (X Y Z : GroupGradedObj G V) :
    (α_ X Y Z).hom.val = (α_ X.obj Y.obj Z.obj).hom := rfl

@[simp]
theorem leftUnitor_hom_val (X : GroupGradedObj G V) : (λ_ X).hom.val = (λ_ X.obj).hom := rfl

@[simp]
theorem rightUnitor_hom_val (X : GroupGradedObj G V) : (ρ_ X).hom.val = (ρ_ X.obj).hom := rfl

instance : MonoidalCategory (GroupGradedObj G V) :=
  Monoidal.induced (forget G V)
    { μIso := fun _ _ => Iso.refl _
      εIso := Iso.refl _
      whiskerLeft_eq := fun X _ _ f => by
        dsimp only [forget_obj, forget_map, whiskerLeft_val, tensor_obj, Iso.refl_hom,
          Iso.refl_inv]
        rw [Category.comp_id, Category.id_comp]
      whiskerRight_eq := fun f Y => by
        dsimp only [forget_obj, forget_map, whiskerRight_val, tensor_obj, Iso.refl_hom,
          Iso.refl_inv]
        rw [Category.comp_id, Category.id_comp]
      tensorHom_eq := fun f g => by
        dsimp only [forget_obj, forget_map, tensor_obj, Iso.refl_hom, Iso.refl_inv]
        rw [Category.comp_id, Category.id_comp, tensorHom_val]
      associator_eq := fun X Y Z => by
        dsimp only [forget_obj, forget_map, associator_hom_val, tensor_obj, Iso.trans_hom,
          Iso.symm_hom, Iso.refl_hom, Iso.refl_inv]
        simp only [tensorIso_hom, Iso.symm_hom, Iso.refl_hom, Iso.refl_inv, tensorHom_id,
          id_whiskerRight, Category.comp_id, Category.id_comp]
      leftUnitor_eq := fun X => by
        dsimp only [forget_obj, forget_map, leftUnitor_hom_val, tensor_obj, tensorUnit_obj,
          Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, Iso.refl_inv]
        simp only [tensorIso_hom, Iso.symm_hom, Iso.refl_hom, Iso.refl_inv, tensorHom_id,
          id_whiskerRight, Category.id_comp]
      rightUnitor_eq := fun X => by
        dsimp only [forget_obj, forget_map, rightUnitor_hom_val, tensor_obj, tensorUnit_obj,
          Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, Iso.refl_inv]
        simp only [tensorIso_hom, Iso.symm_hom, Iso.refl_hom, Iso.refl_inv, tensorHom_id,
          id_whiskerRight, Category.id_comp] }

instance : MonoidalPreadditive (GroupGradedObj G V) where
  whiskerLeft_zero := hom_ext (MonoidalPreadditive.whiskerLeft_zero)
  zero_whiskerRight := hom_ext (MonoidalPreadditive.zero_whiskerRight)
  whiskerLeft_add _ _ := hom_ext (MonoidalPreadditive.whiskerLeft_add _ _)
  add_whiskerRight _ _ := hom_ext (MonoidalPreadditive.add_whiskerRight _ _)

end GroupGradedObj

end CategoryTheory
