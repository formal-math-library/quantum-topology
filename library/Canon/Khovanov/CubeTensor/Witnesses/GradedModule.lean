/-
The tensor product of graded modules over `ℤ[c]`.
-/
import Canon.Topology.Knot.Khovanov.Complex
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.CategoryTheory.Monoidal.Transport
import Mathlib.CategoryTheory.Monoidal.Preadditive

/-!
# The tensor product of graded modules over `ℤ[c]`

The graded modules over the ring `ℤ[c]`, in which `c` has degree two, with the homomorphisms that
preserve the degree, form a monoidal preadditive category: the category over which Khovanov
multiplies cubes.  The tensor product of two graded modules is their tensor product over `ℤ[c]`;
its part of degree `n` is spanned by the tensors `x ⊗ y` of homogeneous elements whose degrees add
up to `n`.  The unit is `ℤ[c]` itself.  The tensor product is the direct sum of these parts: the
part of degree `n` of `x ⊗ y` is the sum of the tensors of the components of `x` and of `y` whose
degrees add up to `n`, which is well defined over `ℤ[c]` because the action of `ℤ[c]` is graded.

## Main results

* `Khovanov.GradedModule.tensorGrading`: the grading of the tensor product over `ℤ[c]`.
* `Khovanov.GradedModule.isInternal_tensorGrading`: the tensor product is the direct sum of its
  parts.
* `Khovanov.GradedModule.monoidalCategory`, `Khovanov.GradedModule.monoidalPreadditive`: the
  monoidal preadditive structure, which the functor that forgets the grading carries to the
  tensor product of modules over `ℤ[c]`.
-/

noncomputable section

open CategoryTheory MonoidalCategory
open scoped TensorProduct DirectSum

namespace Khovanov

namespace GradedModule

variable (M N P : GradedModule.{0})

/-- The part of degree `n` of the tensor product over `ℤ[c]` of two graded modules: the span of
the tensors `x ⊗ y` with `x` of degree `i`, `y` of degree `j` and `i + j = n`. -/
def tensorGrading (n : ℤ) : Submodule ℤ (M.carrier ⊗[GroundRing] N.carrier) :=
  Submodule.span ℤ {z | ∃ (i j : ℤ) (x : M.carrier) (y : N.carrier),
    x ∈ M.grading i ∧ y ∈ N.grading j ∧ i + j = n ∧ z = x ⊗ₜ[GroundRing] y}

variable {M N} in
/-- The tensor of an element of degree `i` and an element of degree `j` has degree `i + j`. -/
theorem tmul_mem_tensorGrading {i j : ℤ} {x : M.carrier} {y : N.carrier} (hx : x ∈ M.grading i)
    (hy : y ∈ N.grading j) : x ⊗ₜ[GroundRing] y ∈ tensorGrading M N (i + j) :=
  Submodule.subset_span ⟨i, j, x, y, hx, hy, rfl, rfl⟩

/-- The component of degree `k` of an element of a graded module, as an additive map. -/
def proj (k : ℤ) : M.carrier →+ M.carrier :=
  letI := M.isInternal.chooseDecomposition
  { toFun := fun x => (DirectSum.decompose M.grading x k : M.carrier)
    map_zero' := by simp
    map_add' := fun x y => by simp }

variable {M} in
/-- The component of degree `k` of an element of degree `i` is the element itself when `i = k`
and zero otherwise. -/
theorem proj_of_mem {i : ℤ} {x : M.carrier} (hx : x ∈ M.grading i) (k : ℤ) :
    M.proj k x = if i = k then x else 0 := by
  let := M.isInternal.chooseDecomposition
  change (DirectSum.decompose M.grading x k : M.carrier) = _
  split_ifs with h
  · subst h
    exact DirectSum.decompose_of_mem_same M.grading hx
  · exact DirectSum.decompose_of_mem_ne M.grading hx h

/-- The tensor `x ⊗ y` as a map that is additive in `x` and in `y`. -/
def tmulAddHom : M.carrier →+ N.carrier →+ M.carrier ⊗[GroundRing] N.carrier :=
  AddMonoidHom.mk' (fun x => AddMonoidHom.mk' (fun y => x ⊗ₜ[GroundRing] y)
    (fun y y' => TensorProduct.tmul_add x y y'))
    (fun x x' => AddMonoidHom.ext fun y => TensorProduct.add_tmul x x' y)

/-- The part of degree `n` of `x ⊗ y`, as a map that is additive in `x` and in `y`: the sum of
the tensors of the components of `x` and `y` whose degrees add up to `n`. -/
def projTensorAux (n : ℤ) : M.carrier →+ N.carrier →+ M.carrier ⊗[GroundRing] N.carrier :=
  letI := M.isInternal.chooseDecomposition
  (DirectSum.toAddMonoid fun i : ℤ =>
      ((AddMonoidHom.compHom' (N.proj (n - i))).comp (tmulAddHom M N)).comp
        (M.grading i).subtype.toAddMonoidHom).comp
    (DirectSum.decomposeAddEquiv M.grading).toAddMonoidHom

variable {M} in
/-- For `x` of degree `i`, the part of degree `n` of `x ⊗ y` is the tensor of `x` and the
component of degree `n - i` of `y`. -/
theorem projTensorAux_of_mem (n : ℤ) {i : ℤ} {x : M.carrier} (hx : x ∈ M.grading i)
    (y : N.carrier) : projTensorAux M N n x y = x ⊗ₜ[GroundRing] N.proj (n - i) y := by
  let := M.isInternal.chooseDecomposition
  change (DirectSum.toAddMonoid _ (DirectSum.decompose M.grading x) :
    N.carrier →+ M.carrier ⊗[GroundRing] N.carrier) y = _
  rw [DirectSum.decompose_of_mem M.grading hx, DirectSum.toAddMonoid_of]
  rfl

/-- The part of degree `n` of `x ⊗ y` is balanced over `ℤ[c]`: it takes the same value on
`(r • x, y)` and on `(x, r • y)`, because the action of `ℤ[c]` is graded. -/
theorem projTensorAux_smul (n : ℤ) (r : GroundRing) (x : M.carrier) (y : N.carrier) :
    projTensorAux M N n (r • x) y = projTensorAux M N n x (r • y) := by
  let := M.isInternal.chooseDecomposition
  let := N.isInternal.chooseDecomposition
  induction r using DirectSum.Decomposition.inductionOn GroundRing.grading generalizing x y with
  | zero => simp
  | add r r' hr hr' => rw [add_smul, add_smul, map_add, map_add, AddMonoidHom.add_apply, hr, hr']
  | @homogeneous k r =>
    induction x using DirectSum.Decomposition.inductionOn M.grading generalizing y with
    | zero => simp
    | add x x' hx hx' =>
      rw [smul_add, map_add, map_add, AddMonoidHom.add_apply, AddMonoidHom.add_apply, hx, hx']
    | @homogeneous a x =>
      induction y using DirectSum.Decomposition.inductionOn N.grading with
      | zero => simp
      | add y y' hy hy' => rw [smul_add, map_add, map_add, hy, hy']
      | @homogeneous b y =>
        have hrx : (r : GroundRing) • (x : M.carrier) ∈ M.grading (k + a) :=
          SetLike.GradedSMul.smul_mem r.2 x.2
        have hry : (r : GroundRing) • (y : N.carrier) ∈ N.grading (k + b) :=
          SetLike.GradedSMul.smul_mem r.2 y.2
        rw [projTensorAux_of_mem N n hrx, projTensorAux_of_mem N n x.2, proj_of_mem y.2,
          proj_of_mem hry]
        by_cases h : b = n - (k + a)
        · rw [if_pos h, if_pos (by omega), TensorProduct.smul_tmul]
        · rw [if_neg h, if_neg (by omega), TensorProduct.tmul_zero, TensorProduct.tmul_zero]

/-- The projection of the tensor product onto its part of degree `n`. -/
def projTensor (n : ℤ) :
    M.carrier ⊗[GroundRing] N.carrier →+ M.carrier ⊗[GroundRing] N.carrier :=
  TensorProduct.liftAddHom (projTensorAux M N n) (projTensorAux_smul M N n)

variable {M N} in
/-- The projection onto the part of degree `n` fixes the tensor of elements of degrees `i` and
`j` when `i + j = n` and kills it otherwise. -/
theorem projTensor_tmul_of_mem (n : ℤ) {i j : ℤ} {x : M.carrier} {y : N.carrier}
    (hx : x ∈ M.grading i) (hy : y ∈ N.grading j) :
    projTensor M N n (x ⊗ₜ[GroundRing] y) = if i + j = n then x ⊗ₜ[GroundRing] y else 0 := by
  rw [projTensor, TensorProduct.liftAddHom_tmul, projTensorAux_of_mem N n hx, proj_of_mem hy]
  by_cases h : j = n - i
  · rw [if_pos h, if_pos (by omega)]
  · rw [if_neg h, if_neg (by omega), TensorProduct.tmul_zero]

variable {M N} in
/-- The projection onto the part of degree `n` fixes the part of degree `n` and kills the parts
of the other degrees. -/
theorem projTensor_of_mem (n : ℤ) {k : ℤ} {z : M.carrier ⊗[GroundRing] N.carrier}
    (hz : z ∈ tensorGrading M N k) : projTensor M N n z = if k = n then z else 0 := by
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨i, j, x, y, hx, hy, rfl, rfl⟩ := hz
    exact projTensor_tmul_of_mem n hx hy
  | zero => simp
  | add z z' _ _ hz hz' => rw [map_add, hz, hz']; split_ifs <;> simp
  | smul a z _ hz => rw [map_zsmul, hz]; split_ifs <;> simp

/-- The parts of the tensor product span it. -/
theorem iSup_tensorGrading : ⨆ n, tensorGrading M N n = ⊤ := by
  let := M.isInternal.chooseDecomposition
  let := N.isInternal.chooseDecomposition
  refine eq_top_iff.2 fun z _ => ?_
  clear ‹z ∈ ⊤›
  induction z using TensorProduct.induction_on with
  | zero => exact zero_mem _
  | add z z' hz hz' => exact add_mem hz hz'
  | tmul x y =>
    induction x using DirectSum.Decomposition.inductionOn M.grading with
    | zero => rw [TensorProduct.zero_tmul]; exact zero_mem _
    | add x x' hx hx' => rw [TensorProduct.add_tmul]; exact add_mem hx hx'
    | @homogeneous i x =>
      induction y using DirectSum.Decomposition.inductionOn N.grading with
      | zero => rw [TensorProduct.tmul_zero]; exact zero_mem _
      | add y y' hy hy' => rw [TensorProduct.tmul_add]; exact add_mem hy hy'
      | @homogeneous j y =>
        exact Submodule.mem_iSup_of_mem (i + j) (tmul_mem_tensorGrading x.2 y.2)

/-- The parts of the tensor product are independent. -/
theorem iSupIndep_tensorGrading : iSupIndep (tensorGrading M N) := by
  intro n
  refine Submodule.disjoint_def.2 fun z hz hz' => ?_
  have h1 : projTensor M N n z = z := by rw [projTensor_of_mem n hz, if_pos rfl]
  have h2 : (⨆ k, ⨆ (_ : k ≠ n), tensorGrading M N k) ≤
      LinearMap.ker (projTensor M N n).toIntLinearMap :=
    iSup₂_le fun k hk w hw => by
      rw [LinearMap.mem_ker, AddMonoidHom.coe_toIntLinearMap, projTensor_of_mem n hw, if_neg hk]
  rw [← h1]
  exact h2 hz'

/-- The tensor product over `ℤ[c]` of two graded modules is the direct sum of its parts. -/
theorem isInternal_tensorGrading : DirectSum.IsInternal (tensorGrading M N) :=
  (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).2
    ⟨iSupIndep_tensorGrading M N, iSup_tensorGrading M N⟩

/-- An element of degree `k` of `ℤ[c]` carries the part of degree `n` of the tensor product into
the part of degree `k + n`. -/
theorem gradedSMul_tensorGrading :
    SetLike.GradedSMul GroundRing.grading (tensorGrading M N) where
  smul_mem := by
    intro k n r z hr hz
    rw [vadd_eq_add]
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨i, j, x, y, hx, hy, rfl, rfl⟩ := hz
      rw [TensorProduct.smul_tmul', ← add_assoc]
      exact tmul_mem_tensorGrading (SetLike.GradedSMul.smul_mem hr hx) hy
    | zero => rw [smul_zero]; exact zero_mem _
    | add z z' _ _ hz hz' => rw [smul_add]; exact add_mem hz hz'
    | smul a z _ hz => rw [smul_comm]; exact Submodule.smul_mem _ a hz

/-- The tensor product over `ℤ[c]` of two graded modules, a graded module. -/
abbrev tensor : GradedModule.{0} where
  carrier := M.carrier ⊗[GroundRing] N.carrier
  grading := tensorGrading M N
  isInternal := isInternal_tensorGrading M N
  gradedSMul := gradedSMul_tensorGrading M N

/-- The ring `ℤ[c]` as a graded module over itself. -/
abbrev unit : GradedModule.{0} where
  carrier := GroundRing
  grading := GroundRing.grading
  isInternal := DirectSum.Decomposition.isInternal GroundRing.grading

variable {M N P}

/-- The tensor product of two homomorphisms of graded modules that preserve the degree. -/
def tensorMap {M' N' : GradedModule.{0}} (f : M ⟶ M') (g : N ⟶ N') : M.tensor N ⟶ M'.tensor N' :=
  (⟨TensorProduct.map (HomOfDegree.toLinearMap f) (HomOfDegree.toLinearMap g), by
    intro n z hz
    rw [zero_add]
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨i, j, x, y, hx, hy, rfl, rfl⟩ := hz
      have hfx := HomOfDegree.map_mem f hx
      have hgy := HomOfDegree.map_mem g hy
      rw [zero_add] at hfx hgy
      exact tmul_mem_tensorGrading hfx hgy
    | zero => rw [map_zero]; exact zero_mem _
    | add z z' _ _ hz hz' => rw [map_add]; exact add_mem hz hz'
    | smul a z _ hz => rw [map_zsmul]; exact Submodule.smul_mem _ a hz⟩ :
    HomOfDegree (M.tensor N) (M'.tensor N') 0)

variable (M N P)

/-- The associativity isomorphism of the tensor product of graded modules. -/
def tensorAssoc : (M.tensor N).tensor P ≅ M.tensor (N.tensor P) where
  hom := (⟨(TensorProduct.assoc GroundRing M.carrier N.carrier P.carrier).toLinearMap, by
    intro n z hz
    rw [zero_add]
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨i, j, w, p, hw, hp, rfl, rfl⟩ := hz
      induction hw using Submodule.span_induction with
      | mem w hw =>
        obtain ⟨a, b, x, y, hx, hy, rfl, rfl⟩ := hw
        rw [add_assoc]
        exact tmul_mem_tensorGrading hx (tmul_mem_tensorGrading hy hp)
      | zero => rw [TensorProduct.zero_tmul, map_zero]; exact zero_mem _
      | add w w' _ _ hw hw' => rw [TensorProduct.add_tmul, map_add]; exact add_mem hw hw'
      | smul c w _ hw =>
        rw [← TensorProduct.smul_tmul', map_zsmul]; exact Submodule.smul_mem _ c hw
    | zero => rw [map_zero]; exact zero_mem _
    | add z z' _ _ hz hz' => rw [map_add]; exact add_mem hz hz'
    | smul a z _ hz => rw [map_zsmul]; exact Submodule.smul_mem _ a hz⟩ :
    HomOfDegree ((M.tensor N).tensor P) (M.tensor (N.tensor P)) 0)
  inv := (⟨(TensorProduct.assoc GroundRing M.carrier N.carrier P.carrier).symm.toLinearMap, by
    intro n z hz
    rw [zero_add]
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨i, j, x, w, hx, hw, rfl, rfl⟩ := hz
      induction hw using Submodule.span_induction with
      | mem w hw =>
        obtain ⟨a, b, y, p, hy, hp, rfl, rfl⟩ := hw
        rw [← add_assoc]
        exact tmul_mem_tensorGrading (tmul_mem_tensorGrading hx hy) hp
      | zero => rw [TensorProduct.tmul_zero, map_zero]; exact zero_mem _
      | add w w' _ _ hw hw' => rw [TensorProduct.tmul_add, map_add]; exact add_mem hw hw'
      | smul c w _ hw =>
        rw [TensorProduct.tmul_smul, map_zsmul]; exact Submodule.smul_mem _ c hw
    | zero => rw [map_zero]; exact zero_mem _
    | add z z' _ _ hz hz' => rw [map_add]; exact add_mem hz hz'
    | smul a z _ hz => rw [map_zsmul]; exact Submodule.smul_mem _ a hz⟩ :
    HomOfDegree (M.tensor (N.tensor P)) ((M.tensor N).tensor P) 0)
  hom_inv_id := HomOfDegree.ext (LinearEquiv.symm_comp _)
  inv_hom_id := HomOfDegree.ext (LinearEquiv.comp_symm _)

/-- The left unit isomorphism of the tensor product of graded modules. -/
def tensorLeftUnit : unit.tensor M ≅ M where
  hom := (⟨(TensorProduct.lid GroundRing M.carrier).toLinearMap, by
    intro n z hz
    rw [zero_add]
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨i, j, r, x, hr, hx, rfl, rfl⟩ := hz
      exact SetLike.GradedSMul.smul_mem hr hx
    | zero => rw [map_zero]; exact zero_mem _
    | add z z' _ _ hz hz' => rw [map_add]; exact add_mem hz hz'
    | smul a z _ hz => rw [map_zsmul]; exact Submodule.smul_mem _ a hz⟩ :
    HomOfDegree (unit.tensor M) M 0)
  inv := (⟨(TensorProduct.lid GroundRing M.carrier).symm.toLinearMap, by
    intro n x hx
    exact tmul_mem_tensorGrading (M := unit) (SetLike.GradedOne.one_mem) hx⟩ :
    HomOfDegree M (unit.tensor M) 0)
  hom_inv_id := HomOfDegree.ext (LinearEquiv.symm_comp _)
  inv_hom_id := HomOfDegree.ext (LinearEquiv.comp_symm _)

/-- The right unit isomorphism of the tensor product of graded modules. -/
def tensorRightUnit : M.tensor unit ≅ M where
  hom := (⟨(TensorProduct.rid GroundRing M.carrier).toLinearMap, by
    intro n z hz
    rw [zero_add]
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨i, j, x, r, hx, hr, rfl, rfl⟩ := hz
      rw [add_comm]
      exact SetLike.GradedSMul.smul_mem hr hx
    | zero => rw [map_zero]; exact zero_mem _
    | add z z' _ _ hz hz' => rw [map_add]; exact add_mem hz hz'
    | smul a z _ hz => rw [map_zsmul]; exact Submodule.smul_mem _ a hz⟩ :
    HomOfDegree (M.tensor unit) M 0)
  inv := (⟨(TensorProduct.rid GroundRing M.carrier).symm.toLinearMap, by
    intro n x hx
    rw [zero_add, ← add_zero n]
    exact tmul_mem_tensorGrading (N := unit) hx (SetLike.GradedOne.one_mem)⟩ :
    HomOfDegree M (M.tensor unit) 0)
  hom_inv_id := HomOfDegree.ext (LinearEquiv.symm_comp _)
  inv_hom_id := HomOfDegree.ext (LinearEquiv.comp_symm _)

/-- The tensor product over `ℤ[c]`, its unit `ℤ[c]` and its isomorphisms on the graded modules
over `ℤ[c]`. -/
instance monoidalCategoryStruct : MonoidalCategoryStruct GradedModule.{0} where
  tensorObj := tensor
  whiskerLeft X _ _ f := tensorMap (𝟙 X) f
  whiskerRight f Y := tensorMap f (𝟙 Y)
  tensorHom f g := tensorMap f g
  tensorUnit := unit
  associator := tensorAssoc
  leftUnitor := tensorLeftUnit
  rightUnitor := tensorRightUnit

/-- A homomorphism of graded modules is determined by its underlying linear map. -/
instance forget_faithful : GradedModule.toModuleCat.Faithful where
  map_injective h := HomOfDegree.ext (congrArg ModuleCat.Hom.hom h)

/-- The functor that forgets the grading carries the tensor product of graded modules, with its
unit and its isomorphisms, to the tensor product of modules over `ℤ[c]`. -/
def inducingFunctorData : Monoidal.InducingFunctorData GradedModule.toModuleCat where
  μIso _ _ := Iso.refl _
  εIso := Iso.refl _
  whiskerLeft_eq _ _ _ _ := by ext1; exact TensorProduct.ext rfl
  whiskerRight_eq _ _ := by ext1; exact TensorProduct.ext rfl
  tensorHom_eq _ _ := by ext1; exact TensorProduct.ext rfl
  associator_eq _ _ _ := by ext1; exact TensorProduct.ext (TensorProduct.ext rfl)
  leftUnitor_eq _ := by ext1; exact TensorProduct.ext rfl
  rightUnitor_eq _ := by ext1; exact TensorProduct.ext rfl

/-- The graded modules over `ℤ[c]` with the homomorphisms that preserve the degree are a monoidal
category under the tensor product over `ℤ[c]`. -/
instance monoidalCategory : MonoidalCategory GradedModule.{0} :=
  Monoidal.induced GradedModule.toModuleCat inducingFunctorData

/-- The tensor product of homomorphisms of graded modules is additive in each factor. -/
instance monoidalPreadditive : MonoidalPreadditive GradedModule.{0} where
  whiskerLeft_zero := HomOfDegree.ext (TensorProduct.map_zero_right _)
  zero_whiskerRight := HomOfDegree.ext (TensorProduct.map_zero_left _)
  whiskerLeft_add _ _ := HomOfDegree.ext (TensorProduct.map_add_right _ _ _)
  add_whiskerRight _ _ := HomOfDegree.ext (TensorProduct.map_add_left _ _ _)

end GradedModule

end Khovanov
