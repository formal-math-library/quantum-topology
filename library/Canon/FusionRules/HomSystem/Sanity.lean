import Canon.FusionRules.HomSystem
import Canon.Lemmas.FusionRules.GroupLine
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Tests for Hom systems

* Examples: for every field `k` and every group `G`, with `a ↦ a⁻¹` as involution and `1` as
  trivial label, the spaces `W^x_l = k` if `x` is the product of `l`, and `0` otherwise, satisfy
  the laws of a Hom system over `k`, checked one by one.
-/

namespace FusionRules

namespace HomSystemSanity

open scoped DirectSum TensorProduct

universe u v w

variable {k : Type w} [Field k]

/-! ### The Hom system of a group -/

section Group

variable {G : Type*} [Group G]

theorem val_spaceCast_vecSpace (x : G) {l l' : List G} (h : l = l') (v : vecSpace k G x l) :
    Line.val (x = l'.prod) (spaceCast (vecSpace k G) x h v) = Line.val (x = l.prod) v := by
  subst h
  rfl

theorem spaceCast_vec (x : G) {l l' : List G} (h : l = l') (v : vecSpace k G x l) :
    spaceCast (vecSpace k G) x h v = Line.val (x = l.prod) v • Line.unit k (x = l'.prod) := by
  subst h
  exact Line.eq_smul_unit v

theorem vecCode_rotateTotal (s : Σ (x : G) (l : List G), vecSpace k G x l) :
    vecCode (rotateTotal (vecSpace k G) (fun a => a⁻¹) vecRotate s) =
      ((vecCode s).1.rotate 1, (vecCode s).2) := by
  obtain ⟨x, l, v⟩ := s
  cases l with
  | nil =>
    refine Prod.ext ?_ rfl
    simp [vecCode, rotateTotal]
  | cons y l =>
    refine Prod.ext ?_ rfl
    simp [vecCode, rotateTotal, List.rotate_cons_succ]

theorem vecCode_iterate (n : ℕ) (s : Σ (x : G) (l : List G), vecSpace k G x l) :
    vecCode ((rotateTotal (vecSpace k G) (fun a => a⁻¹) vecRotate)^[n] s) =
      ((vecCode s).1.rotate n, (vecCode s).2) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', vecCode_rotateTotal, ih, List.rotate_rotate]

/-- C3 for the spaces of a group: `n + 2` uses of (iii) turn the cyclic sequence `(x⁻¹, y, l)`
round once. -/
theorem vec_rotate_iterate (x y : G) (l : List G) (v : vecSpace k G x (y :: l)) :
    (rotateTotal (vecSpace k G) (fun a => a⁻¹) vecRotate)^[l.length + 2] ⟨x, y :: l, v⟩ =
      ⟨x, y :: l, v⟩ :=
  vecCode_injective (by
    rw [vecCode_iterate]
    exact Prod.ext (List.rotate_length (x⁻¹ :: y :: l)) rfl)

variable [DecidableEq G]

theorem splitComponent_vec (x : G) (l₁ l₂ l₃ : List G) {l : List G} (h : l = l₁ ++ l₂ ++ l₃)
    (y : G) (v : vecSpace k G x l) :
    splitComponent (vecSpace k G) vecSplit x l₁ l₂ l₃ h y v =
      Line.val (x = l.prod) v •
        (Line.unit k (x = (l₁ ++ y :: l₃).prod) ⊗ₜ[k] Line.unit k (y = l₂.prod)) := by
  rw [← val_spaceCast_vecSpace x h v]
  exact component_vecSplit x l₁ l₂ l₃ y (spaceCast (vecSpace k G) x h v)

theorem vec_splitTwo_component (x : G) (l₁ l₂ : List G) (v : vecSpace k G x (l₁ ++ l₂))
    (y z : G) :
    DirectSum.component k (G × G)
        (fun p => (vecSpace k G x [p.1, p.2] ⊗[k] vecSpace k G p.1 l₁) ⊗[k] vecSpace k G p.2 l₂)
        (y, z) (vecSplitTwo x l₁ l₂ v) =
      TensorProduct.rightComm k (vecSpace k G x [y, z]) (vecSpace k G z l₂) (vecSpace k G y l₁)
        (LinearMap.rTensor (vecSpace k G y l₁)
          (splitComponent (vecSpace k G) vecSplit x [y] l₂ [] (l := y :: l₂) (by simp) z)
          (splitComponent (vecSpace k G) vecSplit x [] l₁ l₂ (l := l₁ ++ l₂) (by simp) y v)) := by
  rw [component_vecSplitTwo]
  simp only [splitComponent_vec, map_smul, LinearMap.rTensor_tmul, ← TensorProduct.smul_tmul',
    TensorProduct.rightComm_tmul, smul_smul]
  dsimp only [List.nil_append, List.cons_append]
  refine Line.smul_tmul_tmul_unit_congr fun h1 h2 h3 => ?_
  rw [Line.val_unit_of (by rw [h1, h3]; simp), mul_one]

theorem vec_split_assoc (x : G) (l₁ l₂ l₃ l₄ l₅ : List G) (y z : G)
    (v : vecSpace k G x (l₁ ++ (l₂ ++ l₃ ++ l₄) ++ l₅)) :
    LinearMap.lTensor (vecSpace k G x (l₁ ++ y :: l₅))
        (splitComponent (vecSpace k G) vecSplit y l₂ l₃ l₄ rfl z)
        (splitComponent (vecSpace k G) vecSplit x l₁ (l₂ ++ l₃ ++ l₄) l₅ rfl y v) =
      TensorProduct.assoc k (vecSpace k G x (l₁ ++ y :: l₅)) (vecSpace k G y (l₂ ++ z :: l₄))
        (vecSpace k G z l₃)
        (LinearMap.rTensor (vecSpace k G z l₃)
          (splitComponent (vecSpace k G) vecSplit x l₁ (l₂ ++ z :: l₄) l₅
            (l := l₁ ++ l₂ ++ z :: (l₄ ++ l₅)) (by simp) y)
          (splitComponent (vecSpace k G) vecSplit x (l₁ ++ l₂) l₃ (l₄ ++ l₅) (by simp) z v)) := by
  simp only [splitComponent_vec, map_smul, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
    ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, TensorProduct.assoc_tmul, smul_smul]
  refine Line.smul_tmul_tmul_unit_congr' fun h1 h2 h3 => ?_
  rw [Line.val_unit_of (by simp [h2, h3, List.prod_append]),
    Line.val_unit_of (by simp [h1, h2, List.prod_append, mul_assoc])]

theorem vec_split_comm (x : G) (l₁ l₂ l₃ l₄ l₅ : List G) (y z : G)
    (v : vecSpace k G x (l₁ ++ l₂ ++ l₃ ++ l₄ ++ l₅)) :
    LinearMap.rTensor (vecSpace k G z l₄)
        (LinearMap.rTensor (vecSpace k G y l₂)
          (spaceCast (vecSpace k G) x (l := l₁ ++ y :: l₃ ++ z :: l₅)
            (l' := l₁ ++ y :: (l₃ ++ z :: l₅)) (by simp)).toLinearMap)
        (TensorProduct.rightComm k (vecSpace k G x (l₁ ++ y :: l₃ ++ z :: l₅)) (vecSpace k G z l₄)
          (vecSpace k G y l₂)
          (LinearMap.rTensor (vecSpace k G y l₂)
            (splitComponent (vecSpace k G) vecSplit x (l₁ ++ y :: l₃) l₄ l₅
              (l := l₁ ++ y :: (l₃ ++ l₄ ++ l₅)) (by simp) z)
            (splitComponent (vecSpace k G) vecSplit x l₁ l₂ (l₃ ++ l₄ ++ l₅) (by simp) y v))) =
      LinearMap.rTensor (vecSpace k G z l₄)
        (splitComponent (vecSpace k G) vecSplit x l₁ l₂ (l₃ ++ z :: l₅)
          (l := l₁ ++ l₂ ++ l₃ ++ z :: l₅) (by simp) y)
        (splitComponent (vecSpace k G) vecSplit x (l₁ ++ l₂ ++ l₃) l₄ l₅ rfl z v) := by
  simp only [splitComponent_vec, spaceCast_vec, map_smul, LinearMap.rTensor_tmul,
    LinearEquiv.coe_coe, ← TensorProduct.smul_tmul', TensorProduct.rightComm_tmul, smul_smul]
  refine Line.smul_tmul_tmul_unit_congr fun h1 h2 h3 => ?_
  rw [Line.val_unit_of (by simp [h1, h3, List.prod_append]),
    Line.val_unit_of (by simp [h1, List.prod_append]),
    Line.val_unit_of (by simp [h1, h2, List.prod_append]), mul_one, mul_one]

theorem vec_split_single (x : G) (l₁ : List G) (y : G) (l₃ : List G)
    (v : vecSpace k G x (l₁ ++ y :: l₃)) :
    vecSplit x l₁ [y] l₃ (spaceCast (vecSpace k G) x (by simp) v) =
      DirectSum.lof k G (fun y' => vecSpace k G x (l₁ ++ y' :: l₃) ⊗[k] vecSpace k G y' [y]) y
        (v ⊗ₜ[k] (vecSingle y).symm 1) := by
  refine DirectSum.ext_component k fun y' => ?_
  rw [component_vecSplit, val_spaceCast_vecSpace, vecSingle_symm_one]
  by_cases hy : y' = y
  · subst hy
    rw [DirectSum.component.lof_self, TensorProduct.smul_tmul', ← Line.eq_smul_unit]
  · rw [DirectSum.component.of, dif_neg (Ne.symm hy),
      Line.unit_of_not (p := y' = [y].prod) (by simpa using hy), TensorProduct.tmul_zero,
      smul_zero]

theorem vec_split_deleteOne (x : G) (l : List G) (v : vecSpace k G x (l ++ [1])) :
    vecSplit x l [] [] (spaceCast (vecSpace k G) x (by simp) (vecDeleteOne x l v)) =
      DirectSum.lof k G (fun y => vecSpace k G x (l ++ [y]) ⊗[k] vecSpace k G y []) 1
        (v ⊗ₜ[k] vecNil.symm 1) := by
  refine DirectSum.ext_component k fun y => ?_
  rw [component_vecSplit, val_spaceCast_vecSpace, vecNil_symm_one]
  by_cases hy : y = 1
  · subst hy
    rw [DirectSum.component.lof_self, TensorProduct.smul_tmul']
    exact congrArg (· ⊗ₜ[k] Line.unit k ((1 : G) = ([] : List G).prod)) (Line.eq_smul_unit v).symm
  · rw [DirectSum.component.of, dif_neg (Ne.symm hy),
      Line.unit_of_not (p := y = ([] : List G).prod) (by simpa using hy),
      TensorProduct.tmul_zero, smul_zero]

theorem vec_rotate_split (x y : G) (l₁ l₂ l₃ : List G) (z : G)
    (v : vecSpace k G x (y :: (l₁ ++ l₂ ++ l₃))) :
    LinearMap.rTensor (vecSpace k G z l₂)
        ((spaceCast (vecSpace k G) y⁻¹ (l := l₁ ++ z :: l₃ ++ [x⁻¹])
            (l' := l₁ ++ z :: (l₃ ++ [x⁻¹])) (by simp)).toLinearMap ∘ₗ
          (vecRotate x y (l₁ ++ z :: l₃)).toLinearMap)
        (splitComponent (vecSpace k G) vecSplit x (y :: l₁) l₂ l₃ rfl z v) =
      splitComponent (vecSpace k G) vecSplit y⁻¹ l₁ l₂ (l₃ ++ [x⁻¹]) (by simp) z
        (vecRotate x y (l₁ ++ l₂ ++ l₃) v) := by
  simp only [splitComponent_vec, spaceCast_vec, vecRotate_apply, map_smul,
    LinearMap.rTensor_tmul, LinearMap.comp_apply, LinearEquiv.coe_coe,
    ← TensorProduct.smul_tmul', smul_smul]
  dsimp only [List.cons_append]
  refine Line.smul_tmul_unit_congr fun h1 h2 => ?_
  rw [Line.val_unit_of ((rotate_iff x y _).2 (by rw [h1, List.append_assoc, List.cons_append])),
    Line.val_unit_of (by rw [h1, List.append_assoc, List.cons_append]),
    Line.val_unit_of (by simp [h1, h2, List.prod_append]), mul_one]

end Group

end HomSystemSanity

end FusionRules
