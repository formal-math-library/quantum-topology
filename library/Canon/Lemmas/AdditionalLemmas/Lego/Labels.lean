/-
Labels of the steps of a group that cancel along relators.
-/
import Mathlib.Algebra.Group.Action.End
import Mathlib.GroupTheory.PresentedGroup
import Mathlib.GroupTheory.SemidirectProduct

/-!
# Labels and relators

The generators of a group lead from each of its elements to others.  If these steps carry labels in
a second group which cancel along every relator, from every starting point, then the labels are the
differences of a function on the group.

## Main results

* `AdditionalLemmas.Lego.label`: the product of the labels along a word.
* `AdditionalLemmas.Lego.exists_potential`: the function.
-/

noncomputable section

namespace AdditionalLemmas.Lego

variable {α B Γ : Type*} [Group B] [Group Γ]

/-- Right translation of functions on a group. -/
def shift (B Γ : Type*) [Group B] [Group Γ] : B →* MulAut (B → Γ) where
  toFun b :=
    { toFun := fun f p => f (p * b)
      invFun := fun f p => f (p * b⁻¹)
      left_inv := fun f => funext fun p => by simp
      right_inv := fun f => funext fun p => by simp
      map_mul' := fun _ _ => rfl }
  map_one' := MulEquiv.ext fun f => funext fun p => congrArg f (mul_one p)
  map_mul' a b := MulEquiv.ext fun f => funext fun p => congrArg f (mul_assoc p a b).symm

variable {s : α → B} {l : α → B → Γ}

/-- Labels and positions of words. -/
def labelHom (s : α → B) (l : α → B → Γ) : FreeGroup α →* (B → Γ) ⋊[shift B Γ] B :=
  FreeGroup.lift fun a => ⟨l a, s a⟩

/-- Let the letter `a` lead from each point `p` of the group `B` to `p * s a`, with the label
`l a p`.  This is the product of the labels along a word from the point `p`. -/
def label (s : α → B) (l : α → B → Γ) (w : FreeGroup α) (p : B) : Γ :=
  (labelHom s l w).left p

/-- Words lead from `1` to their values. -/
theorem labelHom_right (w : FreeGroup α) : (labelHom s l w).right = FreeGroup.lift s w :=
  DFunLike.congr_fun (f := SemidirectProduct.rightHom.comp (labelHom s l))
    (FreeGroup.ext_hom _ _ fun a => by simp [labelHom]) w

/-- The label of the empty word. -/
@[simp]
theorem label_one (p : B) : label s l 1 p = 1 := by
  simp [label]

/-- The label of a letter. -/
@[simp]
theorem label_of (a : α) (p : B) : label s l (.of a) p = l a p := by
  simp [label, labelHom]

/-- The label of a product of words. -/
theorem label_mul (v w : FreeGroup α) (p : B) :
    label s l (v * w) p = label s l v p * label s l w (p * FreeGroup.lift s v) := by
  rw [label, map_mul, SemidirectProduct.mul_left, labelHom_right]
  rfl

/-- The label of an inverse word. -/
theorem label_inv (w : FreeGroup α) (p : B) :
    label s l w⁻¹ p = (label s l w (p * (FreeGroup.lift s w)⁻¹))⁻¹ := by
  refine eq_inv_of_mul_eq_one_right ?_
  have h := label_mul (s := s) (l := l) w w⁻¹ (p * (FreeGroup.lift s w)⁻¹)
  rw [mul_inv_cancel, label_one, inv_mul_cancel_right] at h
  exact h.symm

/-- **Potentials.**  Let the values `s a` generate the group `B` with the relators `R`.  If the
labels along every relator cancel, from every point, then the labels are the differences of a
function. -/
theorem exists_potential {R : Set (FreeGroup α)}
    (hs : Function.Surjective (FreeGroup.lift s))
    (hker : ∀ w, FreeGroup.lift s w = 1 → w ∈ Subgroup.normalClosure R)
    (hR : ∀ r ∈ R, FreeGroup.lift s r = 1) (hl : ∀ r ∈ R, ∀ p, label s l r p = 1) :
    ∃ f : B → Γ, ∀ a p, f (p * s a) = f p * l a p := by
  have hN : Subgroup.normalClosure R ≤ (labelHom s l).ker :=
    Subgroup.normalClosure_le_normal fun r hr =>
      SemidirectProduct.ext (funext fun p => hl r hr p) ((labelHom_right r).trans (hR r hr))
  have key {v w : FreeGroup α} (h : FreeGroup.lift s v = FreeGroup.lift s w) :
      labelHom s l v = labelHom s l w := by
    rw [← inv_mul_eq_one, ← map_inv, ← map_mul]
    exact hN (hker _ (by rw [map_mul, map_inv, h, inv_mul_cancel]))
  choose w hw using hs
  refine ⟨fun p => label s l (w p) 1, fun a p => ?_⟩
  have e : labelHom s l (w (p * s a)) = labelHom s l (w p * .of a) :=
    key (by rw [hw, map_mul, hw, FreeGroup.lift_apply_of])
  show (labelHom s l (w (p * s a))).left 1 = _
  rw [e]
  exact (label_mul _ _ _).trans (by rw [hw, one_mul, label_of])

/-- The label of a word is the difference of the function. -/
theorem label_eq {f : B → Γ} (hf : ∀ a p, f (p * s a) = f p * l a p) (w : FreeGroup α) (p : B) :
    label s l w p = (f p)⁻¹ * f (p * FreeGroup.lift s w) := by
  have h (a : α) (p : B) : label s l (.of a) p = (f p)⁻¹ * f (p * FreeGroup.lift s (.of a)) := by
    rw [label_of, FreeGroup.lift_apply_of, hf, inv_mul_cancel_left]
  revert p
  refine FreeGroup.induction_on w (fun p => by simp) h (fun a _ p => ?_) fun v w hv hw p => ?_
  · rw [label_inv, h, map_inv, inv_mul_cancel_right, mul_inv_rev, inv_inv]
  · rw [label_mul, hv, hw, map_mul, mul_assoc, mul_inv_cancel_left, mul_assoc]

end AdditionalLemmas.Lego
