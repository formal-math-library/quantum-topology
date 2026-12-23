/-
Coordinates on the tensor products of lines of ends.
-/
import Canon.Hopf.FDRep.Tensor
import Canon.Lemmas.Links3.Proofs.Tangle.Evaluation
import Mathlib.CategoryTheory.Monoidal.Subcategory

/-!
# Coordinates on lines of ends

The ends on a horizontal line of a sliced diagram stand for the tensor product of their modules.
A family of linear forms on each module, indexed by one type `ι`, gives linear forms on the tensor
product, indexed by lists in `ι`.  A morphism between identities acts on them through the factors
between the identities.

## Main definitions

* `Canon.SlicedTangle.lineCov`: the linear forms on the module of a line.

## Main results

* `Canon.SlicedTangle.lineCov_comp_padEnds`: the action of a morphism between identities.
-/

open CategoryTheory MonoidalCategory
open scoped TensorProduct

universe u v

noncomputable section

namespace Canon.SlicedTangle

section Forms

variable {k U V W U' V' : Type*} [CommRing k] [AddCommGroup U] [Module k U] [AddCommGroup V]
  [Module k V] [AddCommGroup W] [Module k W] [AddCommGroup U'] [Module k U'] [AddCommGroup V']
  [Module k V']

/-- The tensor product of two linear forms, as a linear form. -/
def formTensor (φ : U →ₗ[k] k) (ψ : V →ₗ[k] k) : U ⊗[k] V →ₗ[k] k :=
  (TensorProduct.lid k k).toLinearMap ∘ₗ TensorProduct.map φ ψ

theorem formTensor_tmul (φ : U →ₗ[k] k) (ψ : V →ₗ[k] k) (u : U) (v : V) :
    formTensor φ ψ (u ⊗ₜ v) = φ u * ψ v := rfl

theorem formTensor_assoc (φ : U →ₗ[k] k) (ψ : V →ₗ[k] k) (χ : W →ₗ[k] k) :
    formTensor (formTensor φ ψ) χ ∘ₗ (TensorProduct.assoc k U V W).symm.toLinearMap =
      formTensor φ (formTensor ψ χ) := by
  refine TensorProduct.ext' fun u z => ?_
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul v w => exact mul_assoc _ _ _
  | add z z' h h' => rw [TensorProduct.tmul_add, map_add, map_add, h, h']

theorem formTensor_comp_map (φ : U' →ₗ[k] k) (ψ : V' →ₗ[k] k) (f : U →ₗ[k] U') (g : V →ₗ[k] V') :
    formTensor φ ψ ∘ₗ TensorProduct.map f g = formTensor (φ ∘ₗ f) (ψ ∘ₗ g) :=
  TensorProduct.ext' fun _ _ => rfl

theorem formTensor_comp_right (φ : U →ₗ[k] k) (ψ : V →ₗ[k] k) (χ : W →ₗ[k] k)
    (g : V' →ₗ[k] V ⊗[k] W) :
    formTensor φ (formTensor ψ χ ∘ₗ g) = formTensor (formTensor φ ψ) χ ∘ₗ
      ((TensorProduct.assoc k U V W).symm.toLinearMap ∘ₗ TensorProduct.map LinearMap.id g) := by
  rw [← LinearMap.comp_assoc, formTensor_assoc, formTensor_comp_map, LinearMap.comp_id]

theorem formTensor_sum_left {J : Type*} (s : Finset J) (c : J → k) (φ : J → U →ₗ[k] k)
    (ψ : V →ₗ[k] k) :
    formTensor (∑ j ∈ s, c j • φ j) ψ = ∑ j ∈ s, c j • formTensor (φ j) ψ :=
  TensorProduct.ext' fun u v => by
    simp [formTensor_tmul, Finset.sum_mul, mul_assoc]

theorem formTensor_sum_right {J : Type*} (s : Finset J) (c : J → k) (φ : U →ₗ[k] k)
    (ψ : J → V →ₗ[k] k) :
    formTensor φ (∑ j ∈ s, c j • ψ j) = ∑ j ∈ s, c j • formTensor φ (ψ j) :=
  TensorProduct.ext' fun u v => by
    simp [formTensor_tmul, Finset.mul_sum, mul_left_comm]

theorem sum_smul_comp {J : Type*} (s : Finset J) (c : J → k) (φ : J → V →ₗ[k] k) (g : U →ₗ[k] V) :
    (∑ j ∈ s, c j • φ j) ∘ₗ g = ∑ j ∈ s, c j • (φ j ∘ₗ g) :=
  LinearMap.ext fun u => by simp [LinearMap.sum_apply]

end Forms

variable {k : Type u} {A : Type v} [Field k] [Ring A] [Bialgebra k A]
  {Q : ObjectProperty (Hopf.FDRep k A)} [Q.IsMonoidal] [RightRigidCategory Q.FullSubcategory]
  {κ : Type*} {F : κ → Q.FullSubcategory} {ι : Type*}
  (cov : ∀ a : TangleEnd κ, ι → (endObject F a).obj.V →ₗ[k] k)

/-- The linear form on the tensor product of a line of ends that is the product of the forms with
the given indices. -/
def lineCov : (s : List (TangleEnd κ)) → List ι → (endsObject F s).obj.V →ₗ[k] k
  | [], _ => LinearMap.id
  | a :: s, x :: xs => formTensor (cov a x) (lineCov s xs)
  | _ :: _, [] => 0

/-- The form of two lines side by side. -/
theorem lineCov_append (t : List (TangleEnd κ)) (y : List ι) :
    ∀ (s : List (TangleEnd κ)) (x : List ι), x.length = s.length →
      lineCov cov (s ++ t) (x ++ y) =
        formTensor (lineCov cov s x) (lineCov cov t y) ∘ₗ
            (tensorListAppendIso (endObject F) s t).hom.hom.1
  | [], [], _ => LinearMap.ext fun z => (one_mul (lineCov cov t y z)).symm
  | a :: s, x :: xs, h => by
    have ih := lineCov_append t y s xs (by simpa using h)
    refine (congrArg (formTensor (cov a x)) ih).trans ?_
    exact formTensor_comp_right (cov a x) (lineCov cov s xs) (lineCov cov t y)
      (tensorListAppendIso (endObject F) s t).hom.hom.1

/-- The form of two lines side by side, read on their tensor product. -/
theorem lineCov_append_inv (s t : List (TangleEnd κ)) (x y : List ι) (h : x.length = s.length) :
    lineCov cov (s ++ t) (x ++ y) ∘ₗ (tensorListAppendIso (endObject F) s t).inv.hom.1 =
      formTensor (lineCov cov s x) (lineCov cov t y) := by
  rw [lineCov_append cov t y s x h, LinearMap.comp_assoc]
  exact congrArg (fun f : endsObject F s ⊗ endsObject F t ⟶ endsObject F s ⊗ endsObject F t =>
    formTensor (lineCov cov s x) (lineCov cov t y) ∘ₗ f.hom.1)
      (tensorListAppendIso (endObject F) s t).inv_hom_id

/-- **A morphism between identities.**  If a morphism takes a form on its target to a combination
of forms on its source, then so it does with identities put on both sides. -/
theorem lineCov_comp_padEnds (l r : List (TangleEnd κ)) {s t : List (TangleEnd κ)}
    (f : endsObject F s ⟶ endsObject F t) {J : Type*} (S : Finset J) (c : J → k)
    (xs : J → List ι) (xl yt xr : List ι) (hl : xl.length = l.length) (ht : yt.length = t.length)
    (hs : ∀ j ∈ S, (xs j).length = s.length)
    (h : lineCov cov t yt ∘ₗ f.hom.1 = ∑ j ∈ S, c j • lineCov cov s (xs j)) :
    lineCov cov (l ++ (t ++ r)) (xl ++ (yt ++ xr)) ∘ₗ (padEnds F l r f).hom.1 =
      ∑ j ∈ S, c j • lineCov cov (l ++ (s ++ r)) (xl ++ (xs j ++ xr)) := by
  have h₁ : lineCov cov (t ++ r) (yt ++ xr) ∘ₗ
      ((tensorListAppendIso (endObject F) s r).hom ≫ f ▷ endsObject F r ≫
        (tensorListAppendIso (endObject F) t r).inv).hom.1 =
      ∑ j ∈ S, c j • lineCov cov (s ++ r) (xs j ++ xr) := by
    have e : ((tensorListAppendIso (endObject F) s r).hom ≫ f ▷ endsObject F r ≫
        (tensorListAppendIso (endObject F) t r).inv).hom.1 =
      (tensorListAppendIso (endObject F) t r).inv.hom.1 ∘ₗ TensorProduct.map f.hom.1 LinearMap.id ∘ₗ
        (tensorListAppendIso (endObject F) s r).hom.hom.1 := rfl
    rw [e, ← LinearMap.comp_assoc, lineCov_append_inv cov t r yt xr ht, ← LinearMap.comp_assoc]
    have e' := formTensor_comp_map (lineCov cov t yt) (lineCov cov r xr) f.hom.1 LinearMap.id
    rw [h, formTensor_sum_left] at e'
    refine (congrArg (· ∘ₗ (tensorListAppendIso (endObject F) s r).hom.hom.1) e').trans
      ((sum_smul_comp S c _ _).trans (Finset.sum_congr rfl fun j hj => ?_))
    rw [lineCov_append cov r xr s (xs j) (hs j hj), LinearMap.comp_id]
  have e : (padEnds F l r f).hom.1 = (tensorListAppendIso (endObject F) l (t ++ r)).inv.hom.1 ∘ₗ
      TensorProduct.map LinearMap.id ((tensorListAppendIso (endObject F) s r).hom ≫
        f ▷ endsObject F r ≫ (tensorListAppendIso (endObject F) t r).inv).hom.1 ∘ₗ
      (tensorListAppendIso (endObject F) l (s ++ r)).hom.hom.1 := rfl
  rw [e, ← LinearMap.comp_assoc, lineCov_append_inv cov l (t ++ r) xl (yt ++ xr) hl,
    ← LinearMap.comp_assoc]
  have e' := formTensor_comp_map (lineCov cov l xl) (lineCov cov (t ++ r) (yt ++ xr)) LinearMap.id
    ((tensorListAppendIso (endObject F) s r).hom ≫ f ▷ endsObject F r ≫
      (tensorListAppendIso (endObject F) t r).inv).hom.1
  rw [h₁, formTensor_sum_right] at e'
  refine (congrArg (· ∘ₗ (tensorListAppendIso (endObject F) l (s ++ r)).hom.hom.1) e').trans
    ((sum_smul_comp S c _ _).trans (Finset.sum_congr rfl fun j _ => ?_))
  rw [lineCov_append cov (s ++ r) (xs j ++ xr) l xl hl]
  rfl

variable [BraidedCategory Q.FullSubcategory] [RibbonCategory Q.FullSubcategory]
  {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type*}
  (G : ∀ ⦃s t : List (TangleEnd κ)⦄, Coupon s t → (endsObject F s ⟶ endsObject F t))

/-- One more slice on top of a diagram with nothing at the bottom. -/
theorem lineCov_evalPath_snoc {s t : List (TangleEnd κ)} {w : List (Slice κ Coupon)}
    {x : Slice κ Coupon} (hw : IsPath [] w s) (h : IsPath [] (w ++ [x]) t) {J : Type*}
    (S : Finset J) (c : J → k) (ys : J → List ι) (y : List ι)
    (hx : lineCov cov x.tgt y ∘ₗ (x.eval F G).hom.1 = ∑ j ∈ S, c j • lineCov cov x.src (ys j)) :
    lineCov cov t y ((evalPath F G (w ++ [x]) h).hom.1 (1 : k)) =
      ∑ j ∈ S, c j * lineCov cov s (ys j) ((evalPath F G w hw).hom.1 (1 : k)) := by
  obtain ⟨s', hs', hx', ht⟩ := isPath_append_iff.1 h
  obtain rfl := hs'.tgt_unique hw
  subst hx'
  obtain rfl : x.tgt = t := ht
  have e : evalPath F G (w ++ [x]) h = evalPath F G w hw ≫ x.eval F G := by
    rw [evalPath_append F G hw (b := [x]) ⟨rfl, rfl⟩ h]
    simp [evalPath]
  rw [e]
  refine (LinearMap.congr_fun hx ((evalPath F G w hw).hom.1 (1 : k))).trans ?_
  simp [LinearMap.sum_apply]

end Canon.SlicedTangle

end
