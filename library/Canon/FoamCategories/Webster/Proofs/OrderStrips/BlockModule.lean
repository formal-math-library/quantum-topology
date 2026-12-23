/-
Modules of two blocks.
-/
import Canon.Lemmas.FloerLinks.Webster.Moves.InducedStrips
import Canon.Other.Proofs.Lemmas.Algebra.CornerAlgebra
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Modules over a corner of two blocks

For idempotents `f₀` of `A₀` and `f₁` of `A₁` a right module over each corner gives their tensor
product over the field, a right module over the corner of `f₀ ⊗ f₁`. Its higher `Tor` against a
strip to `u₀ ⊗ v`, with `u₀` under `f₀`, vanishes once that of the second factor against the strip
to `v` does.

## Main definitions

* `FloerLinks.Webster.twoBlockModule`: the module structure on the tensor product.
* `FloerLinks.Webster.blockInFirst`: the map that puts an idempotent in the first block.

## Main results

* `FloerLinks.Webster.exists_isRightFree_blockInFirst`: freeness over the second block.
* `FloerLinks.Webster.isTorAcyclic_twoBlockModule`: the vanishing.
-/

noncomputable section

universe u v

open MulOpposite BalancedTensorProduct
open scoped TensorProduct

namespace FloerLinks.Webster

attribute [local instance] IsIdempotentElem.Corner.instModule tensorLeftModule tensorRightModule

variable {k : Type v} [Field k] {A₀ A₁ : Type u} [Ring A₀] [Algebra k A₀] [Ring A₁] [Algebra k A₁]
  {f₀ : A₀} {f₁ : A₁} {hf₀ : IsIdempotentElem f₀} {hf₁ : IsIdempotentElem f₁}
  {hf : IsIdempotentElem (f₀ ⊗ₜ[k] f₁)}
  {L : Type u} [AddCommGroup L] [Module k L] [Module hf₀.Cornerᵐᵒᵖ L]
  [SMulCommClass hf₀.Cornerᵐᵒᵖ k L] [IsScalarTower k hf₀.Cornerᵐᵒᵖ L]
  {Y : Type u} [AddCommGroup Y] [Module k Y] [Module hf₁.Cornerᵐᵒᵖ Y]
  [SMulCommClass hf₁.Cornerᵐᵒᵖ k Y] [IsScalarTower k hf₁.Cornerᵐᵒᵖ Y]

/-- An element of an algebra, read in the corner, acting on a right module over the corner. -/
def cornerAct {A : Type u} [Ring A] [Algebra k A] {f : A} (hf : IsIdempotentElem f)
    (M : Type u) [AddCommGroup M] [Module k M] [Module hf.Cornerᵐᵒᵖ M]
    [SMulCommClass hf.Cornerᵐᵒᵖ k M] [IsScalarTower k hf.Cornerᵐᵒᵖ M] :
    A →ₗ[k] Module.End k M where
  toFun r := DistribSMul.toLinearMap k M (op (IsIdempotentElem.Corner.mk' hf r))
  map_add' r s := LinearMap.ext fun x => by
    show op (IsIdempotentElem.Corner.mk' hf (r + s)) • x = _
    rw [show IsIdempotentElem.Corner.mk' hf (r + s) =
        IsIdempotentElem.Corner.mk' hf r + IsIdempotentElem.Corner.mk' hf s from
      IsIdempotentElem.Corner.val_injective (by simp [mul_add, add_mul]), op_add, add_smul]
    rfl
  map_smul' c r := LinearMap.ext fun x => by
    show op (IsIdempotentElem.Corner.mk' hf (c • r)) • x = c • (op (IsIdempotentElem.Corner.mk' hf r) • x)
    rw [show IsIdempotentElem.Corner.mk' hf (c • r) = c • IsIdempotentElem.Corner.mk' hf r from
      IsIdempotentElem.Corner.val_injective (by simp), op_smul, smul_assoc]

section CornerAct

variable {A : Type u} [Ring A] [Algebra k A] {f : A} {hf : IsIdempotentElem f}
  {M : Type u} [AddCommGroup M] [Module k M] [Module hf.Cornerᵐᵒᵖ M]
  [SMulCommClass hf.Cornerᵐᵒᵖ k M] [IsScalarTower k hf.Cornerᵐᵒᵖ M]

theorem cornerAct_apply (r : A) (x : M) :
    cornerAct (k := k) hf M r x = op (IsIdempotentElem.Corner.mk' hf r) • x :=
  rfl

theorem cornerAct_unit : cornerAct (k := k) hf M f = 1 := LinearMap.ext fun x => by
  rw [cornerAct_apply, show IsIdempotentElem.Corner.mk' hf f = 1 from
    IsIdempotentElem.Corner.val_injective (by simp [hf.eq]), op_one, one_smul]
  rfl

theorem cornerAct_mul (r s : A) :
    cornerAct (k := k) hf M (r * f * s) = cornerAct hf M s * cornerAct hf M r :=
  LinearMap.ext fun x => by
    rw [Module.End.mul_apply, cornerAct_apply, cornerAct_apply, cornerAct_apply, ← mul_smul,
      ← op_mul]
    exact congrArg (fun c => op c • x) (IsIdempotentElem.Corner.val_injective (by
      simp only [IsIdempotentElem.Corner.val_mk', IsIdempotentElem.Corner.val_mul, mul_assoc]
      rw [← mul_assoc f f (s * f), hf.eq]))

theorem cornerAct_corner (c : hf.Corner) (x : M) :
    cornerAct (k := k) hf M (cornerVal c) x = op c • x := by
  rw [cornerAct_apply]
  refine congrArg (fun c => op c • x) (IsIdempotentElem.Corner.val_injective ?_)
  rw [IsIdempotentElem.Corner.val_mk']
  exact (congrArg (· * f) (mul_cornerVal c)).trans (cornerVal_mul_self c)

end CornerAct

variable (hf₀ hf₁ L Y) in
/-- A tensor of two elements acts on a tensor of two vectors factor by factor. -/
def blockAct : A₀ ⊗[k] A₁ →ₗ[k] Module.End k (L ⊗[k] Y) :=
  TensorProduct.lift ((TensorProduct.mapBilinear (RingHom.id k) L Y L Y).compl₁₂
    (cornerAct hf₀ L) (cornerAct hf₁ Y))

theorem blockAct_tmul (a : A₀) (b : A₁) :
    blockAct hf₀ hf₁ L Y (a ⊗ₜ[k] b) =
      TensorProduct.map (cornerAct hf₀ L a) (cornerAct hf₁ Y b) :=
  rfl

theorem blockAct_mul (z z' : A₀ ⊗[k] A₁) :
    blockAct hf₀ hf₁ L Y (z * (f₀ ⊗ₜ[k] f₁) * z') =
      blockAct hf₀ hf₁ L Y z' * blockAct hf₀ hf₁ L Y z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add p q hp hq => simp only [add_mul, map_add, mul_add, hp, hq]
  | tmul a b =>
    induction z' using TensorProduct.induction_on with
    | zero => simp
    | add p q hp hq => simp only [mul_add, map_add, add_mul, hp, hq]
    | tmul a' b' =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, blockAct_tmul,
        blockAct_tmul, blockAct_tmul, cornerAct_mul, cornerAct_mul, TensorProduct.map_mul]

variable (hf L Y) in
/-- The tensor product of right modules over two corners, over the corner of the two blocks. -/
@[implicit_reducible] def twoBlockModule : Module hf.Cornerᵐᵒᵖ (L ⊗[k] Y) where
  smul c z := blockAct hf₀ hf₁ L Y (cornerVal c.unop) z
  one_smul z := by
    show blockAct hf₀ hf₁ L Y (f₀ ⊗ₜ f₁) z = z
    rw [blockAct_tmul, cornerAct_unit, cornerAct_unit, TensorProduct.map_one]
    rfl
  mul_smul c d z := by
    refine LinearMap.congr_fun (show blockAct hf₀ hf₁ L Y (cornerVal d.unop * cornerVal c.unop) =
      blockAct hf₀ hf₁ L Y (cornerVal c.unop) * blockAct hf₀ hf₁ L Y (cornerVal d.unop) from ?_) z
    conv_lhs => rw [← cornerVal_mul_self d.unop]
    exact blockAct_mul _ _
  smul_zero c := map_zero _
  smul_add c := map_add _
  add_smul c d z := by
    show blockAct hf₀ hf₁ L Y (cornerVal c.unop + cornerVal d.unop) z = _
    rw [map_add]
    rfl
  zero_smul z := by
    show blockAct hf₀ hf₁ L Y 0 z = 0
    rw [map_zero]
    rfl

/-- An idempotent put in the first block. -/
def blockInFirst {u₀ : A₀} (hu : IsIdempotentElem u₀) : A₁ →ₙ+* A₀ ⊗[k] A₁ where
  toFun b := u₀ ⊗ₜ b
  map_zero' := TensorProduct.tmul_zero _ _
  map_add' := TensorProduct.tmul_add _
  map_mul' b b' := by rw [Algebra.TensorProduct.tmul_mul_tmul, hu.eq]

theorem blockInFirst_apply {u₀ : A₀} (hu : IsIdempotentElem u₀) (b : A₁) :
    blockInFirst (k := k) hu b = u₀ ⊗ₜ b :=
  rfl

/-- Below `f₀ ⊗ f₁` and above an idempotent of the first block the elements are free on the right
over the second block, on a basis of the first. -/
theorem exists_isRightFree_blockInFirst {u₀ : A₀} (hu : IsIdempotentElem u₀)
    (hf₀ : IsIdempotentElem f₀) (hf₁ : IsIdempotentElem f₁) :
    ∃ (ι : Type u) (w : ι → A₀ ⊗[k] A₁),
      IsRightFree (blockInFirst (k := k) hu) (f₀ ⊗ₜ[k] f₁) (fun _ : ι => f₁) w := by
  classical
  let pr : A₀ →ₗ[k] A₀ := (LinearMap.mulLeft k f₀).comp (LinearMap.mulRight k u₀)
  have hpr : ∀ a, pr a = f₀ * (a * u₀) := fun a => rfl
  let V := LinearMap.range pr
  have hV : ∀ x : V, f₀ * x.1 = x.1 ∧ x.1 * u₀ = x.1 := by
    rintro ⟨_, a, rfl⟩
    refine ⟨?_, ?_⟩
    · show f₀ * pr a = pr a
      rw [hpr, ← mul_assoc, hf₀.eq]
    · show pr a * u₀ = pr a
      rw [hpr, mul_assoc, mul_assoc, hu.eq]
  let b := Module.Basis.ofVectorSpace k V
  let T := TensorProduct.equivFinsuppOfBasisLeft (N := A₁) b
  let inc : V ⊗[k] A₁ →ₗ[k] A₀ ⊗[k] A₁ := LinearMap.rTensor A₁ V.subtype
  have hinj : Function.Injective inc :=
    Module.Flat.rTensor_preserves_injective_linearMap V.subtype V.injective_subtype
  have hsum : ∀ c : Module.Basis.ofVectorSpaceIndex k V →₀ A₁, (∀ m, f₁ * c m = c m) →
      c.sum (fun m r => ((b m).1 ⊗ₜ[k] f₁) * blockInFirst (k := k) hu r) = inc (T.symm c) := by
    intro c hc
    rw [show T.symm c = c.sum fun m r => b m ⊗ₜ[k] r from
      TensorProduct.equivFinsuppOfBasisLeft_symm_apply b c, map_finsuppSum]
    refine Finsupp.sum_congr fun m _ => ?_
    rw [blockInFirst_apply, Algebra.TensorProduct.tmul_mul_tmul, (hV (b m)).2, hc]
    rfl
  refine ⟨_, fun m => (b m).1 ⊗ₜ[k] f₁, ⟨fun _ => hf₁, fun m => ?_, fun m => ?_,
    fun y h₁ h₂ => ?_, fun c hc h => ?_⟩⟩
  · rw [Algebra.TensorProduct.tmul_mul_tmul, (hV (b m)).1, hf₁.eq]
  · rw [blockInFirst_apply, Algebra.TensorProduct.tmul_mul_tmul, (hV (b m)).2, hf₁.eq]
  · let p : A₀ ⊗[k] A₁ →ₗ[k] V ⊗[k] A₁ :=
      TensorProduct.map pr.rangeRestrict (LinearMap.mulLeft k f₁)
    have hp : ∀ z, inc (p z) = (f₀ ⊗ₜ f₁) * (z * (u₀ ⊗ₜ 1)) := fun z => by
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul a r =>
        rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
        rfl
      | add z z' hz hz' => rw [map_add, map_add, hz, hz', add_mul, mul_add]
    have key : ∀ (z : A₀ ⊗[k] A₁) m, f₁ * T (p z) m = T (p z) m := fun z m => by
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul a r =>
        show f₁ * T (_ ⊗ₜ (f₁ * r)) m = T (_ ⊗ₜ (f₁ * r)) m
        rw [TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply, mul_smul_comm, ← mul_assoc,
          hf₁.eq]
      | add z z' hz hz' => rw [map_add, map_add, Finsupp.add_apply, mul_add, hz, hz']
    refine ⟨T (p y), key y, ?_⟩
    rw [hsum _ (key y), LinearEquiv.symm_apply_apply, hp, ← mul_assoc, h₁]
    exact h₂
  · rw [hsum c hc] at h
    exact T.symm.injective ((hinj (h.trans (map_zero inc).symm)).trans (map_zero _).symm)

/-- **The vanishing for the module of two blocks.** -/
theorem isTorAcyclic_twoBlockModule {u₀ : A₀} {v : A₁} (hu : IsIdempotentElem u₀)
    {hv : IsIdempotentElem v} {huv : IsIdempotentElem (u₀ ⊗ₜ[k] v)} (h₁ : u₀ * f₀ = u₀)
    (h₂ : f₀ * u₀ = u₀)
    (hY : IsTorAcyclic hf₁.Corner Y
      (Strip (NonUnitalRingHom.id A₁) hf₁ (NonUnitalRingHom.id A₁) hv)) :
    letI := twoBlockModule (hf₀ := hf₀) (hf₁ := hf₁) hf L Y
    IsTorAcyclic hf.Corner (L ⊗[k] Y)
      (Strip (NonUnitalRingHom.id (A₀ ⊗[k] A₁)) hf (NonUnitalRingHom.id (A₀ ⊗[k] A₁)) huv) := by
  classical
  let := twoBlockModule (hf₀ := hf₀) (hf₁ := hf₁) hf L Y
  obtain ⟨ι, w, hfree⟩ := exists_isRightFree_blockInFirst (k := k) hu hf₀ hf₁
  have hl : (u₀ ⊗ₜ[k] f₁) * (f₀ ⊗ₜ f₁) = u₀ ⊗ₜ f₁ := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, h₁, hf₁.eq]
  have hr : (f₀ ⊗ₜ[k] f₁) * (u₀ ⊗ₜ f₁) = u₀ ⊗ₜ f₁ := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, h₂, hf₁.eq]
  refine isTorAcyclic_piece (j' := blockInFirst (k := k) hu) (hf' := hf₁) (hv' := hv)
    (blockInFirst_apply hu v) hfree (fun _ => ⟨hf₁.eq, hf₁.eq⟩) hl hr ?_
  let S := Strip (NonUnitalRingHom.id (A₀ ⊗[k] A₁)) hf (blockInFirst (k := k) hu) hf₁
  have hmem : ∀ x : S, (f₀ ⊗ₜ f₁) * x.val = x.val ∧ x.val * (f₀ ⊗ₜ f₁) = x.val :=
    fun x => ⟨x.left_val, by rw [← x.val_right, mul_assoc]; exact congrArg (x.val * ·) hl⟩
  -- the product inside the corner
  let act : BalancedTensorProduct hf.Corner (L ⊗[k] Y) S →+ L ⊗[k] Y :=
    lift (AddMonoidHom.mk' (fun m => AddMonoidHom.mk' (fun x => blockAct hf₀ hf₁ L Y x.val m)
        fun x y => by
          show blockAct hf₀ hf₁ L Y (x.val + y.val) m = _
          rw [map_add]
          rfl)
        fun m m' => AddMonoidHom.ext fun x => map_add (blockAct hf₀ hf₁ L Y (Strip.val x)) m m')
      fun m c x => by
        show blockAct hf₀ hf₁ L Y x.val (blockAct hf₀ hf₁ L Y (cornerVal c) m) =
          blockAct hf₀ hf₁ L Y ((c • x : S).val) m
        rw [Strip.val_smul, NonUnitalRingHom.id_apply, ← Module.End.mul_apply, ← blockAct_mul,
          mul_assoc, (hmem x).1]
  let b := Module.Basis.ofVectorSpace k L
  let coord := fun i => (TensorProduct.lid k Y).toLinearMap ∘ₗ LinearMap.rTensor Y (b.coord i)
  let y₀ : S := Strip.mk (u₀ ⊗ₜ[k] f₁) hr
    (show (u₀ ⊗ₜ[k] f₁) * (u₀ ⊗ₜ f₁) = _ by
      rw [Algebra.TensorProduct.tmul_mul_tmul, hu.eq, hf₁.eq])
  let s : ∀ i, BalancedTensorProduct hf.Corner (L ⊗[k] Y) S →ₗ[hf₁.Cornerᵐᵒᵖ] Y := fun i =>
    { toFun := fun z => coord i (act z)
      map_add' := fun z z' => by rw [map_add, map_add]
      map_smul' := fun c z => by
        induction z using tmul_induction with
        | zero => simp
        | add p q hp hq =>
          simp only [smul_add, map_add, RingHom.id_apply] at hp hq ⊢
          rw [hp, hq]
        | tmul m x =>
          obtain ⟨c⟩ := c
          show coord i (blockAct hf₀ hf₁ L Y (x.val * (u₀ ⊗ₜ cornerVal c)) m) =
            op c • coord i (blockAct hf₀ hf₁ L Y x.val m)
          have hx : x.val * (u₀ ⊗ₜ[k] f₁) = x.val := x.val_right
          rw [show x.val * (u₀ ⊗ₜ[k] cornerVal c) = x.val * (f₀ ⊗ₜ f₁) * (u₀ ⊗ₜ cornerVal c) by
            rw [(hmem x).2], blockAct_mul, Module.End.mul_apply]
          conv_rhs => rw [← hx, show x.val * (u₀ ⊗ₜ[k] f₁) = x.val * (f₀ ⊗ₜ f₁) * (u₀ ⊗ₜ f₁) by
            rw [(hmem x).2], blockAct_mul, Module.End.mul_apply]
          rw [blockAct_tmul, blockAct_tmul, cornerAct_unit]
          induction blockAct hf₀ hf₁ L Y x.val m using TensorProduct.induction_on with
          | zero => simp
          | add p q hp hq => simp only [map_add, smul_add, hp, hq]
          | tmul ℓ y =>
            simp only [coord, TensorProduct.map_tmul, LinearMap.coe_comp, Function.comp_apply,
              LinearMap.rTensor_tmul, LinearEquiv.coe_coe, TensorProduct.lid_tmul,
              cornerAct_corner, Module.End.one_apply, smul_comm] }
  let r : ∀ _ : Module.Basis.ofVectorSpaceIndex k L,
      Y →ₗ[hf₁.Cornerᵐᵒᵖ] BalancedTensorProduct hf.Corner (L ⊗[k] Y) S := fun i =>
    { toFun := fun y => tmulHom hf.Corner _ S (b i ⊗ₜ y) y₀
      map_add' := fun y y' => by rw [TensorProduct.tmul_add, map_add]; rfl
      map_smul' := fun c y => by
        obtain ⟨c⟩ := c
        show tmulHom hf.Corner _ S (b i ⊗ₜ (op c • y)) y₀ =
          tmulHom hf.Corner _ S (b i ⊗ₜ y) (op c • y₀)
        let d : hf.Corner := toCorner hf (f₀ ⊗ₜ cornerVal c)
          (by rw [Algebra.TensorProduct.tmul_mul_tmul, hf₀.eq, mul_cornerVal])
          (by rw [Algebra.TensorProduct.tmul_mul_tmul, hf₀.eq, cornerVal_mul_self])
        have hd : b i ⊗ₜ[k] (op c • y) = op d • (b i ⊗ₜ[k] y) := by
          show _ = blockAct hf₀ hf₁ L Y (f₀ ⊗ₜ cornerVal c) (b i ⊗ₜ y)
          rw [blockAct_tmul, cornerAct_unit, TensorProduct.map_tmul, cornerAct_corner]
          rfl
        rw [hd, tmulHom_balanced]
        refine congrArg _ (Strip.ext ?_)
        show (f₀ ⊗ₜ[k] cornerVal c) * (u₀ ⊗ₜ f₁) = (u₀ ⊗ₜ f₁) * (u₀ ⊗ₜ cornerVal c)
        rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, h₂, hu.eq,
          cornerVal_mul_self, mul_cornerVal] }
  refine fun n => TorVanishes.of_family_left s r (fun z => ?_) fun _ => hY n
  induction z using tmul_induction with
  | zero => exact ⟨∅, fun T _ => by simp⟩
  | add p q hp hq =>
    obtain ⟨Sp, hSp⟩ := hp
    obtain ⟨Sq, hSq⟩ := hq
    exact ⟨Sp ∪ Sq, fun T hT => by
      simp only [map_add, Finset.sum_add_distrib, hSp T (Finset.union_subset_left hT),
        hSq T (Finset.union_subset_right hT)]⟩
  | tmul m x =>
    let e := TensorProduct.equivFinsuppOfBasisLeft (N := Y) b
    let z := blockAct hf₀ hf₁ L Y x.val m
    refine ⟨(e z).support, fun T hT => ?_⟩
    have hz : ∑ i ∈ T, b i ⊗ₜ[k] coord i z = z := by
      conv_rhs => rw [← e.symm_apply_apply z, TensorProduct.equivFinsuppOfBasisLeft_symm_apply,
        Finsupp.sum_of_support_subset _ hT _ fun i _ => TensorProduct.tmul_zero _ _]
      exact Finset.sum_congr rfl fun i _ => congrArg _
        (TensorProduct.equivFinsuppOfBasisLeft_apply b z i).symm
    show ∑ i ∈ T, tmulHom hf.Corner _ S (b i ⊗ₜ coord i z) y₀ = tmulHom hf.Corner _ S m x
    rw [← AddMonoidHom.finsetSum_apply, ← map_sum, hz]
    let d : hf.Corner := toCorner hf x.val (hmem x).1 (hmem x).2
    show tmulHom hf.Corner _ S (op d • m) y₀ = _
    rw [tmulHom_balanced]
    exact congrArg _ (Strip.ext x.val_right)

end FloerLinks.Webster

end
