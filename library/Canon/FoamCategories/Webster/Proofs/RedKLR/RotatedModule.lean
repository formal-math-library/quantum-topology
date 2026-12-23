/-
Modules of diagrams with a block in front below.
-/
import Canon.FoamCategories.Webster.Proofs.RedKLR.RotatedShuffles
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.TensorProduct.Free

/-!
# The module of diagrams with a block in front

A module over a ring onto which the diagrams of a block at an idempotent `u` map may consist of the
diagrams with the block at `u` in front of colours `v` below, up to what is killed in the left and
the right part above, the block acting below. Then it is the sum over the shuffles of `v` of the
tensor products of what is left in the left part with the modules of the diagrams of the right part
above the block with straight strands. So it is projective if these are.

## Main results

* `FloerLinks.Webster.RedKLR.exists_rotatedEquiv`: the decomposition.
* `FloerLinks.Webster.RedKLR.projective_rotated`: so the module is projective.
-/

noncomputable section

namespace FloerLinks.Webster.RedKLR

universe u v w w'

open Canon.KLR MulOpposite
open scoped TensorProduct Classical

variable {I : Type u} {D : Canon.CartanDatum I} {k : Type v} [Field k]
  {P : Canon.KLRParameters D k} {ν ν' μ : I →₀ ℕ} {v : Canon.KLR.Seq (ν + μ)}

/-- The column in front is an idempotent. -/
theorem frontColumn_mul_self :
    frontColumn P ν' v * frontColumn P ν' v = frontColumn P ν' v := by
  rw [frontColumn, Finset.sum_mul]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.mul_sum, Finset.sum_eq_single t]
  · exact e_mul_self P _
  · exact fun t' _ ht => e_mul_of_ne P fun e' => ht (frontSeq_injective e').1.symm
  · simp

/-- A combination over the rotations begins and ends in the column. -/
theorem concatUnit_mul_rotatedSum_mul_frontColumn
    (c : Shuffle ν μ v → KLRAlgebra P ν ⊗[k] KLRAlgebra P (ν' + μ)) :
    concatUnit P ν (ν' + μ) * rotatedSum v c * frontColumn P ν' v = rotatedSum v c := by
  rw [rotatedSum, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun g _ => by
    rw [← mul_assoc, concatUnit_mul_juxtapose, mul_assoc, mul_assoc _ (frontColumn P ν' v),
      frontColumn_mul_self]

/-- Straight strands pass a diagram of the block. -/
theorem blockBeside_mul_juxtapose (g : Shuffle ν μ v) (d : KLRAlgebra P ν') :
    juxtapose P ν' μ (d ⊗ₜ 1) * blockBeside P v g =
      blockBeside P v g * juxtapose P ν' μ (d ⊗ₜ 1) := by
  rw [blockBeside, ← map_mul, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul,
    Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, one_mul, mul_one]

variable (P) in
/-- What is left in the left part at the colours of a shuffle. -/
abbrev leftQuotient (X : Submodule k (KLRAlgebra P ν)) (g : Shuffle ν μ v) :
    Submodule k (KLRAlgebra P ν ⧸ X) :=
  LinearMap.range (X.mkQ ∘ₗ LinearMap.mulRight k (e P g.leftSeq))

variable (P ν ν') in
/-- The column in front, cut by a diagram of the block. -/
def blockColumn (v : Canon.KLR.Seq (ν + μ)) (u : KLRAlgebra P ν') :
    KLRAlgebra P (ν + (ν' + μ)) :=
  frontColumn P ν' v * frontLift P ν ν' μ u

/-- Diagrams of the block fixed by `u` pass the cut column. -/
theorem blockColumn_mul_frontLift (v : Canon.KLR.Seq (ν + μ)) {u d : KLRAlgebra P ν'}
    (hd : u * d = d) (hd' : d * u = d) :
    blockColumn P ν ν' v u * frontLift P ν ν' μ d =
      frontLift P ν ν' μ d * blockColumn P ν ν' v u := by
  rw [blockColumn, mul_assoc, ← frontLift_mul, hd, ← frontLift_mul_frontColumn, ← mul_assoc,
    frontLift_mul_frontColumn, mul_assoc, ← frontLift_mul, hd']

variable {X : Submodule k (KLRAlgebra P ν)} {Y : Submodule k (KLRAlgebra P (ν' + μ))}
  (hX : ∀ x ∈ X, ∀ r, x * r ∈ X) (hY : ∀ y ∈ Y, ∀ b, y * b ∈ Y)
  (hJ : ∀ (u : Canon.KLR.Seq ν) (i : I), ν' i ≠ 0 → u.1.head? = some i → ∀ r, r * e P u ∈ X)
  {A : Type w} [Ring A] {M : Type w'} [AddCommGroup M] [Module k M] [Module Aᵐᵒᵖ M]
  {M' : Shuffle ν μ v → Type w'} [∀ g, AddCommGroup (M' g)] [∀ g, Module k (M' g)]
  [∀ g, Module Aᵐᵒᵖ (M' g)] [∀ g, SMulCommClass k Aᵐᵒᵖ (M' g)]
  (u : KLRAlgebra P ν') (hu : u * u = u)
  (π : KLRAlgebra P ν' → A) (hπ : ∀ a, ∃ d, u * d * u = d ∧ π d = a)
  (q : ∀ g, KLRAlgebra P (ν' + μ) →ₗ[k] M' g) (hq : ∀ g, Function.Surjective (q g))
  (hq0 : ∀ g z, q g z = 0 ↔ z * (juxtapose P ν' μ (u ⊗ₜ 1) * blockBeside P v g) ∈ Y)
  (hqA : ∀ g z d, u * d * u = d → q g (z * juxtapose P ν' μ (d ⊗ₜ 1)) = op (π d) • q g z)
  (Θ : KLRAlgebra P (ν + (ν' + μ)) →ₗ[k] M)
  (hsurj : ∀ m, ∃ r, Θ (concatUnit P ν (ν' + μ) * r * blockColumn P ν ν' v u) = m)
  (hker : ∀ r, Θ (concatUnit P ν (ν' + μ) * r * blockColumn P ν ν' v u) = 0 ↔
    concatUnit P ν (ν' + μ) * r * blockColumn P ν ν' v u ∈ juxtaposeKilled X Y)
  (hA : ∀ r d, u * d * u = d →
    Θ (concatUnit P ν (ν' + μ) * r * blockColumn P ν ν' v u * frontLift P ν ν' μ d) =
      op (π d) • Θ (concatUnit P ν (ν' + μ) * r * blockColumn P ν ν' v u))

include hX hY hJ hu hπ hq hq0 hqA hsurj hker hA in
/-- **The module is the sum over the shuffles of what is left in the two parts.** -/
theorem exists_rotatedEquiv :
    ∃ Φ : (∀ g, M' g ⊗[k] leftQuotient P X g) ≃ₗ[Aᵐᵒᵖ] M,
      ∀ c : Shuffle ν μ v → KLRAlgebra P ν ⊗[k] KLRAlgebra P (ν' + μ),
        Φ (fun g => TensorProduct.comm k _ _ (TensorProduct.map
          (X.mkQ ∘ₗ LinearMap.mulRight k (e P g.leftSeq)).rangeRestrict (q g) (c g))) =
          Θ (rotatedSum v c * frontLift P ν ν' μ u) := by
  let T : ∀ g, KLRAlgebra P ν ⊗[k] KLRAlgebra P (ν' + μ) →ₗ[k] M' g ⊗[k] leftQuotient P X g :=
    fun g => (TensorProduct.comm k _ _).toLinearMap ∘ₗ TensorProduct.map
      (X.mkQ ∘ₗ LinearMap.mulRight k (e P g.leftSeq)).rangeRestrict (q g)
  let κ : (Shuffle ν μ v → KLRAlgebra P ν ⊗[k] KLRAlgebra P (ν' + μ)) →ₗ[k]
      ∀ g, M' g ⊗[k] leftQuotient P X g :=
    LinearMap.pi fun g => T g ∘ₗ LinearMap.proj g
  let Γ : (Shuffle ν μ v → KLRAlgebra P ν ⊗[k] KLRAlgebra P (ν' + μ)) →ₗ[k] M :=
    { toFun := fun c => Θ (rotatedSum v c * frontLift P ν ν' μ u)
      map_add' := fun c c' => by
        simp only [rotatedSum, Pi.add_apply, add_mul, map_add, Finset.sum_add_distrib]
      map_smul' := fun a c => by
        simp only [rotatedSum, Pi.smul_apply, smul_mul_assoc, map_smul, ← Finset.smul_sum,
          RingHom.id_apply] }
  have hTs : ∀ g, Function.Surjective (T g) := fun g m => by
    obtain ⟨m', hm'⟩ := (TensorProduct.comm k (leftQuotient P X g) (M' g)).surjective m
    obtain ⟨c, hc⟩ := TensorProduct.map_surjective
      (LinearMap.surjective_rangeRestrict (X.mkQ ∘ₗ LinearMap.mulRight k (e P g.leftSeq)))
      (hq g) m'
    exact ⟨c, (congrArg _ hc).trans hm'⟩
  have hκ : Function.Surjective κ := fun m => by
    choose c hc using fun g => hTs g (m g)
    exact ⟨c, funext hc⟩
  have hTt : ∀ g x y, T g (x ⊗ₜ y) = q g y ⊗ₜ
      (X.mkQ ∘ₗ LinearMap.mulRight k (e P g.leftSeq)).rangeRestrict x := fun g x y => rfl
  have hform : ∀ c, concatUnit P ν (ν' + μ) * rotatedSum v c * blockColumn P ν ν' v u =
      rotatedSum v c * frontLift P ν ν' μ u := fun c => by
    rw [blockColumn, ← mul_assoc, concatUnit_mul_rotatedSum_mul_frontColumn]
  have hcut : ∀ r c, concatUnit P ν (ν' + μ) * r * frontColumn P ν' v - rotatedSum v c ∈
      juxtaposeKilled X Y → concatUnit P ν (ν' + μ) * r * blockColumn P ν ν' v u -
        rotatedSum v c * frontLift P ν ν' μ u ∈ juxtaposeKilled X Y := fun r c h => by
    rw [blockColumn, ← mul_assoc, ← sub_mul]
    exact mul_mem_juxtaposeKilled _ _ h _
  have hmove : ∀ c d, rotatedSum v c * frontLift P ν ν' μ d -
      rotatedSum v (fun g => c g * (1 : KLRAlgebra P ν) ⊗ₜ juxtapose P ν' μ (d ⊗ₜ 1)) ∈
        juxtaposeKilled X Y := fun c d => rotatedSum_mul_frontLift_sub_mem hX hJ c d
  have hΓ : Function.Surjective Γ := fun m => by
    obtain ⟨r, rfl⟩ := hsurj m
    obtain ⟨c, hc⟩ := exists_rotatedSum_sub_mem (Y := Y) (v := v) hJ r
    refine ⟨c, (sub_eq_zero.1 ?_).symm⟩
    show Θ _ - Θ _ = 0
    rw [← map_sub, ← hform c, ← sub_mul, ← mul_sub, hker, mul_sub, sub_mul, hform]
    exact hcut r c hc
  have hT : ∀ g (c : KLRAlgebra P ν ⊗[k] KLRAlgebra P (ν' + μ)), T g c = 0 ↔
      TensorProduct.map X.mkQ Y.mkQ (c * e P g.leftSeq ⊗ₜ
        (juxtapose P ν' μ (u ⊗ₜ 1) * blockBeside P v g)) = 0 := fun g c => by
    set b := juxtapose P ν' μ (u ⊗ₜ 1) * blockBeside P v g
    obtain ⟨ι, hι⟩ := exists_comp_eq (q g) (Y.mkQ ∘ₗ LinearMap.mulRight k b)
      fun z hz => (Submodule.Quotient.mk_eq_zero Y).2 ((hq0 g z).1 hz)
    have hinj : Function.Injective ι := (injective_iff_map_eq_zero ι).2 fun m hm => by
      obtain ⟨z, rfl⟩ := hq g m
      exact (hq0 g z).2 ((Submodule.Quotient.mk_eq_zero Y).1
        ((LinearMap.congr_fun hι z).symm.trans hm))
    have e1 : TensorProduct.map X.mkQ Y.mkQ ∘ₗ LinearMap.mulRight k
          (e P g.leftSeq ⊗ₜ b) =
        TensorProduct.map (leftQuotient P X g).subtype ι ∘ₗ
          (TensorProduct.comm k _ _).toLinearMap ∘ₗ T g := TensorProduct.ext' fun a z => by
      have e2 := LinearMap.congr_fun hι z
      simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.mulRight_apply,
        Submodule.mkQ_apply] at e2
      show TensorProduct.map X.mkQ Y.mkQ (a ⊗ₜ z * e P g.leftSeq ⊗ₜ b) = _
      rw [Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.map_tmul, Submodule.mkQ_apply,
        Submodule.mkQ_apply, ← e2]
      rfl
    rw [← LinearMap.mulRight_apply (R := k), ← LinearMap.comp_apply, e1, LinearMap.comp_apply,
      LinearMap.comp_apply]
    have hmap := TensorProduct.map_injective_of_flat_flat (leftQuotient P X g).subtype ι
      (Submodule.injective_subtype _) hinj
    rw [← map_zero (TensorProduct.map (leftQuotient P X g).subtype ι), hmap.eq_iff]
    simp [T]
  have hker' : LinearMap.ker κ = LinearMap.ker Γ := by
    ext c
    simp only [LinearMap.mem_ker]
    have hg : ∀ g, c g * (1 : KLRAlgebra P ν) ⊗ₜ juxtapose P ν' μ (u ⊗ₜ 1) *
        e P g.leftSeq ⊗ₜ blockBeside P v g =
          c g * e P g.leftSeq ⊗ₜ (juxtapose P ν' μ (u ⊗ₜ 1) * blockBeside P v g) := fun g => by
      rw [mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    constructor
    · intro hc
      show Θ (rotatedSum v c * frontLift P ν ν' μ u) = 0
      rw [← hform c, hker, hform]
      refine sub_add_cancel (G := KLRAlgebra P (ν + (ν' + μ))) (rotatedSum v c * _)
        (rotatedSum v _) ▸ add_mem (hmove c u) ?_
      exact sum_mem fun g _ => Submodule.subset_span
        ⟨_, _, (congrArg _ (hg g)).trans ((hT g _).1 (congrFun hc g)), rfl⟩
    · intro hc
      refine funext fun g => (hT g _).2 ((congrArg _ (hg g)).symm.trans
        (map_mkQ_eq_zero_of_rotatedSum_mem hX hY
          (fun g => c g * (1 : KLRAlgebra P ν) ⊗ₜ juxtapose P ν' μ (u ⊗ₜ 1)) ?_ g))
      have h' : rotatedSum v c * frontLift P ν ν' μ u ∈ juxtaposeKilled X Y := by
        rw [← hform c, ← hker, hform]
        exact hc
      simpa using sub_mem h' (hmove c u)
  let e₀ : (∀ g, M' g ⊗[k] leftQuotient P X g) ≃ₗ[k] M :=
    ((LinearMap.quotKerEquivOfSurjective κ hκ).symm.trans
      (Submodule.quotEquivOfEq _ _ hker')).trans (LinearMap.quotKerEquivOfSurjective Γ hΓ)
  have he₀ : ∀ c, e₀ (κ c) = Γ c := fun c => by
    have : (LinearMap.quotKerEquivOfSurjective κ hκ).symm (κ c) = Submodule.Quotient.mk c := by
      rw [LinearEquiv.symm_apply_eq, LinearMap.quotKerEquivOfSurjective_apply_mk]
    simp only [e₀, LinearEquiv.trans_apply, this, Submodule.quotEquivOfEq_mk,
      LinearMap.quotKerEquivOfSurjective_apply_mk]
  refine ⟨{ e₀.toAddEquiv with map_smul' := fun a m => ?_ }, fun c => he₀ c⟩
  obtain ⟨c, rfl⟩ := hκ m
  obtain ⟨a⟩ := a
  obtain ⟨d, hd, rfl⟩ := hπ a
  have hud : u * d = d := by conv_lhs => rw [← hd, ← mul_assoc, ← mul_assoc, hu]
                             exact hd
  have hdu : d * u = d := by conv_lhs => rw [← hd, mul_assoc, hu]
                             exact hd
  show e₀ (op (π d) • κ c) = op (π d) • e₀ (κ c)
  have hsT : ∀ g z, op (π d) • T g z =
      T g (z * (1 : KLRAlgebra P ν) ⊗ₜ juxtapose P ν' μ (d ⊗ₜ 1)) := fun g z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [add_mul, map_add, map_add, smul_add, hx, hy]
    | tmul x y =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
      rw [hTt, hTt, TensorProduct.smul_tmul', hqA _ _ _ hd]
  have hsm : op (π d) • κ c =
      κ fun g => c g * (1 : KLRAlgebra P ν) ⊗ₜ juxtapose P ν' μ (d ⊗ₜ 1) :=
    funext fun g => hsT g (c g)
  rw [hsm, he₀, he₀]
  show Θ _ = op (π d) • Θ _
  rw [← hform c, ← hA _ _ hd, hform]
  refine (sub_eq_zero.1 ?_).symm
  rw [← map_sub]
  have hmem := mul_mem_juxtaposeKilled _ _ (hmove c d) (frontLift P ν ν' μ u)
  set c' : Shuffle ν μ v → KLRAlgebra P ν ⊗[k] KLRAlgebra P (ν' + μ) :=
    fun g => c g * (1 : KLRAlgebra P ν) ⊗ₜ juxtapose P ν' μ (d ⊗ₜ 1)
  rw [sub_mul, mul_assoc, ← frontLift_mul, hdu] at hmem
  have e1 : rotatedSum v c * frontLift P ν ν' μ u * frontLift P ν ν' μ d =
      rotatedSum v c * frontLift P ν ν' μ d := by rw [mul_assoc, ← frontLift_mul, hud]
  have hf : concatUnit P ν (ν' + μ) * (rotatedSum v c * frontLift P ν ν' μ d - rotatedSum v c') *
      blockColumn P ν ν' v u = rotatedSum v c * frontLift P ν ν' μ d -
        rotatedSum v c' * frontLift P ν ν' μ u := by
    rw [mul_sub, sub_mul, hform, ← mul_assoc, mul_assoc _ (frontLift P ν ν' μ d),
      ← blockColumn_mul_frontLift v hud hdu, ← mul_assoc, hform, e1]
  rw [e1, ← hf, hker, hf]
  exact hmem

include hX hY hJ hu hπ hq hq0 hqA hsurj hker hA in
/-- **The module is projective over the block below if those of the right part are.** -/
theorem projective_rotated [Algebra k A] [∀ g, IsScalarTower k Aᵐᵒᵖ (M' g)]
    [∀ g, Module.Projective Aᵐᵒᵖ (M' g)] : Module.Projective Aᵐᵒᵖ M := by
  obtain ⟨Φ, -⟩ := exists_rotatedEquiv hX hY hJ u hu π hπ q hq hq0 hqA Θ hsurj hker hA
  have : Module.Projective Aᵐᵒᵖ (∀ g, M' g ⊗[k] leftQuotient P X g) :=
    Module.Projective.of_equiv
      (DFinsupp.linearEquivFunOnFintype (R := Aᵐᵒᵖ) (M := fun g => M' g ⊗[k] leftQuotient P X g))
  exact Module.Projective.of_equiv Φ

end FloerLinks.Webster.RedKLR

end
