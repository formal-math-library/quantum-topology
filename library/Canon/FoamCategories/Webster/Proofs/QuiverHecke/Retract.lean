/-
Lemmas only: a retraction over the cyclotomic quotient where the loop degree is negative.
-/
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.KLR.Cyclotomic.CornerTower

/-!
# Splitting the last strand where the loop degree is negative

If the loops of colour `i` round strands of weight `μ` have negative degree, the cyclotomic
quotient has a central tensor whose counit is the idempotent of `μ`.  So a map onto a module of
weight `μ` has a linear section as soon as it lifts the colour `i` of the last strand compatibly
with fewer strands.  A second algebra acts throughout as a spectator.

## Main results

* `FloerLinks.Webster.QuiverHecke.exists_central_tensor`
* `FloerLinks.Webster.QuiverHecke.exists_section_of_loopDegree_neg`
-/

noncomputable section

open Canon.KLR Canon.KLR.SizeAlgebra
open scoped TensorProduct

namespace FloerLinks.Webster.QuiverHecke

universe u v

variable {I : Type u} [Fintype I] {D : Canon.CartanDatum I} {k : Type v} [Field k]
  {P : Canon.KLRParameters D k}

/-- **A central tensor.** Where the loop degree is negative some tensor commutes with the quotient
and has the idempotent of the weight as its counit of the colour. -/
theorem exists_central_tensor {n : ℕ} {a : I → Polynomial k} {i : I} (hmonic : (a i).Monic)
    (μ : SizeWeight I (n + 1)) (hd : loopDegree D a i μ.1 < 0) :
    ∃ t : MixedTensor P n a, (∀ z, mixedMulLeft z t = mixedMulRight P n a z t) ∧
      dottedCounit P n a i 0 t = cyclotomicMk P (n + 1) a (weightIdem P (n + 1) μ) := by
  set e := cyclotomicMk P (n + 1) a (weightIdem P (n + 1) μ) with he
  have hee : e * e = e := cyclotomicMk_weightIdem_mul_self μ
  have hempty : IsEmpty (Fin (loopDegree D a i μ.1).toNat) := by
    rw [Int.toNat_of_nonpos hd.le]
    infer_instance
  obtain ⟨⟨t, c⟩, ht, -, hmap, hv⟩ := exists_mixedMap_add_eq (P := P) (n := n) hmonic μ
    (Y := 0) (map_zero _)
    (v := fun l : Fin (-loopDegree D a i μ.1).toNat => if (l : ℕ) = 0 then e else 0)
    fun l => by split_ifs <;> simp [← he, hee]
  rw [Finset.univ_eq_empty, Finset.sum_empty, add_zero] at hmap
  refine ⟨t, fun z => sub_eq_zero.1 ?_, by
    simpa using hv ⟨0, by omega⟩⟩
  refine (eq_zero_of_mixedMap_add_eq_zero hmonic μ (c := 0) ?_ (fun l => zero_mul _) ?_
    fun l => ?_).1
  · rw [map_sub, mixedProj_mixedMulLeft, mixedProj_mixedMulRight, ht]
  · rw [map_sub, mixedMap_mixedMulLeft, mixedMap_mixedMulRight, hmap]
    simp
  · rw [map_sub, dottedCounit_mixedMulLeft, dottedCounit_mixedMulRight, hv, sub_eq_zero]
    split_ifs
    · exact (commute_cyclotomicMk_weightIdem μ z).eq.symm
    · simp

variable {n : ℕ} {a : I → Polynomial k} {S : Type*} [Ring S] [Algebra k S]

/-- A module with the bottom relation is a module over the cyclotomic quotient, beside the
spectator. -/
theorem exists_quotient_action {M : Type*} [AddCommGroup M]
    [Module (S ⊗[k] SizeAlgebra P (n + 1)) M] [Module k M]
    [IsScalarTower k (S ⊗[k] SizeAlgebra P (n + 1)) M]
    (hM : ∀ x : M, ((1 : S) ⊗ₜ[k] bottom P a : S ⊗[k] SizeAlgebra P (n + 1)) • x = 0) :
    ∃ ρ : CyclotomicAlgebra P (n + 1) a →ₐ[k] Module.End k M,
      (∀ r x, ρ (cyclotomicMk P (n + 1) a r) x =
        ((1 : S) ⊗ₜ[k] r : S ⊗[k] SizeAlgebra P (n + 1)) • x) ∧
      ∀ (σ : S) z x, ρ z ((σ ⊗ₜ[k] (1 : SizeAlgebra P (n + 1))) • x) =
        (σ ⊗ₜ[k] (1 : SizeAlgebra P (n + 1))) • ρ z x := by
  let g : SizeAlgebra P (n + 1) →ₐ[k] Module.End k M :=
    (Algebra.lsmul k k M (A := S ⊗[k] SizeAlgebra P (n + 1))).comp
      Algebra.TensorProduct.includeRight
  have hg : ∀ r ∈ cyclotomicIdeal P (n + 1) a, g r = 0 := fun r hr => LinearMap.ext fun x =>
    cyclotomicIdeal_induction (motive := fun r => ∀ x, g r x = 0) (fun x => by simp)
      (fun y z hy hz x => by simp [map_add, hy, hz]) (fun r s x => by
        simp only [map_mul, Module.End.mul_apply]
        show g r (((1 : S) ⊗ₜ[k] bottom P a : S ⊗[k] SizeAlgebra P (n + 1)) • g s x) = _
        rw [hM, map_zero]) hr x
  refine ⟨Ideal.Quotient.liftₐ _ g hg, fun r x => rfl, fun σ z x => ?_⟩
  obtain ⟨z, rfl⟩ := cyclotomicMk_surjective z
  show ((1 : S) ⊗ₜ[k] z : S ⊗[k] SizeAlgebra P (n + 1)) • (σ ⊗ₜ[k] (1 : SizeAlgebra P (n + 1))) • x
    = (σ ⊗ₜ[k] (1 : SizeAlgebra P (n + 1))) •
      ((1 : S) ⊗ₜ[k] z : S ⊗[k] SizeAlgebra P (n + 1)) • x
  simp only [smul_smul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]

/-- **A section where the loop degree is negative.** -/
theorem exists_section_of_loopDegree_neg {i : I} (hmonic : (a i).Monic)
    (μ : SizeWeight I (n + 1)) (hd : loopDegree D a i μ.1 < 0) {M C : Type*}
    [AddCommGroup M] [Module (S ⊗[k] SizeAlgebra P (n + 1)) M] [Module k M]
    [IsScalarTower k (S ⊗[k] SizeAlgebra P (n + 1)) M]
    [AddCommGroup C] [Module (S ⊗[k] SizeAlgebra P (n + 1)) C] [Module k C]
    [IsScalarTower k (S ⊗[k] SizeAlgebra P (n + 1)) C]
    (hμ : ∀ x : M, ((1 : S) ⊗ₜ[k] weightIdem P (n + 1) μ : S ⊗[k] SizeAlgebra P (n + 1)) • x = x)
    (hM : ∀ x : M, ((1 : S) ⊗ₜ[k] bottom P a : S ⊗[k] SizeAlgebra P (n + 1)) • x = 0)
    (hC : ∀ y : C, ((1 : S) ⊗ₜ[k] bottom P a : S ⊗[k] SizeAlgebra P (n + 1)) • y = 0)
    (r : C →ₗ[S ⊗[k] SizeAlgebra P (n + 1)] M) (f : M →ₗ[k] C)
    (hr : ∀ x, r (f x) = ((1 : S) ⊗ₜ[k] colour P n i : S ⊗[k] SizeAlgebra P (n + 1)) • x)
    (hf : ∀ (s : SizeAlgebra P n) x,
      f (((1 : S) ⊗ₜ[k] addStrand P n s : S ⊗[k] SizeAlgebra P (n + 1)) • x) =
        ((1 : S) ⊗ₜ[k] addStrand P n s : S ⊗[k] SizeAlgebra P (n + 1)) • f x)
    (hS : ∀ (σ : S) x, f ((σ ⊗ₜ[k] (1 : SizeAlgebra P (n + 1))) • x) =
      (σ ⊗ₜ[k] (1 : SizeAlgebra P (n + 1))) • f x) :
    ∃ s : M →ₗ[S ⊗[k] SizeAlgebra P (n + 1)] C, ∀ x, r (s x) = x := by
  obtain ⟨t, hcentral, hcounit⟩ := exists_central_tensor (P := P) hmonic μ hd
  obtain ⟨ρM, hρM, hρMS⟩ := exists_quotient_action hM
  obtain ⟨ρC, hρC, hρCS⟩ := exists_quotient_action hC
  have hbal : ∀ (b : CyclotomicAlgebra P n a) (x : M),
      f (ρM (addStrandQuot P n a b) x) = ρC (addStrandQuot P n a b) (f x) := fun b x => by
    obtain ⟨b, rfl⟩ := cyclotomicMk_surjective b
    rw [addStrandQuot_mk, hρM, hρC, hf]
  let β : MixedTensor P n a →ₗ[k] M →ₗ[k] C := Canon.BalancedTensor.lift
    (LinearMap.mk₂ k (fun u v => (ρC u).comp (f.comp (ρM v)))
      (fun u u' v => by simp [LinearMap.add_comp])
      (fun c u v => by simp [LinearMap.smul_comp])
      (fun u v v' => by simp [LinearMap.comp_add])
      fun c u v => by simp [LinearMap.comp_smul])
    fun u b v => LinearMap.ext fun x => by
      show ρC (u * addStrandQuot P n a b) (f (ρM v x)) =
        ρC u (f (ρM (addStrandQuot P n a b * v) x))
      rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, hbal]
  have hpure : ∀ u v x, β (mixedTmul P n a u v) x = ρC u (f (ρM v x)) := fun u v x => rfl
  have hleft : ∀ z t x, β (mixedMulLeft z t) x = ρC z (β t x) := fun z t x => by
    induction t using Canon.BalancedTensor.induction with
    | zero => simp
    | pure u v =>
      change β (mixedMulLeft z (mixedTmul P n a u v)) x = ρC z (β (mixedTmul P n a u v) x)
      rw [mixedMulLeft_tmul, hpure, hpure, map_mul, Module.End.mul_apply]
    | add s t hs ht => simp only [map_add, LinearMap.add_apply, hs, ht]
  have hright : ∀ z t x, β (mixedMulRight P n a z t) x = β t (ρM z x) := fun z t x => by
    induction t using Canon.BalancedTensor.induction with
    | zero => simp
    | pure u v =>
      change β (mixedMulRight P n a z (mixedTmul P n a u v)) x = β (mixedTmul P n a u v) (ρM z x)
      rw [mixedMulRight_tmul, hpure, hpure, map_mul, Module.End.mul_apply]
    | add s t hs ht => simp only [map_add, LinearMap.add_apply, hs, ht]
  have hspect : ∀ t (σ : S) x, β t ((σ ⊗ₜ[k] (1 : SizeAlgebra P (n + 1))) • x) =
      (σ ⊗ₜ[k] (1 : SizeAlgebra P (n + 1))) • β t x := fun t σ x => by
    induction t using Canon.BalancedTensor.induction with
    | zero => simp
    | pure u v =>
      change β (mixedTmul P n a u v) _ = _ • β (mixedTmul P n a u v) x
      rw [hpure, hpure, hρMS, hS, hρCS]
    | add s t hs ht => simp only [map_add, LinearMap.add_apply, smul_add, hs, ht]
  have hreval : ∀ t x, r (β t x) = ρM (dottedCounit P n a i 0 t) x := fun t x => by
    induction t using Canon.BalancedTensor.induction with
    | zero => simp
    | pure u v =>
      change r (β (mixedTmul P n a u v) x) = ρM (dottedCounit P n a i 0 (mixedTmul P n a u v)) x
      obtain ⟨u, rfl⟩ := cyclotomicMk_surjective u
      rw [hpure, dottedCounit_tmul, map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply,
        hρC, map_smul, hr, hρM, hρM, pow_zero, one_mul]
    | add s t hs ht => simp only [map_add, LinearMap.add_apply, hs, ht]
  have hlin : ∀ z x, β t (ρM z x) = ρC z (β t x) := fun z x => by
    rw [← hright, ← hcentral, hleft]
  refine ⟨⟨⟨β t, map_add _⟩, fun w x => ?_⟩, fun x => ?_⟩
  · show β t (w • x) = w • β t x
    induction w using TensorProduct.induction_on with
    | zero =>
      exact (congrArg (β t) (Module.zero_smul x)).trans
        ((map_zero _).trans (Module.zero_smul _).symm)
    | tmul σ z =>
      rw [show (σ ⊗ₜ[k] z : S ⊗[k] SizeAlgebra P (n + 1)) = (σ ⊗ₜ[k] 1) * ((1 : S) ⊗ₜ[k] z) by
          rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul],
        mul_smul, mul_smul, hspect, ← hρM, hlin, hρC]
    | add w w' hw hw' => simp only [add_smul, map_add, hw, hw']
  · show r (β t x) = x
    rw [hreval, hcounit, hρM, hμ]

end FloerLinks.Webster.QuiverHecke

end
