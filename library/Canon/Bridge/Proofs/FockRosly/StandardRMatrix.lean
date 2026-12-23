import Canon.Lemmas.Lie.SplitReductive.Base
import Canon.Lie.StandardRMatrix

/-!
# The standard r-matrix of a split reductive Lie algebra

Through the form a tensor `a ⊗ b` is the endomorphism `x ↦ κ (x, a) b`. The standard r-matrix is
the endomorphism that is half the identity on the Cartan subalgebra, the identity on the negative
and zero on the positive root vectors. Its bracket with a vector `f` of the opposite of a simple
root is `f ⊗ h - h ⊗ f` for half the vector `h` that represents the root.

## Main definitions

* `Bridge.FockRosly.contract`: the endomorphism of a tensor.

## Main results

* `Bridge.FockRosly.exists_standardRMatrix`: the r-matrix and its brackets.
-/

noncomputable section

open TensorProduct
open scoped TensorProduct

namespace Bridge.FockRosly

open Lie.SplitReductive

attribute [local instance 100] LieRing.ofAssociativeRing

section Contract

variable {g : Type*} [AddCommGroup g] [Module ℂ g] (κ : LinearMap.BilinForm ℂ g)

/-- The endomorphism `x ↦ κ (x, a) b` of a tensor `a ⊗ b`. -/
def contract : g ⊗[ℂ] g →ₗ[ℂ] Module.End ℂ g :=
  dualTensorHom ℂ g g ∘ₗ LinearMap.rTensor g κ.flip

/-- The value on an elementary tensor. -/
theorem contract_tmul (a b x : g) : contract κ (a ⊗ₜ b) x = κ x a • b := rfl

/-- The exchange of the factors is the adjoint. -/
theorem apply_contract_comm (hs : ∀ x y, κ x y = κ y x) (t : g ⊗[ℂ] g) (x y : g) :
    κ (contract κ (TensorProduct.comm ℂ g g t) x) y = κ x (contract κ t y) := by
  induction t with
  | add s t h h' => simp only [map_add, LinearMap.add_apply, h, h']
  | tmul a b =>
    simp only [TensorProduct.comm_tmul, contract_tmul, map_smul, LinearMap.smul_apply,
      smul_eq_mul, hs a y, mul_comm]
  | zero => simp

/-- Linear maps on the two factors. -/
theorem contract_map (A A' B : Module.End ℂ g) (hA : ∀ x a, κ x (A a) = κ (A' x) a)
    (t : g ⊗[ℂ] g) : contract κ (TensorProduct.map A B t) = B ∘ₗ contract κ t ∘ₗ A' := by
  induction t with
  | add s t h h' => simp only [map_add, h, h', LinearMap.comp_add, LinearMap.add_comp]
  | tmul a b =>
    ext x
    simp [contract_tmul, hA]
  | zero => simp

/-- A nondegenerate form makes the contraction injective. -/
theorem contract_injective [Module.Finite ℂ g] (hs : ∀ x y, κ x y = κ y x)
    (hb : Function.Bijective κ) : Function.Injective (contract κ) := by
  have hflip : κ.flip = κ := LinearMap.ext fun x => LinearMap.ext fun y => hs y x
  rw [contract, hflip, LinearMap.coe_comp]
  refine (dualTensorHomEquiv ℂ g g).injective.comp ?_
  exact ((LinearEquiv.ofBijective κ hb).rTensor g).injective

/-- The Casimir tensor is the identity. -/
theorem contract_casimirTensor [Module.Finite ℂ g] (hs : ∀ x y, κ x y = κ y x)
    (hb : Function.Bijective κ) : contract κ (LieAlgebra.casimirTensor κ) = LinearMap.id := by
  have hflip : κ.flip = κ := LinearMap.ext fun x => LinearMap.ext fun y => hs y x
  have hcomp : κ ∘ₗ (LinearEquiv.ofBijective κ hb).symm.toLinearMap = LinearMap.id :=
    LinearMap.ext fun φ => (LinearEquiv.ofBijective κ hb).apply_symm_apply φ
  rw [LieAlgebra.casimirTensor, dif_pos hb, contract, hflip, LinearMap.comp_apply,
    ← LinearMap.comp_apply (LinearMap.rTensor g κ), ← LinearMap.rTensor_comp, hcomp,
    LinearMap.rTensor_id, LinearMap.id_apply]
  exact (dualTensorHomEquiv ℂ g g).apply_symm_apply _

end Contract

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] {V : Type*} [AddCommGroup V] [Module ℂ V]
  {H : LieSubalgebra ℂ g} {κ : LinearMap.BilinForm ℂ g} {ρ : g →ₗ⁅ℂ⁆ Module.End ℂ V}
  {ι : Type*} [Fintype ι] {α : ι → Module.Dual ℂ H}

/-- The positive root vectors lie in the span. -/
theorem mem_positiveRootSpan_of_mem_rootVectors {c : ι → ℕ} (hc : c ≠ 0) {x : g}
    (hx : x ∈ rootVectors H (∑ i, c i • α i)) : x ∈ H.positiveRootSpan α := by
  refine Submodule.subset_span ⟨c, hc, fun h => ?_⟩
  rw [mem_rootVectors.1 hx h, LinearMap.sum_apply]
  rfl

/-- A map is zero on the span if it is zero on the positive root vectors. -/
theorem eq_zero_of_mem_positiveRootSpan {W : Type*} [AddCommGroup W] [Module ℂ W] (F : g →ₗ[ℂ] W)
    (h : ∀ c : ι → ℕ, c ≠ 0 → ∀ x ∈ rootVectors H (∑ i, c i • α i), F x = 0) {x : g}
    (hx : x ∈ H.positiveRootSpan α) : F x = 0 := by
  refine (Submodule.span_le (p := LinearMap.ker F)).2 ?_ hx
  rintro y ⟨c, hc, hy⟩
  refine h c hc y (mem_rootVectors.2 fun z => ?_)
  rw [hy z, LinearMap.sum_apply]
  rfl

/-- Coefficients on a base are unique. -/
theorem natCoefficients_ne_zero (hα : H.IsRootBase α) (c d : ι → ℕ) (hc : c ≠ 0) :
    ∑ i, c i • α i + ∑ i, d i • α i ≠ 0 := by
  intro e
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hc
  have h := Fintype.linearIndependent_iff.1 hα.2.2.1 (fun j => ((c j + d j : ℕ) : ℂ)) (by
    simpa [add_smul, Finset.sum_add_distrib, Nat.cast_smul_eq_nsmul] using e) i
  rw [Nat.cast_eq_zero, Nat.add_eq_zero_iff] at h
  exact hi h.1

variable (S : IsDatum H κ ρ)
include S

/-- Root vectors of weights that do not cancel with those of a family are orthogonal to it. -/
theorem apply_eq_zero_of_forall_ne {x y : g} {χ : Module.Dual ℂ H}
    (hx : x ∈ rootVectors H χ) (hy : y ∈ H.positiveRootSpan α)
    (hne : ∀ c : ι → ℕ, c ≠ 0 → χ + ∑ i, c i • α i ≠ 0) : κ x y = 0 :=
  eq_zero_of_mem_positiveRootSpan (κ x)
    (fun c hc _ hz => S.apply_eq_zero_of_add_ne_zero (hne c hc) hx hz) hy

variable (hα : H.IsRootBase α)
include hα

/-- The positive root vectors are isotropic. -/
theorem apply_positive_positive {x y : g} (hx : x ∈ H.positiveRootSpan α)
    (hy : y ∈ H.positiveRootSpan α) : κ x y = 0 :=
  eq_zero_of_mem_positiveRootSpan (κ.flip y)
    (fun _ hc _ hz => apply_eq_zero_of_forall_ne S hz hy fun d _ =>
      natCoefficients_ne_zero hα _ d hc) hx

/-- The negative root vectors are isotropic. -/
theorem apply_negative_negative {x y : g} (hx : x ∈ H.positiveRootSpan (-α))
    (hy : y ∈ H.positiveRootSpan (-α)) : κ x y = 0 :=
  eq_zero_of_mem_positiveRootSpan (κ.flip y)
    (fun c hc _ hz => apply_eq_zero_of_forall_ne S hz hy fun d _ e =>
      natCoefficients_ne_zero hα c d hc (by
        simp only [Pi.neg_apply, smul_neg, Finset.sum_neg_distrib, ← neg_add, neg_eq_zero] at e
        exact e)) hx

/-- The root vectors are orthogonal to the subalgebra. -/
theorem apply_positive_coe {x : g} (hx : x ∈ H.positiveRootSpan α) (h : H) : κ x h = 0 :=
  eq_zero_of_mem_positiveRootSpan (κ.flip (h : g))
    (fun c hc _ hz => S.apply_eq_zero_of_add_ne_zero (by
      rw [add_zero]
      exact fun e => natCoefficients_ne_zero hα c 0 hc (by simp [e])) hz
        (S.coe_mem_rootVectors_zero h)) hx

/-- The negative root vectors are orthogonal to the subalgebra. -/
theorem apply_negative_coe {x : g} (hx : x ∈ H.positiveRootSpan (-α)) (h : H) : κ x h = 0 :=
  eq_zero_of_mem_positiveRootSpan (κ.flip (h : g))
    (fun c hc _ hz => S.apply_eq_zero_of_add_ne_zero (by
      rw [add_zero]
      exact fun e => natCoefficients_ne_zero hα c 0 hc (by
        simpa [smul_neg, Finset.sum_neg_distrib] using e)) hz
        (S.coe_mem_rootVectors_zero h)) hx

/-- The positive, negative and Cartan parts span. -/
theorem exists_triangular (x : g) : ∃ p ∈ H.positiveRootSpan α,
    ∃ m ∈ H.positiveRootSpan (-α), ∃ h : H, x = p + m + (h : g) := by
  have hx : x ∈ ⨆ χ, rootVectors H χ := S.span ▸ Submodule.mem_top
  induction hx using Submodule.iSup_induction' with
  | mem χ y hy =>
    rcases eq_or_ne χ 0 with rfl | hχ
    · exact ⟨0, zero_mem _, 0, zero_mem _, ⟨y, S.mem_of_mem_rootVectors_zero hy⟩, by simp⟩
    rcases eq_or_ne y 0 with rfl | hy0
    · exact ⟨0, zero_mem _, 0, zero_mem _, 0, by simp⟩
    obtain ⟨c, hsign, rfl⟩ := hα.2.2.2 χ (isRootOf_of_mem_rootVectors hχ hy hy0)
    rcases hsign with hs | hs
    · lift c to ι → ℕ using hs with c
      refine ⟨y, mem_positiveRootSpan_of_mem_rootVectors (c := c) ?_ ?_, 0, zero_mem _, 0, by simp⟩
      · exact fun e => hχ (by simp [e])
      · simpa using hy
    · obtain ⟨d, rfl⟩ : ∃ d : ι → ℕ, c = fun j => -(d j : ℤ) :=
        ⟨fun j => (-c j).toNat, funext fun j => by
          have : c j ≤ 0 := hs j
          simp only
          omega⟩
      refine ⟨0, zero_mem _, y, mem_positiveRootSpan_of_mem_rootVectors (c := d) ?_ ?_, 0,
        by simp⟩
      · exact fun e => hχ (by simp [e])
      · simpa [smul_neg, neg_smul] using hy
  | zero => exact ⟨0, zero_mem _, 0, zero_mem _, 0, by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨p, hp, m, hm, h, rfl⟩ := ha
    obtain ⟨p', hp', m', hm', h', rfl⟩ := hb
    exact ⟨p + p', add_mem hp hp', m + m', add_mem hm hm', h + h',
      by push_cast; abel⟩

/-- The positive part is complemented. -/
theorem isCompl_positive :
    IsCompl (H.positiveRootSpan α) (H.positiveRootSpan (-α) ⊔ H.toSubmodule) := by
  refine ⟨Submodule.disjoint_def.2 fun x hp hx => ?_, codisjoint_iff.2 (eq_top_iff.2 fun x _ => ?_)⟩
  · obtain ⟨m, hm, h, hh, rfl⟩ := Submodule.mem_sup.1 hx
    refine S.nondegenerate _ fun y => ?_
    obtain ⟨p', hp', m', hm', h', rfl⟩ := exists_triangular S hα y
    rw [map_add, map_add, apply_positive_positive S hα hp hp', apply_positive_coe S hα hp,
      map_add, LinearMap.add_apply, apply_negative_negative S hα hm hm', S.symm h m',
      apply_negative_coe S hα hm' ⟨h, hh⟩]
    simp
  · obtain ⟨p, hp, m, hm, h, rfl⟩ := exists_triangular S hα x
    rw [add_assoc]
    exact Submodule.add_mem_sup hp (Submodule.add_mem_sup hm h.2)

/-- The negative part is complemented. -/
theorem isCompl_negative :
    IsCompl (H.positiveRootSpan (-α)) (H.positiveRootSpan α ⊔ H.toSubmodule) := by
  refine ⟨Submodule.disjoint_def.2 fun x hm hx => ?_, codisjoint_iff.2 (eq_top_iff.2 fun x _ => ?_)⟩
  · obtain ⟨p, hp, h, hh, rfl⟩ := Submodule.mem_sup.1 hx
    refine S.nondegenerate _ fun y => ?_
    obtain ⟨p', hp', m', hm', h', rfl⟩ := exists_triangular S hα y
    rw [map_add, map_add, apply_negative_negative S hα hm hm', apply_negative_coe S hα hm,
      map_add, LinearMap.add_apply, apply_positive_positive S hα hp hp', S.symm h p',
      apply_positive_coe S hα hp' ⟨h, hh⟩]
    simp
  · obtain ⟨p, hp, m, hm, h, rfl⟩ := exists_triangular S hα x
    rw [add_comm p, add_assoc]
    exact Submodule.add_mem_sup hm (Submodule.add_mem_sup hp h.2)

variable [Module.Finite ℂ g]

/-- **The standard r-matrix exists**, and the bracket with a vector `f` of the opposite of a
simple root takes it to `f ⊗ h - h ⊗ f`, `h` half the vector that represents the root. -/
theorem exists_standardRMatrix :
    ∃ r : g ⊗[ℂ] g, H.IsStandardRMatrix κ α r ∧
      ∀ i, ∀ f ∈ rootVectors H (-α i),
        TensorProduct.map (LieAlgebra.ad ℂ g f) LinearMap.id r +
            TensorProduct.map LinearMap.id (LieAlgebra.ad ℂ g f) r =
          f ⊗ₜ[ℂ] ((2 : ℂ)⁻¹ • (S.dualVec (α i) : g)) -
            ((2 : ℂ)⁻¹ • (S.dualVec (α i) : g)) ⊗ₜ[ℂ] f := by
  classical
  set P := H.positiveRootSpan α
  set N := H.positiveRootSpan (-α)
  set πp : Module.End ℂ g := P.projection _ (isCompl_positive S hα)
  set πn : Module.End ℂ g := N.projection _ (isCompl_negative S hα)
  have hPP : ∀ x ∈ P, πp x = x ∧ πn x = 0 := fun x hx =>
    ⟨Submodule.projection_apply_of_mem_left _ hx,
      Submodule.projection_apply_of_mem_right _ (Submodule.mem_sup_left hx)⟩
  have hNN : ∀ x ∈ N, πp x = 0 ∧ πn x = x := fun x hx =>
    ⟨Submodule.projection_apply_of_mem_right _ (Submodule.mem_sup_left hx),
      Submodule.projection_apply_of_mem_left _ hx⟩
  have hHH : ∀ h : H, πp h = 0 ∧ πn h = 0 := fun h =>
    ⟨Submodule.projection_apply_of_mem_right _ (Submodule.mem_sup_right h.2),
      Submodule.projection_apply_of_mem_right _ (Submodule.mem_sup_right h.2)⟩
  set π₀ : Module.End ℂ g := LinearMap.id - πp - πn
  have hdec : ∀ x, ∃ p ∈ P, ∃ m ∈ N, ∃ h : H,
      x = p + m + (h : g) ∧ πp x = p ∧ πn x = m ∧ π₀ x = h := by
    intro x
    obtain ⟨p, hp, m, hm, h, rfl⟩ := exists_triangular S hα x
    have e1 : πp (p + m + (h : g)) = p := by
      rw [map_add, map_add, (hPP p hp).1, (hNN m hm).1, (hHH h).1, add_zero, add_zero]
    have e2 : πn (p + m + (h : g)) = m := by
      rw [map_add, map_add, (hPP p hp).2, (hNN m hm).2, (hHH h).2, zero_add, add_zero]
    refine ⟨p, hp, m, hm, h, rfl, e1, e2, ?_⟩
    simp only [π₀, LinearMap.sub_apply, LinearMap.id_apply, e1, e2]
    abel
  have hadj : ∀ x y, κ x (πp y) = κ (πn x) y ∧ κ x (πn y) = κ (πp x) y ∧
      κ x (π₀ y) = κ (π₀ x) y := by
    intro x y
    obtain ⟨p, hp, m, hm, h, rfl, e1, e2, e3⟩ := hdec x
    obtain ⟨p', hp', m', hm', h', rfl, e1', e2', e3'⟩ := hdec y
    rw [e1', e2', e3', e1, e2, e3]
    simp only [map_add, LinearMap.add_apply, apply_positive_positive S hα hp hp',
      apply_negative_negative S hα hm hm', apply_positive_coe S hα hp,
      apply_negative_coe S hα hm, S.symm (h : g) p', S.symm (h : g) m',
      apply_positive_coe S hα hp', apply_negative_coe S hα hm']
    simp
  have hb : Function.Bijective κ := by
    have hinj : Function.Injective κ := (injective_iff_map_eq_zero κ).2 fun x hx =>
      S.nondegenerate x fun y => by rw [hx]; rfl
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      Subspace.dual_finrank_eq.symm).1 hinj⟩
  have : FiniteDimensional ℂ H := inferInstanceAs (Module.Finite ℂ H.toSubmodule)
  set κH : LinearMap.BilinForm ℂ H :=
    κ.compl₁₂ (H.incl : H →ₗ[ℂ] g) (H.incl : H →ₗ[ℂ] g) with hκH
  set t₀ := TensorProduct.map (H.incl : H →ₗ[ℂ] g) (H.incl : H →ₗ[ℂ] g)
    (LieAlgebra.casimirTensor κH)
  have ht₀ : contract κ t₀ = π₀ := by
    refine LinearMap.ext fun x => ?_
    obtain ⟨p, hp, m, hm, h, rfl, -, -, e3⟩ := hdec x
    have key : ∀ t : H ⊗[ℂ] H, contract κ (TensorProduct.map (H.incl : H →ₗ[ℂ] g)
        (H.incl : H →ₗ[ℂ] g) t) (p + m + (h : g)) = (contract κH t h : g) := by
      intro t
      induction t with
      | add s t hs ht =>
        simp only [map_add, LinearMap.add_apply] at hs ht ⊢
        rw [H.coe_add, ← hs, ← ht]
        abel
      | tmul a b =>
        simp only [TensorProduct.map_tmul, contract_tmul, hκH, map_add,
          LieHom.coe_toLinearMap, LieSubalgebra.coe_incl, apply_positive_coe S hα hp,
          apply_negative_coe S hα hm, zero_smul, zero_add, LinearMap.compl₁₂_apply, H.coe_smul]
      | zero => simp
    rw [key, e3, contract_casimirTensor κH (fun a b => S.symm _ _) S.bijective_restrict,
      LinearMap.id_apply]
  set Ω := LieAlgebra.casimirTensor κ
  set nn := TensorProduct.map πp πn Ω
  have hnn : contract κ nn = πn := by
    rw [contract_map κ πp πn πn (fun x a => (hadj x a).1), contract_casimirTensor κ S.symm hb,
      LinearMap.id_comp]
    exact LinearMap.ext fun x => by
      obtain ⟨p, hp, m, hm, h, rfl, -, e2, -⟩ := hdec x
      rw [LinearMap.comp_apply, e2, (hNN m hm).2]
  set r := (2 : ℂ)⁻¹ • t₀ + nn
  have hr : contract κ r = (2 : ℂ)⁻¹ • π₀ + πn := by
    rw [map_add, map_smul, ht₀, hnn]
  have hinj := contract_injective κ S.symm hb
  refine ⟨r, ⟨hinj ?_, ?_⟩, ?_⟩
  · refine LinearMap.ext fun x => hb.1 (LinearMap.ext fun y => ?_)
    rw [map_add, LinearMap.add_apply, map_add, LinearMap.add_apply,
      apply_contract_comm κ S.symm, hr, contract_casimirTensor κ S.symm hb, LinearMap.id_apply]
    simp only [LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul, smul_eq_mul,
      (hadj x y).2.1, (hadj x y).2.2]
    rw [show π₀ x = x - πp x - πn x from rfl, map_sub, map_sub, LinearMap.sub_apply,
      LinearMap.sub_apply]
    ring
  · rw [show r - (2 : ℂ)⁻¹ • t₀ = nn from add_sub_cancel_left _ _]
    refine ⟨TensorProduct.map (P.projectionOnto _ (isCompl_positive S hα))
      (N.projectionOnto _ (isCompl_negative S hα)) Ω, ?_⟩
    rw [← LinearMap.comp_apply, ← TensorProduct.map_comp]
    rfl
  · intro i f hf
    refine hinj (LinearMap.ext fun x => ?_)
    set v : g := (2 : ℂ)⁻¹ • (S.dualVec (α i) : g) with hv
    have hskew : ∀ x a, κ x (LieAlgebra.ad ℂ g f a) = κ ((-LieAlgebra.ad ℂ g f) x) a :=
      fun x a => by
        rw [LinearMap.neg_apply, LieAlgebra.ad_apply, LieAlgebra.ad_apply, lie_skew, S.invariant]
    rw [map_add, contract_map κ _ (-LieAlgebra.ad ℂ g f) _ hskew,
      contract_map κ LinearMap.id LinearMap.id _ (fun _ _ => rfl), map_sub]
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_apply,
      LinearMap.neg_apply, map_neg, contract_tmul, LieAlgebra.ad_apply]
    rw [hr, neg_add_eq_sub]
    set op : Module.End ℂ g := (2 : ℂ)⁻¹ • π₀ + πn with hop
    have hvH : v = (((2 : ℂ)⁻¹ • S.dualVec (α i) : H) : g) := rfl
    have hfN : f ∈ N := by
      refine mem_positiveRootSpan_of_mem_rootVectors (c := Pi.single i 1)
        (fun e => Nat.one_ne_zero (by simpa using congrFun e i)) ?_
      simpa [Pi.single_apply, ite_smul] using hf
    have hne : α i ≠ 0 := (hα.2.1 i).1
    have hval : ∀ z : g, op z = (2 : ℂ)⁻¹ • π₀ z + πn z := fun z => rfl
    have hopP : ∀ z ∈ P, op z = 0 := fun z hz => by
      rw [hval, show π₀ z = z - πp z - πn z from rfl, (hPP z hz).1, (hPP z hz).2]
      simp
    have hopN : ∀ z ∈ N, op z = z := fun z hz => by
      rw [hval, show π₀ z = z - πp z - πn z from rfl, (hNN z hz).1, (hNN z hz).2]
      simp
    have hopH : ∀ h : H, op h = (2 : ℂ)⁻¹ • (h : g) :=
      fun h => by
        rw [hval, show π₀ (h : g) = (h : g) - πp h - πn h from rfl, (hHH h).1, (hHH h).2]
        simp
    obtain ⟨p, hp, m, hm, h, rfl, -, -, -⟩ := hdec x
    simp only [map_add, lie_add, LinearMap.add_apply, hopP p hp, hopN m hm, hopH h, lie_zero,
      lie_smul]
    have hfh : ⁅f, (h : g)⁆ = α i h • f := by
      rw [← lie_skew, mem_rootVectors.1 hf, LinearMap.neg_apply, neg_smul, neg_neg]
    have h2 : κ m f = 0 := apply_negative_negative S hα hm hfN
    have h3 : κ m v = 0 := by rw [hvH]; exact apply_negative_coe S hα hm _
    have h4 : κ (h : g) f = 0 := by rw [S.symm]; exact apply_negative_coe S hα hfN h
    have h5 : κ p v = 0 := by rw [hvH]; exact apply_positive_coe S hα hp _
    have h6 : κ (h : g) v = (2 : ℂ)⁻¹ * α i h := by
      rw [hv, map_smul, smul_eq_mul, S.symm, S.apply_dualVec]
    have hP : op ⁅f, p⁆ = -(κ p f • v) := by
      refine sub_eq_zero.1 (eq_zero_of_mem_positiveRootSpan
        (op ∘ₗ LieAlgebra.ad ℂ g f -
          (-((κ.flip f).smulRight v) : g →ₗ[ℂ] g)) ?_ hp)
      intro c hc z hz
      rw [sub_neg_eq_add, LinearMap.add_apply, LinearMap.comp_apply, LieAlgebra.ad_apply,
        LinearMap.smulRight_apply]
      change op ⁅f, z⁆ + κ z f • v = 0
      have hfz := lie_mem_rootVectors hf hz
      by_cases hci : c = Pi.single i 1
      · have hz' : z ∈ rootVectors H (α i) := by
          simpa [hci, Pi.single_apply, ite_smul] using hz
        rw [← lie_skew, S.lie_eq hz' hf, ← neg_smul, map_smul, hopH, ← hv, neg_smul,
          neg_add_cancel]
      · have hne' : ∑ j, c j • α j + -α i ≠ 0 := by
          intro e
          refine hci (funext fun j => ?_)
          have hlin := Fintype.linearIndependent_iff.1 hα.2.2.1
            (fun j => (c j : ℂ) - (Pi.single i 1 : ι → ℂ) j) (by
              simp only [sub_smul, Finset.sum_sub_distrib, Nat.cast_smul_eq_nsmul]
              rw [show ∑ j, (Pi.single i 1 : ι → ℂ) j • α j = α i by simp [Pi.single_apply],
                sub_eq_add_neg, e]) j
          rcases eq_or_ne j i with rfl | hji
          · simpa [sub_eq_zero] using hlin
          · simpa [hji] using hlin
        rw [S.apply_eq_zero_of_add_ne_zero hne' hz hf, zero_smul, add_zero]
        rcases Nat.eq_zero_or_pos (c i) with hi | hi
        · obtain ⟨j, hj⟩ := Function.ne_iff.1 hc
          have hbot := rootVectors_eq_bot_of_mixed hα
            (c := fun l => (c l : ℤ) - (Pi.single i 1 : ι → ℤ) l)
            ⟨j, by
              have hji : j ≠ i := fun e => hj (e ▸ hi)
              simp [hji, Nat.pos_of_ne_zero hj]⟩
            ⟨i, by simp [hi]⟩
          rw [show ∑ l, ((c l : ℤ) - (Pi.single i 1 : ι → ℤ) l) • α l =
              -α i + ∑ l, c l • α l by
            simp [sub_smul, Finset.sum_sub_distrib, Pi.single_apply, ite_smul]
            abel] at hbot
          rw [hbot, Submodule.mem_bot] at hfz
          rw [hfz, map_zero]
        · refine hopP _ (mem_positiveRootSpan_of_mem_rootVectors (c := c - Pi.single i 1) ?_ ?_)
          · intro e
            refine hci (funext fun j => ?_)
            have := congrFun e j
            simp only [Pi.sub_apply, Pi.zero_apply] at this
            rcases eq_or_ne j i with rfl | hji
            · rw [Pi.single_eq_same] at this ⊢; omega
            · rw [Pi.single_eq_of_ne hji] at this ⊢; omega
          · convert hfz using 2
            rw [eq_neg_add_iff_add_eq,
              show α i = ∑ l, (Pi.single i 1 : ι → ℕ) l • α l by simp [Pi.single_apply, ite_smul],
              ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun l _ => ?_
            rw [← add_smul]
            congr 1
            rcases eq_or_ne l i with rfl | hli
            · simp
              omega
            · simp [*]
    have hN : op ⁅f, m⁆ = ⁅f, m⁆ := by
      refine hopN _ ?_
      refine (Submodule.span_le (p := N.comap (LieAlgebra.ad ℂ g f))).2 ?_ hm
      rintro y ⟨c, hc, hy⟩
      refine mem_positiveRootSpan_of_mem_rootVectors (c := Pi.single i 1 + c)
        (fun e => hc (funext fun j => by
          have := congrFun e j
          simp only [Pi.add_apply, Pi.zero_apply] at this
          simp only [Pi.zero_apply]
          omega)) ?_
      have hy' : y ∈ rootVectors H (∑ j, c j • (-α) j) := mem_rootVectors.2 fun z => by
        rw [hy z, LinearMap.sum_apply]
        rfl
      convert lie_mem_rootVectors hf hy' using 2
      · simp [add_smul, Finset.sum_add_distrib, Pi.single_apply, ite_smul, add_comm]
      · rfl
    rw [hP, hN, hfh, map_smul, hopN f hfN, h2, h3, h4, h5, h6]
    module

end Bridge.FockRosly

end
