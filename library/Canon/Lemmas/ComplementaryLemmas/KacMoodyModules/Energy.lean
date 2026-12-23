/-
The operator `L₀` on modules induced from representations of `g`.
-/
import Canon.Lemmas.ComplementaryLemmas.KacMoodyModules.InducedSpace

/-!
# The operator `L₀` on induced modules

The derivation `L₀ = -t ∂ₜ` of the enveloping algebra of an affine algebra acts on the module
induced from a representation `V` of `g`, so that it kills `V`.  Its other eigenvalues are the
positive integers, because polar loops raise them.  So `V` is the kernel of `L₀`, and no vector has
a negative degree.

## Main definitions

* `ComplementaryLemmas.KacMoodyModules.energy`: the derivation `L₀` of the enveloping algebra.

## Main results

* `ComplementaryLemmas.KacMoodyModules.exists_energy_induced`: the operator `L₀` on an induced module.
-/

universe u v w

open scoped TensorProduct
open LieAlgebra FormalAffineKacMoody LieModule.Cohomology ComplementaryLemmas.Sugawara PowerSeries

noncomputable section

namespace ComplementaryLemmas.KacMoodyModules

section Derivation

variable {k A V : Type*} [CommRing k] [Ring A] [Algebra k A] [AddCommGroup V] (δ : Module.End k A)

/-- The second component of an element of the dual numbers. -/
theorem snd_inl_add_inr (a b : A) :
    (TrivSqZeroExt.inl a + TrivSqZeroExt.inr b : TrivSqZeroExt A A).snd = b := by
  rw [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add]

/-- An algebra map `a ↦ a - ε δ(a)` to the dual numbers gives a derivation `δ`. -/
theorem neg_snd_mul {F : A →ₐ[k] TrivSqZeroExt A A} (h : ∀ a, (F a).fst = a) (a b : A) :
    -(F (a * b)).snd = -(F a).snd * b + a * -(F b).snd := by
  rw [map_mul, TrivSqZeroExt.snd_mul, h, h, smul_eq_mul, op_smul_eq_mul, neg_add_rev, neg_mul,
    mul_neg]

variable {δ} in
/-- A derivation kills the scalars. -/
theorem derivation_algebraMap (hδ : ∀ a b, δ (a * b) = δ a * b + a * δ b) (c : k) :
    δ (algebraMap k A c) = 0 := by
  have h := hδ 1 1
  rw [mul_one, mul_one, one_mul, left_eq_add] at h
  rw [Algebra.algebraMap_eq_smul_one, map_smul, h, smul_zero]

/-- The operator `δ ⊗ id` on `A ⊗ V`. -/
def tensorDerivation : Module.End k (A ⊗[ℤ] V) :=
  TensorProduct.AlgebraTensorModule.map δ LinearMap.id

variable {δ}

/-- For a derivation `δ` the operator `δ ⊗ id` satisfies the Leibniz rule. -/
theorem tensorDerivation_smul (hδ : ∀ a b, δ (a * b) = δ a * b + a * δ b) (a : A) (x : A ⊗[ℤ] V) :
    tensorDerivation δ (a • x) = δ a • x + a • tensorDerivation δ x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [smul_add, map_add, hx, hy]; abel
  | tmul b v =>
    change δ (a * b) ⊗ₜ v = (δ a * b) ⊗ₜ v + (a * δ b) ⊗ₜ v
    rw [hδ, TensorProduct.add_tmul]

/-- For a derivation `δ` the operator `δ ⊗ id` kills `1 ⊗ v`. -/
theorem tensorDerivation_one_tmul (hδ : ∀ a b, δ (a * b) = δ a * b + a * δ b) (v : V) :
    tensorDerivation δ (1 ⊗ₜ v) = 0 := by
  change δ 1 ⊗ₜ v = _
  rw [← map_one (algebraMap k A), derivation_algebraMap hδ, TensorProduct.zero_tmul]

/-- The operator `δ ⊗ id` on the difference of two tensors. -/
theorem tensorDerivation_sub (hδ : ∀ a b, δ (a * b) = δ a * b + a * δ b) (a : A) (v w : V) :
    tensorDerivation δ (a ⊗ₜ v - 1 ⊗ₜ w) = δ a ⊗ₜ v := by
  rw [map_sub, tensorDerivation_one_tmul hδ, sub_zero]
  rfl

variable (hδ : ∀ a b, δ (a * b) = δ a * b + a * δ b) {s : Set (A ⊗[ℤ] V)}
  (hs : ∀ x ∈ s, tensorDerivation δ x ∈ Submodule.span A s)

include hδ hs in
/-- A derivation that keeps generating relations keeps all relations. -/
theorem tensorDerivation_mem {x : A ⊗[ℤ] V} (hx : x ∈ Submodule.span A s) :
    tensorDerivation δ x ∈ Submodule.span A s := by
  induction hx using Submodule.span_induction with
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul a x hx hx' =>
    rw [tensorDerivation_smul hδ]
    exact add_mem (Submodule.smul_mem _ _ hx) (Submodule.smul_mem _ _ hx')
  | mem x hx => exact hs x hx

/-- The operator on a quotient of `A ⊗ V` that a derivation of `A` gives, if it keeps the
relations. -/
def quotientDerivation : Module.End k (A ⊗[ℤ] V ⧸ Submodule.span A s) :=
  (Submodule.Quotient.restrictScalarsEquiv k (Submodule.span A s)).toLinearMap ∘ₗ
    ((Submodule.span A s).restrictScalars k).mapQ ((Submodule.span A s).restrictScalars k)
      (tensorDerivation δ) (fun _ ↦ tensorDerivation_mem hδ hs) ∘ₗ
    (Submodule.Quotient.restrictScalarsEquiv k (Submodule.span A s)).symm.toLinearMap

/-- The operator satisfies the Leibniz rule. -/
theorem quotientDerivation_smul (a : A) (m : A ⊗[ℤ] V ⧸ Submodule.span A s) :
    quotientDerivation hδ hs (a • m) = δ a • m + a • quotientDerivation hδ hs m := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ m
  exact congrArg Submodule.Quotient.mk (tensorDerivation_smul hδ a x)

include hδ in
omit hs in
/-- The relations of an induced module are kept by a derivation `δ` with `δ(u) = -E(u)`, when `E(u)`
acts by zero on the module that is induced. -/
theorem tensorDerivation_mem_span {U : Type*} {C : Set U} {ℓ : U → A} {e : U → V → V}
    {m : k → V → V} {E : U → U} (hE : ∀ u, δ (ℓ u) = -ℓ (E u)) (hC : ∀ u ∈ C, E u ∈ C)
    (he : ∀ u ∈ C, ∀ v, e (E u) v = 0) (x : A ⊗[ℤ] V)
    (hx : x ∈ {x : A ⊗[ℤ] V | (∃ u ∈ C, ∃ v, x = ℓ u ⊗ₜ v - 1 ⊗ₜ e u v) ∨
      ∃ c v, x = algebraMap k A c ⊗ₜ v - 1 ⊗ₜ m c v}) :
    tensorDerivation δ x ∈ Submodule.span A
      {x : A ⊗[ℤ] V | (∃ u ∈ C, ∃ v, x = ℓ u ⊗ₜ v - 1 ⊗ₜ e u v) ∨
        ∃ c v, x = algebraMap k A c ⊗ₜ v - 1 ⊗ₜ m c v} := by
  obtain ⟨u, hu, v, rfl⟩ | ⟨c, v, rfl⟩ := hx
  · rw [tensorDerivation_sub hδ, hE, TensorProduct.neg_tmul]
    refine neg_mem (Submodule.subset_span (Or.inl ⟨E u, hC u hu, v, ?_⟩))
    rw [he u hu, TensorProduct.tmul_zero, sub_zero]
  · rw [tensorDerivation_sub hδ, derivation_algebraMap hδ, TensorProduct.zero_tmul]
    exact zero_mem _

end Derivation

variable {k : Type u} [Field k] [CharZero k] {g : Type v} [LieRing g] [LieAlgebra k g]
  (κ : LinearMap.BilinForm k g) (hκ : κ.lieInvariant g) (hκs : κ.IsSymm)

section Energy

attribute [local instance 100] LieRing.ofAssociativeRing

open TrivSqZeroExt

/-- The operator `L₀ = -t ∂ₜ` on the enveloping algebra of the affine algebra. -/
def energy : Module.End k (Enveloping k g κ hκ hκs) :=
  -envelopingDerivation k g κ hκ hκs ((X : k⟦X⟧) • derivative k)

variable {κ hκ hκs}

/-- The operator `L₀` is a derivation. -/
theorem energy_mul (a b : Enveloping k g κ hκ hκs) :
    energy κ hκ hκs (a * b) = energy κ hκ hκs a * b + a * energy κ hκ hκs b := by
  set F := derivationLift k g κ hκ hκs ((X : k⟦X⟧) • derivative k)
  have h : (fstHom k _ _).comp F = AlgHom.id k (Enveloping k g κ hκ hκs) := by
    refine RingQuot.ringQuot_ext' k _ _ <|
      UniversalEnvelopingAlgebra.hom_ext k <| LieHom.ext fun x ↦ ?_
    have hx := derivationLift_ofLie k g κ hκ hκs ((X : k⟦X⟧) • derivative k) x
    simp only [ofLie, LieHom.comp_apply, AlgHom.coe_toLieHom, NormalizedEnvelopingAlgebra.mk] at hx
    simp only [F, LieHom.coe_comp, Function.comp_apply, AlgHom.coe_toLieHom, AlgHom.coe_comp, hx,
      fstHom_apply, fst_add, fst_inl, fst_inr, add_zero, AlgHom.id_apply]
  exact neg_snd_mul (fun a ↦ DFunLike.congr_fun h a) a b

/-- The operator `L₀` on a loop. -/
theorem energy_loop (u : formalLoopAlgebra k g) : energy κ hκ hκs (loop k g κ hκ hκs u) =
    -loop k g κ hκ hκs ((LaurentSeries.eulerDerivation k).toLinearMap.rTensor g u) := by
  have hX : LaurentSeries.vectorFieldDerivation k ((X : k⟦X⟧) • derivative k) =
      LaurentSeries.eulerDerivation k := Derivation.ext fun f ↦ by
    rw [LaurentSeries.vectorFieldDerivation_apply, Derivation.smul_apply, derivative_X, smul_eq_mul,
      mul_one, HahnSeries.ofPowerSeries_X, HahnSeries.single_mul_single, mul_one]
    exact one_mul _
  rw [← hX]
  exact congrArg Neg.neg ((congrArg TrivSqZeroExt.snd (derivationLift_ofLie k g κ hκ hκs
    ((X : k⟦X⟧) • derivative k) (ofProd _ (u, 0)))).trans (snd_inl_add_inr _ _))

omit [CharZero k] in
/-- The Euler derivative of a loop without a pole has no pole and vanishes at `t = 0`. -/
theorem euler_mem_congruence {N : ℕ} {u : formalLoopAlgebra k g}
    (hu : u ∈ FormalLoopAlgebra.congruence k g N) :
    (LaurentSeries.eulerDerivation k).toLinearMap.rTensor g u ∈
        FormalLoopAlgebra.congruence k g N ∧
      FormalLoopAlgebra.evalZero k g
        ((LaurentSeries.eulerDerivation k).toLinearMap.rTensor g u) = 0 := by
  refine congruence_induction (P := fun u ↦
      (LaurentSeries.eulerDerivation k).toLinearMap.rTensor g u ∈
        FormalLoopAlgebra.congruence k g N ∧ FormalLoopAlgebra.evalZero k g
          ((LaurentSeries.eulerDerivation k).toLinearMap.rTensor g u) = 0)
    ⟨by rw [map_zero]; exact zero_mem _, by rw [map_zero, map_zero]⟩
    (fun u v hu hv ↦ ⟨by rw [map_add]; exact add_mem hu.1 hv.1,
      by rw [map_add, map_add, hu.2, hv.2, add_zero]⟩) (fun f x hf ↦ ?_) hu
  have h (m : ℤ) : (LaurentSeries.eulerDerivation k f).coeff m = m * f.coeff m := rfl
  refine ⟨tmul_mem_congruence _ _ fun m hm ↦ ?_, ?_⟩
  · change (LaurentSeries.eulerDerivation k f).coeff m = 0
    rw [h, hf m hm, mul_zero]
  · rw [LinearMap.rTensor_tmul]
    change (LaurentSeries.eulerDerivation k f).coeff 0 • x = 0
    rw [h, Int.cast_zero, zero_mul, zero_smul]

end Energy

omit [CharZero k] in
/-- The polar part of a loop is a finite sum of modes with negative powers of `t`. -/
theorem polarPart_mem_span (u : formalLoopAlgebra k g) : polarPart k g u ∈
    Submodule.span k (Set.range fun p : g × ℕ ↦ FormalLoopAlgebra.mode k p.1 (-(p.2 + 1 : ℤ))) := by
  obtain ⟨s, hs, h⟩ := exists_truncation u 0
  rw [mem_congruence_zero, map_sub, sub_eq_zero] at h
  rw [h]
  clear h
  induction hs using Submodule.span_induction with
  | zero => rw [map_zero]; exact zero_mem _
  | add s t _ _ hs ht => rw [map_add]; exact add_mem hs ht
  | smul c s _ hs => rw [map_smul]; exact Submodule.smul_mem _ c hs
  | mem s hs =>
    obtain ⟨⟨x, m⟩, rfl⟩ := hs
    rcases lt_or_ge m 0 with hm | hm
    · refine Submodule.subset_span ⟨(x, (-m - 1).toNat), ?_⟩
      have h : HahnSeries.truncLTLinearMap k (0 : ℤ) (HahnSeries.single m (1 : k)) =
          HahnSeries.single m 1 := HahnSeries.ext <| funext fun i ↦ by
        rw [HahnSeries.coe_truncLTLinearMap, HahnSeries.coeff_truncLT]
        split_ifs with hi
        · rfl
        · rw [HahnSeries.coeff_single_of_ne (by omega)]
      have hm' : -(((-m - 1).toNat : ℤ) + 1) = m := by omega
      simp only [hm', FormalLoopAlgebra.mode, polarPart, LinearMap.rTensor_tmul, h]
    · rw [mem_congruence_zero.1 (mode_mem_congruence x hm)]
      exact zero_mem _

variable {κ hκ hκs}

/-- The operator `L₀` on a mode. -/
theorem energy_mode (x : g) (m : ℤ) : energy κ hκ hκs (loop k g κ hκ hκs
    (FormalLoopAlgebra.mode k x m)) =
      (-m : k) • loop k g κ hκ hκs (FormalLoopAlgebra.mode k x m) := by
  have h : LaurentSeries.eulerDerivation k (HahnSeries.single m 1) =
      (m : k) • HahnSeries.single m (1 : k) := HahnSeries.ext <| funext fun i ↦ by
    change (i : k) * (HahnSeries.single m (1 : k)).coeff i =
      m * (HahnSeries.single m (1 : k)).coeff i
    rcases eq_or_ne i m with rfl | hi
    · rfl
    · rw [HahnSeries.coeff_single_of_ne hi, mul_zero, mul_zero]
  have h' : (LaurentSeries.eulerDerivation k).toLinearMap.rTensor g (FormalLoopAlgebra.mode k x m) =
      (m : k) • FormalLoopAlgebra.mode k x m := by
    rw [FormalLoopAlgebra.mode, LinearMap.rTensor_tmul]
    exact (congrArg (· ⊗ₜ[k] x) h).trans (TensorProduct.smul_tmul' ..).symm
  rw [energy_loop, h', ← loopMap_apply, map_smul, neg_smul, loopMap_apply]

section Eigen

variable {M : Type w} [AddCommGroup M] [Module k M] {D : Module.End k M}

omit [CharZero k] in
/-- An eigenvector in a sum of eigenspaces for other eigenvalues is zero. -/
theorem eq_zero_of_mem_iSup {ι : Type*} {f : ι → k} {c : k} (hf : ∀ i, f i ≠ c) {x : M}
    (hx : D x = c • x) (h : x ∈ ⨆ i, D.eigenspace (f i)) : x = 0 := by
  have h' : ⨆ i, D.eigenspace (f i) ≤ ⨆ r, ⨆ _ : r ≠ c, D.eigenspace r :=
    iSup_le fun i ↦ le_iSup₂_of_le (f i) (hf i) le_rfl
  exact Submodule.disjoint_def.1 (D.eigenspaces_iSupIndep c) x (Module.End.mem_eigenspace_iff.2 hx)
    (h' h)

omit [CharZero k] in
/-- A vector lies in the sum of the eigenspaces for the natural numbers if it does so up to a vector
that the operator kills. -/
theorem mem_iSup_of_sub_mem {x y : M} (hy : D y = 0)
    (h : x - y ∈ ⨆ n : ℕ, D.eigenspace (n + 1 : k)) : x ∈ ⨆ n : ℕ, D.eigenspace (n : k) := by
  have h' : ⨆ n : ℕ, D.eigenspace (n + 1 : k) ≤ ⨆ n : ℕ, D.eigenspace (n : k) :=
    iSup_le fun n ↦ le_iSup_of_le (n + 1) (by rw [Nat.cast_succ])
  rw [← sub_add_cancel x y]
  exact add_mem (h' h) (Submodule.mem_iSup_of_mem 0 (Module.End.mem_eigenspace_iff.2 (by
    rw [hy, Nat.cast_zero, zero_smul])))

variable [Module (Enveloping k g κ hκ hκs) M] [IsScalarTower k (Enveloping k g κ hκ hκs) M]
  (hD : ∀ a m, D (a • m) = energy κ hκ hκs a • m + a • D m)

include hD in
/-- Polar loops raise the eigenvalues of `L₀`. -/
theorem polarPart_smul_mem (u : formalLoopAlgebra k g) {x : M}
    (hx : x ∈ ⨆ n : ℕ, D.eigenspace (n : k)) :
    loop k g κ hκ hκs (polarPart k g u) • x ∈ ⨆ n : ℕ, D.eigenspace (n + 1 : k) := by
  rw [← loopMap_apply]
  have hu := polarPart_mem_span u
  generalize polarPart k g u = u at hu
  induction hu using Submodule.span_induction with
  | zero => rw [map_zero, zero_smul]; exact zero_mem _
  | add s t _ _ hs ht => rw [map_add, add_smul]; exact add_mem hs ht
  | smul c s _ hs => rw [map_smul, smul_assoc]; exact Submodule.smul_mem _ c hs
  | mem s hs =>
    obtain ⟨⟨y, m⟩, rfl⟩ := hs
    refine Submodule.iSup_induction _ (motive := fun x ↦ loopMap κ hκ hκs
      (FormalLoopAlgebra.mode k y (-(m + 1 : ℤ))) • x ∈ ⨆ n : ℕ, D.eigenspace (n + 1 : k)) hx
      (fun n x hx ↦ ?_) (by rw [smul_zero]; exact zero_mem _)
      fun a b ha hb ↦ by rw [smul_add]; exact add_mem ha hb
    refine Submodule.mem_iSup_of_mem (n + m) (Module.End.mem_eigenspace_iff.2 ?_)
    rw [loopMap_apply, hD, energy_mode, Module.End.mem_eigenspace_iff.1 hx, smul_assoc,
      smul_comm _ (n : k), ← add_smul]
    congr 1
    push_cast
    ring

variable {V : Type*} [AddCommGroup V] {T : V →+ M}
  (hT : Submodule.span k {x | ∃ w, ∃ y ∈ Set.range T, x = polarHom κ hκ hκs w • y} = ⊤)
  (hc : ∀ (c : k) v, ∃ w, c • T v = T w) (hV : ∀ v, D (T v) = 0)

include hD hT hc hV in
/-- A module with an operator `L₀` that the polar loops generate from a subspace `V`, which `L₀`
kills, is the sum of `V` and of eigenspaces of `L₀` with positive eigenvalues. -/
theorem exists_sub_mem_iSup (x : M) : ∃ v, x - T v ∈ ⨆ n : ℕ, D.eigenspace (n + 1 : k) := by
  have hadd {x y} (hx : ∃ v, x - T v ∈ ⨆ n : ℕ, D.eigenspace (n + 1 : k))
      (hy : ∃ v, y - T v ∈ ⨆ n : ℕ, D.eigenspace (n + 1 : k)) :
      ∃ v, x + y - T v ∈ ⨆ n : ℕ, D.eigenspace (n + 1 : k) := by
    obtain ⟨v, hv⟩ := hx
    obtain ⟨w, hw⟩ := hy
    exact ⟨v + w, by rw [map_add, add_sub_add_comm]; exact add_mem hv hw⟩
  have hsmul (c : k) {x} (hx : ∃ v, x - T v ∈ ⨆ n : ℕ, D.eigenspace (n + 1 : k)) :
      ∃ v, c • x - T v ∈ ⨆ n : ℕ, D.eigenspace (n + 1 : k) := by
    obtain ⟨v, hv⟩ := hx
    obtain ⟨w, hw⟩ := hc c v
    exact ⟨w, by rw [← hw, ← smul_sub]; exact Submodule.smul_mem _ c hv⟩
  induction (hT ▸ Submodule.mem_top : x ∈ _) using Submodule.span_induction with
  | zero => exact ⟨0, by rw [map_zero, sub_zero]; exact zero_mem _⟩
  | add x y _ _ hx hy => exact hadd hx hy
  | smul c x _ hx => exact hsmul c hx
  | mem x hx =>
    obtain ⟨w, _, ⟨v, rfl⟩, rfl⟩ := hx
    induction w using UniversalEnvelopingAlgebra.induction_left with
    | one => exact ⟨v, by rw [map_one, one_smul, sub_self]; exact zero_mem _⟩
    | add a b ha hb => rw [map_add, add_smul]; exact hadd ha hb
    | smul c a ha => rw [map_smul, smul_assoc]; exact hsmul c ha
    | ι_mul y a ha =>
      obtain ⟨_, u, rfl⟩ := y
      obtain ⟨w, hw⟩ := ha
      refine ⟨0, ?_⟩
      rw [map_zero, sub_zero, map_mul, polarHom_ι, mul_smul]
      exact polarPart_smul_mem hD u (mem_iSup_of_sub_mem (hV w) hw)

include hD hT hc hV in
/-- In such a module a vector that `L₀` kills lies in `V`. -/
theorem exists_eq_of_energy_eq_zero {x : M} (hx : D x = 0) : ∃ v, T v = x := by
  obtain ⟨v, hv⟩ := exists_sub_mem_iSup hD hT hc hV x
  refine ⟨v, (sub_eq_zero.1 (eq_zero_of_mem_iSup (c := 0) (fun n ↦ ?_) ?_ hv)).symm⟩
  · exact_mod_cast n.succ_ne_zero
  · rw [map_sub, hx, hV, sub_zero, zero_smul]

include hD hT hc hV in
/-- In such a module there is no vector with a negative eigenvalue. -/
theorem eq_zero_of_energy_eq {x : M} {n : ℤ} (hn : n < 0) (hx : D x = (n : k) • x) : x = 0 := by
  obtain ⟨v, hv⟩ := exists_sub_mem_iSup hD hT hc hV x
  refine eq_zero_of_mem_iSup (f := fun n : ℕ ↦ (n : k)) (fun m h ↦ ?_) hx
    (mem_iSup_of_sub_mem (hV v) hv)
  have : (m : ℤ) = n := by exact_mod_cast h
  omega

end Eigen

section Induced

variable (V : Type w) [AddCommGroup V] [Module (UniversalEnvelopingAlgebra k g) V]

variable (κ hκ hκs) in
/-- The operator `L₀` on the module induced from a representation `V` of `g`: it kills `V`. -/
theorem exists_inducedEnergy : ∃ D : Module.End k (Induced k g κ hκ hκs V),
    (∀ a m, D (a • m) = energy κ hκ hκs a • m + a • D m) ∧
      ∀ v, D (toInduced κ hκ hκs V v) = 0 := by
  have h (x) (hx : x ∈ inductionRelations k g κ hκ hκs V) :
      tensorDerivation (A := Enveloping k g κ hκ hκs) (energy κ hκ hκs) x ∈
        Submodule.span (Enveloping k g κ hκ hκs) (inductionRelations k g κ hκ hκs V) :=
    tensorDerivation_mem_span (A := Enveloping k g κ hκ hκs) energy_mul energy_loop
      (fun _ hu ↦ (euler_mem_congruence hu).1) (fun _ hu v ↦ by
        rw [(euler_mem_congruence hu).2, map_zero, zero_smul]) x hx
  exact ⟨quotientDerivation (A := Enveloping k g κ hκ hκs) energy_mul h,
    quotientDerivation_smul (A := Enveloping k g κ hκ hκs) energy_mul h,
    fun v ↦ congrArg Submodule.Quotient.mk
      (tensorDerivation_one_tmul (A := Enveloping k g κ hκ hκs) energy_mul v)⟩

variable (κ hκ hκs) in
/-- **The degrees in an induced module**: on the module induced from a representation `V` of `g`
there is an operator `L₀` whose kernel is `V` and that has no negative eigenvalue. -/
theorem exists_energy_induced : ∃ D : Induced k g κ hκ hκs V →+ Induced k g κ hκ hκs V,
    (∀ (a : Enveloping k g κ hκ hκs) m, D (a • m) = energy κ hκ hκs a • m + a • D m) ∧
      (∀ x, D x = 0 ↔ ∃ v, toInduced κ hκ hκs V v = x) ∧
        ∀ x (n : ℤ), n < 0 → D x = n • x → x = 0 := by
  obtain ⟨D, hD, hV⟩ := exists_inducedEnergy κ hκ hκs V
  have hc (c : k) (v : V) : ∃ w, c • toInduced κ hκ hκs V v = toInduced κ hκ hκs V w :=
    ⟨_, (algebraMap_smul (Enveloping k g κ hκ hκs) c _).symm.trans
      (algebraMap_smul_toInduced κ hκ hκs c v)⟩
  exact ⟨D.toAddMonoidHom, hD,
    fun x ↦ ⟨exists_eq_of_energy_eq_zero hD (span_polarHom_smul κ hκ hκs V) hc hV,
      fun ⟨v, hv⟩ ↦ hv ▸ hV v⟩, fun x n hn hx ↦
        eq_zero_of_energy_eq hD (span_polarHom_smul κ hκ hκs V) hc hV hn
          (hx.trans (Int.cast_smul_eq_zsmul k n x).symm)⟩

end Induced

end ComplementaryLemmas.KacMoodyModules
