import Canon.Bridge.Proofs.QuantumGroup.ComplexDeformation.Deformation
import Canon.Bridge.Proofs.QuantumLie.Datum
import Canon.Lemmas.QuantumGroup.HopfAlgebra
import Canon.Other.Proofs.Lemmas.QuantumGroup.Family.BraidingSeries
import Canon.Other.Proofs.QuantumGroup.WeightRepresentation.Braiding
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# The R-matrix braiding of a deformation at a complex parameter

An R-matrix braiding of weight representations is, carried to a module of the quantum group with
the same operators and weights, the braiding given by the universal R-matrix. So for `ħ` outside
`πiℚ` and `q = exp (ħ / 2)` the tensor square of the deformation of a module has this braiding.

## Main results

* `Bridge.ComplexDeformation.exists_isRMatrixBraiding`
* `Bridge.ComplexDeformation.exists_deformation_exp`
-/

noncomputable section

open ModuleCat
open scoped TensorProduct

namespace Bridge.ComplexDeformation

open QuantumGroup
open Canon.WeightRepresentation (mem_singular)

section Datum

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {C : CartanDatum ι} {I : Type*} [Fintype I]
  {D : Canon.CartanDatum I} {e : I ≃ ι}

/-- The forms on the weights of two matching data agree. -/
theorem IsDatumMatch.index_mul_weightForm (h : IsDatumMatch D C e) (hC : C.IsFiniteType)
    (hd : ∃ i, C.d i = 1) (μ ν : I → ℤ) :
    (C.index : ℚ) * D.weightForm μ ν =
      C.scaledWeightForm (reindexWeight e μ) (reindexWeight e ν) := by
  classical
  let C' : CartanDatum I :=
    { cartan := C.cartan.submatrix e e
      d := C.d ∘ e
      cartan_diag := fun i => C.cartan_diag (e i)
      cartan_nonpos := fun _ _ hij => C.cartan_nonpos _ _ (e.injective.ne hij)
      d_pos := fun i => C.d_pos (e i)
      symm := fun i j => C.symm (e i) (e j) }
  have hD : C'.toOther = D := by
    obtain ⟨a, d, _, _, _, _⟩ := D
    obtain rfl : a = fun i j => C.cartan (e i) (e j) := funext fun i => funext fun j => h.cartan i j
    obtain rfl : d = fun i => C.d (e i) := funext fun i => h.d_eq i
    rfl
  have hfin : C'.IsFiniteType := fun β hβ => by
    have := hC (β ∘ e.symm) fun h0 => hβ (funext fun i => by simpa using congrFun h0 (e i))
    rw [CartanDatum.rootNorm_eq_sum, ← e.sum_comp] at this
    simp only [← e.sum_comp (fun j => (β ∘ e.symm) (e _) * (β ∘ e.symm) j * _)] at this
    simpa [CartanDatum.rootNorm_eq_sum, C', ← e.sum_comp] using this
  obtain ⟨i₀, hi₀⟩ := hd
  have hindex : C'.index = C.index := Matrix.det_submatrix_equiv_self e C.cartan
  rw [← hindex, ← hD, C'.index_mul_weightForm_toOther hfin ⟨e.symm i₀, by simp [C', hi₀]⟩]
  congr 1
  simp only [CartanDatum.scaledWeightForm, C', Matrix.adjugate_submatrix_equiv_self]
  simp [dotProduct, Matrix.mulVec, ← e.sum_comp]

end Datum

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {C : CartanDatum ι} {I : Type}
  {D : Canon.CartanDatum I} {e : I ≃ ι}

section Module

variable {q : ℂˣ} {M : Type*} [AddCommGroup M] [Module ℂ M]
  [Module (Uq ℂ q (RootDatum.rootLattice C)) M]
  [IsScalarTower ℂ (Uq ℂ q (RootDatum.rootLattice C)) M]
  {W : Canon.WeightRepresentation D.weightLattice q} (h : IsDatumMatch D C e)
  (χ : M ≃ₗ[ℂ] W.space)
  (hE : ∀ i m, χ (Uq.E ℂ q (RootDatum.rootLattice C) (e i) • m) = W.E i (χ m))
  (hF : ∀ i m, χ (Uq.F ℂ q (RootDatum.rootLattice C) (e i) • m) = W.F i (χ m))
  (hW : ∀ μ m, χ m ∈ W.weightSpace μ ↔ m ∈ QuantumGroup.weightSpace q
    (RootDatum.rootLattice C) M (C.weight (reindexWeight e μ)))

include h hE hF hW

omit [Fintype ι] [DecidableEq ι] in
/-- An endomorphism of the tensor square of a weight representation commutes, on a module of the
quantum group with the same operators and weights, with the action through the coproduct. -/
theorem comm_tensorRep
    (f : Canon.WeightRepresentation.tensor W W ⟶ Canon.WeightRepresentation.tensor W W)
    (a : Uq ℂ q (RootDatum.rootLattice C)) :
    ((TensorProduct.congr χ χ).symm.toLinearMap ∘ₗ f.toLinearMap ∘ₗ
        (TensorProduct.congr χ χ).toLinearMap) ∘ₗ
        Hopf.tensorRep (IsRMatrixBraiding.action ℂ q (RootDatum.rootLattice C) M)
          (IsRMatrixBraiding.action ℂ q (RootDatum.rootLattice C) M) a =
      Hopf.tensorRep (IsRMatrixBraiding.action ℂ q (RootDatum.rootLattice C) M)
          (IsRMatrixBraiding.action ℂ q (RootDatum.rootLattice C) M) a ∘ₗ
        ((TensorProduct.congr χ χ).symm.toLinearMap ∘ₗ f.toLinearMap ∘ₗ
          (TensorProduct.congr χ χ).toLinearMap) := by
  classical
  let χ₂ : (M ⊗[ℂ] M) ≃ₗ[ℂ] (W.space ⊗[ℂ] W.space) := TensorProduct.congr χ χ
  let c : Module.End ℂ (M ⊗[ℂ] M) :=
    χ₂.symm.toLinearMap ∘ₗ f.toLinearMap ∘ₗ χ₂.toLinearMap
  have hc : ∀ u, χ₂ (c u) = f.toLinearMap (χ₂ u) := fun u => χ₂.apply_symm_apply _
  let ρ := IsRMatrixBraiding.action ℂ q (RootDatum.rootLattice C) M
  let P : Uq ℂ q (RootDatum.rootLattice C) → Module.End ℂ (M ⊗[ℂ] M) := Hopf.tensorRep ρ ρ
  change c ∘ₗ P a = P a ∘ₗ c
  -- the torus acts on weight vectors by scalars
  have hK : ∀ γ {μ : I → ℤ} {m : M}, χ m ∈ W.weightSpace μ →
      χ (Uq.K ℂ q (RootDatum.rootLattice C) γ • m) =
        ((q ^ C.weight (reindexWeight e μ) γ : ℂˣ) : ℂ) • χ m := by
    intro γ μ m hm
    rw [(hW μ m).1 hm γ, map_smul]
  have hroot : ∀ i μ, C.weight (reindexWeight e μ) ((RootDatum.rootLattice C).root (e i)) =
      (D.d i : ℤ) * μ i := by
    intro i μ
    rw [LatticeDatum.weight_rootLattice_root, h.d_eq, reindexWeight_apply,
      e.symm_apply_apply]
  have hKi : ∀ i m, χ (Uq.K ℂ q (RootDatum.rootLattice C)
      ((RootDatum.rootLattice C).root (e i)) • m) = W.K i (χ m) := fun i m => by
    obtain ⟨w, rfl⟩ := χ.symm.surjective m
    rw [χ.apply_symm_apply]
    refine LinearMap.congr_fun (W.ext_weight
      (f := χ.toLinearMap ∘ₗ ρ (Uq.K ℂ q (RootDatum.rootLattice C)
        ((RootDatum.rootLattice C).root (e i))) ∘ₗ χ.symm.toLinearMap)
      (g := W.K i) fun μ w hw => ?_) w
    refine (hK _ (m := χ.symm w) (by rwa [χ.apply_symm_apply])).trans ?_
    rw [χ.apply_symm_apply, W.K_apply i hw, hroot, zpow_mul, zpow_natCast]
    rfl
  have hKi' : ∀ i m, χ (Uq.K ℂ q (RootDatum.rootLattice C)
      (-(RootDatum.rootLattice C).root (e i)) • m) = W.Kinv i (χ m) := fun i m => by
    obtain ⟨w, rfl⟩ := χ.symm.surjective m
    rw [χ.apply_symm_apply]
    refine LinearMap.congr_fun (W.ext_weight
      (f := χ.toLinearMap ∘ₗ ρ (Uq.K ℂ q (RootDatum.rootLattice C)
        (-(RootDatum.rootLattice C).root (e i))) ∘ₗ χ.symm.toLinearMap)
      (g := W.Kinv i) fun μ w hw => ?_) w
    refine (hK _ (m := χ.symm w) (by rwa [χ.apply_symm_apply])).trans ?_
    rw [χ.apply_symm_apply, W.Kinv_apply i hw, map_neg, hroot, zpow_neg, zpow_mul, zpow_natCast]
    rfl
  induction a using Uq.induction_on with
  | algebraMap r => ext; simp [P, c, Algebra.algebraMap_eq_smul_one]
  | E i =>
    obtain ⟨i, rfl⟩ := e.surjective i
    have hPE : ∀ u, χ₂ (P (Uq.E ℂ q (RootDatum.rootLattice C) (e i)) u) =
        W.tensorE W i (χ₂ u) := fun u => by
      refine LinearMap.congr_fun (f := χ₂.toLinearMap ∘ₗ P _) (g := W.tensorE W i ∘ₗ χ₂.toLinearMap)
        (TensorProduct.ext' fun a d => ?_) u
      simp [P, χ₂, Hopf.tensorRep, Uq.comul_apply, Uq.comul_E, ρ, IsRMatrixBraiding.action,
        Canon.WeightRepresentation.tensorE_tmul, Module.endTensorEndAlgHom_apply, hE]
      exact congrArg _ (hKi i d)
    refine LinearMap.ext fun u => χ₂.injective ?_
    change χ₂ (c (P _ u)) = χ₂ (P _ (c u))
    rw [hc, hPE, hPE, hc]
    exact f.comm_E i _
  | F i =>
    obtain ⟨i, rfl⟩ := e.surjective i
    have hPF : ∀ u, χ₂ (P (Uq.F ℂ q (RootDatum.rootLattice C) (e i)) u) =
        W.tensorF W i (χ₂ u) := fun u => by
      refine LinearMap.congr_fun (f := χ₂.toLinearMap ∘ₗ P _) (g := W.tensorF W i ∘ₗ χ₂.toLinearMap)
        (TensorProduct.ext' fun a d => ?_) u
      simp [P, χ₂, Hopf.tensorRep, Uq.comul_apply, Uq.comul_F, ρ, IsRMatrixBraiding.action,
        Canon.WeightRepresentation.tensorF_tmul, Module.endTensorEndAlgHom_apply, hF]
      exact congrArg (· ⊗ₜ[ℂ] _) (hKi' i a)
    refine LinearMap.ext fun u => χ₂.injective ?_
    change χ₂ (c (P _ u)) = χ₂ (P _ (c u))
    rw [hc, hPF, hPF, hc]
    exact f.comm_F i _
  | K γ =>
    have hPK : ∀ l, ∀ z ∈ W.tensorWeightSpace W l,
        χ₂ (P (Uq.K ℂ q (RootDatum.rootLattice C) γ) (χ₂.symm z)) =
          ((q ^ C.weight (reindexWeight e l) γ : ℂˣ) : ℂ) • z := by
      intro l z hz
      refine LinearMap.mem_eqLocus.1 (W.tensorWeightSpace_le W
        (N := LinearMap.eqLocus (χ₂.toLinearMap ∘ₗ P _ ∘ₗ χ₂.symm.toLinearMap)
          (((q ^ C.weight (reindexWeight e l) γ : ℂˣ) : ℂ) • LinearMap.id))
        (fun μ ν hl x hx y hy => ?_) hz)
      rw [LinearMap.mem_eqLocus]
      have hx' := hK γ (m := χ.symm x) (μ := μ) (by rwa [χ.apply_symm_apply])
      have hy' := hK γ (m := χ.symm y) (μ := ν) (by rwa [χ.apply_symm_apply])
      simp [P, χ₂, Hopf.tensorRep, Uq.comul_apply, Uq.comul_K, ρ, IsRMatrixBraiding.action,
        Module.endTensorEndAlgHom_apply, hx', hy', ← hl, CartanDatum.weight_add, zpow_add,
        TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_smul, mul_comm]
    refine LinearMap.ext fun u => χ₂.injective ?_
    obtain ⟨z, rfl⟩ := χ₂.symm.surjective u
    refine LinearMap.congr_fun ((Canon.WeightRepresentation.tensor W W).ext_weight
      (f := χ₂.toLinearMap ∘ₗ (c ∘ₗ P _) ∘ₗ χ₂.symm.toLinearMap)
      (g := χ₂.toLinearMap ∘ₗ (P _ ∘ₗ c) ∘ₗ χ₂.symm.toLinearMap) fun l z hz => ?_) z
    change χ₂ (c (P _ (χ₂.symm z))) = χ₂ (P _ (c (χ₂.symm z)))
    rw [hc, hPK l z hz, map_smul, ← χ₂.symm_apply_apply (c (χ₂.symm z)), hc, χ₂.apply_symm_apply,
      hPK l _ (f.map_mem l z hz)]
  | add a d ha hd => simp [P, map_add, LinearMap.comp_add, LinearMap.add_comp, ha, hd]
  | mul a d ha hd =>
    simp only [P, map_mul, Module.End.mul_eq_comp] at ha hd ⊢
    rw [← LinearMap.comp_assoc, ha, LinearMap.comp_assoc, hd, ← LinearMap.comp_assoc]

/-- On a vector on which only the powers of one `E i` act, a series map is the sum over them of
the quantum exponential. -/
theorem apply_tmul_pow (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) {s : ℂˣ}
    {κ : (I → ℤ) → (I → ℤ) → ℂˣ}
    (hκ : ∀ μ ν, κ μ ν = s ^ C.scaledWeightForm (reindexWeight e μ) (reindexWeight e ν))
    {θ : List I → List I →₀ ℂ}
    (hθ : Canon.WeightRepresentation.IsStandardSeries D.weightLattice q κ θ)
    {f : Canon.WeightRepresentation.tensor W W ⟶ Canon.WeightRepresentation.tensor W W}
    (hf : Canon.WeightRepresentation.IsSeriesMap κ θ f) (i : I) (x y : ι → ℤ) (v w : M) (N : ℕ)
    (hv : v ∈ QuantumGroup.weightSpace q (RootDatum.rootLattice C) M (C.weight x))
    (hEj : ∀ j, j ≠ e i → ∀ n : ℕ, Uq.E ℂ q (RootDatum.rootLattice C) j •
      Uq.E ℂ q (RootDatum.rootLattice C) (e i) ^ n • v = 0)
    (hN : Uq.E ℂ q (RootDatum.rootLattice C) (e i) ^ N • v = 0)
    (hw : w ∈ QuantumGroup.weightSpace q (RootDatum.rootLattice C) M (C.weight y)) :
    f.toLinearMap (χ v ⊗ₜ[ℂ] χ w) =
      TensorProduct.congr χ χ (TensorProduct.comm ℂ M M (∑ n ∈ Finset.range N,
        (((q ^ C.d (e i) : ℂˣ) : ℂ) ^ (n * (n - 1) / 2) *
            (((q ^ C.d (e i) : ℂˣ) : ℂ) - ((q ^ C.d (e i))⁻¹ : ℂˣ)) ^ n /
            qFactorial (q ^ C.d (e i)) n *
          ((s ^ C.scaledWeightForm (x + (n : ℤ) • fun j => C.cartan j (e i))
            (y - (n : ℤ) • fun j => C.cartan j (e i)) : ℂˣ) : ℂ)) •
          (Uq.E ℂ q (RootDatum.rootLattice C) (e i) ^ n • v) ⊗ₜ[ℂ]
            (Uq.F ℂ q (RootDatum.rootLattice C) (e i) ^ n • w))) := by
  classical
  have hpow : ∀ n m, χ (Uq.E ℂ q (RootDatum.rootLattice C) (e i) ^ n • m) =
      (W.E i ^ n) (χ m) := by
    intro n m
    induction n generalizing m with
    | zero => simp
    | succ n ih => rw [pow_succ, mul_smul, ih, hE, pow_succ, Module.End.mul_apply]
  have hpowF : ∀ n m, χ (Uq.F ℂ q (RootDatum.rootLattice C) (e i) ^ n • m) =
      (W.F i ^ n) (χ m) := by
    intro n m
    induction n generalizing m with
    | zero => simp
    | succ n ih => rw [pow_succ, mul_smul, ih, hF, pow_succ, Module.End.mul_apply]
  have hrepl : ∀ n, W.monomialE (List.replicate n i) = W.E i ^ n ∧
      W.monomialF (List.replicate n i) = W.F i ^ n := fun n => by
    simp [Canon.WeightRepresentation.monomialE, Canon.WeightRepresentation.monomialF]
  -- only the powers of `E i` survive on `v`
  have honly : ∀ a : List I, W.monomialE a (χ v) ≠ 0 →
      ∃ n, n < N ∧ a = List.replicate n i := by
    intro a
    induction a with
    | nil =>
      intro h0
      refine ⟨0, Nat.pos_of_ne_zero fun hN0 => h0 ?_, rfl⟩
      subst hN0
      simpa [Canon.WeightRepresentation.monomialE] using congrArg χ hN
    | cons j a ih =>
      intro h0
      have hcons : W.monomialE (j :: a) (χ v) = W.E j (W.monomialE a (χ v)) := by
        simp [Canon.WeightRepresentation.monomialE]
      rw [hcons] at h0
      obtain ⟨n, hn, rfl⟩ := ih fun h1 => h0 (by rw [h1, map_zero])
      rw [(hrepl n).1, ← hpow, ← hE] at h0
      obtain rfl : j = i := by_contra fun hj =>
        h0 (by rw [hEj (e j) (e.injective.ne hj) n, map_zero])
      refine ⟨n + 1, ?_, rfl⟩
      by_contra hlt
      obtain rfl : N = n + 1 := by omega
      rw [← mul_smul, ← pow_succ', hN, map_zero] at h0
      exact h0 rfl
  have hwt : ∀ {z : ι → ℤ} {m : M},
      m ∈ QuantumGroup.weightSpace q (RootDatum.rootLattice C) M (C.weight z) →
      χ m ∈ W.weightSpace ((reindexWeight e).symm z) := fun {z m} hm =>
    (hW _ m).2 (by rwa [AddEquiv.apply_symm_apply])
  rw [hf.apply_eq (hwt hv) (hwt hw) (t := (Finset.range N).image fun n => List.replicate n i)
      fun a ha => by_contra fun h0 => by
        obtain ⟨n, hn, rfl⟩ := honly a h0
        exact ha (Finset.mem_image_of_mem _ (Finset.mem_range.2 hn)),
    Finset.sum_image fun a _ d _ hr => by simpa using congrArg List.length hr,
    map_sum, map_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [(hrepl n).1, ← hpow]
  by_cases h0 : Uq.E ℂ q (RootDatum.rootLattice C) (e i) ^ n • v = 0
  · simp [h0]
  have hθn := hθ.2.2.2 i n ⟨W, fun hz => h0 (χ.injective (by
    rw [hpow, hz, LinearMap.zero_apply, map_zero]))⟩
  rw [h.d_eq, otherQFactorial_eq] at hθn
  have hne : qFactorial (q ^ C.d (e i)) n ≠ 0 := fun hz => by
    rw [hz, zero_mul] at hθn
    exact mul_ne_zero (Units.ne_zero _) (pow_ne_zero n (pow_d_sub_inv_ne_zero hq (e i))) hθn.symm
  rw [Finsupp.sum, Finset.sum_subset (s₂ := {List.replicate n i}) (fun b hb => by
    rw [Finset.mem_singleton]
    exact List.perm_replicate.1 (hθ.2.1 _ b hb).symm) (fun b _ hb => by
      simp [Finsupp.notMem_support_iff.1 hb]), Finset.sum_singleton, (hrepl n).2, ← hpowF,
    hκ, List.map_replicate, List.sum_replicate, map_add, map_sub, map_nsmul,
    h.reindexWeight_root, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply, ← natCast_zsmul,
    LinearEquiv.map_smul, LinearEquiv.map_smul, TensorProduct.comm_tmul, TensorProduct.congr_tmul,
    ← Units.val_pow_eq_pow_val, ← hθn, mul_div_cancel_left₀ _ hne]
  rfl

end Module

/-- An R-matrix braiding of weight representations, on a module of the quantum group with the same
operators and weights, is given by the universal R-matrix. -/
theorem exists_isRMatrixBraiding (h : IsDatumMatch D C e) (hD : D.IsFiniteType) (s : ℂˣ)
    (hs : ∀ n : ℕ, n ≠ 0 → s ^ n ≠ 1) {q : ℂˣ} (hqs : s ^ C.index = q)
    {κ : (I → ℤ) → (I → ℤ) → ℂˣ}
    (hκ : ∀ μ ν, κ μ ν = s ^ C.scaledWeightForm (reindexWeight e μ) (reindexWeight e ν))
    {M : Type*} [AddCommGroup M] [Module ℂ M]
    [Module (Uq ℂ (s ^ C.index) (RootDatum.rootLattice C)) M]
    [IsScalarTower ℂ (Uq ℂ (s ^ C.index) (RootDatum.rootLattice C)) M]
    {W : Canon.WeightRepresentation D.weightLattice q} (χ : M ≃ₗ[ℂ] W.space)
    (hE : ∀ i m, χ (Uq.E ℂ (s ^ C.index) (RootDatum.rootLattice C) (e i) • m) = W.E i (χ m))
    (hF : ∀ i m, χ (Uq.F ℂ (s ^ C.index) (RootDatum.rootLattice C) (e i) • m) = W.F i (χ m))
    (hW : ∀ μ m, χ m ∈ W.weightSpace μ ↔ m ∈ QuantumGroup.weightSpace (s ^ C.index)
      (RootDatum.rootLattice C) M (C.weight (reindexWeight e μ)))
    (f : Canon.WeightRepresentation.tensor W W ⟶ Canon.WeightRepresentation.tensor W W)
    (hf : Canon.WeightRepresentation.IsRMatrixBraiding κ f) :
    ∃ c : Module.End ℂ (M ⊗[ℂ] M), QuantumGroup.IsRMatrixBraiding C s c ∧
      ∀ u, TensorProduct.congr χ χ (c u) = f.toLinearMap (TensorProduct.congr χ χ u) := by
  subst hqs
  have hi : C.index ≠ 0 := (C.index_pos (h.isFiniteType hD)).ne'
  have hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1 := fun n hn h0 => by
    refine hs (C.index.natAbs * n) (Nat.mul_ne_zero (Int.natAbs_ne_zero.2 hi) hn) ?_
    rw [← zpow_natCast, Nat.cast_mul, Int.natAbs_of_nonneg (C.index_pos (h.isFiniteType hD)).le,
      zpow_mul, zpow_natCast]
    exact h0
  obtain ⟨θ, hθ, hser⟩ := hf.exists_series
  refine ⟨(TensorProduct.congr χ χ).symm.toLinearMap ∘ₗ f.toLinearMap ∘ₗ
      (TensorProduct.congr χ χ).toLinearMap,
    ⟨hi, hs, span_primitive_eq_top hD hq χ hE hF hW, ?_, comm_tensorRep h χ hE hF hW f, ?_, ?_⟩,
    fun u => (TensorProduct.congr χ χ).apply_symm_apply _⟩
  · refine eq_top_iff.2 fun m _ => ?_
    have : χ m ∈ (⨆ y : ι → ℤ, QuantumGroup.weightSpace (s ^ C.index) (RootDatum.rootLattice C) M
        (C.weight y)).map χ.toLinearMap := by
      refine (iSup_le fun μ => ?_ : (⨆ μ, W.weightSpace μ) ≤ _)
        (W.iSup_weightSpace.ge Submodule.mem_top)
      intro w hw
      obtain ⟨v, rfl⟩ := χ.surjective w
      exact ⟨v, Submodule.mem_iSup_of_mem _ ((hW μ v).1 hw), rfl⟩
    obtain ⟨v, hv, hvm⟩ := this
    rwa [← χ.injective hvm]
  · intro x y v w hv hEv hw
    refine (TensorProduct.congr χ χ).injective ?_
    refine ((TensorProduct.congr χ χ).apply_symm_apply _).trans ?_
    change f.toLinearMap (χ v ⊗ₜ[ℂ] χ w) = _
    rw [hser.apply_singular hθ.1 ((hW ((reindexWeight e).symm x) v).2
        (by rwa [AddEquiv.apply_symm_apply])) (fun i => by rw [← hE, hEv, map_zero])
      ((hW ((reindexWeight e).symm y) w).2 (by rwa [AddEquiv.apply_symm_apply])), hκ,
      AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply, map_smul, TensorProduct.congr_tmul]
  · intro i x y v w N hv hEj hN hw
    obtain ⟨i, rfl⟩ := e.surjective i
    refine (TensorProduct.congr χ χ).injective ?_
    exact ((TensorProduct.congr χ χ).apply_symm_apply _).trans
      (apply_tmul_pow h χ hE hF hW hq hκ hθ hser i x y v w N hv hEj hN hw)

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g]
  [LieAlgebra.IsSimple ℂ g] {H : LieSubalgebra ℂ g}
  {b : LieAlgebra.Basis ι H} {hC : ∀ i j, C.cartan i j = b.A j i} {hd : ∃ i, C.d i = 1}
  {V : Type*} [AddCommGroup V] [Module ℂ V] [LieRingModule g V] [LieModule ℂ g V]
  [FiniteDimensional ℂ V] [DecidableEq I] [Fintype I]
  {V' : Type} [AddCommGroup V'] [Module ℂ V'] [LieRingModule (D.lieAlgebra ℂ) V']
  [LieModule ℂ (D.lieAlgebra ℂ) V'] [FiniteDimensional ℂ V']

/-- For `ħ` outside `πiℚ` and `s ^ D = exp (ħ / 2)` the deformation of a module is a quantum
deformation, and the R-matrix braidings of weight representations give its tensor square the
braiding of the universal R-matrix. -/
theorem exists_deformation_exp (h : IsDatumMatch D C e) (hD : D.IsFiniteType) (ψ : V ≃ₗ[ℂ] V')
    (he : ∀ i v, ψ ⁅b.e (e i), v⁆ = ⁅D.lieE ℂ i, ψ v⁆)
    (hh : ∀ i v, ψ ⁅b.h (e i), v⁆ = ⁅D.lieH ℂ i, ψ v⁆) (ħ : ℂ) (s : ℂˣ)
    (hħ : ∀ r : ℚ, ħ ≠ Real.pi * Complex.I * r)
    (hs : (s : ℂ) = Complex.exp (ħ / (2 * C.index))) :
    ∃ (hq : ∀ m : ℕ, m ≠ 0 → (s ^ C.index) ^ m ≠ 1)
      (W : Canon.WeightRepresentation D.weightLattice
        (Units.mk0 (Complex.exp (ħ / 2)) (Complex.exp_ne_zero _)))
      (χ : deformation b V C hC hd (s ^ C.index) hq ≃ₗ[ℂ] W.space),
      Canon.WeightRepresentation.IsQuantumDeformation V' W ∧
      ∀ f : Canon.WeightRepresentation.tensor W W ⟶ Canon.WeightRepresentation.tensor W W,
        Canon.WeightRepresentation.IsRMatrixBraiding (fun μ ν => Units.mk0
          (Complex.exp (ħ / 2 * D.weightForm μ ν)) (Complex.exp_ne_zero _)) f →
        ∃ c, QuantumGroup.IsRMatrixBraiding C s c ∧
          ∀ u, TensorProduct.congr χ χ (c u) = f.toLinearMap (TensorProduct.congr χ χ u) := by
  have hCf := h.isFiniteType hD
  have hi : (C.index : ℂ) ≠ 0 := Int.cast_ne_zero.2 (C.index_pos hCf).ne'
  have hroot : ∀ n : ℕ, n ≠ 0 → s ^ n ≠ 1 := fun n hn h0 => by
    have h1 := congrArg (Units.val) h0
    rw [Units.val_pow_eq_pow_val, Units.val_one, hs, ← Complex.exp_nat_mul,
      Complex.exp_eq_one_iff] at h1
    obtain ⟨k, hk⟩ := h1
    refine hħ (4 * C.index * k / n) ?_
    field_simp at hk
    push_cast
    field_simp
    linear_combination hk
  have hq : ∀ m : ℕ, m ≠ 0 → (s ^ C.index) ^ m ≠ 1 := fun n hn h0 => by
    refine hroot (C.index.natAbs * n)
      (Nat.mul_ne_zero (Int.natAbs_ne_zero.2 (C.index_pos hCf).ne') hn) ?_
    rw [← zpow_natCast, Nat.cast_mul, Int.natAbs_of_nonneg (C.index_pos hCf).le, zpow_mul,
      zpow_natCast]
    exact h0
  have hsD : s ^ C.index = Units.mk0 (Complex.exp (ħ / 2)) (Complex.exp_ne_zero _) := by
    refine Units.ext ?_
    rw [Units.val_zpow_eq_zpow_val, hs, ← Complex.exp_int_mul, Units.val_mk0]
    congr 1
    field_simp
  refine ⟨hq, ?_⟩
  have key : ∀ {q : ℂˣ}, s ^ C.index = q →
      ∃ (W : Canon.WeightRepresentation D.weightLattice q)
        (χ : deformation b V C hC hd (s ^ C.index) hq ≃ₗ[ℂ] W.space),
        Canon.WeightRepresentation.IsQuantumDeformation V' W ∧
        ∀ f : Canon.WeightRepresentation.tensor W W ⟶ Canon.WeightRepresentation.tensor W W,
          Canon.WeightRepresentation.IsRMatrixBraiding (fun μ ν => Units.mk0
            (Complex.exp (ħ / 2 * D.weightForm μ ν)) (Complex.exp_ne_zero _)) f →
          ∃ c, QuantumGroup.IsRMatrixBraiding C s c ∧
            ∀ u, TensorProduct.congr χ χ (c u) = f.toLinearMap (TensorProduct.congr χ χ u) := by
    rintro q rfl
    obtain ⟨W, χ, hE, hF, hW, hdef⟩ := exists_isQuantumDeformation (hC := hC) (hd := hd) h
      (hD := hD) ψ he hh hq
    refine ⟨W, χ, hdef, fun f hf => exists_isRMatrixBraiding h hD s hroot rfl (fun μ ν => ?_) χ
      hE hF hW f hf⟩
    refine Units.ext ?_
    rw [Units.val_zpow_eq_zpow_val, hs, ← Complex.exp_int_mul, Units.val_mk0]
    have hform := congrArg (Rat.cast : ℚ → ℂ) (h.index_mul_weightForm hCf hd μ ν)
    push_cast at hform
    congr 1
    field_simp
    linear_combination ħ * hform
  exact key hsD

end Bridge.ComplexDeformation

end
