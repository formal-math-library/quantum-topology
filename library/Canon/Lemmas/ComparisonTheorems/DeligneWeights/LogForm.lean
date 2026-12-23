/-
Holomorphic logarithmic forms on open sets of `ℂ^d`.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.SeveralVariables
import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.LinearAlgebra.Multilinear.FiniteDimensional

/-!
# Holomorphic logarithmic forms

On an open set `V` of `ℂ^d` with the hyperplanes `z_j = 0` for `j` in a finite set `J`, the
logarithmic forms of weight at most `m` are the sums of the products of a holomorphic form and of at
most `m` of the forms `dz_j / z_j`.

## Main definitions

* `ComparisonTheorems.DeligneWeights.coordIdeal I k`: the alternating forms of degree `k` on `ℂ^d` that
  are multiples of `dz_i` for each `i` in `I`.
* `ComparisonTheorems.DeligneWeights.IsLogFormOn J V m w`: the form `w` is logarithmic on `V`, of weight
  at most `m`.

## Main results

* `ComparisonTheorems.DeligneWeights.IsLogFormOn.extDeriv`: the derivative of a logarithmic form is
  logarithmic, of the same weight.
-/

open Set Filter Finset
open scoped Topology

noncomputable section

namespace ComparisonTheorems.DeligneWeights

variable {d k : ℕ}

/-- The alternating forms of degree `k` on `ℂ^d` that are multiples of `dz_i` for each `i` in `I`,
that is, zero on all vectors with the `i`-th coordinate zero. -/
def coordIdeal (I : Finset (Fin d)) (k : ℕ) : Submodule ℂ ((Fin d → ℂ) [⋀^Fin k]→L[ℂ] ℂ) where
  carrier := {b | ∀ i ∈ I, ∀ v : Fin k → Fin d → ℂ, (∀ l, v l i = 0) → b v = 0}
  zero_mem' _ _ _ _ := rfl
  add_mem' ha hb i hi v hv := by
    rw [ContinuousAlternatingMap.add_apply, ha i hi v hv, hb i hi v hv, add_zero]
  smul_mem' c b hb i hi v hv := by
    rw [ContinuousAlternatingMap.smul_apply, hb i hi v hv, smul_zero]

/-- A larger set of coordinates gives a smaller space of multiples. -/
theorem coordIdeal_anti {I I' : Finset (Fin d)} (h : I ⊆ I') : coordIdeal I' k ≤ coordIdeal I k :=
  fun _ hb i hi => hb i (h hi)

/-- For the empty set of coordinates there is no condition. -/
@[simp]
theorem coordIdeal_empty : coordIdeal (∅ : Finset (Fin d)) k = ⊤ :=
  eq_top_iff.2 fun _ _ i hi => absurd hi (Finset.notMem_empty i)

/-- The product of `dz_i` and a multiple of `dz_i` is zero. -/
theorem alternatizeUncurryFin_smulRight_proj {I : Finset (Fin d)} {i : Fin d} (hi : i ∈ I)
    {b : (Fin d → ℂ) [⋀^Fin k]→L[ℂ] ℂ} (hb : b ∈ coordIdeal I k) :
    ContinuousAlternatingMap.alternatizeUncurryFin
      ((ContinuousLinearMap.proj i : (Fin d → ℂ) →L[ℂ] ℂ).smulRight b) = 0 := by
  refine ContinuousAlternatingMap.toAlternatingMap_injective
    (Module.Basis.ext_alternating (Pi.basisFun ℂ (Fin d)) fun e he => ?_)
  change ContinuousAlternatingMap.alternatizeUncurryFin _ _ = 0
  rw [ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  simp only [Pi.basisFun_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply,
    ContinuousAlternatingMap.smul_apply]
  by_cases hj : e j = i
  · rw [hb i hi _ fun l => ?_, smul_zero, smul_zero]
    exact Pi.single_eq_of_ne (fun h => j.succAbove_ne l (he (hj.trans h)).symm) _
  · rw [Pi.single_eq_of_ne (Ne.symm hj), zero_smul, smul_zero]

variable {J : Finset (Fin d)} {V : Set (Fin d → ℂ)} {m : ℤ}

/-- The derivative of a form with values in the multiples of `dz_i` for `i` in `I`. -/
theorem extDeriv_mem_coordIdeal {I : Finset (Fin d)} (hV : IsOpen V)
    {b : (Fin d → ℂ) → (Fin d → ℂ) [⋀^Fin k]→L[ℂ] ℂ} (hb : DifferentiableOn ℂ b V)
    (h : ∀ x ∈ V, b x ∈ coordIdeal I k) {x : Fin d → ℂ} (hx : x ∈ V) :
    extDeriv b x ∈ coordIdeal I (k + 1) := by
  intro i hi v hv
  rw [extDeriv_apply (hb.differentiableAt (hV.mem_nhds hx))]
  refine Finset.sum_eq_zero fun j _ => ?_
  have h0 : (fun y => b y (j.removeNth v)) =ᶠ[𝓝 x] fun _ => 0 :=
    eventually_of_mem (hV.mem_nhds hx) fun y hy => h y hy i hi _ fun l => hv _
  rw [h0.fderiv_eq]
  simp

instance : FiniteDimensional ℂ ((Fin d → ℂ) [⋀^Fin k]→L[ℂ] ℂ) :=
  have : FiniteDimensional ℂ (ContinuousMultilinearMap ℂ (fun _ : Fin k => Fin d → ℂ) ℂ) :=
    FiniteDimensional.of_injective (ContinuousMultilinearMap.toMultilinearMapLinear :
      ContinuousMultilinearMap ℂ (fun _ : Fin k => Fin d → ℂ) ℂ →ₗ[ℂ] _)
        ContinuousMultilinearMap.toMultilinearMap_injective
  FiniteDimensional.of_injective
    (ContinuousAlternatingMap.toContinuousMultilinearMapLI (𝕜 := ℂ) (E := Fin d → ℂ) (F := ℂ)
      (ι := Fin k)).toLinearMap ContinuousAlternatingMap.toContinuousMultilinearMap_injective

/-- The derivative of a holomorphic form is holomorphic. -/
theorem differentiableOn_extDeriv (hV : IsOpen V)
    {b : (Fin d → ℂ) → (Fin d → ℂ) [⋀^Fin k]→L[ℂ] ℂ} (hb : DifferentiableOn ℂ b V) :
    DifferentiableOn ℂ (extDeriv b) V :=
  (ContinuousAlternatingMap.alternatizeUncurryFinCLM
    ℂ (Fin d → ℂ) ℂ).differentiable.comp_differentiableOn
      (StableMappingClass.Moduli.differentiableOn_fderiv hV hb)

/-- The form `w` is a **holomorphic logarithmic form** of weight at most `m` on the set `V`, for the
hyperplanes `z_j = 0` with `j` in `J`: off these it is the sum over the sets `I` of at most `m`
elements of `J` of holomorphic multiples of the products of the forms `dz_i / z_i` with `i` in
`I`. -/
def IsLogFormOn (J : Finset (Fin d)) (V : Set (Fin d → ℂ)) (m : ℤ)
    (w : (Fin d → ℂ) → (Fin d → ℂ) [⋀^Fin k]→L[ℂ] ℂ) : Prop :=
  ∃ b : Finset (Fin d) → (Fin d → ℂ) → (Fin d → ℂ) [⋀^Fin k]→L[ℂ] ℂ,
    (∀ I, DifferentiableOn ℂ (b I) V ∧ ∀ x ∈ V, b I x ∈ coordIdeal I k) ∧
      ∀ x ∈ V, (∀ j ∈ J, x j ≠ 0) →
        w x = ∑ I ∈ J.powerset with (I.card : ℤ) ≤ m, (∏ i ∈ I, x i)⁻¹ • b I x

variable {w w' : (Fin d → ℂ) → (Fin d → ℂ) [⋀^Fin k]→L[ℂ] ℂ}

/-- A logarithmic form stays one on a smaller set, and for a larger weight. -/
theorem IsLogFormOn.mono {V' : Set (Fin d → ℂ)} {m' : ℤ} (hw : IsLogFormOn J V m w) (hV : V' ⊆ V)
    (hm : m ≤ m') : IsLogFormOn J V' m' w := by
  classical
  obtain ⟨b, hb, h⟩ := hw
  refine ⟨fun I => if (I.card : ℤ) ≤ m then b I else 0, fun I => ?_, fun x hx hJ => ?_⟩
  · dsimp only
    split_ifs with hI
    · exact ⟨(hb I).1.mono hV, fun x hx => (hb I).2 x (hV hx)⟩
    · exact ⟨differentiableOn_const 0, fun x _ => zero_mem _⟩
  · rw [h x (hV hx) hJ]
    refine (Finset.sum_subset_zero_on_sdiff (fun I hI => ?_) (fun I hI => ?_) fun I hI => ?_)
    · rw [Finset.mem_filter] at hI ⊢
      exact ⟨hI.1, hI.2.trans hm⟩
    · rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_filter, not_and] at hI
      dsimp only
      rw [if_neg (hI.2 hI.1.1)]
      exact smul_zero (M := ℂ) (A := (Fin d → ℂ) [⋀^Fin k]→L[ℂ] ℂ) _
    · dsimp only
      rw [if_pos (Finset.mem_filter.1 hI).2]

/-- Only the values off the hyperplanes matter. -/
theorem IsLogFormOn.congr (hw : IsLogFormOn J V m w)
    (h : ∀ x ∈ V, (∀ j ∈ J, x j ≠ 0) → w' x = w x) : IsLogFormOn J V m w' :=
  let ⟨b, hb, h'⟩ := hw
  ⟨b, hb, fun x hx hJ => (h x hx hJ).trans (h' x hx hJ)⟩

/-- The form zero is logarithmic of every weight. -/
theorem isLogFormOn_zero :
    IsLogFormOn J V m (0 : (Fin d → ℂ) → (Fin d → ℂ) [⋀^Fin k]→L[ℂ] ℂ) :=
  ⟨0, fun _ => ⟨differentiableOn_const 0, fun _ _ => zero_mem _⟩, fun _ _ _ =>
    (Finset.sum_eq_zero fun _ _ => smul_zero _).symm⟩

/-- The sum of two logarithmic forms is logarithmic. -/
theorem IsLogFormOn.add (hw : IsLogFormOn J V m w) (hw' : IsLogFormOn J V m w') :
    IsLogFormOn J V m (w + w') := by
  obtain ⟨b, hb, h⟩ := hw
  obtain ⟨b', hb', h'⟩ := hw'
  refine ⟨b + b', fun I => ⟨(hb I).1.add (hb' I).1, fun x hx =>
    add_mem ((hb I).2 x hx) ((hb' I).2 x hx)⟩, fun x hx hJ => ?_⟩
  rw [Pi.add_apply, h x hx hJ, h' x hx hJ, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun I _ => (smul_add _ _ _).symm

/-- The product of a holomorphic function and a logarithmic form. -/
theorem IsLogFormOn.smul {f : (Fin d → ℂ) → ℂ} (hf : DifferentiableOn ℂ f V)
    (hw : IsLogFormOn J V m w) : IsLogFormOn J V m fun x => f x • w x := by
  obtain ⟨b, hb, h⟩ := hw
  refine ⟨fun I x => f x • b I x, fun I => ⟨hf.smul (hb I).1, fun x hx =>
    Submodule.smul_mem _ _ ((hb I).2 x hx)⟩, fun x hx hJ => ?_⟩
  dsimp only
  rw [h x hx hJ, Finset.smul_sum]
  exact Finset.sum_congr rfl fun I _ => smul_comm _ _ _

/-- Finite sums of logarithmic forms. -/
theorem IsLogFormOn.sum {ι : Type*} {s : Finset ι}
    {w : ι → (Fin d → ℂ) → (Fin d → ℂ) [⋀^Fin k]→L[ℂ] ℂ} (hw : ∀ i ∈ s, IsLogFormOn J V m (w i)) :
    IsLogFormOn J V m fun x => ∑ i ∈ s, w i x := by
  rw [← Finset.sum_fn]
  exact Finset.sum_induction w _ (fun _ _ => IsLogFormOn.add) isLogFormOn_zero hw

/-- The product of `1 / z_i` for at most `m` elements `i` of `J` and of a holomorphic multiple of
these `dz_i` is a logarithmic form. -/
theorem isLogFormOn_inv_prod_smul {I : Finset (Fin d)} (hI : I ⊆ J) (hm : (I.card : ℤ) ≤ m)
    {b : (Fin d → ℂ) → (Fin d → ℂ) [⋀^Fin k]→L[ℂ] ℂ} (hb : DifferentiableOn ℂ b V)
    (hbI : ∀ x ∈ V, b x ∈ coordIdeal I k) :
    IsLogFormOn J V m fun x => (∏ i ∈ I, x i)⁻¹ • b x := by
  refine ⟨fun I' => if I' = I then b else 0, fun I' => ?_, fun x hx hJ => ?_⟩
  · dsimp only
    split_ifs with h
    · subst h
      exact ⟨hb, hbI⟩
    · exact ⟨differentiableOn_const 0, fun x _ => zero_mem _⟩
  · rw [Finset.sum_eq_single_of_mem I (Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hI, hm⟩)
      fun I' _ h => ?_]
    · simp
    · dsimp only
      rw [if_neg h]
      exact smul_zero (M := ℂ) (A := (Fin d → ℂ) [⋀^Fin k]→L[ℂ] ℂ) _

/-- A holomorphic form is logarithmic of weight zero. -/
theorem isLogFormOn_of_differentiableOn (hw : DifferentiableOn ℂ w V) : IsLogFormOn J V 0 w :=
  (isLogFormOn_inv_prod_smul (Finset.empty_subset J) (by simp) hw fun x _ => by simp).congr
    fun x _ _ => by simp

/-- The derivative of the product of `1 / z_i` for `i` in `I` and of a multiple of these `dz_i`. -/
theorem extDeriv_inv_prod_smul {I : Finset (Fin d)}
    {b : (Fin d → ℂ) → (Fin d → ℂ) [⋀^Fin k]→L[ℂ] ℂ} {x : Fin d → ℂ} (hb : DifferentiableAt ℂ b x)
    (hbI : b x ∈ coordIdeal I k) (hx : ∀ i ∈ I, x i ≠ 0) :
    extDeriv (fun y => (∏ i ∈ I, y i)⁻¹ • b y) x = (∏ i ∈ I, x i)⁻¹ • extDeriv b x := by
  classical
  let L := ContinuousAlternatingMap.alternatizeUncurryFinCLM (n := k) ℂ (Fin d → ℂ) ℂ
  have hp : HasFDerivAt (fun y : Fin d → ℂ => ∏ i ∈ I, y i)
      (∑ i ∈ I, (∏ j ∈ I.erase i, x j) • (ContinuousLinearMap.proj i : (Fin d → ℂ) →L[ℂ] ℂ)) x :=
    HasFDerivAt.finsetProd fun i _ => hasFDerivAt_apply i x
  have hi := (hasDerivAt_inv (Finset.prod_ne_zero_iff.2 hx)).comp_hasFDerivAt x hp
  have h : fderiv ℂ (fun y => (∏ i ∈ I, y i)⁻¹ • b y) x = _ := (hi.smul hb.hasFDerivAt).fderiv
  change L (fderiv ℂ (fun y => (∏ i ∈ I, y i)⁻¹ • b y) x) = (∏ i ∈ I, x i)⁻¹ • L (fderiv ℂ b x)
  rw [h, map_add, map_smul, Finset.smul_sum]
  refine (congrArg _ ?_).trans (add_zero ((∏ i ∈ I, x i)⁻¹ • L (fderiv ℂ b x)))
  have hs : ∀ c : Fin d → ℂ, (∑ i ∈ I, c i •
      (ContinuousLinearMap.proj i : (Fin d → ℂ) →L[ℂ] ℂ)).smulRight (b x) =
        ∑ i ∈ I, c i • (ContinuousLinearMap.proj i : (Fin d → ℂ) →L[ℂ] ℂ).smulRight (b x) :=
    fun c => by
      ext v w
      simp [Finset.sum_mul, mul_assoc]
  simp only [smul_smul]
  rw [hs, map_sum]
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [map_smul]
  exact (congrArg _ (alternatizeUncurryFin_smulRight_proj hi hbI)).trans (smul_zero _)

/-- Coordinates that are not zero at a point are not zero near it. -/
theorem eventually_forall_ne {x : Fin d → ℂ} (hJ : ∀ j ∈ J, x j ≠ 0) :
    ∀ᶠ y in 𝓝 x, ∀ j ∈ J, y j ≠ 0 :=
  (Filter.eventually_all_finset J).2 fun j hj =>
    (continuous_apply j).continuousAt.eventually_ne (hJ j hj)

/-- Off the hyperplanes the product of the functions `1 / z_i` and of a holomorphic form is
holomorphic. -/
theorem differentiableAt_inv_prod_smul {I : Finset (Fin d)}
    {b : (Fin d → ℂ) → (Fin d → ℂ) [⋀^Fin k]→L[ℂ] ℂ} {x : Fin d → ℂ} (hb : DifferentiableAt ℂ b x)
    (hx : ∀ i ∈ I, x i ≠ 0) : DifferentiableAt ℂ (fun y => (∏ i ∈ I, y i)⁻¹ • b y) x :=
  DifferentiableAt.smul (DifferentiableAt.inv (by fun_prop) (Finset.prod_ne_zero_iff.2 hx)) hb

/-- The derivative of a sum of such products. -/
theorem extDeriv_sum_inv_prod_smul {S : Finset (Finset (Fin d))}
    {b : Finset (Fin d) → (Fin d → ℂ) → (Fin d → ℂ) [⋀^Fin k]→L[ℂ] ℂ} {x : Fin d → ℂ}
    (hb : ∀ I ∈ S, DifferentiableAt ℂ (b I) x) (hbI : ∀ I ∈ S, b I x ∈ coordIdeal I k)
    (hx : ∀ I ∈ S, ∀ i ∈ I, x i ≠ 0) :
    extDeriv (fun y => ∑ I ∈ S, (∏ i ∈ I, y i)⁻¹ • b I y) x =
      ∑ I ∈ S, (∏ i ∈ I, x i)⁻¹ • extDeriv (b I) x := by
  let L := ContinuousAlternatingMap.alternatizeUncurryFinCLM (n := k) ℂ (Fin d → ℂ) ℂ
  change L (fderiv ℂ (fun y => ∑ I ∈ S, (∏ i ∈ I, y i)⁻¹ • b I y) x) = _
  rw [fderiv_fun_sum fun I hI => differentiableAt_inv_prod_smul (hb I hI) (hx I hI), map_sum]
  exact Finset.sum_congr rfl fun I hI => extDeriv_inv_prod_smul (hb I hI) (hbI I hI) (hx I hI)

/-- **The derivative of a logarithmic form** is a logarithmic form of the same weight. -/
theorem IsLogFormOn.extDeriv (hV : IsOpen V) (hw : IsLogFormOn J V m w) :
    IsLogFormOn J V m (extDeriv w) := by
  obtain ⟨b, hb, h⟩ := hw
  refine ⟨fun I => _root_.extDeriv (b I), fun I => ⟨differentiableOn_extDeriv hV (hb I).1,
    fun x hx => extDeriv_mem_coordIdeal hV (hb I).1 (hb I).2 hx⟩, fun x hx hJ => ?_⟩
  have hev : w =ᶠ[𝓝 x] fun y =>
      ∑ I ∈ J.powerset with (I.card : ℤ) ≤ m, (∏ i ∈ I, y i)⁻¹ • b I y := by
    filter_upwards [eventually_forall_ne hJ, hV.mem_nhds hx] with y hy hyV using h y hyV hy
  rw [hev.extDeriv_eq]
  exact extDeriv_sum_inv_prod_smul (fun I _ => (hb I).1.differentiableAt (hV.mem_nhds hx))
    (fun I _ => (hb I).2 x hx) fun I hI i hi =>
      hJ i (Finset.mem_powerset.1 (Finset.mem_filter.1 hI).1 hi)

end ComparisonTheorems.DeligneWeights
