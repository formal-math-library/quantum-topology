/-
Complex one-forms as vectors of the complexification.
-/
import Canon.Lemmas.ComparisonTheorems.FramingNumber.SpanningSections
import Canon.Lemmas.ComparisonTheorems.FramingNumber.ThomFrame
import Canon.FurtherNotions.Complexification
import Mathlib.Topology.VectorBundle.Hom

/-!
# Complex one-forms as vectors of the complexification

Let `u` be a finite family that spans a real vector space `T`.  A real linear map `φ : T → ℂ` gives
the vector `∑ φ (u a) • u a` of `T ⊗ ℂ`, and this map to `T ⊗ ℂ` is linear over `ℂ` and injective.
For a vector bundle with spanning sections, continuous families of such maps give continuous
families of vectors.

## Main results

* `ComparisonTheorems.FramingNumber.realVector`: the vector `v ⊗ 1`.
* `ComparisonTheorems.FramingNumber.sharp`, `ComparisonTheorems.FramingNumber.sharp_injective`.
* `ComparisonTheorems.FramingNumber.continuous_sharp`.
-/

open AlgebraicTopology Bundle Module Set Topology

noncomputable section

namespace ComparisonTheorems.FramingNumber

attribute [local instance] ringHomIsometric_algebraMap finiteDimensional_complexified

section Fibre

variable {T : Type} [AddCommGroup T] [Module ℝ T] [TopologicalSpace T] [ContinuousSMul ℝ T]

/-- The vector `v ⊗ 1` of the complexification. -/
def realVector (v : T) : Complexified T where
  toFun ℓ := algebraMap ℝ ℂ (ℓ v)
  map_add' ℓ ℓ' := map_add (algebraMap ℝ ℂ) (ℓ v) (ℓ' v)
  map_smul' c ℓ := map_mul (algebraMap ℝ ℂ) c (ℓ v)
  cont := Complex.continuous_ofReal.comp (continuous_eval_const v)

variable {ι : Type} [Fintype ι]

/-- The vector `∑ φ (u a) • u a` of the complexification given by a complex one-form `φ`. -/
def sharp (u : ι → T) : (T →L[ℝ] ℂ) →ₗ[ℂ] Complexified T where
  toFun φ := ∑ a, φ (u a) • realVector (u a)
  map_add' φ ψ := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => add_smul (φ (u a)) (ψ (u a)) (realVector (u a))
  map_smul' c φ := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun a _ => mul_smul _ _ _

/-- The value of a real one-form on the vector given by a complex one-form. -/
theorem sharp_apply (u : ι → T) (φ : T →L[ℝ] ℂ) (ℓ : T →L[ℝ] ℝ) :
    sharp u φ ℓ = ∑ a, φ (u a) * (ℓ (u a) : ℂ) :=
  sum_apply _ _ _

/-- **The vectors determine the one-forms.** -/
theorem sharp_injective {u : ι → T} (hu : Submodule.span ℝ (range u) = ⊤) :
    Function.Injective (sharp u) := by
  refine (injective_iff_map_eq_zero _).2 fun φ hφ => ?_
  have h (ℓ : T →L[ℝ] ℝ) : ∑ a, φ (u a) * (ℓ (u a) : ℂ) = 0 := by
    rw [← sharp_apply, hφ, zero_apply]
  have hre := congrArg Complex.re (h (Complex.reCLM.comp φ))
  have him := congrArg Complex.im (h (Complex.imCLM.comp φ))
  simp only [Complex.re_sum, Complex.im_sum, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, ContinuousLinearMap.comp_apply, Complex.reCLM_apply, Complex.imCLM_apply,
    mul_zero, sub_zero, zero_add, Complex.zero_re, Complex.zero_im] at hre him
  have hre' := (Finset.sum_eq_zero_iff_of_nonneg fun a _ => mul_self_nonneg _).1 hre
  have him' := (Finset.sum_eq_zero_iff_of_nonneg fun a _ => mul_self_nonneg _).1 him
  refine ContinuousLinearMap.coe_injective (LinearMap.ext_on_range hu fun a => ?_)
  exact Complex.ext (mul_self_eq_zero.1 (hre' a (Finset.mem_univ a)))
    (mul_self_eq_zero.1 (him' a (Finset.mem_univ a)))

/-- Independent one-forms give independent vectors. -/
theorem linearIndependent_sharp {u : ι → T} (hu : Submodule.span ℝ (range u) = ⊤) {n : ℕ}
    {w : Fin n → T →L[ℝ] ℂ} {w' : Fin n → Complexified T} (h : LinearIndependent ℂ w)
    (hw : ∀ i, w' i = sharp u (w i)) : LinearIndependent ℂ w' := by
  refine (Fintype.linearIndependent_iff (M := Complexified T)).2 fun c hc => ?_
  refine (Fintype.linearIndependent_iff (M := T →L[ℝ] ℂ)).1 h c ?_
  refine sharp_injective hu ?_
  rw [map_sum, map_zero, ← hc]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, hw]

/-- **The complexification has the dimension of the real space.** -/
theorem finrank_complexified (T : Type) [NormedAddCommGroup T] [NormedSpace ℝ T]
    [FiniteDimensional ℝ T] : finrank ℂ (Complexified T) = finrank ℝ T := by
  let β := finBasis ℝ T
  let γ (i : Fin (finrank ℝ T)) : T →L[ℝ] ℝ := (β.coord i).toContinuousLinearMap
  have hγ (ℓ : T →L[ℝ] ℝ) : ℓ = ∑ i, ℓ (β i) • γ i := by
    refine ContinuousLinearMap.ext fun v => ?_
    rw [sum_apply]
    conv_lhs => rw [← β.sum_repr v, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul, mul_comm]
    rfl
  let ε : Complexified T →ₗ[ℂ] Fin (finrank ℝ T) → ℂ :=
    { toFun := fun L i => L (γ i), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hε : Function.Bijective ε := by
    refine ⟨fun L L' h => ContinuousLinearMap.ext fun ℓ => ?_,
      fun c => ⟨∑ j, c j • realVector (β j), funext fun i => ?_⟩⟩
    · rw [hγ ℓ, map_sum, map_sum]
      exact Finset.sum_congr rfl fun i _ => by
        rw [map_smulₛₗ, map_smulₛₗ, show L (γ i) = L' (γ i) from congrFun h i]
    · change (∑ j, c j • realVector (β j)) (γ i) = c i
      rw [sum_apply, Finset.sum_eq_single i (fun j _ hj => ?_)
        fun hi => (hi (Finset.mem_univ i)).elim]
      · change c i * ((β.repr (β i) i : ℝ) : ℂ) = c i
        rw [β.repr_self, Finsupp.single_eq_same, Complex.ofReal_one, mul_one]
      · change c j * ((β.repr (β j) i : ℝ) : ℂ) = 0
        rw [β.repr_self, Finsupp.single_eq_of_ne hj.symm, Complex.ofReal_zero, mul_zero]
  rw [(LinearEquiv.ofBijective ε hε).finrank_eq, finrank_fin_fun]

end Fibre

section Bundle

/-- The multiplication of the fibres of a vector bundle by scalars is continuous. -/
theorem continuousSMul_fibre {X : Type} [TopologicalSpace X] (F : Type) [NormedAddCommGroup F]
    [NormedSpace ℝ F] (E : X → Type) [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)]
    [∀ b, TopologicalSpace (E b)] [TopologicalSpace (TotalSpace F E)] [FiberBundle F E]
    [VectorBundle ℝ F E] (b : X) : ContinuousSMul ℝ (E b) :=
  let e := (trivializationAt F E b).continuousLinearEquivAt ℝ b (mem_baseSet_trivializationAt F E b)
  e.toHomeomorph.isInducing.continuousSMul continuous_id fun {c v} => e.map_smul c v

variable {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  {Y : Type} [TopologicalSpace Y]

variable (F) in
/-- The vector `v ⊗ 1` depends continuously on `v`. -/
theorem continuous_realVector_model : Continuous (realVector : F → Complexified F) := by
  let K : F →+ Complexified F :=
    { toFun := realVector
      map_zero' := ContinuousLinearMap.ext fun ℓ => by
        change ((ℓ 0 : ℝ) : ℂ) = 0
        rw [map_zero, Complex.ofReal_zero]
      map_add' := fun v w => ContinuousLinearMap.ext fun ℓ => by
        change ((ℓ (v + w) : ℝ) : ℂ) = (ℓ v : ℂ) + (ℓ w : ℂ)
        rw [map_add, Complex.ofReal_add] }
  refine AddMonoidHomClass.continuous_of_bound K 1 fun v => ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun ℓ => ?_
  change ‖((ℓ v : ℝ) : ℂ)‖ ≤ _
  rw [Complex.norm_real, one_mul, mul_comm]
  exact ℓ.le_opNorm v

/-- The vectors `v ⊗ 1` of a family of vectors are continuous at a point if the family is. -/
theorem continuousAt_realVector [∀ b, ContinuousSMul ℝ (E b)] {g : Y → X} {v : ∀ y, E (g y)}
    {y₀ : Y} (hv : ContinuousAt (fun y => (⟨g y, v y⟩ : TotalSpace F E)) y₀) :
    ContinuousAt (fun y => (⟨g y, realVector (v y)⟩ :
      TotalSpace (Complexified F) fun b => Complexified (E b))) y₀ := by
  obtain ⟨h0, h1⟩ := (FiberBundle.continuousAt_totalSpace F _).1 hv
  refine (continuousAt_hom_bundle _ _).2 ⟨h0, ?_⟩
  set e := trivializationAt F E (g y₀)
  have hmem : ∀ᶠ y in 𝓝 y₀, g y ∈ e.baseSet :=
    h0.eventually (e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt F E (g y₀)))
  refine ((continuous_realVector_model F).continuousAt.comp h1).congr (hmem.mono fun y hy => ?_)
  set e' := trivializationAt (F →L[ℝ] ℝ) (fun b => E b →L[ℝ] ℝ) (g y₀)
  have hy' : g y ∈ e'.baseSet := ⟨hy, mem_univ _⟩
  ext ℓ
  have h2 : e'.symmL ℝ (g y) ℓ = ℓ.comp (e.continuousLinearMapAt ℝ (g y)) := by
    have h3 : (e' ⟨g y, ℓ.comp (e.continuousLinearMapAt ℝ (g y))⟩).2 = ℓ := by
      refine ContinuousLinearMap.ext fun w => ?_
      change (Trivial.trivialization X ℝ).continuousLinearMapAt ℝ (g y)
        (ℓ (e.continuousLinearMapAt ℝ (g y) (e.symmL ℝ (g y) w))) = ℓ w
      rw [Trivial.continuousLinearMapAt_trivialization, e.continuousLinearMapAt_symmL hy]
      rfl
    rw [e'.symmL_apply hy', ← e'.symm_apply_apply_mk hy' (ℓ.comp _), h3]
  change ((ℓ (e ⟨g y, v y⟩).2 : ℝ) : ℂ) = (Trivial.trivialization X ℂ).continuousLinearMapAt ℂ
    (g y) (((e'.symmL ℝ (g y) ℓ) (v y) : ℝ) : ℂ)
  rw [h2, Trivial.continuousLinearMapAt_trivialization]
  change _ = ((e.linearMapAt ℝ (g y) (v y) |> ℓ : ℝ) : ℂ)
  rw [e.coe_linearMapAt_of_mem hy]

/-- The vectors `v ⊗ 1` of a continuous family of vectors are a continuous family. -/
theorem continuous_realVector [∀ b, ContinuousSMul ℝ (E b)] {g : Y → X} {v : ∀ y, E (g y)}
    (hv : Continuous fun y => (⟨g y, v y⟩ : TotalSpace F E)) :
    Continuous fun y => (⟨g y, realVector (v y)⟩ :
      TotalSpace (Complexified F) fun b => Complexified (E b)) :=
  continuous_iff_continuousAt.2 fun _ => continuousAt_realVector hv.continuousAt

/-- **A continuous family of complex one-forms is a continuous family of vectors** of the
complexification. -/
theorem continuous_sharp [FiniteDimensional ℝ F] [∀ b, ContinuousSMul ℝ (E b)] {ι : Type}
    [Fintype ι] {u : ι → ∀ x, E x} (hu : ∀ a, Continuous fun x => (⟨x, u a x⟩ : TotalSpace F E))
    {g : Y → X} (hg : Continuous g) {φ : ∀ y, E (g y) →L[ℝ] ℂ}
    (hφ : ∀ a, Continuous fun y => φ y (u a (g y))) :
    Continuous fun y => (⟨g y, sharp (fun a => u a (g y)) (φ y)⟩ :
      TotalSpace (Complexified F) fun b => Complexified (E b)) :=
  continuous_sum_smul hg hφ fun a => (continuous_realVector (hu a)).comp hg

end Bundle

end ComparisonTheorems.FramingNumber
