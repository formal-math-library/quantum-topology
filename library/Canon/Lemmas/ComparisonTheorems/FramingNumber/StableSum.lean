/-
The complexification of the sum of a real vector bundle and a trivial line.
-/
import Canon.Lemmas.ComparisonTheorems.FramingNumber.BundleMap
import Canon.Lemmas.ComparisonTheorems.FramingNumber.ChernSum
import Canon.Lemmas.ComparisonTheorems.FramingNumber.ComplexSections

/-!
# The complexification of `E ⊕ ℝ`

A continuous family of linear maps of the fibres of two vector bundles induces such a family of the
functionals, and of the complexifications.  So the isomorphism of `(E ⊗ ℂ) ⊕ ℂ` and `(E ⊕ ℝ) ⊗ ℂ` on
the fibres is one of vector bundles.

## Main results

* `ComparisonTheorems.FramingNumber.continuous_comp_functional`: the functionals.
* `ComparisonTheorems.FramingNumber.complexifiedSumMap`: the isomorphism.
-/

open Bundle ContinuousLinearMap Filter Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace ComparisonTheorems.FramingNumber

section Functionals

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] {B : Type} [TopologicalSpace B]
  {F : Type} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F] {E : B → Type}
  [∀ b, AddCommGroup (E b)] [∀ b, Module 𝕜 (E b)] [∀ b, TopologicalSpace (E b)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle 𝕜 F E]
  {F' : Type} [NormedAddCommGroup F'] [NormedSpace 𝕜 F'] {E' : B → Type}
  [∀ b, AddCommGroup (E' b)] [∀ b, Module 𝕜 (E' b)] [∀ b, TopologicalSpace (E' b)]
  [TopologicalSpace (TotalSpace F' E')] [FiberBundle F' E'] [VectorBundle 𝕜 F' E']
  {φ : ∀ b, E b →L[𝕜] E' b}

/-- A continuous family of linear maps of the fibres is continuous in coordinates. -/
theorem continuousAt_inCoordinates_of_continuous
    (hφ : Continuous fun x : TotalSpace F E => (⟨x.proj, φ x.proj x.snd⟩ : TotalSpace F' E'))
    (b₀ : B) : ContinuousAt (fun b => inCoordinates F E F' E' b₀ b b₀ b (φ b)) b₀ := by
  rw [continuousAt_clm_apply]
  intro v
  let e := trivializationAt F E b₀
  let e' := trivializationAt F' E' b₀
  have hb : b₀ ∈ e.baseSet := mem_baseSet_trivializationAt F E b₀
  have hb' : b₀ ∈ e'.baseSet := mem_baseSet_trivializationAt F' E' b₀
  have h₁ : ContinuousAt (fun b => (⟨b, e.symm b v⟩ : TotalSpace F E)) b₀ :=
    ContinuousAt.comp (f := fun b => (b, v)) (x := b₀)
      (e.continuousOn_symm.continuousAt
        ((e.open_baseSet.prod isOpen_univ).mem_nhds ⟨hb, Set.mem_univ v⟩)) (by fun_prop)
  have h₂ : ContinuousAt (fun b => (e' ⟨b, φ b (e.symm b v)⟩).2) b₀ :=
    (ContinuousAt.comp (f := fun b => (⟨b, φ b (e.symm b v)⟩ : TotalSpace F' E')) (x := b₀)
      (e'.continuousAt (e'.mem_source.2 hb')) (hφ.continuousAt.comp h₁)).snd
  refine h₂.congr ?_
  filter_upwards [e.open_baseSet.mem_nhds hb, e'.open_baseSet.mem_nhds hb'] with b hb₀ hb₁
  change _ = e'.linearMapAt 𝕜 b (φ b (e.symmL 𝕜 b v))
  rw [e'.coe_linearMapAt_of_mem hb₁, e.symmL_apply hb₀]

/-- **Functionals.**  A continuous family of linear maps `φ` of the fibres gives the continuous
family `ℓ ↦ ℓ ∘ φ` of linear maps of the functionals. -/
theorem continuous_comp_functional {𝕂 : Type} [NontriviallyNormedField 𝕂] (σ : 𝕜 →+* 𝕂)
    [RingHomIsometric σ]
    (hφ : Continuous fun x : TotalSpace F E => (⟨x.proj, φ x.proj x.snd⟩ : TotalSpace F' E')) :
    Continuous fun x : TotalSpace (F' →SL[σ] 𝕂) (fun b => E' b →SL[σ] 𝕂) =>
      (⟨x.proj, x.snd.comp (φ x.proj)⟩ : TotalSpace (F →SL[σ] 𝕂) (fun b => E b →SL[σ] 𝕂)) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  have h₀ := (continuousAt_hom_bundle σ (E₁ := E') (E₂ := Trivial B 𝕂)
    (fun x : TotalSpace (F' →SL[σ] 𝕂) (fun b => E' b →SL[σ] 𝕂) => x) (x₀ := x₀)).1 continuousAt_id
  refine (continuousAt_hom_bundle σ (E₁ := E) (E₂ := Trivial B 𝕂) _).2 ⟨h₀.1, ?_⟩
  refine (BundleMap.continuousAt_comp σ h₀.2 (Filter.Tendsto.comp
    (continuousAt_inCoordinates_of_continuous hφ x₀.proj) h₀.1)).congr ?_
  filter_upwards [h₀.1 ((trivializationAt F' E' x₀.proj).open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt F' E' x₀.proj))] with x h
  refine ContinuousLinearMap.ext fun v => ?_
  exact congrArg (fun w => (trivializationAt 𝕂 (Trivial B 𝕂) x₀.proj).continuousLinearMapAt 𝕂
    x.proj (x.snd w)) ((trivializationAt F' E' x₀.proj).symmL_continuousLinearMapAt h _)

end Functionals

attribute [local instance] ringHomIsometric_algebraMap finiteDimensional_complexified

section Fibre

variable {T T' : Type} [AddCommGroup T] [Module ℝ T] [TopologicalSpace T] [AddCommGroup T']
  [Module ℝ T'] [TopologicalSpace T']

/-- The map of the complexifications given by a linear map. -/
def complexifiedMap (φ : T →L[ℝ] T') : Complexified T →ₗ[ℂ] Complexified T' where
  toFun w := w.comp (φ.precomp ℝ)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable [ContinuousSMul ℝ T]

variable (T) in
/-- The map of `(T ⊗ ℂ) ⊕ ℂ` to `(T ⊕ ℝ) ⊗ ℂ`. -/
def complexifiedSum : Complexified T × ℂ →ₗ[ℂ] Complexified (T × ℝ) :=
  (complexifiedMap (inl ℝ T ℝ)).coprod (LinearMap.toSpanSingleton ℂ _ (realVector (0, 1)))

/-- The values of the map. -/
theorem complexifiedSum_apply (x : Complexified T × ℂ) (ℓ : T × ℝ →L[ℝ] ℝ) :
    complexifiedSum T x ℓ = x.1 (ℓ.comp (inl ℝ T ℝ)) + x.2 * (ℓ (0, 1) : ℂ) :=
  rfl

/-- The map of `(T ⊗ ℂ) ⊕ ℂ` to `(T ⊕ ℝ) ⊗ ℂ` is an isomorphism. -/
theorem bijective_complexifiedSum : Function.Bijective (complexifiedSum T) := by
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
    have h (ℓ : T × ℝ →L[ℝ] ℝ) : x.1 (ℓ.comp (inl ℝ T ℝ)) + x.2 * (ℓ (0, 1) : ℂ) = 0 := by
      rw [← complexifiedSum_apply, hx, zero_apply]
    have h₂ : x.2 = 0 := by
      have h := h (snd ℝ T ℝ)
      rwa [show (snd ℝ T ℝ).comp (inl ℝ T ℝ) = 0 from rfl, map_zero, zero_add,
        show snd ℝ T ℝ (0, 1) = 1 from rfl, Complex.ofReal_one, mul_one] at h
    refine Prod.ext (ContinuousLinearMap.ext fun ℓ => ?_) h₂
    have h₁ := h (ℓ.comp (fst ℝ T ℝ))
    rwa [h₂, zero_mul, add_zero] at h₁
  · intro M
    refine ⟨(complexifiedMap (fst ℝ T ℝ) M, M (snd ℝ T ℝ)), ContinuousLinearMap.ext fun ℓ => ?_⟩
    have e : ℓ = (ℓ.comp (inl ℝ T ℝ)).comp (fst ℝ T ℝ) + ℓ (0, 1) • snd ℝ T ℝ := by
      refine ContinuousLinearMap.ext fun v => ?_
      have hv : v = (v.1, 0) + v.2 • ((0, 1) : T × ℝ) := by simp
      conv_lhs => rw [hv, map_add, map_smul, smul_eq_mul, mul_comm]
      rfl
    conv_rhs => rw [e, map_add, map_smulₛₗ]
    rw [complexifiedSum_apply, mul_comm]
    rfl

end Fibre

variable {B : Type} [TopologicalSpace B] (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] (E : B → Type) [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)]
  [∀ b, TopologicalSpace (E b)] [TopologicalSpace (TotalSpace F E)] [FiberBundle F E]
  [VectorBundle ℝ F E] [∀ b, ContinuousSMul ℝ (E b)]

/-- **The isomorphism** of the vector bundles `(E ⊗ ℂ) ⊕ ℂ` and `(E ⊕ ℝ) ⊗ ℂ`. -/
def complexifiedSumMap : BundleMap ℂ (Complexified F × ℂ)
    ((fun b => Complexified (E b)) ×ᵇ Trivial B ℂ) (Complexified (F × ℝ))
    (fun b => Complexified ((E ×ᵇ Trivial B ℝ) b)) where
  baseMap b := b
  fiberEquiv b := LinearEquiv.ofBijective (complexifiedSum (E b)) bijective_complexifiedSum
  continuous_toFun := by
    let S := TotalSpace (Complexified F × ℂ) ((fun b => Complexified (E b)) ×ᵇ Trivial B ℂ)
    have hp : Continuous fun x : S => x.proj := FiberBundle.continuous_proj _ _
    have hz : Continuous fun x : S => x.snd.2 :=
      continuous_snd.comp ((Trivial.homeomorphProd B ℂ).continuous.comp
        (sumSnd (Complexified F) (fun b => Complexified (E b)) ℂ (Trivial B ℂ)).continuous)
    have h {Y : Type} [TopologicalSpace Y] {g : Y → B} {v : ∀ y, E (g y)}
        (hv : Continuous fun y => (⟨g y, v y⟩ : TotalSpace F E)) (r : ℝ) :
        Continuous fun y => (⟨g y, (v y, r)⟩ : TotalSpace (F × ℝ) (E ×ᵇ Trivial B ℝ)) :=
      (FiberBundle.Prod.isInducing_diag F E ℝ (Trivial B ℝ)).continuous_iff.2
        (hv.prodMk ((Trivial.isInducing_toProd B ℝ).continuous_iff.2
          (((FiberBundle.continuous_proj F E).comp hv).prodMk continuous_const)))
    have h₁ := continuous_comp_functional (algebraMap ℝ ℂ)
      (φ := fun b => (inl ℝ (E b) ℝ).precomp ℝ)
        (continuous_comp_functional (RingHom.id ℝ) (φ := fun b => inl ℝ (E b) ℝ)
          (h continuous_id 0))
    have h₂ := continuous_realVector (F := F × ℝ) (E := E ×ᵇ Trivial B ℝ)
      (h (Trivialization.continuous_zeroSection (F := F) (E := E) ℝ) 1)
    have h₃ := continuous_sum_smul (Y := S) (F := Complexified (F × ℝ))
      (V := fun b => Complexified ((E ×ᵇ Trivial B ℝ) b)) (ι := Fin 2) hp
      (c := ![fun _ => 1, fun x => x.snd.2])
      (v := ![fun x => complexifiedMap (inl ℝ (E x.proj) ℝ) x.snd.1, fun x => realVector (0, 1)])
      (fun i => by fin_cases i; exacts [continuous_const, hz])
      (fun i => by
        fin_cases i
        · exact h₁.comp (sumFst (Complexified F) (fun b => Complexified (E b)) ℂ
            (Trivial B ℂ)).continuous
        · exact h₂.comp hp)
    refine h₃.congr fun x => congrArg (TotalSpace.mk x.proj) ?_
    exact (Fin.sum_univ_two _).trans (congrArg (· + _) (one_smul ℂ _))

end ComparisonTheorems.FramingNumber
