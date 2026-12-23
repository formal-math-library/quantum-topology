/-
The complexification of the real bundle of a complex line bundle.
-/
import Canon.Lemmas.ComparisonTheorems.FramingNumber.ChernRecursion
import Canon.Lemmas.ComparisonTheorems.FramingNumber.ChernSum
import Canon.Lemmas.ComparisonTheorems.FramingNumber.ComplexSections

/-!
# The second Chern class of the complexification of a complex line bundle

Let `V` be a complex line bundle, and `V ⊗ ℂ` the complexification of its real bundle.  The sum
`V ⊕ V` is identified with `V ⊗ ℂ` by a map that is linear over `ℂ` in the first vector and
conjugate linear in the second.  So it reverses the orientation of the fibres, and the second Chern
class of `V ⊗ ℂ` is minus that of `V ⊕ V`, which is the square of the first Chern class of `V`.

## Main result

* `ComparisonTheorems.FramingNumber.eq_neg_cup_of_isChernClass_complexified`.
-/

open AlgebraicTopology Bundle Complex Module Set

set_option maxSynthPendingDepth 3

noncomputable section

namespace ComparisonTheorems.FramingNumber

attribute [local instance] ringHomIsometric_algebraMap finiteDimensional_complexified

/-- Conjugation of the second coordinate of `ℂ^2`. -/
def conjLast : C(Fin 2 → ℂ, Fin 2 → ℂ) :=
  ⟨fun z => ![z 0, starRingEnd ℂ (z 1)], by fun_prop⟩

/-- Conjugation of the second coordinate keeps the vectors other than zero. -/
theorem mapsTo_conjLast : MapsTo conjLast {0}ᶜ {0}ᶜ := by
  intro z hz h
  refine hz (funext fun i => ?_)
  fin_cases i
  · exact congrFun h 0
  · exact (map_eq_zero (starRingEnd ℂ)).1 (congrFun h 1)

/-- Conjugation of the second coordinate reverses the complex orientation of `ℂ^2`. -/
theorem map_conjLast_complexGenerator :
    relativeCohomology.map ℤ ℤ 4 conjLast mapsTo_conjLast (relativeCohomology.complexGenerator 2) =
      -relativeCohomology.complexGenerator 2 := by
  have hA := isOpen_preimage_fst_of_isOpen (isOpen_compl_singleton (x := (0 : Fin 1 → ℂ)))
    ({0}ᶜ : Set ℂ)
  have hB := isOpen_preimage_snd_of_isOpen ({0}ᶜ : Set (Fin 1 → ℂ))
    (isOpen_compl_singleton (x := (0 : ℂ)))
  have h := relativeCohomology.map_crossProduct ℤ hA hB hA hB (ContinuousMap.id (Fin 1 → ℂ)) conjMap
    (mapsTo_id _) mapsTo_conjMap (relativeCohomology.complexGenerator 1)
    relativeCohomology.complexLineGenerator
  rw [relativeCohomology.map_id ℤ ℤ _ _ (mapsTo_id _), LinearMap.id_apply,
    OpenCochains.complexLineGenerator_eq,
    map_conjMap_complexClass, map_neg, ← OpenCochains.complexLineGenerator_eq] at h
  have k : MapsTo ((complexSplitLast 1).comp conjLast) {0}ᶜ
      (Prod.fst ⁻¹' ({0}ᶜ : Set (Fin 1 → ℂ)) ∪ Prod.snd ⁻¹' ({0}ᶜ : Set ℂ)) :=
    (mapsTo_complexSplitLast 1).comp mapsTo_conjLast
  have k₁ := (mapsTo_prodMap_preimage_fst (ContinuousMap.id (Fin 1 → ℂ)) conjMap
    (mapsTo_id ({0}ᶜ : Set (Fin 1 → ℂ)))).union_union
      (mapsTo_prodMap_preimage_snd (ContinuousMap.id (Fin 1 → ℂ)) conjMap mapsTo_conjMap)
  have k' : MapsTo ((ContinuousMap.prodMap (ContinuousMap.id (Fin 1 → ℂ)) conjMap).comp
      (complexSplitLast 1)) {0}ᶜ
      (Prod.fst ⁻¹' ({0}ᶜ : Set (Fin 1 → ℂ)) ∪ Prod.snd ⁻¹' ({0}ᶜ : Set ℂ)) :=
    k₁.comp (mapsTo_complexSplitLast 1)
  have e : (complexSplitLast 1).comp conjLast =
      (ContinuousMap.prodMap (ContinuousMap.id (Fin 1 → ℂ)) conjMap).comp (complexSplitLast 1) :=
    ContinuousMap.ext fun z => Prod.ext (funext fun i => by rw [Subsingleton.elim i 0]; rfl) rfl
  rw [relativeCohomology.complexGenerator]
  refine (relativeCohomology.map_map ℤ ℤ 4 (complexSplitLast 1) conjLast _ _ _ k).trans ?_
  refine (LinearMap.congr_fun (relativeCohomology.map_congr ℤ ℤ 4 k k' e) _).trans ?_
  refine (relativeCohomology.map_map ℤ ℤ 4 _ (complexSplitLast 1) k₁ (mapsTo_complexSplitLast 1) _
    k').symm.trans ?_
  exact (congrArg _ h).trans (map_neg _ _)

section Fibre

variable {T : Type} [AddCommGroup T] [Module ℂ T] [TopologicalSpace T] [ContinuousSMul ℝ T]

/-- The vector `v ⊗ 1 - i v ⊗ i + w ⊗ 1 + i w ⊗ i` of `T ⊗ ℂ`, linear in `v` and conjugate linear in
`w`. -/
def conjSum (v w : T) : Complexified T :=
  ∑ i : Fin 4, ![1, -I, 1, I] i • realVector (![v, I • v, w, I • w] i)

/-- `conjSum v w` takes the value `ℓ v - i ℓ (i v) + ℓ w + i ℓ (i w)` at `ℓ`. -/
theorem conjSum_apply (v w : T) (ℓ : T →L[ℝ] ℝ) :
    conjSum v w ℓ = ℓ v - I * ℓ (I • v) + ℓ w + I * ℓ (I • w) := by
  rw [conjSum, sum_apply, Fin.sum_univ_four]
  change 1 * (ℓ v : ℂ) + -I * (ℓ (I • v) : ℂ) + 1 * (ℓ w : ℂ) + I * (ℓ (I • w) : ℂ) = _
  ring

/-- On a complex line. -/
theorem conjSum_line (φ : ℂ ≃L[ℂ] T) (z w : ℂ) :
    conjSum (φ z) (φ w) = z • conjSum (φ 1) 0 + starRingEnd ℂ w • conjSum 0 (φ 1) := by
  refine ContinuousLinearMap.ext fun ℓ => ?_
  have h (z : ℂ) : ℓ (φ z) = z.re * ℓ (φ 1) + z.im * ℓ (φ I) := by
    have e : φ z = z.re • φ 1 + z.im • φ I := by
      rw [← coe_smul z.re, ← coe_smul z.im, ← map_smul, ← map_smul, ← map_add, smul_eq_mul,
        smul_eq_mul, mul_one, re_add_im]
    rw [e, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  rw [add_apply, smul_apply, smul_apply, conjSum_apply, conjSum_apply, conjSum_apply,
    ← map_smul φ I z, ← map_smul φ I w, ← map_smul φ I 1, smul_zero, map_zero, h z, h w, h (I • z),
    h (I • w)]
  apply Complex.ext
  · simp
  · simp
    ring

/-- The vectors `v ⊗ 1 - i v ⊗ i` and `v ⊗ 1 + i v ⊗ i` of a complex line are independent. -/
theorem conjSum_injective (φ : ℂ ≃L[ℂ] T) {z w : ℂ}
    (h : z • conjSum (φ 1) 0 + w • conjSum 0 (φ 1) = 0) : z = 0 ∧ w = 0 := by
  have h₁ := DFunLike.congr_fun h (reCLM.comp (φ.symm.toContinuousLinearMap.restrictScalars ℝ))
  have h₂ := DFunLike.congr_fun h (imCLM.comp (φ.symm.toContinuousLinearMap.restrictScalars ℝ))
  rw [add_apply, smul_apply, smul_apply, conjSum_apply, conjSum_apply] at h₁ h₂
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearEquiv.coe_coe, map_smul, φ.symm_apply_apply, map_zero, smul_zero, smul_eq_mul,
    reCLM_apply, imCLM_apply, one_re, one_im, mul_one, I_re, I_im, ofReal_zero, ofReal_one,
    mul_zero, sub_zero, add_zero, zero_add, zero_sub, zero_apply] at h₁ h₂
  have e : w = z := sub_eq_zero.1 ((mul_eq_zero.1
    (by linear_combination h₂ : I * (w - z) = 0)).resolve_left I_ne_zero)
  rw [e, add_self_eq_zero] at h₁
  exact ⟨h₁, e.trans h₁⟩

end Fibre

section Bundle

variable {B : Type} [TopologicalSpace B] {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
  [FiniteDimensional ℂ F] {V : B → Type} [∀ b, AddCommGroup (V b)] [∀ b, Module ℂ (V b)]
  [∀ b, TopologicalSpace (V b)] [TopologicalSpace (TotalSpace F V)] [FiberBundle F V]
  [VectorBundle ℂ F V]

/-- A linear identification of a fibre of a line bundle with `ℂ`. -/
theorem exists_lineFrame (hF : finrank ℂ F = 1) (b : B) : Nonempty (ℂ ≃L[ℂ] V b) :=
  ⟨(ContinuousLinearEquiv.ofFinrankEq ((finrank_self ℂ).trans hF.symm)).trans
    ((trivializationAt F V b).continuousLinearEquivAt ℂ b
      (mem_baseSet_trivializationAt F V b)).symm⟩

variable [VectorBundle ℝ F V] [∀ b, ContinuousSMul ℝ (V b)]

variable (F V) in
/-- The identification of `V ⊕ V` with the complexification of `V`, linear in the first vector and
conjugate linear in the second. -/
def conjSumMap : C(TotalSpace (F × F) (V ×ᵇ V),
    TotalSpace (Complexified F) fun b => Complexified (V b)) :=
  ⟨fun x => ⟨x.proj, conjSum x.snd.1 x.snd.2⟩, by
    refine continuous_sum_smul (FiberBundle.continuous_proj (F × F) (V ×ᵇ V))
      (fun _ => continuous_const) fun i => continuous_realVector ?_
    have h₁ : Continuous fun x : TotalSpace (F × F) (V ×ᵇ V) =>
      (⟨x.proj, x.snd.1⟩ : TotalSpace F V) := (sumFst F V F V).continuous
    have h₂ : Continuous fun x : TotalSpace (F × F) (V ×ᵇ V) =>
      (⟨x.proj, x.snd.2⟩ : TotalSpace F V) := (sumSnd F V F V).continuous
    fin_cases i
    · exact h₁
    · exact continuous_smul_totalSpace.comp (continuous_const.prodMk h₁)
    · exact h₂
    · exact continuous_smul_totalSpace.comp (continuous_const.prodMk h₂)⟩

/-- Nonzero vectors go to nonzero vectors. -/
theorem mapsTo_conjSumMap (hF : finrank ℂ F = 1) : MapsTo (conjSumMap F V)
    (nonzeroVectors (F × F) (V ×ᵇ V))
    (nonzeroVectors (Complexified F) fun b => Complexified (V b)) := by
  intro x hx h
  obtain ⟨φ⟩ := exists_lineFrame (V := V) hF x.proj
  have k : conjSum (φ (φ.symm x.snd.1)) (φ (φ.symm x.snd.2)) = 0 := by
    rw [φ.apply_symm_apply, φ.apply_symm_apply]
    exact h
  rw [conjSum_line] at k
  obtain ⟨h₁, h₂⟩ := conjSum_injective φ k
  exact hx (Prod.ext (φ.symm.map_eq_zero_iff.1 h₁)
    (φ.symm.map_eq_zero_iff.1 ((map_eq_zero (starRingEnd ℂ)).1 h₂)))

/-- **Minus the pull-back of the Thom class** of the complexification is the Thom class of
`V ⊕ V`. -/
theorem isThomClass_neg_map_conjSumMap (hF : finrank ℂ F = 1)
    {u : relativeCohomology ℤ (TotalSpace (Complexified F) fun b => Complexified (V b)) ℤ
      (nonzeroVectors (Complexified F) fun b => Complexified (V b)) 4}
    (hu : IsThomClass (Complexified F) (fun b => Complexified (V b)) 2 u) :
    IsThomClass (F × F) (V ×ᵇ V) 2
      (-relativeCohomology.map ℤ ℤ 4 (conjSumMap F V) (mapsTo_conjSumMap hF) u) := by
  refine isThomClass_of_exists fun b => ?_
  obtain ⟨φ⟩ := exists_lineFrame (V := V) hF b
  refine ⟨(splitLastEquiv 1).trans
    (((ContinuousLinearEquiv.funUnique (Fin 1) ℂ ℂ).trans φ).prodCongr φ), ?_⟩
  have hd : finrank ℂ (Fin 2 → ℂ) = finrank ℂ (Complexified F) := by
    rw [finrank_fin_fun, finrank_complexified, finrank_real_of_complex, hF]
  have χ : (Fin 2 → ℂ) ≃L[ℂ] Complexified (V b) := (ContinuousLinearEquiv.ofFinrankEq hd).trans
    ((trivializationAt (Complexified F) (fun b => Complexified (V b)) b).continuousLinearEquivAt ℂ b
      (mem_baseSet_trivializationAt _ _ b)).symm
  let A : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) := χ.symm.toLinearMap ∘ₗ
    ((LinearMap.proj 0).smulRight (conjSum (φ 1) 0) +
      (LinearMap.proj 1).smulRight (conjSum 0 (φ 1)))
  have hA : Function.Injective A := (injective_iff_map_eq_zero A).2 fun z hz => by
    obtain ⟨h₀, h₁⟩ := conjSum_injective φ (χ.symm.map_eq_zero_iff.1 hz)
    exact funext fun i => by fin_cases i <;> assumption
  let ψ : (Fin 2 → ℂ) ≃L[ℂ] Complexified (V b) :=
    (LinearEquiv.ofInjectiveEndo A hA).toContinuousLinearEquiv.trans χ
  have e : (conjSumMap F V).comp (fibreFrame (F × F) (V ×ᵇ V) b ((splitLastEquiv 1).trans
      (((ContinuousLinearEquiv.funUnique (Fin 1) ℂ ℂ).trans φ).prodCongr φ))) =
      (fibreFrame (Complexified F) (fun b => Complexified (V b)) b ψ).comp conjLast := by
    refine ContinuousMap.ext fun z => congrArg (TotalSpace.mk b) ?_
    exact (conjSum_line φ (z 0) (z 1)).trans (χ.apply_symm_apply _).symm
  have k := (mapsTo_conjSumMap (V := V) hF).comp (mapsTo_fibreFrame (F × F) (V ×ᵇ V) b
    ((splitLastEquiv 1).trans
      (((ContinuousLinearEquiv.funUnique (Fin 1) ℂ ℂ).trans φ).prodCongr φ)))
  have hψ := mapsTo_fibreFrame (Complexified F) (fun b => Complexified (V b)) b ψ
  have k' : MapsTo ((fibreFrame (Complexified F) (fun b => Complexified (V b)) b ψ).comp conjLast)
      {0}ᶜ (nonzeroVectors (Complexified F) fun b => Complexified (V b)) := hψ.comp mapsTo_conjLast
  rw [map_neg, neg_eq_iff_eq_neg, ← map_conjLast_complexGenerator, ← hu b ψ]
  refine (relativeCohomology.map_map ℤ ℤ 4 (conjSumMap F V) _ _ _ u k).trans ?_
  refine (LinearMap.congr_fun (relativeCohomology.map_congr ℤ ℤ 4 k k' e) u).trans ?_
  exact (relativeCohomology.map_map ℤ ℤ 4 _ conjLast hψ mapsTo_conjLast u k').symm

/-- **The second Chern class of the complexification** of a complex line bundle `V` is minus the
second Chern class of `V ⊕ V`. -/
theorem eq_neg_of_isTopChernClass_complexified (hF : finrank ℂ F = 1)
    {c c' : singularCohomologyB ℤ B ℤ 4}
    (hc : IsTopChernClass (Complexified F) (fun b => Complexified (V b)) 2 c)
    (hc' : IsTopChernClass (F × F) (V ×ᵇ V) 2 c') : c' = -c := by
  obtain ⟨-, u, hu, hc⟩ := hc
  obtain ⟨-, w, hw, hc'⟩ := hc'
  obtain rfl := (hw _).1 (isThomClass_neg_map_conjSumMap hF ((hu u).2 rfl))
  refine ((hc' _).1 ?_).symm
  rw [map_neg, map_neg, neg_inj]
  refine Eq.trans ?_ (relativeCohomology.forget_map ℤ ℤ 4 (conjSumMap F V) _ u).symm
  refine Eq.trans ?_ (congrArg _ ((hc c).2 rfl))
  exact (singularCohomologyB.map_map 4 (projection (Complexified F) fun b => Complexified (V b))
    (conjSumMap F V) c).symm

omit [∀ b, ContinuousSMul ℝ (V b)] in
/-- **The second Chern class of the complexification** of a complex line bundle `V` is minus the
square of the first Chern class of `V`. -/
theorem eq_neg_cup_of_isChernClass_complexified [CompactSpace B] [Nonempty B]
    (hF : finrank ℂ F = 1) {c : singularCohomologyB ℤ B ℤ 2} (hc : IsChernClass F V 1 c)
    {c' : singularCohomologyB ℤ B ℤ 4}
    (hc' : IsChernClass (Complexified F) (fun b => Complexified (V b)) 2 c') :
    c' = -cupProductB (LinearMap.mul ℤ ℤ) c c := by
  obtain ⟨d, hd, -⟩ := existsUnique_isChernClass (F := F × F) (V := V ×ᵇ V) .of_compactSpace 2
  have h := hd.isTopChernClass (by rw [finrank_prod, hF])
  have := fun b => continuousSMul_fibre F V b
  have h' := hc'.isTopChernClass (by rw [finrank_complexified, finrank_real_of_complex, hF])
  have e := IsTopChernClass.sum (hc.isTopChernClass hF) (hc.isTopChernClass hF) h
  have e' := eq_neg_of_isTopChernClass_complexified hF h' h
  rw [← neg_eq_iff_eq_neg, ← e', e]

end Bundle

end ComparisonTheorems.FramingNumber
