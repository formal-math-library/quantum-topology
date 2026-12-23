/-
Changes of frame for square integrable paths on the strip.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.FramePotentials
import Canon.Lemmas.FloerAnalysis.SquareStrip.FrameChanges
import Canon.Lemmas.FloerAnalysis.SquareStrip.StripIndex

/-!
# Changes of frame for paths

A change of frame along the strip acts on the paths between which the normal forms of the
Cauchy-Riemann operators are realised. So operators in other frames are invertible with them.

## Main definitions

* `FloerAnalysis.Orientation.IsFrameField`: changes of frame along the strip.
* `FloerAnalysis.Orientation.IsFieldTerm`: multiplication by a field of linear maps, at each time.

## Main result

* `FloerAnalysis.Orientation.IsFrameField.exists_equiv`: **the operators in two frames.**
-/

open scoped ContDiff BoundedContinuousFunction
open Set Filter MeasureTheory HeegaardFloer
open FurtherProofs.InstantonKnot (SquarePaths timeGreen greenOperator)

noncomputable section

namespace FloerAnalysis.Orientation

variable {d : ℕ} {A W : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
  {M : ℝ →ᵇ IntervalFunctions d 0 1 →L[ℝ] IntervalFunctions d 0 1}

/-- **Changes of frame** along the strip: complex linear, real on the edges and bounded with all
derivatives, together with their inverses. -/
structure IsFrameField (W : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) : Prop where
  hasBoundedDeriv : HasBoundedDeriv W strip
  hasBoundedDeriv_inverse : HasBoundedDeriv (fun p => Ring.inverse (W p)) strip
  isUnit {p : ℝ × ℝ} (hp : p ∈ strip) : IsUnit (W p)
  commute {p : ℝ × ℝ} (hp : p ∈ strip) : Commute (W p) (Gauge.mulI d)
  mem_realVectors {p : ℝ × ℝ} (hp : p ∈ strip) (he : p.1 = 0 ∨ p.1 = 1) {v : Fin d → ℂ}
    (hv : v ∈ realVectors d) : W p v ∈ realVectors d ∧ Ring.inverse (W p) v ∈ realVectors d

/-- The inverse of a change of frame. -/
theorem IsFrameField.inverse (h : IsFrameField W) : IsFrameField fun p => Ring.inverse (W p) := by
  have h1 {p : ℝ × ℝ} (hp : p ∈ strip) : Ring.inverse (Ring.inverse (W p)) = W p := by
    obtain ⟨u, hu⟩ := h.isUnit hp
    rw [← hu, Ring.inverse_unit, Ring.inverse_unit, inv_inv]
  refine ⟨h.hasBoundedDeriv_inverse, h.hasBoundedDeriv.congr fun p hp => h1 hp,
    fun hp => (h.isUnit hp).ringInverse, fun {p} hp => ?_, fun hp he v hv => ?_⟩
  · obtain ⟨u, hu⟩ := h.isUnit hp
    rw [← hu, Ring.inverse_unit]
    exact (hu ▸ h.commute hp : Commute (u : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) _).units_inv_left
  · rw [h1 hp]
    exact (h.mem_realVectors hp he hv).symm

/-- The operators `M` multiply functions on the interval by the field `A`, at each time. -/
def IsFieldTerm (A : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
    (M : ℝ →ᵇ IntervalFunctions d 0 1 →L[ℝ] IntervalFunctions d 0 1) : Prop :=
  ∀ t, IsSliceTerm (fun s => Gauge.mulI d * A (s, t) + squarePotential d (s, 0)) (M t)

/-- Bounded fields have terms. -/
theorem exists_isFieldTerm (hA : HasBoundedDeriv A strip) :
    ∃ M : ℝ →ᵇ IntervalFunctions d 0 1 →L[ℝ] IntervalFunctions d 0 1, IsFieldTerm A M := by
  obtain ⟨C, hC⟩ := hA.2 0
  have h1 : ContinuousOn (fun p => Gauge.mulI d * A p + squarePotential d (p.1, 0)) strip :=
    (continuousOn_const.mul hA.1.continuousOn).add continuousOn_const
  have h2 (p : ℝ × ℝ) (hp : p ∈ strip) : ‖Gauge.mulI d * A p + squarePotential d (p.1, 0)‖ ≤
      ‖Gauge.mulI d‖ * C + ‖squarePotential d 0‖ := by
    have h3 : ‖A p‖ ≤ C := by simpa using hC p hp
    exact (norm_add_le _ _).trans (add_le_add ((norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_left h3 (norm_nonneg _))) le_rfl)
  obtain ⟨M, hM⟩ := exists_isSliceTerm h1 h2
  exact ⟨M, hM⟩

/-- Terms of fields multiply paths. -/
theorem IsFieldTerm.fibreMul_stripPath (h : IsFieldTerm A M) (hA : HasBoundedDeriv A strip)
    (f : targetSubmodule d) : fibreMul volume 2 M (stripPath f) = stripPath (targetMul hA f) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_fibreMul M (stripPath f), coeFn_stripPath f,
    coeFn_stripPath (targetMul hA f)] with t h1 h2 h3
  rw [h1, h2, h3]
  refine Lp.ext ?_
  filter_upwards [h t (coeFn_stripSlice f t), coeFn_stripSlice (targetMul hA f) t] with s h4 h5
  rw [h4, h5]
  refine congrArg (hermitian d) ?_
  rw [add_apply, add_sub_cancel_right]
  show -(Complex.I • Complex.I • A (s, t) _) = A (s, t) _
  rw [smul_smul, Complex.I_mul_I, neg_one_smul, neg_neg]

/-- Complex linear fields multiply right-hand sides. -/
theorem IsFieldTerm.fibreMul_squareTarget (h : IsFieldTerm A M) (hA : HasBoundedDeriv A strip)
    (hc : ∀ p ∈ strip, Commute (A p) (Gauge.mulI d)) (f : targetSubmodule d) :
    fibreMul volume 2 M (squareTarget d f) = squareTarget d (targetMul hA f) := by
  rw [squareTarget, LinearMap.comp_apply, LinearMap.comp_apply, h.fibreMul_stripPath hA]
  refine congrArg stripPath (Subtype.ext (funext fun p => ?_))
  by_cases hp : p ∈ strip
  · exact ((map_neg (A p) _).trans (congrArg _ (DFunLike.congr_fun (hc p hp).eq _))).trans
      (neg_apply _ _).symm
  · rw [(targetMul hA _).2.1 p hp, (targetMul _ (targetMul hA f)).2.1 p hp]

/-- Sections in another frame. -/
def IsFrameField.section (h : IsFrameField W) (u : sectionSubmodule d) : sectionSubmodule d :=
  ⟨fieldMul W u, clm_apply_mem_stripTargets h.hasBoundedDeriv u.2.1, fun t =>
    ⟨(h.mem_realVectors ⟨left_mem_Icc.2 zero_le_one, mem_univ t⟩ (.inl rfl) (u.2.2 t).1).1,
      (h.mem_realVectors ⟨right_mem_Icc.2 zero_le_one, mem_univ t⟩ (.inr rfl) (u.2.2 t).2).1⟩⟩

/-- The potential which a change of frame makes out of `S`. -/
def framePotential (W S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (p : ℝ × ℝ) :
    (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  Ring.inverse (W p) * (dbarField W p + S p * W p)

variable {S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}

theorem IsFrameField.intertwines (h : IsFrameField W) : Intertwines (framePotential W S) S W where
  contDiffOn := h.hasBoundedDeriv.1
  commute _ hp := h.commute hp
  eq _ hp := (Ring.mul_inverse_cancel_left _ _ (h.isUnit hp)).symm

/-- The potential in another frame is bounded. -/
theorem IsFrameField.exists_bound (h : IsFrameField W) {C : ℝ} (hS : ∀ p ∈ strip, ‖S p‖ ≤ C) :
    ∃ C', ∀ p ∈ strip, ‖framePotential W S p‖ ≤ C' := by
  obtain ⟨C₀, hC₀⟩ := h.hasBoundedDeriv.2 0
  obtain ⟨C₁, hC₁⟩ := h.hasBoundedDeriv.2 1
  obtain ⟨C₂, hC₂⟩ := h.hasBoundedDeriv_inverse.2 0
  have h1 (v : ℝ × ℝ) (p : ℝ × ℝ) (hp : p ∈ strip) : ‖fderivWithin ℝ W strip p v‖ ≤ C₁ * ‖v‖ := by
    refine ((fderivWithin ℝ W strip p).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right ?_ (norm_nonneg v))
    rw [← norm_iteratedFDerivWithin_one _ (uniqueDiffOn_strip p hp)]
    exact hC₁ p hp
  refine ⟨C₂ * (C₁ * ‖((1, 0) : ℝ × ℝ)‖ + ‖Gauge.mulI d‖ * (C₁ * ‖((0, 1) : ℝ × ℝ)‖) + |C| * C₀),
    fun p hp => ?_⟩
  have h2 : ‖W p‖ ≤ C₀ := by simpa using hC₀ p hp
  have h3 : ‖Ring.inverse (W p)‖ ≤ C₂ := by simpa using hC₂ p hp
  refine (norm_mul_le _ _).trans (mul_le_mul h3 ?_ (norm_nonneg _) ((norm_nonneg _).trans h3))
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add (h1 _ p hp)
    ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (h1 _ p hp) (norm_nonneg _)))))
      ((norm_mul_le _ _).trans (mul_le_mul ((hS p hp).trans (le_abs_self C)) h2 (norm_nonneg _)
        (abs_nonneg C))))

/-- The operator in another frame. -/
theorem IsFrameField.modelOperator_section (h : IsFrameField W)
    {T : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hT : Intertwines T S W)
    (u : sectionSubmodule d) : modelOperator S (h.section u) = fieldMul W (modelOperator T u) :=
  hT.operator_comp (u.2.1.2.1.differentiableOn (by simp))

/-- The operator in another frame keeps decaying sections. -/
theorem IsFrameField.modelOperator_mem (h : IsFrameField W)
    {T : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hT : Intertwines T S W)
    (hS : ∀ u : sectionSubmodule d, modelOperator S u ∈ stripTargets d) (u : sectionSubmodule d) :
    modelOperator T u ∈ stripTargets d := by
  have h1 := clm_apply_mem_stripTargets h.hasBoundedDeriv_inverse (hS (h.section u))
  rw [h.modelOperator_section hT] at h1
  convert h1 using 1
  funext p
  by_cases hp : p ∈ strip
  · exact (DFunLike.congr_fun (Ring.inverse_mul_cancel _ (h.isUnit hp)) (modelOperator T u p)).symm
  · show fieldOperator _ _ _ p = Ring.inverse (W p) (W p (fieldOperator _ _ _ p))
    rw [fieldOperator, if_neg hp, map_zero, map_zero]

/-- The map of the unknowns in another frame. -/
private theorem IsFrameField.exists_map (h : IsFrameField W) :
    ∃ V : SquarePaths (IntervalFunctions d 0 1) →L[ℝ] SquarePaths (IntervalFunctions d 0 1),
      ∀ u, V (squareEmb d u) = squareEmb d (h.section u) := by
  obtain ⟨M, hM⟩ := exists_isFieldTerm h.hasBoundedDeriv
  have hT := h.intertwines (S := squarePotential d)
  obtain ⟨C, hC⟩ := h.exists_bound (S := squarePotential d) (C := ‖squarePotential d 0‖)
    fun _ _ => le_rfl
  obtain ⟨B, hB⟩ := exists_isSliceTerm
    (hT.contDiffOn_potential (fun _ hp => h.isUnit hp) contDiffOn_const).continuousOn hC
  refine ⟨fibreMul volume 2 M ∘L greenOperator (timeGreen (intervalInverse 0 1)) B, fun u => ?_⟩
  have h1 := h.modelOperator_mem hT (fun u => ((stripModel d).realises _ _ (squarePotential d)
    isGeneric_intervalMass isGeneric_intervalMass (isPotential_diagI _)).mapsTo u) u
  rw [ContinuousLinearMap.comp_apply, greenOperator_squareEmb hB (f := ⟨_, h1⟩) rfl,
    hM.fibreMul_squareTarget h.hasBoundedDeriv fun _ hp => h.commute hp]
  exact congrArg (squareTarget d) (Subtype.ext (h.modelOperator_section hT u).symm)

private theorem IsFrameField.section_section (h : IsFrameField W) (u : sectionSubmodule d) :
    h.inverse.section (h.section u) = u := by
  refine Subtype.ext (funext fun p => ?_)
  by_cases hp : p ∈ strip
  · exact DFunLike.congr_fun (Ring.inverse_mul_cancel _ (h.isUnit hp)) ((u : ℝ × ℝ → Fin d → ℂ) p)
  · exact ((h.inverse.section _).2.1.1 p hp).trans (u.2.1.1 p hp).symm

private theorem IsFrameField.section_section' (h : IsFrameField W) (u : sectionSubmodule d) :
    h.section (h.inverse.section u) = u := by
  refine Subtype.ext (funext fun p => ?_)
  by_cases hp : p ∈ strip
  · exact DFunLike.congr_fun (Ring.mul_inverse_cancel _ (h.isUnit hp)) ((u : ℝ × ℝ → Fin d → ℂ) p)
  · exact ((h.section _).2.1.1 p hp).trans (u.2.1.1 p hp).symm

/-- Multiplication by changes of frame is invertible. -/
theorem IsFrameField.isInvertible_fibreMul (h : IsFrameField W) (hM : IsFieldTerm W M) :
    (fibreMul volume 2 M).IsInvertible := by
  obtain ⟨M', hM'⟩ := exists_isFieldTerm h.inverse.hasBoundedDeriv
  refine ⟨.equivOfInverse (fibreMul volume 2 M) (fibreMul volume 2 M')
    (congrFun (denseRange_stripPath.equalizer (by fun_prop) continuous_id (funext fun f => ?_)))
    (congrFun (denseRange_stripPath.equalizer (by fun_prop) continuous_id (funext fun f => ?_))),
      rfl⟩
  · show fibreMul volume 2 M' (fibreMul volume 2 M (stripPath f)) = stripPath f
    rw [hM.fibreMul_stripPath h.hasBoundedDeriv, hM'.fibreMul_stripPath h.inverse.hasBoundedDeriv]
    refine congrArg stripPath (Subtype.ext (funext fun p => ?_))
    by_cases hp : p ∈ strip
    · exact DFunLike.congr_fun (Ring.inverse_mul_cancel _ (h.isUnit hp)) _
    · exact ((targetMul _ _).2.1 p hp).trans (f.2.1 p hp).symm
  · show fibreMul volume 2 M (fibreMul volume 2 M' (stripPath f)) = stripPath f
    rw [hM'.fibreMul_stripPath h.inverse.hasBoundedDeriv, hM.fibreMul_stripPath h.hasBoundedDeriv]
    refine congrArg stripPath (Subtype.ext (funext fun p => ?_))
    by_cases hp : p ∈ strip
    · exact DFunLike.congr_fun (Ring.mul_inverse_cancel _ (h.isUnit hp)) _
    · exact ((targetMul _ _).2.1 p hp).trans (f.2.1 p hp).symm

/-- **The operators in two frames** are carried to each other by invertible maps. -/
theorem IsFrameField.exists_equiv (h : IsFrameField W) (hM : IsFieldTerm W M) :
    ∃ V : SquarePaths (IntervalFunctions d 0 1) ≃L[ℝ] SquarePaths (IntervalFunctions d 0 1),
      (∀ x, timeGreen (intervalInverse 0 1) (V x) =
        fibreMul volume 2 M (timeGreen (intervalInverse 0 1) x)) ∧
      ∀ {S T : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
        {B B' : ℝ →ᵇ IntervalFunctions d 0 1 →L[ℝ] IntervalFunctions d 0 1}, Intertwines T S W →
        (∀ u : sectionSubmodule d, modelOperator S u ∈ stripTargets d) →
        (∀ t, IsSliceTerm (fun s => S (s, t)) (B t)) →
        (∀ t, IsSliceTerm (fun s => T (s, t)) (B' t)) →
          ∀ x, greenOperator (timeGreen (intervalInverse 0 1)) B (V x) =
            fibreMul volume 2 M (greenOperator (timeGreen (intervalInverse 0 1)) B' x) := by
  obtain ⟨V, hV⟩ := h.exists_map
  obtain ⟨V', hV'⟩ := h.inverse.exists_map
  refine ⟨.equivOfInverse V V'
    (congrFun ((denseRange_squareEmb d).equalizer (by fun_prop) continuous_id (funext fun u => ?_)))
    (congrFun
      ((denseRange_squareEmb d).equalizer (by fun_prop) continuous_id (funext fun u => ?_))),
    congrFun ((denseRange_squareEmb d).equalizer (by fun_prop) (by fun_prop) (funext fun u => ?_)),
    fun {S T B B'} hT hS hB hB' => congrFun ((denseRange_squareEmb d).equalizer (by fun_prop)
      (by fun_prop) (funext fun u => ?_))⟩
  · show V' (V (squareEmb d u)) = squareEmb d u
    rw [hV, hV', h.section_section]
  · show V (V' (squareEmb d u)) = squareEmb d u
    rw [hV', hV, h.section_section']
  · show timeGreen _ (V (squareEmb d u)) = fibreMul volume 2 M (timeGreen _ (squareEmb d u))
    rw [hV, timeGreen_squareEmb, timeGreen_squareEmb, sectionPath, LinearMap.comp_apply,
      LinearMap.comp_apply, hM.fibreMul_stripPath h.hasBoundedDeriv]
    rfl
  · show greenOperator _ B (V (squareEmb d u)) = fibreMul volume 2 M (greenOperator _ B' _)
    have h1 := h.modelOperator_mem hT hS u
    rw [hV, greenOperator_squareEmb hB (f := ⟨_, hS _⟩) rfl,
      greenOperator_squareEmb hB' (f := ⟨_, h1⟩) rfl,
      hM.fibreMul_squareTarget h.hasBoundedDeriv fun _ hp => h.commute hp]
    exact congrArg (squareTarget d) (Subtype.ext (h.modelOperator_section hT u))

end FloerAnalysis.Orientation
