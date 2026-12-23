/-
Fields along a curve with their first derivatives.
-/
import Canon.Lemmas.BareCurves.Unique.FieldsInCharts
import Canon.Lemmas.BareCurves.Unique.TangentParts

/-!
# Jets of fields along a curve

A field along a curve with its first derivatives is shown by a smooth function with values in a
Euclidean space, which is linear in the field and bounds it with its first derivatives.

## Main definitions

* `BareCurves.IsJet`: such functions.

## Main results

* `BareCurves.exists_isJet`: they exist for compact curves.
-/

open Asymptotics Filter Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {u : S → X} {g : X → F} {a : S → F →L[ℝ] E} {τ : S → E →L[ℝ] EuclideanSpace ℝ (Fin 2)}
  {w w' : S → E} {p : S}

/-- The field `w` along `u` in the coordinates `g`. -/
def coordinateField (g : X → F) (u : S → X) (w : S → E) (p : S) : F :=
  (show E →L[ℝ] F from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) g (u p)) (w p)

/-- The field `w` at `p` with its first derivatives, in the coordinates `g`. -/
def jet (g : X → F) (a : S → F →L[ℝ] E) (τ : S → E →L[ℝ] EuclideanSpace ℝ (Fin 2)) (u : S → X)
    (w : S → E) (p : S) : F × (F →L[ℝ] F) :=
  (coordinateField g u w p, (show EuclideanSpace ℝ (Fin 2) →L[ℝ] F from
    mvfderiv (𝓡∂ 2) (coordinateField g u w) p).comp ((τ p).comp (a p)))

section

variable (hg : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ g)
include hg

/-- Fields are smooth in the coordinates. -/
theorem contMDiff_coordinateField (hw : IsSmoothAlong u w) :
    ContMDiff (𝓡∂ 2) 𝓘(ℝ, F) ∞ (coordinateField g u w) := fun p =>
  (contMDiffAt_mfderiv (v := (⟨u p, w p⟩ : TangentBundle 𝓘(ℝ, E) X)) hg.contMDiffAt).comp p (hw p)

/-- Jets are additive. -/
theorem jet_add (hw : IsSmoothAlong u w) (hw' : IsSmoothAlong u w') :
    jet g a τ u (w + w') = jet g a τ u w + jet g a τ u w' := by
  have h1 : coordinateField g u (w + w') = coordinateField g u w + coordinateField g u w' :=
    funext fun p => map_add _ _ _
  funext p
  have h2 := mvfderiv_add ((contMDiff_coordinateField hg hw).mdifferentiableAt (by simp) (x := p))
    ((contMDiff_coordinateField hg hw').mdifferentiableAt (by simp))
  refine Prod.ext (congrFun h1 p) ?_
  simp only [jet, h1, h2]
  exact ContinuousLinearMap.add_comp _ _ _

/-- Jets are linear. -/
theorem jet_smul (c : ℝ) (hw : IsSmoothAlong u w) :
    jet g a τ u (c • w) = c • jet g a τ u w := by
  have h1 : coordinateField g u (c • w) = c • coordinateField g u w :=
    funext fun p => map_smul _ _ _
  funext p
  have h2 : mvfderiv (𝓡∂ 2) (c • coordinateField g u w) p =
      c • mvfderiv (𝓡∂ 2) (coordinateField g u w) p :=
    const_smul_mfderiv ((contMDiff_coordinateField hg hw).mdifferentiableAt (by simp)) c
  refine Prod.ext (congrFun h1 p) ?_
  simp only [jet, h1, h2]
  exact ContinuousLinearMap.smul_comp _ _ _

/-- Fields without derivatives of order one at a point. -/
theorem jet_eq_zero (hw : IsSmoothAlong u w) (h0 : w p = 0) (h1 : alongDeriv u w p = 0) :
    jet g a τ u w p = 0 := by
  have hu : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, E) ∞ u p := (contMDiff_field_iff.1 hw p).1
  have hx := mem_extChartAt_source (I := 𝓘(ℝ, E)) (u p)
  let G (z : E) : F := g ((extChartAt 𝓘(ℝ, E) (u p)).symm z)
  have hG : ContDiffAt ℝ ∞ G (extChartAt 𝓘(ℝ, E) (u p) (u p)) :=
    (hg.contMDiffAt.comp _ ((contMDiffOn_extChartAt_symm (n := ∞) (u p)).contMDiffAt
      (extChartAt_target_mem_nhds (u p)))).contDiffAt
  have h2 : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, E →L[ℝ] F)
      (fun q => fderiv ℝ G (extChartAt 𝓘(ℝ, E) (u p) (u q))) p :=
    ((hG.fderiv_right (m := ∞) (by simp)).contMDiffAt.comp p
      (contMDiffAt_extChartAt.comp p hu)).mdifferentiableAt (by simp)
  have h3 := hasMFDerivAt_clm_apply h2.hasMFDerivAt
    ((contMDiff_field_iff.1 hw p).2.mdifferentiableAt (by simp)).hasMFDerivAt
  have h4 : mvfderiv (𝓡∂ 2) (coordinateField g u w) p = 0 := by
    refine (h3.congr_of_eventuallyEq ?_).mfderiv.trans ?_
    · filter_upwards [hu.continuousAt.eventually (extChartAt_source_mem_nhds (I := 𝓘(ℝ, E)) (u p))]
        with q hq
      have hq' := mem_extChartAt_source (I := 𝓘(ℝ, E)) (u q)
      rw [fderiv_comp_extChartAt_symm hg hq, ContinuousLinearMap.comp_apply,
        tangentCoordChange_comp ⟨⟨hq', hq⟩, hq'⟩, tangentCoordChange_self hq']
      rfl
    · rw [h0, map_zero, map_zero, add_zero]
      refine (congrArg (ContinuousLinearMap.comp _) h1).trans (ContinuousLinearMap.comp_zero _)
  refine Prod.ext (by rw [jet, coordinateField, h0, map_zero]; rfl) ?_
  simp only [jet, h4]
  exact ContinuousLinearMap.zero_comp _

/-- Fields with their first derivatives are smooth. -/
theorem contMDiff_jet [IsManifold (𝓡∂ 2) ∞ S] [FiniteDimensional ℝ F]
    (ha : ∀ c, IsSmoothAlong u fun p => a p c) (hτ : ∀ w, IsSmoothAlong u w →
      ContMDiff (𝓡∂ 2) (𝓡∂ 2).tangent ∞ fun p => (⟨p, τ p (w p)⟩ : TangentBundle (𝓡∂ 2) S))
    (hw : IsSmoothAlong u w) : ContMDiff (𝓡∂ 2) 𝓘(ℝ, F × (F →L[ℝ] F)) ∞ (jet g a τ u w) := by
  have h1 := contMDiff_coordinateField hg hw
  exact h1.prodMk_space fun p => contMDiffAt_clm fun c =>
    (contMDiffAt_mfderiv (v := (⟨p, τ p (a p c)⟩ : TangentBundle (𝓡∂ 2) S)) h1.contMDiffAt).comp p
      (hτ _ (ha c) p)

end

variable [BorderedRiemannSurface S] [FiniteDimensional ℝ F] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {i : M → X}

/-- The derivative of a field in charts. -/
private theorem fderivWithin_fieldInCharts (hg : IsCoordinates i u g a univ)
    (hτ : ∀ p v, τ p (curveDeriv u p v) = v) {p₀ : S} (hp : p ∈ (extChartAt (𝓡∂ 2) p₀).source)
    (hx : u p ∈ (extChartAt 𝓘(ℝ, E) (u p₀)).source) (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u)
    (hw : IsSmoothAlong u w) :
    let φ := extChartAt (𝓡∂ 2) p₀
    let A (y : EuclideanSpace ℝ (Fin 2)) : F →L[ℝ] E :=
      (show E →L[ℝ] E from tangentCoordChange 𝓘(ℝ, E) (u (φ.symm y)) (u p₀) (u (φ.symm y))).comp
        (a (φ.symm y))
    let D (f : EuclideanSpace ℝ (Fin 2) → F) := fderivWithin ℝ f (range (𝓡∂ 2)) (φ p)
    fieldInCharts u p₀ w (φ p) = A (φ p) (jet g a τ u w p).1 ∧
      fderivWithin ℝ (fieldInCharts u p₀ w) (range (𝓡∂ 2)) (φ p) =
        (A (φ p)).comp ((jet g a τ u w p).2.comp (D fun y => g (u (φ.symm y)))) +
          (fderivWithin ℝ A (range (𝓡∂ 2)) (φ p)).flip (jet g a τ u w p).1 := by
  intro φ A D
  have h1 : φ.symm (φ p) = p := φ.left_inv hp
  have h2 (y) : fieldInCharts u p₀ w y = A y (coordinateField g u w (φ.symm y)) :=
    congrArg (tangentCoordChange 𝓘(ℝ, E) (u (φ.symm y)) (u p₀) (u (φ.symm y)))
      (hg.apply_mfderiv _ (mem_univ _) (w (φ.symm y))).symm
  have h3 : (jet g a τ u w p).1 = coordinateField g u w (φ.symm (φ p)) := by rw [h1]; rfl
  have hz := contMDiff_coordinateField hg.contMDiff hw
  have h4 : D (fun y => coordinateField g u w (φ.symm y)) =
      (jet g a τ u w p).2.comp (D fun y => g (u (φ.symm y))) := by
    refine (fderivWithin_comp_symm (φ.map_source hp) h1 (hz.mdifferentiableAt (by simp))).trans ?_
    have h5 : D (fun y => g (u (φ.symm y))) = _ := fderivWithin_comp_symm (φ.map_source hp) h1
      ((hg.contMDiff.comp hu).mdifferentiableAt (by simp))
    rw [mfderiv_comp p (hg.contMDiff.mdifferentiableAt (by simp))
      (hu.mdifferentiableAt (by simp))] at h5
    rw [h5]
    ext v
    refine congrArg (mvfderiv (𝓡∂ 2) (coordinateField g u w) p) ?_
    exact ((congrArg (τ p) (hg.apply_mfderiv p (mem_univ p) _)).trans (hτ p _)).symm
  refine ⟨by rw [h2, h3], ?_⟩
  rw [← h4, h3, funext h2]
  have hφ := φ.map_source hp
  refine (HasFDerivWithinAt.clm_apply ?_ ?_).fderivWithin ((𝓡∂ 2).uniqueDiffOn _ (mem_range_self _))
  · exact ((hg.contDiffWithinAt hφ (by rwa [h1])).differentiableWithinAt
      (by simp)).hasFDerivWithinAt
  · refine DifferentiableWithinAt.hasFDerivWithinAt ?_
    exact (contMDiffWithinAt_iff_contDiffWithinAt.1 (hz.contMDiffAt.comp_contMDiffWithinAt _
      (contMDiffWithinAt_extChartAt_symm_range p₀ hφ))).differentiableWithinAt (by simp)

/-- **Jets bound fields with their first derivatives** in charts. -/
theorem exists_jetSize_le (hg : IsCoordinates i u g a univ) (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u)
    (hτ : ∀ p v, τ p (curveDeriv u p v) = v) (p₀ : S) :
    ∃ C, ∀ᶠ p in 𝓝 p₀, ∀ w, IsSmoothAlong u w → jetSize u p₀ w p ≤ C * ‖jet g a τ u w p‖ := by
  set φ := extChartAt (𝓡∂ 2) p₀
  let A (y : EuclideanSpace ℝ (Fin 2)) : F →L[ℝ] E :=
    (show E →L[ℝ] E from tangentCoordChange 𝓘(ℝ, E) (u (φ.symm y)) (u p₀) (u (φ.symm y))).comp
      (a (φ.symm y))
  have h0 : φ.symm (φ p₀) = p₀ := extChartAt_to_inv p₀
  have hy₀ : φ p₀ ∈ range (𝓡∂ 2) := mem_range_self _
  have hφ : Tendsto φ (𝓝 p₀) (𝓝[range (𝓡∂ 2)] φ p₀) := tendsto_nhdsWithin_iff.2
    ⟨(continuousAt_extChartAt p₀).tendsto, .of_forall fun _ => mem_range_self _⟩
  have hA : ContDiffWithinAt ℝ ∞ A (range (𝓡∂ 2)) (φ p₀) := hg.contDiffWithinAt
    (mem_extChartAt_target p₀) (by rw [extChartAt_to_inv]; exact mem_extChartAt_source (u p₀))
  have hL : ContDiffWithinAt ℝ ∞ (fun y => g (u (φ.symm y))) (range (𝓡∂ 2)) (φ p₀) :=
    contMDiffWithinAt_iff_contDiffWithinAt.1
      ((hg.contMDiff.comp hu).contMDiffAt.comp_contMDiffWithinAt _
        (contMDiffWithinAt_extChartAt_symm_range p₀ (mem_extChartAt_target p₀)))
  obtain ⟨K₁, h1⟩ := (hA.continuousWithinAt.tendsto.comp hφ).norm.isBoundedUnder_le
  obtain ⟨K₂, h2⟩ := ((hL.fderivWithin_right (m := 0) (𝓡∂ 2).uniqueDiffOn (by simp)
    hy₀).continuousWithinAt.tendsto.comp hφ).norm.isBoundedUnder_le
  obtain ⟨K₃, h3⟩ := ((hA.fderivWithin_right (m := 0) (𝓡∂ 2).uniqueDiffOn (by simp)
    hy₀).continuousWithinAt.tendsto.comp hφ).norm.isBoundedUnder_le
  refine ⟨K₁ + (K₁ * K₂ + K₃), ?_⟩
  filter_upwards [eventually_map.1 h1, eventually_map.1 h2, eventually_map.1 h3,
    extChartAt_source_mem_nhds (I := 𝓡∂ 2) p₀, hu.continuous.continuousAt.eventually
      (extChartAt_source_mem_nhds (I := 𝓘(ℝ, E)) (u p₀))] with p h1 h2 h3 h4 h5 w hw
  obtain ⟨h6, h7⟩ := fderivWithin_fieldInCharts hg hτ h4 h5 hu hw
  set j := jet g a τ u w p
  have h8 := norm_fst_le j
  have h9 := norm_snd_le j
  have hK₁ : 0 ≤ K₁ := (norm_nonneg _).trans h1
  have hK₃ : 0 ≤ K₃ := (norm_nonneg _).trans h3
  rw [jetSize, h6, h7, add_mul, add_mul]
  refine add_le_add ?_ ((norm_add_le _ _).trans (add_le_add ?_ ?_))
  · exact (ContinuousLinearMap.le_of_opNorm_le _ h1 _).trans (mul_le_mul_of_nonneg_left h8 hK₁)
  · refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    rw [mul_assoc]
    refine mul_le_mul h1 ((ContinuousLinearMap.opNorm_comp_le _ _).trans ?_) (norm_nonneg _) hK₁
    rw [mul_comm]
    exact mul_le_mul h2 h9 (norm_nonneg _) ((norm_nonneg _).trans h2)
  · refine (ContinuousLinearMap.le_of_opNorm_le _ ?_ _).trans (mul_le_mul_of_nonneg_left h8 hK₃)
    exact (ContinuousLinearMap.opNorm_flip _).trans_le h3

/-- The vectors `j w p` show the field `w` at `p` with its first derivatives. -/
structure IsJet {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (u : S → X)
    (j : (S → E) → S → V) : Prop where
  add : ∀ w w', IsSmoothAlong u w → IsSmoothAlong u w' → j (w + w') = j w + j w'
  smul : ∀ (c : ℝ) w, IsSmoothAlong u w → j (c • w) = c • j w
  eq_zero : ∀ w p, IsSmoothAlong u w → w p = 0 → alongDeriv u w p = 0 → j w p = 0
  contMDiff : ∀ w, IsSmoothAlong u w → ContMDiff (𝓡∂ 2) 𝓘(ℝ, V) ∞ (j w)
  exists_le : ∀ p₀, ∃ C, ∀ᶠ p in 𝓝 p₀, ∀ w, IsSmoothAlong u w → jetSize u p₀ w p ≤ C * ‖j w p‖

/-- **Jets** of fields along a curve. -/
theorem exists_isJet [FiniteDimensional ℝ E] [T2Space X] [CompactSpace S] {J : EndoField E X}
    (hu : IsBorderedCurve J i u) :
    ∃ (m : ℕ) (j : (S → E) → S → EuclideanSpace ℝ (Fin m)), IsJet u j := by
  obtain ⟨t, g, a, hg⟩ := exists_isCoordinates hu
  obtain ⟨τ, hτ, hτu, -, -⟩ := exists_tangentPart hu
  let L : ((t → E) × ((t → E) →L[ℝ] (t → E))) ≃L[ℝ] _ := toEuclidean
  refine ⟨_, fun w p => L (jet g a τ u w p), fun w w' hw hw' => ?_, fun c w hw => ?_,
    fun w p hw h0 h1 => ?_, fun w hw => ?_, fun p₀ => ?_⟩
  · rw [jet_add hg.contMDiff hw hw']
    exact funext fun p => map_add L _ _
  · rw [jet_smul hg.contMDiff c hw]
    exact funext fun p => map_smul L _ _
  · rw [jet_eq_zero hg.contMDiff hw h0 h1, map_zero]
  · exact L.contDiff.contMDiff.comp (contMDiff_jet hg.contMDiff
      (fun c p => hg.contMDiffAt p (mem_univ p) c) hτ hw)
  · obtain ⟨C, hC⟩ := exists_jetSize_le hg hu.contMDiff hτu p₀
    refine ⟨|C| * ‖L.symm.toContinuousLinearMap‖, hC.mono fun p hp w hw => (hp w hw).trans ?_⟩
    rw [mul_assoc]
    refine mul_le_mul (le_abs_self C) ?_ (norm_nonneg _) (abs_nonneg C)
    simpa using L.symm.toContinuousLinearMap.le_opNorm (L (jet g a τ u w p))

end BareCurves
