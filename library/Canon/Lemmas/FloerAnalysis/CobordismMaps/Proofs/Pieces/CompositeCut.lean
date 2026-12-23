/-
The cut of a composite cobordism along its seam.
-/
import Canon.Lemmas.Bordism.GluingMaps
import Canon.Lemmas.Bordism.MorseChart
import Canon.Lemmas.Bordism.MorseNormalise
import Canon.Lemmas.Bordism.MorseSlicing
import Canon.Lemmas.Bordism.Proofs.ConnectedHandles.Adapted
import Canon.Lemmas.Bordism.Proofs.ConnectedHandles.Concatenation
import Canon.Lemmas.FloerAnalysis.CobordismMaps.Proofs.Pieces.Interior
import Canon.Lemmas.FloerAnalysis.CobordismMaps.Proofs.Pieces.Cut
import Canon.Lemmas.SpinTQFT.Rigid.BordismGluing
import Canon.Other.Proofs.Lemmas.Manifold.Morse.Chart

/-!
# The cut of a composite along its seam

A based cobordism has a height without extrema which is the coordinate of the collars near the
ends.  Two of these, on the parts of a composite, concatenate to a height of the composite which
is cut at one half into the two parts.

## Main results

* `Manifold.morseIndexB_eq_of_morseForm_chart`: the index read in a chart of the standard form;
* `FloerAnalysis.BasedCobordism.exists_collaredHeight`: heights without extrema;
* `FloerAnalysis.BasedCobordism.IsComposite.exists_isCut`: the cut of a composite.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {f : M → ℝ}
  {x : M}

/-- At an interior point the range of the model imposes no restriction on the Hessian. -/
theorem chartHessianB_eq_of_isInteriorPoint (hx : I.IsInteriorPoint x) :
    chartHessianB I f x = Canon.chartHessian I f x := by
  have h : ∀ᶠ z in 𝓝 (extChartAt I x x), range I ∈ 𝓝 z :=
    eventually_mem_nhds_iff.2 (range_mem_nhds_of_isInteriorPoint hx)
  have he : fderivWithin ℝ (f ∘ (extChartAt I x).symm) (range I) =ᶠ[𝓝 (extChartAt I x x)]
      fderiv ℝ (f ∘ (extChartAt I x).symm) := h.mono fun z hz => fderivWithin_of_mem_nhds hz
  rw [chartHessianB, fderivWithin_of_mem_nhds (range_mem_nhds_of_isInteriorPoint hx),
    he.fderiv_eq]
  rfl

/-- In a chart in which the function is the standard form of index `i`, the centre has index
`i`. -/
theorem morseIndexB_eq_of_morseForm_chart {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 4) M] [IsManifold (𝓡∂ 4) ∞ M] {f : M → ℝ} {x : M} {i : ℕ}
    (hi : i ≤ 4) (hx : (𝓡∂ 4).IsInteriorPoint x)
    (φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 4))) (hxs : x ∈ φ.source) (h0 : φ x = 0)
    (h1 : ContMDiffOn (𝓡∂ 4) (𝓡 4) ∞ φ φ.source)
    (h2 : ContMDiffOn (𝓡 4) (𝓡∂ 4) ∞ φ.symm φ.target)
    (hf : ∀ y ∈ φ.source, f y = f x + Canon.morseForm i (φ y)) :
    morseIndexB (𝓡∂ 4) f x = i := by
  set g : EuclideanSpace ℝ (Fin 4) → ℝ := fun v => f x + Canon.morseForm i v
  have hev : f =ᶠ[𝓝 x] g ∘ φ :=
    Filter.mem_of_superset (φ.open_source.mem_nhds hxs) hf
  have hg : ContDiff ℝ ∞ g := by
    show ContDiff ℝ ∞ fun v => f x + Canon.morseForm i v
    unfold Canon.morseForm
    fun_prop
  have hc : IsCriticalPoint (𝓡 4) g (φ x) := by
    rw [h0]
    refine ⟨(hg.differentiable (by simp) 0).mdifferentiableAt, ?_⟩
    rw [mfderiv_eq_fderiv, (Canon.hasFDerivAt_morseForm i (f x) 0).fderiv]
    ext v
    simp
    rfl
  rw [morseIndex_congr_of_eventuallyEq hev,
    morseIndex_comp_of_isLocalDiffeomorphAt (isLocalDiffeomorphAt_of_contMDiffOn h1 h2 hxs)
      hg.contMDiff.contMDiffAt hc hx BoundarylessManifold.isInteriorPoint, h0]
  refine morseIndexB_eq_of_chartHessian hi (ContinuousLinearEquiv.refl ℝ _) fun v => ?_
  have e : Canon.chartHessian (𝓡 4) g 0 v v = fderiv ℝ (fderiv ℝ g) 0 v v := by
    simp [Canon.chartHessian, chartAt_self_eq]
  have hu : v = ∑ l, v l • EuclideanSpace.single l (1 : ℝ) := by
    simpa using ((EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr v).symm
  rw [e, ContinuousLinearEquiv.refl_apply, Canon.morseForm, Finset.mul_sum]
  conv_lhs => arg 2; rw [hu]
  simp only [map_sum, map_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  erw [Canon.fderiv_fderiv_morseForm i (f x) 0 v l]
  ring

end Manifold

namespace FloerAnalysis

open Piece Manifold

variable {X X' X'' : BasedThreeManifold}

/-- A based cobordism has an adapted height without extrema, the coordinate of the collars near
the ends. -/
theorem BasedCobordism.exists_collaredHeight (W : BasedCobordism X X') :
    ∃ (f : W.bordism.carrier → ℝ) (δ : ℝ), BordismB.IsCollaredHeight W.bordism f δ ∧
      Canon.IsAdaptedMorseFunction (𝓡∂ 4) f (W.bordism.inCollar '' {p | p.1.1 0 = 0})
        (W.bordism.outCollar '' {p | p.1.1 0 = 0}) ∧
      Piece.HasIndices ⟨W, f⟩ {1, 2, 3} := by
  have : Nonempty X.toClosedOrientedManifold.carrier := ⟨X.basepoint⟩
  have : Nonempty X'.toClosedOrientedManifold.carrier := ⟨X'.basepoint⟩
  obtain ⟨F, δ, t, hδ, -, -, -, hcr⟩ :=
    BordismB.exists_adaptedMorseFunction_no_extremum (by norm_num) W.bordism
  have hF := IsHeight.of_adaptedMorseFunction W F
  refine ⟨F.toFun, δ, hδ, ⟨⟨F.contMDiff_toFun, fun x hx => ?_⟩, F.mem_Icc, F.preimage_zero,
    F.preimage_one, W.bordism.boundary_eq, ?_, F.injOn,
    fun hx => hF.mem_Ioo_of_isInteriorPoint (F.isInteriorPoint _ hx)⟩, hF, fun x hx => ?_⟩
  · obtain ⟨hi, hc, hn⟩ := F.nondegenerate x hx
    refine ⟨hi, (F.contMDiff_toFun x).of_le (WithTop.coe_le_coe.2 le_top), hx,
      fun u hu => by_contra fun hne => ?_⟩
    obtain ⟨v, hv⟩ := hn u hne
    rw [chartHessianB_eq_of_isInteriorPoint hi] at hv
    exact hv (hu v)
  · have hclosed : IsClosed {x | Manifold.IsCriticalPoint (𝓡∂ 4) F.toFun x} :=
      Manifold.isClosed_setOf_isCriticalPoint (F.contMDiff_toFun.of_le (by simp))
    refine hclosed.isCompact.finite (isDiscrete_iff_forall_mem_exists_isOpen.2 fun x hx => ?_)
    obtain ⟨U, hU, hUo, hxU⟩ := mem_nhds_iff.1 (eventually_nhdsWithin_iff.1
      (Manifold.eventually_not_isCriticalPoint (I := 𝓡∂ 4) (f := F.toFun) (x := x)
        (Eventually.of_forall fun y => F.contMDiff_toFun.contMDiffAt) (F.isInteriorPoint x hx)
        (F.nondegenerate x hx)))
    refine ⟨U, hUo, Set.ext fun y => ⟨fun hy => ?_, fun hy => hy ▸ ⟨hxU, hx⟩⟩⟩
    by_contra hne
    exact hU hy.1 hne hy.2
  · obtain ⟨i, hi1, hi3, -, φ, hxs, h0, h1, h2, hf⟩ := hcr x hx
    show morseIndexB (𝓡∂ 4) F.toFun x ∈ _
    rw [morseIndexB_eq_of_morseForm_chart (by omega) (F.isInteriorPoint x hx) φ hxs h0 h1 h2 hf]
    simp
    omega

/-- **The cut of a composite**: heights without extrema on the two parts give a height of the
composite which is cut into them at one half. -/
theorem BasedCobordism.IsComposite.exists_isCut {W₁ : BasedCobordism X X'}
    {W₂ : BasedCobordism X' X''} {W : BasedCobordism X X''}
    (h : BasedCobordism.IsComposite W₁ W₂ W) :
    ∃ (f : W.bordism.carrier → ℝ) (f₁ : W₁.bordism.carrier → ℝ) (f₂ : W₂.bordism.carrier → ℝ),
      Piece.IsHeight ⟨W, f⟩ ∧ Piece.IsCut ⟨W, f⟩ ⟨W₁, f₁⟩ ⟨W₂, f₂⟩ (1 / 2) ∧
      Piece.HasIndices ⟨W₁, f₁⟩ {1, 2, 3} ∧ Piece.HasIndices ⟨W₂, f₂⟩ {1, 2, 3} := by
  obtain ⟨j₁, j₂, a, b, hg, ha, hb, hab⟩ := h
  obtain ⟨f₁, δ₁, hh₁, hf₁, hi₁⟩ := W₁.exists_collaredHeight
  obtain ⟨f₂, δ₂, hh₂, hf₂, hi₂⟩ := W₂.exists_collaredHeight
  obtain ⟨f, δ, φ, hf, -, ⟨hφ, hφd⟩, hφ0, hφ1, e₁, e₂, -⟩ :=
    BordismB.exists_concatenation hg hf₁ hh₁ hf₂ hh₂
  have hm : StrictMono φ := strictMono_of_deriv_pos hφd
  have hP : Piece.IsHeight ⟨W, f⟩ := IsHeight.of_adaptedMorseFunction W
    { toFun := f
      contMDiff_toFun := hf.isMorse.1
      preimage_zero := hf.preimage_zero
      preimage_one := hf.preimage_one
      mem_Icc := hf.mem_Icc
      nondegenerate := fun x hx => by
        obtain ⟨hi, -, -, hn⟩ := hf.isMorse.2 x hx
        refine ⟨hi, hx, fun u hu => ?_⟩
        rw [chartHessianB_eq_of_isInteriorPoint hi]
        by_contra! hne
        exact hu (hn u hne)
      isInteriorPoint := fun x hx => (hf.isMorse.2 x hx).1
      injOn := hf.injOn_criticalPoints }
  have hin : ∀ z, j₁ (W₁.bordism.inEnd z) = W.bordism.inEnd z := fun z => by
    obtain ⟨ε, hε, he⟩ := hg.exists_inCollar
    exact he (halfLineMk 0, z) ((halfLineCoord_mk_of_nonneg le_rfl).trans_lt hε)
  have hout : ∀ z, j₂ (W₂.bordism.outEnd z) = W.bordism.outEnd z := fun z => by
    obtain ⟨ε, hε, he⟩ := hg.exists_outCollar
    exact he (halfLineMk 0, z) ((halfLineCoord_mk_of_nonneg le_rfl).trans_lt hε)
  have hseam : ∀ z, j₁ (W₁.bordism.outEnd z) = j₂ (W₂.bordism.inEnd z) := fun z =>
    (hg.eq_iff _ _).2 ⟨z, rfl, rfl⟩
  have hle₁ : ∀ w, φ (f₁ w) ≤ 1 / 2 := fun w => hφ1 ▸ hm.monotone (hi₁.1.mem_Icc w).2
  have hle₂ : ∀ w, 0 ≤ φ (f₂ w) := fun w => hφ0 ▸ hm.monotone (hi₂.1.mem_Icc w).1
  refine ⟨f, f₁, f₂, hP, Piece.isCut_iff.2 ⟨j₁, j₂,
    ⟨hg.contMDiff_left, hg.injective_left, hg.injective_mfderiv_left, hg.preserves_left, ?_,
      φ, hφ, hφd, e₁⟩,
    ⟨hg.contMDiff_right, hg.injective_right, hg.injective_mfderiv_right, hg.preserves_right, ?_,
      fun t => φ t + 1 / 2, hφ.add contDiff_const, fun t => by rw [deriv_add_const]; exact hφd t,
      e₂⟩,
    hin, hout, hseam, a, b, ha, hb, hab⟩, hi₁, hi₂⟩
  · ext y
    refine ⟨fun ⟨w, hw⟩ => hw ▸ (e₁ w).trans_le (hle₁ w), fun hy => ?_⟩
    rcases hg.range_union.ge (mem_univ y) with hy₁ | ⟨w, rfl⟩
    · exact hy₁
    · have h0 : φ (f₂ w) = φ 0 := by
        have : f (j₂ w) ≤ 1 / 2 := hy
        linarith [e₂ w, hle₂ w, hφ0]
      obtain ⟨z, rfl⟩ := (hi₂.1.eq_zero_iff w).1 (hm.injective h0)
      exact ⟨_, hseam z⟩
  · ext y
    refine ⟨fun ⟨w, hw⟩ => hw ▸ show 1 / 2 ≤ f (j₂ w) by linarith [e₂ w, hle₂ w], fun hy => ?_⟩
    rcases hg.range_union.ge (mem_univ y) with ⟨w, rfl⟩ | hy₂
    · have h1 : φ (f₁ w) = φ 1 := by
        have : 1 / 2 ≤ f (j₁ w) := hy
        linarith [e₁ w, hle₁ w, hφ1]
      obtain ⟨z, rfl⟩ := (hi₁.1.eq_one_iff w).1 (hm.injective h1)
      exact ⟨_, (hseam z).symm⟩
    · exact hy₂

end FloerAnalysis
