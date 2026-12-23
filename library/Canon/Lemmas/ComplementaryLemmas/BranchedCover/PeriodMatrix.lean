/-
The Prym period matrix of a branched double cover.
-/
import Canon.Algebra.Vertex.FreeBoson.TwistCorrelator
import Canon.Lemmas.FurtherTheory.RiemannRelations.PeriodMatrix
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.PolarDimension
import Mathlib.Analysis.Meromorphic.NormalForm

/-!
# The Prym period matrix of a branched double cover

A form that is odd under the sheet interchange changes its sign along the image of a loop, so
Riemann's bilinear relations on the cover become relations between the Prym periods.

## Main results

* `exists_eventuallyEq_of_isFirstKind`: a form of the first kind agrees, off a discrete set, with
  a holomorphic one.
* `isSymm_and_posDef_branchedPrymPeriodMatrix`: the matrix is symmetric with positive definite
  imaginary part.
-/

open Set Filter StableMappingClass.Moduli RiemannSurface TopologicalRecursion Complex
open FurtherTheory.RiemannRelations
open scoped Topology ContDiff Manifold ComplexConjugate Matrix

noncomputable section

namespace ComplementaryLemmas.BranchedCover

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]

/-- Where the coefficient of a form in a chart is analytic, so is the one in the preferred chart. -/
theorem analyticAt_chartCoeff_of_analyticAt {η : X → ℂ} {p : X} {w : ℂ}
    (hw : w ∈ (chartAt ℂ p).target) (h : AnalyticAt ℂ (chartCoeff η p) w) :
    AnalyticAt ℂ (chartCoeff η ((chartAt ℂ p).symm w))
      (chartAt ℂ ((chartAt ℂ p).symm w) ((chartAt ℂ p).symm w)) := by
  set y := (chartAt ℂ p).symm w with hy
  set T := (chartMem y).1.symm.trans (chartMem p).1 with hT
  have hys : y ∈ (chartAt ℂ p).source := (chartAt ℂ p).map_target hw
  have hs : chartAt ℂ y y ∈ T.source := by
    refine ⟨mem_chart_target ℂ y, ?_⟩
    change (chartAt ℂ y).symm (chartAt ℂ y y) ∈ (chartAt ℂ p).source
    rwa [(chartAt ℂ y).left_inv (mem_chart_source ℂ y)]
  have hTw : T (chartAt ℂ y y) = w := by
    change chartAt ℂ p ((chartAt ℂ y).symm (chartAt ℂ y y)) = w
    rw [(chartAt ℂ y).left_inv (mem_chart_source ℂ y), hy, (chartAt ℂ p).right_inv hw]
  have h1 : AnalyticAt ℂ T (chartAt ℂ y y) :=
    (differentiableOn_transition (chartMem p) (chartMem y)).analyticOnNhd T.open_source _ hs
  have h2 : AnalyticAt ℂ (fun z => chartCoeff η p (T z) * deriv T z) (chartAt ℂ y y) :=
    (AnalyticAt.comp (hTw ▸ h : AnalyticAt ℂ (chartCoeff η p) (T _)) h1).mul h1.deriv
  refine h2.congr ?_
  filter_upwards [T.open_source.mem_nhds hs, (chartAt ℂ y).open_target.mem_nhds
    (mem_chart_target ℂ y)] with z hz hzt
  rw [← formOf_eq_chartCoeff η hzt, isCovariant_formOf η (chartMem p) (chartMem y) z hz,
    formOf_eq_chartCoeff η (T.map_source hz).1]

/-- A form of the first kind agrees, off a discrete set, with a holomorphic one. -/
theorem exists_eventuallyEq_of_isFirstKind {η : X → ℂ} (hη : IsFirstKind η) :
    ∃ F : X → ℂ, F =ᶠ[codiscrete X] η ∧
      ∀ p, AnalyticAt ℂ (chartCoeff F p) (extChartAt 𝓘(ℂ) p p) := by
  let N (x : X) := toMeromorphicNFAt (chartCoeff η x) (chartAt ℂ x x)
  let F (x : X) : ℂ := N x (chartAt ℂ x x)
  have hself (ζ : X → ℂ) (x : X) : chartCoeff ζ x (chartAt ℂ x x) = ζ x := by
    rw [← formOf_eq_chartCoeff ζ (mem_chart_target ℂ x), formOf_self]
  have hF (x : X) : ∀ᶠ w in 𝓝[≠] (chartAt ℂ x x), F ((chartAt ℂ x).symm w) =
      η ((chartAt ℂ x).symm w) := by
    filter_upwards [(hη.1 x).eventually_analyticAt, mem_nhdsWithin_of_mem_nhds
      ((chartAt ℂ x).open_target.mem_nhds (mem_chart_target ℂ x))] with w hw hwt
    have h2 := analyticAt_chartCoeff_of_analyticAt hwt hw
    simp only [F, N]
    rw [toMeromorphicNFAt_eq_self.2 h2.meromorphicNFAt, hself]
  refine ⟨F, mem_codiscrete.2 fun x ↦ ?_, fun x ↦ ?_⟩
  · rw [disjoint_principal_right, compl_compl]
    filter_upwards [(tendsto_chartAt_punctured x).eventually (hF x), mem_nhdsWithin_of_mem_nhds
      ((chartAt ℂ x).open_source.mem_nhds (mem_chart_source ℂ x))] with y hy hys
    simpa [hys] using hy
  · refine ((hη.1 x).meromorphicOrderAt_nonneg_iff_analyticAt_toMeromorphicNFAt.1
      (hη.2 x)).congr ?_
    filter_upwards [eventually_nhdsWithin_iff.1 (hF x)] with w hw
    by_cases h : w = chartAt ℂ x x
    · rw [h, hself F x]
      rfl
    · exact ((hη.1 x).eqOn_compl_singleton_toMeromorphicNFAt h).symm.trans
        (congrArg (· * _) (hw h).symm)

omit [RiemannSurface X] in
/-- Forms that agree off a discrete set of a compact surface have the same integral along a simple
loop. -/
theorem integralAlong_congr_codiscrete [CompactSpace X] {η ζ : X → ℂ} (h : η =ᶠ[codiscrete X] ζ)
    {γ : ℝ → X} (hγ : IsSimpleLoop γ) : integralAlong η γ = integralAlong ζ γ := by
  obtain ⟨h1, h2⟩ := mem_codiscrete'.1 h
  have h3 : {p | η p = ζ p}ᶜ.Finite := h1.isClosed_compl.isCompact.finite h2
  have h4 : {t ∈ Ico (0 : ℝ) 1 | η (γ t) ≠ ζ (γ t)}.Finite :=
    Set.Finite.of_finite_image (h3.subset (by rintro _ ⟨t, ht, rfl⟩; exact ht.2))
      (hγ.injOn.mono fun t ht => ht.1)
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [(h4.insert 1).countable.ae_notMem MeasureTheory.volume] with t ht ht1
  rw [uIoc_of_le zero_le_one] at ht1
  by_contra h5
  refine ht ?_
  by_cases h6 : t = 1
  · exact Or.inl h6
  · exact Or.inr ⟨⟨ht1.1.le, lt_of_le_of_ne ht1.2 h6⟩, fun h7 => h5 (by rw [h7])⟩

omit [RiemannSurface X] in
/-- A form that is odd under a holomorphic map changes its sign along the image of a curve. -/
theorem integralAlong_comp [IsManifold 𝓘(ℂ) ω X] {t : X → X} (ht : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω t)
    {v : X → ℂ} (hv : ∀ p, pullbackForm t v p = -v p) {γ : ℝ → X}
    (hγ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 γ) : integralAlong v (t ∘ γ) = -integralAlong v γ := by
  rw [integralAlong, integralAlong, ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun s _ => ?_
  have h1 : DifferentiableAt ℂ (extChartAt 𝓘(ℂ) (t (γ s)) ∘ t ∘ (extChartAt 𝓘(ℂ) (γ s)).symm)
      (extChartAt 𝓘(ℂ) (γ s) (γ s)) := by
    have h := ((ht (γ s)).mdifferentiableAt (by simp)).differentiableWithinAt_writtenInExtChartAt
    rwa [modelWithCornersSelf_coe, range_id, differentiableWithinAt_univ] at h
  have h2 : HasDerivAt (extChartAt 𝓘(ℂ) (γ s) ∘ γ) (deriv (extChartAt 𝓘(ℂ) (γ s) ∘ γ) s) s :=
    ((contDiffAt_chart hγ s).differentiableAt one_ne_zero).hasDerivAt
  have h3 := h1.hasDerivAt.comp s h2
  have h4 : extChartAt 𝓘(ℂ) (t (γ s)) ∘ (t ∘ γ) =ᶠ[𝓝 s]
      (extChartAt 𝓘(ℂ) (t (γ s)) ∘ t ∘ (extChartAt 𝓘(ℂ) (γ s)).symm) ∘
        (extChartAt 𝓘(ℂ) (γ s) ∘ γ) := by
    filter_upwards [hγ.continuous.continuousAt.preimage_mem_nhds
      (extChartAt_source_mem_nhds (I := 𝓘(ℂ)) (γ s))] with r hr
    simp only [Function.comp_apply, (extChartAt 𝓘(ℂ) (γ s)).left_inv hr]
  change v (t (γ s)) * deriv (extChartAt 𝓘(ℂ) (t (γ s)) ∘ (t ∘ γ)) s =
    -(v (γ s) * deriv (extChartAt 𝓘(ℂ) (γ s) ∘ γ) s)
  rw [h4.deriv_eq, h3.deriv, ← mul_assoc, ← neg_mul, ← hv (γ s), pullbackForm]

/-- The integral along a curve is linear in the form. -/
theorem loopIntegral_sum {n : ℕ} {γ : ℝ → X} (hγ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 γ) (x : Fin n → ℂ)
    (θ : Fin n → holomorphicOneForms X) :
    loopIntegral (∑ j, x j • θ j).1 γ = ∑ j, x j * loopIntegral (θ j).1 γ := by
  have h := congrFun (map_sum (loopPeriods fun _ : Fin 1 => hγ) (fun j => x j • θ j) Finset.univ) 0
  refine h.trans ?_
  simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rfl

/-- **The Prym period matrix** of a branched double cover is symmetric with positive definite
imaginary part. The sheet interchange is `t`, and `A_i, tA_i, A_λ` and `B_i, tB_i, B_λ` are a
canonical system of loops. -/
theorem isSymm_and_posDef_branchedPrymPeriodMatrix [CompactSpace X] [ConnectedSpace X] {g k : ℕ}
    (hX : Module.finrank ℂ (holomorphicOneForms X) = g + g + k) {t : X → X}
    (ht : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω t) {A' B' : Fin g → ℝ → X} {AL BL : Fin k → ℝ → X}
    (h : IsCanonicalLoopSystem (Fin.append (Fin.append A' fun i => t ∘ A' i) AL)
      (Fin.append (Fin.append B' fun i => t ∘ B' i) BL)) {v : Fin (g + k) → X → ℂ}
    (hv : IsBranchedPrymBasis t A' AL v) :
    (branchedPrymPeriodMatrix t A' B' AL BL v).IsSymm ∧
      ((branchedPrymPeriodMatrix t A' B' AL BL v).map im).PosDef := by
  -- the loops
  have hA1 (i : Fin g) : IsSimpleLoop (A' i) := by
    simpa using h.isSimpleLoop_A (Fin.castAdd k (Fin.castAdd g i))
  have hA2 (i : Fin g) : IsSimpleLoop (t ∘ A' i) := by
    simpa only [Fin.append_left, Fin.append_right] using
      h.isSimpleLoop_A (Fin.castAdd k (Fin.natAdd g i))
  have hA3 (l : Fin k) : IsSimpleLoop (AL l) := by
    simpa using h.isSimpleLoop_A (Fin.natAdd (g + g) l)
  have hB1 (i : Fin g) : IsSimpleLoop (B' i) := by
    simpa using h.isSimpleLoop_B (Fin.castAdd k (Fin.castAdd g i))
  have hB2 (i : Fin g) : IsSimpleLoop (t ∘ B' i) := by
    simpa only [Fin.append_left, Fin.append_right] using
      h.isSimpleLoop_B (Fin.castAdd k (Fin.natAdd g i))
  have hB3 (l : Fin k) : IsSimpleLoop (BL l) := by
    simpa using h.isSimpleLoop_B (Fin.natAdd (g + g) l)
  -- the forms
  choose F hF hFa using fun j => exists_eventuallyEq_of_isFirstKind (hv.isPrymDifferential j).1
  set θ : Fin (g + k) → holomorphicOneForms X := fun j => ⟨formOf (F j), formOf_mem (hFa j)⟩
  have hθ (j) {γ : ℝ → X} (hγ : IsSimpleLoop γ) :
      loopIntegral (θ j).1 γ = integralAlong (v j) γ :=
    (loopIntegral_formOf _ _).trans (integralAlong_congr_codiscrete (hF j) hγ)
  have hodd (j) {γ : ℝ → X} (hγ : IsSimpleLoop γ) :
      integralAlong (v j) (t ∘ γ) = -integralAlong (v j) γ :=
    integralAlong_comp ht (hv.isPrymDifferential j).2 hγ.contMDiff
  have hprym (j) {γ : ℝ → X} (hγ : IsSimpleLoop γ) :
      prymPeriod t (v j) γ = 2 * integralAlong (v j) γ := by rw [prymPeriod, hodd j hγ]; ring
  -- the periods
  set P := branchedPrymPeriodMatrix t A' B' AL BL v with hPdef
  have hP : P = Matrix.of fun i j =>
      Fin.append (prymPeriod t (v j) ∘ B') (integralAlong (v j) ∘ BL) i := by
    have h1 : (Matrix.of fun i j => prymPeriod t (v j) (Fin.append A' AL i)) = 1 := by
      ext i j; rw [Matrix.of_apply, hv.prymPeriod_A, Matrix.one_apply]
    rw [hPdef, branchedPrymPeriodMatrix, h1, inv_one, mul_one]
  let f (x : Fin (g + k) → ℂ) : holomorphicOneForms X := ∑ j, x j • θ j
  have hfA1 (x i) : loopIntegral (f x).1 (A' i) = x (Fin.castAdd k i) / 2 := by
    have h1 (j) : loopIntegral (θ j).1 (A' i) = if Fin.castAdd k i = j then 1 / 2 else 0 := by
      have h2 := hv.prymPeriod_A (Fin.castAdd k i) j
      rw [Fin.append_left, hprym j (hA1 i)] at h2
      rw [hθ j (hA1 i), eq_div_of_mul_eq two_ne_zero ((mul_comm _ _).trans h2)]
      split_ifs <;> simp
    simp only [f, loopIntegral_sum (hA1 i).contMDiff, h1]
    simp [div_eq_mul_inv]
  have hfA3 (x l) : loopIntegral (f x).1 (AL l) = x (Fin.natAdd g l) / 2 := by
    have h1 (j) : loopIntegral (θ j).1 (AL l) = if Fin.natAdd g l = j then 1 / 2 else 0 := by
      have h2 := hv.prymPeriod_A (Fin.natAdd g l) j
      rw [Fin.append_right, hprym j (hA3 l)] at h2
      rw [hθ j (hA3 l), eq_div_of_mul_eq two_ne_zero ((mul_comm _ _).trans h2)]
      split_ifs <;> simp
    simp only [f, loopIntegral_sum (hA3 l).contMDiff, h1]
    simp [div_eq_mul_inv]
  have hfB1 (x i) : loopIntegral (f x).1 (B' i) = (P *ᵥ x) (Fin.castAdd k i) / 2 := by
    have h1 (j) : loopIntegral (θ j).1 (B' i) = P (Fin.castAdd k i) j / 2 := by
      rw [hθ j (hB1 i), hP, Matrix.of_apply, Fin.append_left, Function.comp_apply,
        hprym j (hB1 i)]
      ring
    simp only [f, loopIntegral_sum (hB1 i).contMDiff, h1, Matrix.mulVec, dotProduct, Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hfB3 (x l) : loopIntegral (f x).1 (BL l) = (P *ᵥ x) (Fin.natAdd g l) := by
    have h1 (j) : loopIntegral (θ j).1 (BL l) = P (Fin.natAdd g l) j := by
      rw [hθ j (hB3 l), hP, Matrix.of_apply, Fin.append_right, Function.comp_apply]
    simp only [f, loopIntegral_sum (hB3 l).contMDiff, h1, Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hneg (x) {γ : ℝ → X} (hγ : IsSimpleLoop γ) (hγ' : IsSimpleLoop (t ∘ γ)) :
      loopIntegral (f x).1 (t ∘ γ) = -loopIntegral (f x).1 γ := by
    simp only [f, loopIntegral_sum hγ.contMDiff, loopIntegral_sum hγ'.contMDiff, hθ _ hγ, hθ _ hγ',
      hodd _ hγ, mul_neg, Finset.sum_neg_distrib]
  have hneg1 (x i) := hneg x (hA1 i) (hA2 i)
  have hneg2 (x i) := hneg x (hB1 i) (hB2 i)
  have hbil (x y) : x ⬝ᵥ P *ᵥ y = P *ᵥ x ⬝ᵥ y := by
    have h1 := (riemann_bilinear hX h (f x).2 (f y).2).1
    simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right, hneg1, hneg2, hfA1, hfA3, hfB1,
      hfB3] at h1
    rw [← sub_eq_zero, dotProduct, dotProduct, ← Finset.sum_sub_distrib, Fin.sum_univ_add,
      ← mul_zero 2, ← h1, mul_add, mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    congr 1 <;> exact Finset.sum_congr rfl fun i _ => by ring
  have hpos (x) : star x ⬝ᵥ P *ᵥ x - star (P *ᵥ x) ⬝ᵥ x =
      4 * I * hermitianProduct X (f x) (f x) := by
    have h1 := (riemann_bilinear hX h (f x).2 (f x).2).2
    simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right, hneg1, hneg2, hfA1, hfA3, hfB1,
      hfB3, map_div₀, map_neg] at h1
    rw [hermitianProduct_apply, show (4 : ℂ) * I = 2 * (2 * I) by ring, mul_assoc, ← h1, dotProduct,
      dotProduct, ← Finset.sum_sub_distrib, Fin.sum_univ_add,
      mul_add, mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    have h2 : conj (2 : ℂ) = 2 := map_ofNat _ 2
    congr 1 <;> refine Finset.sum_congr rfl fun i _ => ?_ <;> simp only [h2, Pi.star_apply,
      RCLike.star_def] <;> ring
  have hsymm : P.IsSymm := Matrix.IsSymm.ext fun a b => by
    simpa [dotProduct_comm] using hbil (Pi.single b 1) (Pi.single a 1)
  refine ⟨hsymm, .of_dotProduct_mulVec_pos ?_ fun x hx => ?_⟩
  · exact Matrix.IsHermitian.ext fun j k => by simp [hsymm.apply j k]
  · set y : Fin (g + k) → ℂ := fun j => x j
    have hf : f y ≠ 0 := fun h0 => hx (funext fun j => by
      have h1 : ∀ γ : ℝ → X, loopIntegral (f y).1 γ = 0 := fun γ => by
        rw [h0]; simp [loopIntegral, formAlong]
      have h2 : y j / 2 = 0 := by
        induction j using Fin.addCases with
        | left i => rw [← hfA1, h1]
        | right l => rw [← hfA3, h1]
      simpa [y] using h2)
    have h1 := congrArg im (hpos y)
    have h2 : (star y ⬝ᵥ P *ᵥ y - star (P *ᵥ y) ⬝ᵥ y).im = 2 * (star x ⬝ᵥ P.map im *ᵥ x) := by
      rw [dotProduct, dotProduct, ← Finset.sum_sub_distrib, im_sum, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h3 : ((P *ᵥ y) i).im = (P.map im *ᵥ x) i := by simp [Matrix.mulVec, dotProduct, y]
      simp [y, h3]
      ring
    have h4 : ∀ w : ℂ, (4 * I * w).im = 4 * w.re := fun w => by simp [mul_assoc]
    rw [h2, h4] at h1
    have h5 := hermitianProduct_self_pos hf
    linarith

end ComplementaryLemmas.BranchedCover
