/-
The coefficients of the equation of a triangle depend continuously on the family.
-/
import Canon.Lemmas.FloerAnalysis.TR.CoefficientContinuity
import Canon.Lemmas.FloerAnalysis.TRI.TriangleChartFamily
import Canon.Lemmas.FloerAnalysis.TRI.TriangleRegular

/-!
# Convergence of the coefficients over the triangle

Families over the triangle that converge with all derivatives on compact sets, and agree at every
point of the three ends, give in a chart family along a triangle coefficients of the equation
that converge uniformly on the whole strip without the origin times a smaller ball, with their
derivatives in the fibre: outside a compact part of the strip they do not change at all.

## Main definitions

* `FloerAnalysis.IsCloseAt η f f' w`: two functions and their derivatives are within `η` at `w`.

## Main results

* `FloerAnalysis.exists_compact_of_notMem_ends`: outside a compact part the points go to the ends.
* `FloerAnalysis.exists_affine_close`: closeness of expressions affine in a function.
* `FloerAnalysis.exists_chart_close`: closeness of the coefficients near a point of a chart family.
* `FloerAnalysis.eventually_chart_close`: convergence of the coefficients on compact sets.
* `FloerAnalysis.IsTriangleChart.eventually_coefficients_close`: the closeness, in the form used
  for openness of regularity.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric ContinuousLinearMap HeegaardFloer HeegaardFloer.PathCoefficients

noncomputable section

namespace FloerAnalysis

open FamilySpace (Family familyDomain familyCoefficients)
open GLUB (chartA chartB fibreDeriv chart_coefficients_eq)

/-- The point of the disc is continuous along the closed strip. -/
theorem continuousAt_trianglePoint {q : ℝ × ℝ} (hq : q.1 ∈ Icc (0 : ℝ) 1) :
    ContinuousAt trianglePoint q := by
  have hre : ((q.1 : ℂ) + q.2 * Complex.I).re ∈ Icc (0 : ℝ) 1 := by simpa using hq
  exact (StripDisc.contDiffAt_stripMap (n := 0)
    (exp_pi_I_mul_add_I_ne_zero hre.1 hre.2)).continuousAt.comp
    (f := fun q : ℝ × ℝ => (q.1 : ℂ) + q.2 * Complex.I)
    (Continuous.continuousAt (by fun_prop))

/-- Outside a compact part of the strip without the origin the points go to the three ends. -/
theorem exists_compact_of_notMem_ends (T : ℝ) :
    ∃ K ⊆ triangleStrip, IsCompact K ∧ ∀ q ∈ triangleStrip \ K,
      trianglePoint q ∈ incomingEnd T ∨ Complex.I * trianglePoint q ∈ incomingEnd T ∨
        trianglePoint q ∈ outgoingEnd T := by
  have hmem : Complex.I * trianglePoint 0 ∈ incomingEnd T := by
    show _ * ‖_‖ < ‖_‖
    norm_num [trianglePoint, stripMap_zero_eq, Complex.I_mul_I]
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1
    (((continuousAt_trianglePoint (q := 0) (by simp)).const_mul Complex.I).preimage_mem_nhds
      ((isOpen_incomingEnd T).mem_nhds hmem))
  refine ⟨(Icc (0 : ℝ) 1 ×ˢ Icc (-|T|) |T|) \ ball 0 δ,
    fun q hq => ⟨⟨hq.1.1, mem_univ _⟩, fun h => hq.2 (by rw [h]; exact mem_ball_self hδ)⟩,
    (isCompact_Icc.prod isCompact_Icc).diff isOpen_ball, fun q hq => ?_⟩
  have hre : ((q.1 : ℂ) + q.2 * Complex.I).re ∈ Icc (0 : ℝ) 1 := by simpa using hq.1.1.1
  by_cases hb : q ∈ ball (0 : ℝ × ℝ) δ
  · exact Or.inr (Or.inl (hball hb))
  · have hout : q.2 < -|T| ∨ |T| < q.2 := by
      by_contra h
      push Not at h
      exact hq.2 ⟨⟨hq.1.1.1, h⟩, hb⟩
    have := neg_abs_le T
    have := le_abs_self T
    rcases hout with h | h
    · exact Or.inl (stripMap_mem_incomingEnd hre (by simp; linarith))
    · exact Or.inr (Or.inr (stripMap_mem_outgoingEnd hre (by simp; linarith)))

section Affine

variable {E F A W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup W]
  [NormedSpace ℝ W]

/-- The functions `f` and `f'` are within `η` of one another at `w`, and so are their
derivatives. -/
def IsCloseAt (η : ℝ) (f f' : E → F) (w : E) : Prop :=
  ‖f w - f' w‖ ≤ η ∧ ‖fderiv ℝ f w - fderiv ℝ f' w‖ ≤ η

/-- A function is close to itself. -/
theorem IsCloseAt.refl {η : ℝ} (hη : 0 ≤ η) (f : E → F) (w : E) : IsCloseAt η f f w := by
  simp [IsCloseAt, hη]

/-- Functions that are close are so for every larger bound. -/
theorem IsCloseAt.mono {η η' : ℝ} {f f' : E → F} {w : E} (h : IsCloseAt η f f' w) (hη : η ≤ η') :
    IsCloseAt η' f f' w :=
  ⟨h.1.trans hη, h.2.trans hη⟩

/-- Closeness at a point depends only on the functions near it. -/
theorem IsCloseAt.congr {η : ℝ} {f f' g g' : E → F} {w : E} (h : IsCloseAt η f f' w)
    (hg : g =ᶠ[𝓝 w] f) (hg' : g' =ᶠ[𝓝 w] f') : IsCloseAt η g g' w := by
  rw [IsCloseAt, hg.eq_of_nhds, hg'.eq_of_nhds, hg.fderiv_eq, hg'.fderiv_eq]
  exact h

/-- Multiples by a number of absolute value at most one are as close. -/
theorem IsCloseAt.smul_le {η σ : ℝ} {f f' : E → F} {w : E} (h : IsCloseAt η f f' w)
    (hσ : |σ| ≤ 1) :
    ‖σ • f w - σ • f' w‖ ≤ η ∧ ‖σ • fderiv ℝ f w - σ • fderiv ℝ f' w‖ ≤ η := by
  simp only [← smul_sub, norm_smul]
  exact ⟨(mul_le_of_le_one_left (norm_nonneg _) hσ).trans h.1,
    (mul_le_of_le_one_left (norm_nonneg _) hσ).trans h.2⟩

/-- Let an expression be affine in a function of the point, with smooth coefficients.  On a compact
set its change, with one derivative along the fibre, is at most a multiple of the change of the
function. -/
theorem exists_affine_close {U L : Set (W × E)} (hU : IsOpen U) (hL : IsCompact L) (hLU : L ⊆ U)
    {g : W × E → E} (hg : ContDiffOn ℝ ∞ g U) {Λ : W × E → A →L[ℝ] F} (hΛ : ContDiffOn ℝ ∞ Λ U)
    {β : W × E → F} (hβ : ContDiffOn ℝ ∞ β U) :
    ∃ M : ℝ, 0 < M ∧ ∀ q ∈ L, ∀ c c' : E → A, ∀ f f' : E → F,
      (∀ w, (q.1, w) ∈ U → f w = Λ (q.1, w) (c (g (q.1, w))) + β (q.1, w)) →
      (∀ w, (q.1, w) ∈ U → f' w = Λ (q.1, w) (c' (g (q.1, w))) + β (q.1, w)) →
      DifferentiableAt ℝ c (g q) → DifferentiableAt ℝ c' (g q) → ∀ η : ℝ,
        IsCloseAt η c c' (g q) → IsCloseAt (M * η) f f' q.2 := by
  obtain ⟨B, hB⟩ := hL.exists_bound_of_continuousOn (hΛ.continuousOn.mono hLU)
  obtain ⟨B', hB'⟩ := hL.exists_bound_of_continuousOn
    ((hΛ.continuousOn_fderiv_of_isOpen hU (by simp)).mono hLU)
  obtain ⟨G, hG⟩ := hL.exists_bound_of_continuousOn
    ((hg.continuousOn_fderiv_of_isOpen hU (by simp)).mono hLU)
  refine ⟨|B| + |B'| + |B| * |G| + 1, by positivity,
    fun q hq c c' f f' hf hf' hc hc' η ⟨h₀, h₁⟩ => ?_⟩
  have hη : 0 ≤ η := (norm_nonneg _).trans h₀
  have hin : ∀ᶠ w in 𝓝 q.2, (q.1, w) ∈ U :=
    (continuous_const.prodMk continuous_id).continuousAt.eventually_mem (hU.mem_nhds (hLU hq))
  have hΛd := ((hΛ.differentiableOn (by simp)).differentiableAt (hU.mem_nhds (hLU hq))).hasFDerivAt
    |>.comp q.2 (hasFDerivAt_prodMk_right (𝕜 := ℝ) q.1 q.2)
  have hgd := ((hg.differentiableOn (by simp)).differentiableAt (hU.mem_nhds (hLU hq))).hasFDerivAt
    |>.comp q.2 (hasFDerivAt_prodMk_right (𝕜 := ℝ) q.1 q.2)
  have hβd := ((hβ.differentiableOn (by simp)).differentiableAt (hU.mem_nhds (hLU hq))).hasFDerivAt
    |>.comp q.2 (hasFDerivAt_prodMk_right (𝕜 := ℝ) q.1 q.2)
  have hfd : ∀ {c : E → A} {f : E → F},
      (∀ w, (q.1, w) ∈ U → f w = Λ (q.1, w) (c (g (q.1, w))) + β (q.1, w)) →
      DifferentiableAt ℝ c (g q) → DifferentiableAt ℝ f q.2 := fun hf hc =>
    ((hΛd.clm_apply (hc.hasFDerivAt.comp q.2 hgd)).add hβd).differentiableAt.congr_of_eventuallyEq
      (hin.mono fun w hw => hf w hw)
  have hdiff : (fun w => f w - f' w) =ᶠ[𝓝 q.2]
      fun w => Λ (q.1, w) ((c - c') (g (q.1, w))) := by
    filter_upwards [hin] with w hw
    rw [hf _ hw, hf' _ hw, add_sub_add_right_eq_sub, ← map_sub, Pi.sub_apply]
  have hprod : HasFDerivAt (fun w => Λ (q.1, w) ((c - c') (g (q.1, w)))) _ q.2 :=
    hΛd.clm_apply ((hc.hasFDerivAt.sub hc'.hasFDerivAt).comp q.2 hgd)
  constructor
  · rw [hdiff.eq_of_nhds]
    refine (le_opNorm _ _).trans ((mul_le_mul ((hB q hq).trans (le_abs_self B)) h₀
      (norm_nonneg _) (abs_nonneg _)).trans ?_)
    exact mul_le_mul_of_nonneg_right (by nlinarith [abs_nonneg B', abs_nonneg B, abs_nonneg G]) hη
  · rw [← (((hfd hf hc).hasFDerivAt.fun_sub (hfd hf' hc').hasFDerivAt)).fderiv,
      hdiff.fderiv_eq, hprod.fderiv]
    refine (norm_add_le _ _).trans ?_
    have h1 : ‖(Λ q).comp ((fderiv ℝ c (g q) - fderiv ℝ c' (g q)).comp
        ((fderiv ℝ g q).comp (inr ℝ W E)))‖ ≤ |B| * (η * |G|) := by
      refine (opNorm_comp_le _ _).trans (mul_le_mul ((hB q hq).trans (le_abs_self B))
        ((opNorm_comp_le _ _).trans (mul_le_mul h₁ ?_ (norm_nonneg _) hη))
        (norm_nonneg _) (abs_nonneg _))
      exact (opNorm_comp_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
        (norm_inr_le_one ℝ W E)).trans ((hG q hq).trans (le_abs_self G)))
    have h2 : ‖((fderiv ℝ Λ q).comp (inr ℝ W E)).flip ((c - c') (g q))‖ ≤ |B'| * η := by
      refine (le_opNorm _ _).trans (mul_le_mul ?_ h₀ (norm_nonneg _) (abs_nonneg _))
      rw [opNorm_flip]
      exact (opNorm_comp_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
        (norm_inr_le_one ℝ W E)).trans ((hB' q hq).trans (le_abs_self B')))
    refine (add_le_add h1 h2).trans ?_
    calc |B| * (η * |G|) + |B'| * η = (|B| * |G| + |B'|) * η := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [abs_nonneg B]) hη

variable {E₁ E₂ E₃ E₄ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂]
  [NormedSpace ℝ E₂] [NormedAddCommGroup E₃] [NormedSpace ℝ E₃] [NormedAddCommGroup E₄]
  [NormedSpace ℝ E₄]

/-- The change of a linear map between two fixed ones, and of its value at a fixed vector. -/
theorem exists_conj_close {U L : Set (W × E)} (hU : IsOpen U) (hL : IsCompact L) (hLU : L ⊆ U)
    {g : W × E → E} (hg : ContDiffOn ℝ ∞ g U) {D : W × E → E₁ →L[ℝ] E₂} (hD : ContDiffOn ℝ ∞ D U)
    {D' : W × E → E₃ →L[ℝ] E₄} (hD' : ContDiffOn ℝ ∞ D' U) {a : W × E → E₂}
    (ha : ContDiffOn ℝ ∞ a U) {b : W × E → E₃} (hb : ContDiffOn ℝ ∞ b U) :
    ∃ M : ℝ, 0 < M ∧ ∀ q ∈ L, ∀ c c' : E → E₂ →L[ℝ] E₃,
      DifferentiableAt ℝ c (g q) → DifferentiableAt ℝ c' (g q) → ∀ η : ℝ,
      IsCloseAt η c c' (g q) →
      (∀ f f' : E → E₁ →L[ℝ] E₄,
        (∀ w, (q.1, w) ∈ U → f w = (D' (q.1, w)).comp ((c (g (q.1, w))).comp (D (q.1, w)))) →
        (∀ w, (q.1, w) ∈ U → f' w = (D' (q.1, w)).comp ((c' (g (q.1, w))).comp (D (q.1, w)))) →
        IsCloseAt (M * η) f f' q.2) ∧
      ∀ f f' : E → E₄,
        (∀ w, (q.1, w) ∈ U → f w = D' (q.1, w) (b (q.1, w) + c (g (q.1, w)) (a (q.1, w)))) →
        (∀ w, (q.1, w) ∈ U → f' w = D' (q.1, w) (b (q.1, w) + c' (g (q.1, w)) (a (q.1, w)))) →
        IsCloseAt (M * η) f f' q.2 := by
  obtain ⟨M, hM, h⟩ := exists_affine_close hU hL hLU hg
    (((compL ℝ E₁ E₃ E₄).contDiff.comp_contDiffOn hD').clm_comp
      ((compL ℝ E₁ E₂ E₃).flip.contDiff.comp_contDiffOn hD)) (contDiffOn_const (c := 0))
  obtain ⟨M', hM', h'⟩ := exists_affine_close hU hL hLU hg
    (hD'.clm_comp ((ContinuousLinearMap.apply ℝ E₃ (E := E₂)).contDiff.comp_contDiffOn ha))
    (hD'.clm_apply hb)
  refine ⟨max M M', lt_max_of_lt_left hM, fun q hq c c' hc hc' η hη => ?_⟩
  have hη₀ : 0 ≤ η := (norm_nonneg _).trans hη.1
  refine ⟨fun f f' hf hf' => (h q hq c c' f f' (fun w hw => ?_) (fun w hw => ?_) hc hc' η hη).mono
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hη₀),
    fun f f' hf hf' => (h' q hq c c' f f' (fun w hw => ?_) (fun w hw => ?_) hc hc' η hη).mono
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hη₀)⟩
  · rw [hf w hw, add_zero]; rfl
  · rw [hf' w hw, add_zero]; rfl
  · rw [hf w hw, map_add, add_comm]; rfl
  · rw [hf' w hw, map_add, add_comm]; rfl

/-- Smooth maps of a product that are close at a point with their first derivative are so along
the second factor. -/
theorem isCloseAt_slice {S : Set W} {T : Set E} (hS : UniqueDiffOn ℝ S) (hT : IsOpen T)
    {u v : W × E → A} (hu : ContDiffOn ℝ ∞ u (S ×ˢ T)) (hv : ContDiffOn ℝ ∞ v (S ×ˢ T))
    {z : W} (hz : z ∈ S) {y : E} (hy : y ∈ T) {η : ℝ}
    (h : ∀ k ≤ 1, dist (iteratedFDerivWithin ℝ k u (S ×ˢ T) (z, y))
      (iteratedFDerivWithin ℝ k v (S ×ˢ T) (z, y)) ≤ η) :
    DifferentiableAt ℝ (fun y => u (z, y)) y ∧ DifferentiableAt ℝ (fun y => v (z, y)) y ∧
      IsCloseAt η (fun y => u (z, y)) (fun y => v (z, y)) y := by
  have hD : UniqueDiffOn ℝ (S ×ˢ T) := hS.prod hT.uniqueDiffOn
  have hp : (z, y) ∈ S ×ˢ T := ⟨hz, hy⟩
  have hslice : ∀ {w : W × E → A}, ContDiffOn ℝ ∞ w (S ×ˢ T) → HasFDerivAt (fun y => w (z, y))
      ((fderivWithin ℝ w (S ×ˢ T) (z, y)).comp (inr ℝ W E)) y := fun hw =>
    ((hw.differentiableOn (by simp) _ hp).hasFDerivWithinAt.comp y
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) z y).hasFDerivWithinAt (s := T)
        fun _ hy => ⟨hz, hy⟩).hasFDerivAt (hT.mem_nhds hy)
  have hk : ∀ k ≤ 1, ‖iteratedFDerivWithin ℝ k (u - v) (S ×ˢ T) (z, y)‖ ≤ η := fun k hk => by
    have hk' : ((k : ℕ∞) : ℕ∞ω) ≤ (∞ : ℕ∞ω) := by exact_mod_cast le_top
    rw [iteratedFDerivWithin_sub_apply ((hu _ hp).of_le hk') ((hv _ hp).of_le hk') hD hp,
      ← dist_eq_norm]
    exact h k hk
  refine ⟨(hslice hu).differentiableAt, (hslice hv).differentiableAt, ?_, ?_⟩
  · simpa using hk 0 zero_le_one
  · rw [← ((hslice hu).differentiableAt.hasFDerivAt.fun_sub
      (hslice hv).differentiableAt.hasFDerivAt).fderiv]
    refine (le_of_eq (congrArg norm (hslice (hu.sub hv)).fderiv)).trans
      ((opNorm_comp_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
        (norm_inr_le_one ℝ W E)).trans ?_))
    have := hk 1 le_rfl
    rwa [norm_iteratedFDerivWithin_one _ (hD _ hp)] at this

end Affine

section Coefficients

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type*}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {Φ : (ℝ × ℝ) × E → X}
  {V : Set ((ℝ × ℝ) × E)}

/-- **Coefficients near a point.**  Near every point of a chart family there is a chart of the
manifold such that the coefficients of two fields of endomorphisms in the chart family differ, with
one derivative along the fibre, by at most a multiple of what the fields do in the chart. -/
theorem exists_chart_close (hV : IsOpen V) (hΦ : ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × E) 𝓘(ℝ, E) ∞ Φ V)
    (hinv : ∀ q ∈ V, (fibreDeriv Φ q).IsInvertible) {q₀ : (ℝ × ℝ) × E} (hq₀ : q₀ ∈ V) :
    ∃ (U : Set ((ℝ × ℝ) × E)) (x₀ : X) (g : (ℝ × ℝ) × E → E), IsOpen U ∧ q₀ ∈ U ∧
      ContDiffOn ℝ ∞ g U ∧ MapsTo g U (extChartAt 𝓘(ℝ, E) x₀).target ∧
      ∀ L ⊆ U, IsCompact L → ∃ M : ℝ, 0 < M ∧
        ∀ G G' : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x, ∀ q ∈ L,
          DifferentiableAt ℝ (fun y => coefficients (fun _ => G) x₀ (0, y)) (g q) →
          DifferentiableAt ℝ (fun y => coefficients (fun _ => G') x₀ (0, y)) (g q) → ∀ η : ℝ,
          IsCloseAt η (fun y => coefficients (fun _ => G) x₀ (0, y))
            (fun y => coefficients (fun _ => G') x₀ (0, y)) (g q) →
          IsCloseAt (M * η) (fun w => chartA Φ (fun _ => G) (q.1, w))
              (fun w => chartA Φ (fun _ => G') (q.1, w)) q.2 ∧
            IsCloseAt (M * η) (fun w => chartB Φ (fun _ => G) (q.1, w))
              (fun w => chartB Φ (fun _ => G') (q.1, w)) q.2 := by
  obtain ⟨U, x₀, hU, hqU, hUV, hsrc, hg, hfib, hd, hi⟩ :=
    TR.exists_chartNeighbourhood hV hΦ hinv hq₀
  refine ⟨U, x₀, extChartAt 𝓘(ℝ, E) x₀ ∘ Φ, hU, hqU, hg, fun q hq =>
    (extChartAt 𝓘(ℝ, E) x₀).map_source (by rw [extChartAt_source]; exact hsrc hq),
    fun L hLU hL => ?_⟩
  obtain ⟨M, hM, h⟩ := exists_conj_close hU hL hLU hg hfib hi
    (hd.clm_apply (contDiffOn_const (c := (((0 : ℝ), (1 : ℝ)), (0 : E)))))
    (hd.clm_apply (contDiffOn_const (c := (((1 : ℝ), (0 : ℝ)), (0 : E)))))
  refine ⟨M, hM, fun G G' q hq hG hG' η hη => ?_⟩
  have key := fun (G : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) q
      (hq : q ∈ U) => (chart_coefficients_eq (J := fun _ => G)
    ((hΦ.contMDiffAt (hV.mem_nhds (hUV hq))).mdifferentiableAt (by simp)) (hsrc hq)
    (hinv q (hUV hq))).2
  obtain ⟨hA, hB⟩ := h q hq _ _ hG hG' η hη
  exact ⟨hA _ _ (fun w hw => (key G _ hw).1) fun w hw => (key G' _ hw).1,
    hB _ _ (fun w hw => (key G _ hw).2) fun w hw => (key G' _ hw).2⟩

variable {ι : Type*} {l : Filter ι} {J : ι → Family E X} {J₀ : Family E X}

/-- **Convergence of the coefficients on compact sets.**  Along converging smooth families the
coefficients in a chart family converge uniformly on compact sets, with their derivatives in the
fibre. -/
theorem eventually_chart_close (hV : IsOpen V)
    (hΦ : ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × E) 𝓘(ℝ, E) ∞ Φ V)
    (hinv : ∀ q ∈ V, (fibreDeriv Φ q).IsInvertible)
    (hJ : ∀ i x₀, ContDiffOn ℝ ∞ (familyCoefficients (J i) x₀) (familyDomain E x₀))
    (hJ₀ : ∀ x₀, ContDiffOn ℝ ∞ (familyCoefficients J₀ x₀) (familyDomain E x₀))
    (ht : Tendsto J l (𝓝 J₀)) {K : Set ((ℝ × ℝ) × E)} (hK : IsCompact K) (hKV : K ⊆ V)
    (hKs : ∀ q ∈ K, q.1 ∈ triangleStrip) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ q ∈ K,
      IsCloseAt ε (fun w => chartA Φ (fun _ => J i (trianglePoint q.1)) (q.1, w))
          (fun w => chartA Φ (fun _ => J₀ (trianglePoint q.1)) (q.1, w)) q.2 ∧
        IsCloseAt ε (fun w => chartB Φ (fun _ => J i (trianglePoint q.1)) (q.1, w))
          (fun w => chartB Φ (fun _ => J₀ (trianglePoint q.1)) (q.1, w)) q.2 := by
  have : ProperSpace E := FiniteDimensional.proper_real E
  refine hK.induction_on (Eventually.of_forall fun _ _ h => absurd h (notMem_empty _))
    (fun s s' hs h => h.mono fun i hi q hq => hi q (hs hq))
    (fun s s' h h' => (h.and h').mono fun i hi q hq => hq.elim (hi.1 q) (hi.2 q)) fun q₀ hq₀ => ?_
  obtain ⟨U, x₀, g, hU, hqU, hg, hgT, hUM⟩ := exists_chart_close hV hΦ hinv (hKV hq₀)
  obtain ⟨δ, hδ, hδU⟩ := nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hqU)
  set L := closedBall q₀ δ ∩ K
  have hL : IsCompact L := (isCompact_closedBall q₀ δ).inter hK
  have hLU : L ⊆ U := fun q hq => hδU hq.1
  obtain ⟨M, hM, h⟩ := hUM L hLU hL
  refine ⟨L, inter_mem (mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds q₀ hδ))
    self_mem_nhdsWithin, ?_⟩
  have hθ : ContinuousOn (fun q : (ℝ × ℝ) × E => (trianglePoint q.1, g q)) L := fun q hq =>
    ((continuousAt_trianglePoint (hKs q hq.2).1.1).comp continuousAt_fst).continuousWithinAt.prodMk
      ((hg.continuousOn q (hLU hq)).mono hLU)
  have hcv := fun k => FamilySpace.tendstoUniformlyOn_familyDeriv_iff.1
    (FamilySpace.tendsto_nhds_iff.1 ht x₀ k _ (hL.image_of_continuousOn hθ)
      (image_subset_iff.2 fun q hq => ⟨trianglePoint_mem (hKs q hq.2), hgT (hLU hq)⟩))
      (ε / M) (by positivity)
  filter_upwards [hcv 0, hcv 1] with i hi₀ hi₁ q hq
  obtain ⟨hc, hc', hη⟩ := isCloseAt_slice FamilySpace.uniqueDiffOn_puncturedTriangle
    (isOpen_extChartAt_target x₀) (hJ i x₀) (hJ₀ x₀) (trianglePoint_mem (hKs q hq.2)) (hgT (hLU hq))
    (η := ε / M) fun k hk => by
      rw [dist_comm]
      interval_cases k
      exacts [(hi₀ _ (mem_image_of_mem _ hq)).le, (hi₁ _ (mem_image_of_mem _ hq)).le]
  have := h (J i (trianglePoint q.1)) (J₀ (trianglePoint q.1)) q hq hc hc' _ hη
  rwa [mul_div_cancel₀ ε hM.ne'] at this

/-- On a compact part of the strip the coefficients converge as before, and where the families
agree they do not change: so they converge on the whole strip without the origin. -/
theorem eventually_chart_close_of_eqOn (hV : IsOpen V)
    (hΦ : ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × E) 𝓘(ℝ, E) ∞ Φ V)
    (hinv : ∀ q ∈ V, (fibreDeriv Φ q).IsInvertible)
    (hJ : ∀ i x₀, ContDiffOn ℝ ∞ (familyCoefficients (J i) x₀) (familyDomain E x₀))
    (hJ₀ : ∀ x₀, ContDiffOn ℝ ∞ (familyCoefficients J₀ x₀) (familyDomain E x₀))
    (ht : Tendsto J l (𝓝 J₀)) {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hKs : K ⊆ triangleStrip)
    (heq : ∀ i, ∀ p ∈ triangleStrip \ K, J i (trianglePoint p) = J₀ (trianglePoint p))
    {B : Set E} (hB : IsCompact B) (hBV : ∀ p ∈ triangleStrip, ∀ w ∈ B, (p, w) ∈ V)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ p ∈ triangleStrip, ∀ w ∈ B,
      IsCloseAt ε (fun w => chartA Φ (fun _ => J i (trianglePoint p)) (p, w))
          (fun w => chartA Φ (fun _ => J₀ (trianglePoint p)) (p, w)) w ∧
        IsCloseAt ε (fun w => chartB Φ (fun _ => J i (trianglePoint p)) (p, w))
          (fun w => chartB Φ (fun _ => J₀ (trianglePoint p)) (p, w)) w := by
  filter_upwards [eventually_chart_close hV hΦ hinv hJ hJ₀ ht (hK.prod hB)
    (fun q hq => hBV _ (hKs hq.1) _ hq.2) (fun q hq => hKs hq.1) hε] with i hi p hp w hw
  by_cases hpK : p ∈ K
  · exact hi (p, w) ⟨hpK, hw⟩
  · rw [heq i p ⟨hp, hpK⟩]
    exact ⟨.refl hε.le _ _, .refl hε.le _ _⟩

end Coefficients

section Chart

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ Tγ : Set X} {x y v : X}
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {ρ R T : ℝ}
  {ι : Type*} {l : Filter ι} {J : ι → EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}
  {J₀ : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}

/-- **Closeness of the coefficients along converging families.**  If the families agree at every
point of the three ends, the coefficient of `∂ξ/∂t`, the scaled term of order zero and their
derivatives in the fibre converge uniformly on the strip without the origin times a smaller
ball. -/
theorem IsTriangleChart.eventually_coefficients_close {P : Type*}
    (h : IsTriangleChart Tα Tβ Tγ x y v Φ Ψ V W ρ R)
    (hJ : ∀ i x₀, ContDiffOn ℝ ∞ (familyCoefficients (J i) x₀) (familyDomain (Fin d → ℂ) x₀))
    (hJ₀ : ∀ x₀, ContDiffOn ℝ ∞ (familyCoefficients J₀ x₀) (familyDomain (Fin d → ℂ) x₀))
    (hends : ∀ i, ∀ z ∈ puncturedTriangle,
      z ∈ incomingEnd T ∨ Complex.I * z ∈ incomingEnd T ∨ z ∈ outgoingEnd T → J i z = J₀ z)
    (ht : Tendsto J l (𝓝 J₀)) (c : P) {r : ℝ} (hr : r < ρ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ q ∈ Punctured.puncturedStrip ({0} : Finset ℝ),
      ∀ w ∈ closedBall (0 : Fin d → ℂ) r,
        ‖triangleLead Φ (fun _ : P => J i) q (c, w) -
          triangleLead Φ (fun _ : P => J₀) q (c, w)‖ ≤ ε ∧
        ‖Punctured.scaledZero {0} (triangleZero Φ fun _ : P => J i) q (c, w) -
          Punctured.scaledZero {0} (triangleZero Φ fun _ : P => J₀) q (c, w)‖ ≤ ε ∧
        ‖fderiv ℝ (fun w => triangleLead Φ (fun _ : P => J i) q (c, w)) w -
          fderiv ℝ (fun w => triangleLead Φ (fun _ : P => J₀) q (c, w)) w‖ ≤ ε ∧
        ‖Punctured.scale {0} q •
            fderiv ℝ (fun w => triangleZero Φ (fun _ : P => J i) q (c, w)) w -
          Punctured.scale {0} q •
            fderiv ℝ (fun w => triangleZero Φ (fun _ : P => J₀) q (c, w)) w‖ ≤ ε := by
  obtain ⟨K, hKs, hKc, hK⟩ := exists_compact_of_notMem_ends T
  filter_upwards [eventually_chart_close_of_eqOn h.isOpen_source h.contMDiffOn h.isInvertible hJ hJ₀
    ht hKc hKs (fun i p hp => hends i _ (trianglePoint_mem hp.1) (hK p hp))
    (isCompact_closedBall (0 : Fin d → ℂ) r) (fun p hp w hw =>
      h.subset_source ⟨hp, closedBall_subset_ball hr hw⟩) hε] with i hi q hq w hw
  rw [puncturedStrip_zero] at hq
  obtain ⟨hσ, hσ₁, -⟩ := Punctured.scale_spec ({0} : Finset ℝ) q
  obtain ⟨h₁, h₂⟩ := hi q hq w hw
  obtain ⟨h₃, h₄⟩ := h₂.smul_le ((abs_of_pos hσ).le.trans hσ₁)
  exact ⟨h₁.1, h₃, h₁.2, h₄⟩

end Chart

end FloerAnalysis
