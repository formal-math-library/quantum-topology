/-
Levelling a band of the plane by a change of parameter along its columns.
-/
import Canon.Lemmas.Analysis.ArcInverseFamily
import Canon.Lemmas.Analysis.PlanePartials
import Canon.Lemmas.Analysis.SmoothClamp

/-!
# Levelling the columns of a band

Let `H` be a smooth real function of the plane, thought of as a height, that increases along
the columns of the band `[c - w, c + w] × [-d, 0]` and is the function `(x, t) ↦ t + d` below
the row `μ - d`. The columns of the band are reparametrised by their heights: there is a smooth
function `φ` of the plane, increasing along every column, with `H (x, φ (x, t)) = t + d'` for
`t ≤ b₀`, with `φ (x, t) = t` from a row `b₂` on and `φ (x, t) = t + d' - d` near the lower
edge. Between the rows `b₀` and `b₂` the function `φ` passes from the change of parameter by
the height to the identity; this asks that the band is thin: the row `e` lies above the height
`b₁ + d'`, where `b₀ < b₁ < e` and `e - b₀ < b₂ - b₁`. For two such functions that agree
from a row on, the two changes of parameter are built with the same cutoff functions, and they
agree on the rows whose heights lie above this row.

## Main results

* `LevelReparam.exists_enlarged_rect_subset`: an open set of the plane that contains a closed
  rectangle contains a larger open rectangle.
* `LevelReparam.contDiff_mul_of_eq_zero`: a smooth function that vanishes outside a closed
  subset of an open set, times a function that is smooth on the open set, is smooth.
* `LevelReparam.exists_width`: a band on whose columns a function increases is a part of a
  wider one.
* `LevelReparam.exists_height_reparam_of_cutoffs`: the change of parameter by the height, built
  with given cutoff functions.
* `LevelReparam.exists_height_reparam₂`: the changes of parameter by the height for two bands
  that agree near the top, which agree near the top.
* `LevelReparam.exists_thin`: the band is thin as soon as it is narrow.
* `LevelReparam.exists_reparam_family`: a smooth family of changes of parameter along the
  columns from the identity to a given one.
-/

open Set Filter
open scoped ContDiff Topology

noncomputable section

namespace LevelReparam

/-- A number in an interval enlarged by `η` on both sides is within `η` of the nearest point of
the interval. -/
theorem abs_sub_clamp_lt {x x₀ x₁ η : ℝ} (hη : 0 < η) (hx : x₀ ≤ x₁) (h0 : x₀ - η < x)
    (h1 : x < x₁ + η) : |x - max x₀ (min x x₁)| < η := by
  rcases le_total x x₁ with h | h
  · rw [min_eq_left h]
    rcases le_total x₀ x with h' | h'
    · rw [max_eq_right h', sub_self, abs_zero]
      exact hη
    · rw [max_eq_left h', abs_lt]
      constructor <;> linarith
  · rw [min_eq_right h, max_eq_right hx, abs_lt]
    constructor <;> linarith

/-- An open set of the plane that contains a closed rectangle contains a larger open
rectangle. -/
theorem exists_enlarged_rect_subset {U : Set (ℝ × ℝ)} (hU : IsOpen U) {x₀ x₁ t₀ t₁ : ℝ}
    (hx : x₀ ≤ x₁) (ht : t₀ ≤ t₁) (h : Icc x₀ x₁ ×ˢ Icc t₀ t₁ ⊆ U) :
    ∃ η > 0, Ioo (x₀ - η) (x₁ + η) ×ˢ Ioo (t₀ - η) (t₁ + η) ⊆ U := by
  obtain ⟨δ, hδ, hsub⟩ := (isCompact_Icc.prod isCompact_Icc).exists_thickening_subset_open hU h
  refine ⟨δ, hδ, fun q hq => hsub ?_⟩
  rw [Metric.mem_thickening_iff]
  refine ⟨(max x₀ (min q.1 x₁), max t₀ (min q.2 t₁)),
    ⟨⟨le_max_left _ _, max_le hx (min_le_right _ _)⟩,
      ⟨le_max_left _ _, max_le ht (min_le_right _ _)⟩⟩, ?_⟩
  rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
  exact ⟨abs_sub_clamp_lt hδ hx hq.1.1 hq.1.2, abs_sub_clamp_lt hδ ht hq.2.1 hq.2.2⟩

/-- A smooth function that vanishes outside a closed subset of an open set, times a function
that is smooth on the open set, is smooth. -/
theorem contDiff_mul_of_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {β f : E → ℝ} {O S : Set E} (hO : IsOpen O) (hS : IsClosed S) (hSO : S ⊆ O)
    (hβ : ContDiff ℝ ∞ β) (hβ0 : ∀ q, q ∉ S → β q = 0) (hf : ContDiffOn ℝ ∞ f O) :
    ContDiff ℝ ∞ fun q => β q * f q := by
  rw [contDiff_iff_contDiffAt]
  intro q
  by_cases hq : q ∈ O
  · exact hβ.contDiffAt.mul (hf.contDiffAt (hO.mem_nhds hq))
  · have he : (fun q => β q * f q) =ᶠ[𝓝 q] fun _ => 0 := by
      filter_upwards [hS.isOpen_compl.mem_nhds fun h => hq (hSO h)] with p hp
      rw [hβ0 p hp, zero_mul]
    exact contDiffAt_const.congr_of_eventuallyEq he

/-- The height of the derivative of a differentiable map into space is the derivative of its
height. -/
theorem fderiv_apply_snd_snd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N : E → ℝ × ℝ × ℝ} {q : E} (hN : DifferentiableAt ℝ N q) (v : E) :
    (fderiv ℝ N q v).2.2 = fderiv ℝ (fun q => (N q).2.2) q v := by
  have h1 : HasFDerivAt (fun q : E => (N q).2.2)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp
        (fderiv ℝ N q))) q := hN.hasFDerivAt.snd.snd
  rw [h1.fderiv]
  rfl

/-- The partial derivative of a smooth function of the plane along a column is its derivative
as a function of the second variable. -/
theorem hasDerivAt_column {H : ℝ × ℝ → ℝ} (hH : ContDiff ℝ ∞ H) (x t : ℝ) :
    HasDerivAt (fun y => H (x, y)) (fderiv ℝ H (x, t) (0, 1)) t := by
  have h₁ : HasFDerivAt H (fderiv ℝ H (x, t)) (x, t) :=
    (hH.differentiable (by simp)).differentiableAt.hasFDerivAt
  have h₂ : HasDerivAt (fun y : ℝ => (x, y)) ((0 : ℝ), (1 : ℝ)) t :=
    (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
  exact h₁.comp_hasDerivAt t h₂

/-- A function of the plane whose derivative along a column is positive below a row increases
along the column below this row. -/
theorem strictMonoOn_column {H : ℝ × ℝ → ℝ} (hH : ContDiff ℝ ∞ H) {x η : ℝ}
    (hpos : ∀ t, t < η → 0 < fderiv ℝ H (x, t) (0, 1)) :
    StrictMonoOn (fun t => H (x, t)) (Iic η) := by
  refine strictMonoOn_of_deriv_pos (convex_Iic η)
    (hH.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn fun t ht => ?_
  rw [interior_Iic] at ht
  rw [(hasDerivAt_column hH x t).deriv]
  exact hpos t ht

/-- **A band on whose columns a function increases is a part of a wider one.** Let the smooth
function `H` of the plane increase along the columns of the band `[c - w, c + w] × [-d, 0]` and
be `(x, t) ↦ t + d` below the row `μ - d`, and let the columns of the band lie in an open set
`P` of columns. Then for all small `η > 0` the function increases along the columns between
`c - w - η` and `c + w + η` below the row `η`, and these columns lie in `P`. -/
theorem exists_width {H : ℝ × ℝ → ℝ} (hH : ContDiff ℝ ∞ H) {c w d μ : ℝ} (hw : 0 ≤ w)
    (hd : 0 < d) (hμ : 0 < μ) {P : Set ℝ} (hP : IsOpen P)
    (hmono : ∀ q ∈ Icc (c - w) (c + w) ×ˢ Icc (-d) 0, 0 < fderiv ℝ H q (0, 1))
    (hfoot : ∀ q : ℝ × ℝ, q.2 < μ - d → H q = q.2 + d) (hPw : Icc (c - w) (c + w) ⊆ P) :
    ∃ η₀ > 0, ∀ η, 0 < η → η ≤ η₀ →
      (∀ x ∈ Ioo (c - w - η) (c + w + η), ∀ t, t < η → 0 < fderiv ℝ H (x, t) (0, 1)) ∧
        Ioo (c - w - η) (c + w + η) ⊆ P := by
  have hg : Continuous fun q : ℝ × ℝ => fderiv ℝ H q (0, 1) :=
    (hH.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdfoot : ∀ q : ℝ × ℝ, q.2 < μ - d → fderiv ℝ H q (0, 1) = 1 := by
    intro q hq
    have he : H =ᶠ[𝓝 q] fun q => q.2 + d := by
      filter_upwards [(isOpen_lt continuous_snd continuous_const).mem_nhds hq] with p hp
      exact hfoot p hp
    have hd' : HasFDerivAt (fun q : ℝ × ℝ => q.2 + d) (ContinuousLinearMap.snd ℝ ℝ ℝ) q :=
      hasFDerivAt_snd.add_const d
    rw [he.fderiv_eq, hd'.fderiv]
    rfl
  have hUo : IsOpen {q : ℝ × ℝ | 0 < fderiv ℝ H q (0, 1) ∧ q.1 ∈ P} :=
    (isOpen_lt continuous_const hg).inter (hP.preimage continuous_fst)
  obtain ⟨η₀, hη₀, hηU⟩ := exists_enlarged_rect_subset hUo (by linarith : c - w ≤ c + w)
    (by linarith : -d ≤ 0) (fun q hq => ⟨hmono q hq, hPw hq.1⟩)
  refine ⟨η₀, hη₀, fun η hη hηle => ⟨fun x hx t ht => ?_, fun x hx => ?_⟩⟩
  · rcases lt_or_ge t (μ - d) with h | h
    · rw [hdfoot (x, t) h]
      exact one_pos
    · exact (hηU (show (x, t) ∈ Ioo (c - w - η₀) (c + w + η₀) ×ˢ Ioo (-d - η₀) (0 + η₀) from
        ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩,
          by simp only [mem_Ioo]; constructor <;> linarith⟩)).1
  · exact (hηU (show (x, (0 : ℝ)) ∈ Ioo (c - w - η₀) (c + w + η₀) ×ˢ Ioo (-d - η₀) (0 + η₀) from
      ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩,
        by simp only [mem_Ioo]; constructor <;> linarith⟩)).2

/-- **Levelling the columns of a band by their heights, with given cutoffs.** Let the smooth
function `H` of the plane increase, below the row `η`, along the columns between `c - w - η`
and `c + w + η`, let it be `(x, t) ↦ t + d` below the row `μ - d`, and let the row `e` of these
columns lie above the height `b₁ + d'`, where `b₀ < b₁ < e`, `e - b₀ < b₂ - b₁`, `b₂ ≤ 0` and
`-d' ≤ b₀`. Let `θ` be an increasing smooth function that is `t ↦ t + (e - b₀)` up to `b₁` and
the identity from `b₂` on, and let `κ` be a smooth function that is the identity on
`[-(w + η / 2), w + η / 2]` and has absolute value less than `w + η`. Then there is a smooth
function `φ` of the plane that increases along every column, is `(x, t) ↦ t` from the row `b₂`
on and `(x, t) ↦ t + d' - d` on the rows below both `μ - d'` and `b₀`, and levels the band
below the row `b₀`: there `H (x, φ (x, t)) = t + d'`. From the row `(b₀ + b₁) / 2` on it is
`(x, t) ↦ θ t`, and on the rows between `-d' - 1 / 2` and `b₁` it is the mean, with the weight
`SmoothReparam.step b₀ ((b₀ + b₁) / 2) t` of `θ t`, of `θ t` and the point of the column
`c + κ (x - c)` at the height `t + d'`. -/
theorem exists_height_reparam_of_cutoffs {H : ℝ × ℝ → ℝ} (hH : ContDiff ℝ ∞ H)
    {c w d d' μ b₀ b₁ e b₂ η : ℝ} (hd : 0 < d) (hμ : 0 < μ) (hμd : μ ≤ d)
    (hd' : -d' ≤ b₀) (h01 : b₀ < b₁) (h1e : b₁ < e) (hgap : e - b₀ < b₂ - b₁) (h2 : b₂ ≤ 0)
    (hη : 0 < η)
    (hpos : ∀ x ∈ Ioo (c - w - η) (c + w + η), ∀ t, t < η → 0 < fderiv ℝ H (x, t) (0, 1))
    (hfoot : ∀ q : ℝ × ℝ, q.2 < μ - d → H q = q.2 + d)
    (hthin' : ∀ x ∈ Ioo (c - w - η) (c + w + η), b₁ + d' < H (x, e))
    {θ κ₀ : ℝ → ℝ} (hθs : ContDiff ℝ ∞ θ) (hθd : ∀ t, 0 < deriv θ t)
    (hθ1 : ∀ t, t ≤ b₁ → θ t = 1 * t + (e - b₀)) (hθ2 : ∀ t, b₂ ≤ t → θ t = 1 * t + 0)
    (hκs : ContDiff ℝ ∞ κ₀) (hκid : ∀ u, |u| ≤ w + η / 2 → κ₀ u = u)
    (hκb : ∀ u, |κ₀ u| < w + η) :
    ∃ φ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ φ ∧ (∀ q : ℝ × ℝ, b₂ ≤ q.2 → φ q = q.2) ∧
      (∀ q : ℝ × ℝ, q.2 + d' < μ → q.2 ≤ b₀ → φ q = q.2 + d' - d) ∧
      (∀ q : ℝ × ℝ, 0 < fderiv ℝ φ q (0, 1)) ∧
      (∀ q : ℝ × ℝ, |q.1 - c| < w + η / 2 → q.2 ≤ b₀ → H (q.1, φ q) = q.2 + d') ∧
      (∀ q : ℝ × ℝ, (b₀ + b₁) / 2 ≤ q.2 → φ q = θ q.2) ∧
      ∀ q : ℝ × ℝ, -d' - 1 / 2 ≤ q.2 → q.2 < b₁ →
        ∃ s, s < η ∧ H (c + κ₀ (q.1 - c), s) = q.2 + d' ∧
          φ q = (1 - SmoothReparam.step b₀ ((b₀ + b₁) / 2) q.2) * s +
            SmoothReparam.step b₀ ((b₀ + b₁) / 2) q.2 * θ q.2 := by
  have hb1 : b₁ < b₂ := by linarith
  have he0 : e < η := by linarith
  have hderiv : ∀ x t, HasDerivAt (fun y => H (x, y)) (fderiv ℝ H (x, t) (0, 1)) t :=
    hasDerivAt_column hH
  have hsm : ∀ x ∈ Ioo (c - w - η) (c + w + η), StrictMonoOn (fun t => H (x, t)) (Iic η) :=
    fun x hx => strictMonoOn_column hH (hpos x hx)
  -- the inverses of the columns
  obtain ⟨ξ, hξ1, hξ2, hξ3⟩ := ParametricMorse.exists_arcInverse (H := fun u x => H (u, x))
    (show ContDiff ℝ ∞ (Function.uncurry fun u x => H (u, x)) from hH)
    (a := fun _ => -d - 1) (b := fun _ => η) continuous_const continuous_const
    (Λ := Ioo (c - w - η) (c + w + η)) isOpen_Ioo (fun _ _ => by linarith)
    (fun u hu x hx => by
      rw [(hderiv u x).deriv]
      exact (hpos u hu x hx.2).ne')
  have hlow : ∀ x, H (x, -d - 1) = -1 := fun x => by
    rw [hfoot (x, -d - 1) (by simp only; linarith)]
    ring
  have hlt : ∀ x ∈ Ioo (c - w - η) (c + w + η), H (x, -d - 1) < H (x, η) := fun x hx =>
    hsm x hx (show -d - 1 ∈ Iic η by simp only [mem_Iic]; linarith) (mem_Iic.2 le_rfl)
      (by linarith)
  -- the change of parameter by the height
  obtain ⟨φ₀, hφ₀⟩ : ∃ φ₀ : ℝ × ℝ → ℝ, φ₀ = fun q => ξ q.1 (q.2 + d') := ⟨_, rfl⟩
  have hOo : IsOpen (Ioo (c - w - η) (c + w + η) ×ˢ Ioo (-d' - 1) b₁) :=
    isOpen_Ioo.prod isOpen_Ioo
  have hdom : ∀ q ∈ Ioo (c - w - η) (c + w + η) ×ˢ Ioo (-d' - 1) b₁,
      min (H (q.1, -d - 1)) (H (q.1, η)) < q.2 + d' ∧
        q.2 + d' < max (H (q.1, -d - 1)) (H (q.1, η)) := by
    intro q hq
    rw [min_eq_left (hlt q.1 hq.1).le, max_eq_right (hlt q.1 hq.1).le, hlow]
    exact ⟨by linarith [hq.2.1], lt_trans (by linarith [hq.2.2, hthin' q.1 hq.1])
      (hsm q.1 hq.1 (mem_Iic.2 he0.le) (mem_Iic.2 le_rfl) he0)⟩
  have hmem : ∀ q ∈ Ioo (c - w - η) (c + w + η) ×ˢ Ioo (-d' - 1) b₁,
      φ₀ q ∈ Ioo (-d - 1) η ∧ H (q.1, φ₀ q) = q.2 + d' := fun q hq => by
    rw [hφ₀]
    exact hξ2 q.1 hq.1 _ (hdom q hq).1 (hdom q hq).2
  have hlte : ∀ q ∈ Ioo (c - w - η) (c + w + η) ×ˢ Ioo (-d' - 1) b₁, φ₀ q < e := by
    intro q hq
    by_contra hcon
    have h1 := (hsm q.1 hq.1).monotoneOn (mem_Iic.2 he0.le)
      (mem_Iic.2 (hmem q hq).1.2.le) (not_lt.1 hcon)
    have h2 : H (q.1, e) ≤ H (q.1, φ₀ q) := h1
    rw [(hmem q hq).2] at h2
    linarith [hq.2.2, hthin' q.1 hq.1]
  have hsmooth : ContDiffOn ℝ ∞ φ₀ (Ioo (c - w - η) (c + w + η) ×ˢ Ioo (-d' - 1) b₁) := by
    rw [hφ₀]
    exact hξ3.comp (contDiff_fst.prodMk (contDiff_snd.add contDiff_const)).contDiffOn
      fun q hq => ⟨hq.1, (hdom q hq).1, (hdom q hq).2⟩
  have hfootφ : ∀ q ∈ Ioo (c - w - η) (c + w + η) ×ˢ Ioo (-d' - 1) b₁, q.2 + d' < μ →
      φ₀ q = q.2 + d' - d := by
    intro q hq hq2
    have h1 : q.2 + d' = H (q.1, q.2 + d' - d) := by
      rw [hfoot (q.1, q.2 + d' - d) (by simp only; linarith)]
      ring
    have h2 := hξ1 q.1 hq.1 (q.2 + d' - d) ⟨by linarith [hq.2.1], by linarith⟩
    rw [← h1] at h2
    rw [hφ₀]
    exact h2
  -- the derivative of the change of parameter along the columns
  have hderivφ : ∀ x ∈ Ioo (c - w - η) (c + w + η), ∀ t ∈ Ioo (-d' - 1) b₁,
      ∃ D, 0 < D ∧ HasDerivAt (fun t' => φ₀ (x, t')) D t := by
    intro x hx t ht
    have hq : (x, t) ∈ Ioo (c - w - η) (c + w + η) ×ˢ Ioo (-d' - 1) b₁ := ⟨hx, ht⟩
    have h₁ : HasFDerivAt φ₀ (fderiv ℝ φ₀ (x, t)) (x, t) :=
      ((hsmooth.contDiffAt (hOo.mem_nhds hq)).differentiableAt (by simp)).hasFDerivAt
    have h₂ : HasDerivAt (fun y : ℝ => (x, y)) ((0 : ℝ), (1 : ℝ)) t :=
      (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
    have h₃ : HasDerivAt (fun t' => φ₀ (x, t')) (fderiv ℝ φ₀ (x, t) (0, 1)) t :=
      h₁.comp_hasDerivAt t h₂
    refine ⟨_, ?_, h₃⟩
    -- differentiate `H (x, φ₀ (x, t')) = t' + d'`
    have h₄ : HasDerivAt (fun t' => H (x, φ₀ (x, t')))
        (fderiv ℝ H (x, φ₀ (x, t)) (0, 1) * fderiv ℝ φ₀ (x, t) (0, 1)) t :=
      HasDerivAt.comp t (h₂ := fun y => H (x, y)) (h := fun t' => φ₀ (x, t'))
        (hderiv x (φ₀ (x, t))) h₃
    have h₅ : (fun t' => H (x, φ₀ (x, t'))) =ᶠ[𝓝 t] fun t' => t' + d' := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with t' ht'
      exact (hmem (x, t') ⟨hx, ht'⟩).2
    have h₆ := (h₄.congr_of_eventuallyEq h₅.symm).unique ((hasDerivAt_id t).add_const d')
    have h₈ : 0 < fderiv ℝ H (x, φ₀ (x, t)) (0, 1) := hpos x hx _ (hmem (x, t) hq).1.2
    have h₇ : 0 < fderiv ℝ H (x, φ₀ (x, t)) (0, 1) * fderiv ℝ φ₀ (x, t) (0, 1) := by
      rw [h₆]
      exact one_pos
    exact (mul_pos_iff_of_pos_left h₈).1 h₇
  have hκmem : ∀ x, c + κ₀ (x - c) ∈ Ioo (c - w - η) (c + w + η) := fun x => by
    have := abs_lt.1 (hκb (x - c))
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  obtain ⟨bm, hbm⟩ : ∃ bm : ℝ, bm = (b₀ + b₁) / 2 := ⟨_, rfl⟩
  have hb0m : b₀ < bm := by rw [hbm]; linarith
  have hbm1 : bm < b₁ := by rw [hbm]; linarith
  obtain ⟨χ, hχ⟩ : ∃ χ : ℝ → ℝ, χ = SmoothReparam.step b₀ bm := ⟨_, rfl⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ → ℝ, ρ = SmoothReparam.step (-d' - 3 / 4) (-d' - 1 / 2) := ⟨_, rfl⟩
  have hχs : ContDiff ℝ ∞ χ := by rw [hχ]; exact SmoothReparam.contDiff_step _ _
  have hρs : ContDiff ℝ ∞ ρ := by rw [hρ]; exact SmoothReparam.contDiff_step _ _
  have hχ0 : ∀ t, t ≤ b₀ → χ t = 0 := fun t ht => by
    rw [hχ]; exact SmoothReparam.step_of_le hb0m ht
  have hχ1 : ∀ t, bm ≤ t → χ t = 1 := fun t ht => by
    rw [hχ]; exact SmoothReparam.step_of_ge hb0m ht
  have hρ0 : ∀ t, t ≤ -d' - 3 / 4 → ρ t = 0 := fun t ht => by
    rw [hρ]; exact SmoothReparam.step_of_le (by linarith) ht
  have hρ1 : ∀ t, -d' - 1 / 2 ≤ t → ρ t = 1 := fun t ht => by
    rw [hρ]; exact SmoothReparam.step_of_ge (by linarith) ht
  -- the change of parameter
  have hSO : (univ : Set ℝ) ×ˢ Icc (-d' - 3 / 4) bm ⊆ (univ : Set ℝ) ×ˢ Ioo (-d' - 1) b₁ := by
    rintro q ⟨-, h3, h4⟩
    exact ⟨mem_univ _, by linarith, by linarith⟩
  have hβ0 : ∀ q : ℝ × ℝ, q ∉ (univ : Set ℝ) ×ˢ Icc (-d' - 3 / 4) bm →
      ρ q.2 * (1 - χ q.2) = 0 := by
    intro q hq
    rcases lt_or_ge q.2 (-d' - 3 / 4) with h | h
    · rw [hρ0 q.2 h.le]
      ring
    · have h' : bm ≤ q.2 := by
        by_contra hcon
        exact hq ⟨mem_univ _, h, (not_le.1 hcon).le⟩
      rw [hχ1 q.2 h']
      ring
  have hκq : ContDiff ℝ ∞ fun q : ℝ × ℝ => (c + κ₀ (q.1 - c), q.2) :=
    (contDiff_const.add (hκs.comp (contDiff_fst.sub contDiff_const))).prodMk contDiff_snd
  have hΦ₁ : ContDiff ℝ ∞ fun q : ℝ × ℝ =>
      ρ q.2 * (1 - χ q.2) * (φ₀ (c + κ₀ (q.1 - c), q.2) - (q.2 + d' - d)) :=
    contDiff_mul_of_eq_zero (isOpen_univ.prod isOpen_Ioo) (isClosed_univ.prod isClosed_Icc) hSO
      ((hρs.comp contDiff_snd).mul (contDiff_const.sub (hχs.comp contDiff_snd))) hβ0
      ((hsmooth.comp hκq.contDiffOn fun q hq => ⟨hκmem q.1, hq.2⟩).sub
        ((contDiff_snd.add contDiff_const).sub contDiff_const).contDiffOn)
  obtain ⟨φ, hφ⟩ : ∃ φ : ℝ × ℝ → ℝ, φ = fun q =>
      (1 - χ q.2) * (q.2 + d' - d) +
        ρ q.2 * (1 - χ q.2) * (φ₀ (c + κ₀ (q.1 - c), q.2) - (q.2 + d' - d)) +
          χ q.2 * θ q.2 := ⟨_, rfl⟩
  have hφs : ContDiff ℝ ∞ φ := by
    rw [hφ]
    exact (((contDiff_const.sub (hχs.comp contDiff_snd)).mul
      ((contDiff_snd.add contDiff_const).sub contDiff_const)).add hΦ₁).add
        ((hχs.comp contDiff_snd).mul (hθs.comp contDiff_snd))
  have hφapply : ∀ q : ℝ × ℝ, φ q = (1 - χ q.2) * (q.2 + d' - d) +
      ρ q.2 * (1 - χ q.2) * (φ₀ (c + κ₀ (q.1 - c), q.2) - (q.2 + d' - d)) + χ q.2 * θ q.2 :=
    fun q => by rw [hφ]
  -- the change of parameter near the lower edge
  have hlowφ : ∀ q : ℝ × ℝ, q.2 + d' < μ → q.2 ≤ b₀ → φ q = q.2 + d' - d := by
    intro q hq hq0
    rw [hφapply, hχ0 q.2 hq0]
    rcases le_or_gt q.2 (-d' - 3 / 4) with h | h
    · rw [hρ0 q.2 h]
      ring
    · rw [hfootφ (c + κ₀ (q.1 - c), q.2) ⟨hκmem q.1, by simp only; linarith,
        by simp only; linarith⟩ hq]
      ring
  refine ⟨φ, hφs, fun q hq => ?_, hlowφ, fun q => ?_, fun q hq hq0 => ?_, fun q hq => ?_,
    fun q hq hq1 => ?_⟩
  · -- the identity from the row `b₂` on
    rw [hφapply, hχ1 q.2 (by linarith), hθ2 q.2 hq]
    ring
  · -- the columns increase
    have hx := hκmem q.1
    have hfd : fderiv ℝ φ q (0, 1) = deriv (fun t => φ (q.1, t)) q.2 :=
      (ParametricMorse.deriv_eq_fderiv_apply hφs q.1 q.2).symm
    rw [hfd]
    rcases lt_or_ge q.2 (-d' - 1 / 4) with hlow | hlow
    · have he : (fun t => φ (q.1, t)) =ᶠ[𝓝 q.2] fun t => t + (d' - d) := by
        filter_upwards [isOpen_Iio.mem_nhds (show q.2 ∈ Iio (-d' - 1 / 4) from hlow)] with t ht
        have ht' : t < -d' - 1 / 4 := ht
        rw [hlowφ (q.1, t) (by simp only; linarith) (by simp only; linarith)]
        ring
      have hd1 : HasDerivAt (fun t : ℝ => t + (d' - d)) 1 q.2 :=
        (hasDerivAt_id q.2).add_const (d' - d)
      rw [he.deriv_eq, hd1.deriv]
      exact one_pos
    rcases lt_or_ge q.2 b₁ with hlt1 | hge1
    · have hq2' : q.2 ∈ Ioo (-d' - 1) b₁ := ⟨by linarith, hlt1⟩
      obtain ⟨D, hD, hDd⟩ := hderivφ _ hx q.2 hq2'
      have he : (fun t => φ (q.1, t)) =ᶠ[𝓝 q.2]
          fun t => (1 - χ t) * φ₀ (c + κ₀ (q.1 - c), t) + χ t * θ t := by
        filter_upwards [isOpen_Ioi.mem_nhds (show q.2 ∈ Ioi (-d' - 1 / 2) by
          simp only [mem_Ioi]; linarith)] with t ht
        rw [hφapply]
        simp only
        rw [hρ1 t (le_of_lt ht)]
        ring
      have hχd : HasDerivAt χ (deriv χ q.2) q.2 := by
        rw [hχ]; exact SmoothReparam.hasDerivAt_step _ _ _
      have hθd' : HasDerivAt θ (deriv θ q.2) q.2 :=
        (hθs.differentiable (by simp)).differentiableAt.hasDerivAt
      have hd' : HasDerivAt (fun t => (1 - χ t) * φ₀ (c + κ₀ (q.1 - c), t) + χ t * θ t)
          ((0 - deriv χ q.2) * φ₀ (c + κ₀ (q.1 - c), q.2) + (1 - χ q.2) * D +
            (deriv χ q.2 * θ q.2 + χ q.2 * deriv θ q.2)) q.2 :=
        (((hasDerivAt_const q.2 (1 : ℝ)).sub hχd).mul hDd).add (hχd.mul hθd')
      rw [he.deriv_eq, hd'.deriv]
      have p0 : 0 ≤ χ q.2 := by rw [hχ]; exact SmoothReparam.step_nonneg _ _ _
      have p1 : χ q.2 ≤ 1 := by rw [hχ]; exact SmoothReparam.step_le_one _ _ _
      have p2 : 0 ≤ deriv χ q.2 := by rw [hχ]; exact SmoothReparam.deriv_step_nonneg hb0m _
      have p3 := hθd q.2
      have p4 : 0 ≤ deriv χ q.2 * (θ q.2 - φ₀ (c + κ₀ (q.1 - c), q.2)) := by
        rcases le_or_gt q.2 b₀ with h | h
        · have : deriv χ q.2 = 0 := by rw [hχ]; exact SmoothReparam.deriv_step_of_le hb0m h
          rw [this, zero_mul]
        · refine mul_nonneg p2 ?_
          have := hlte (c + κ₀ (q.1 - c), q.2) ⟨hx, hq2'⟩
          rw [hθ1 q.2 hlt1.le]
          linarith
      rcases le_or_gt (χ q.2) (1 / 2) with hhalf | hhalf
      · have r1 : 0 < (1 - χ q.2) * D := mul_pos (by linarith) hD
        have r2 : 0 ≤ χ q.2 * deriv θ q.2 := mul_nonneg p0 p3.le
        nlinarith
      · have r1 : 0 ≤ (1 - χ q.2) * D := mul_nonneg (by linarith) hD.le
        have r2 : 0 < χ q.2 * deriv θ q.2 := mul_pos (by linarith) p3
        nlinarith
    · have he : (fun t => φ (q.1, t)) =ᶠ[𝓝 q.2] θ := by
        filter_upwards [isOpen_Ioi.mem_nhds (show q.2 ∈ Ioi bm by
          simp only [mem_Ioi]; linarith)] with t ht
        rw [hφapply]
        simp only
        rw [hχ1 t (le_of_lt ht)]
        ring
      rw [he.deriv_eq]
      exact hθd q.2
  · -- the band is level
    have hκ : c + κ₀ (q.1 - c) = q.1 := by
      rw [hκid (q.1 - c) (by linarith)]
      ring
    have hx : q.1 ∈ Ioo (c - w - η) (c + w + η) := by
      rw [abs_lt] at hq
      exact ⟨by linarith [hq.1], by linarith [hq.2]⟩
    rcases lt_or_ge (q.2 + d') μ with h | h
    · rw [hlowφ q h hq0, hfoot (q.1, q.2 + d' - d) (by simp only; linarith)]
      ring
    · have hqO : q ∈ Ioo (c - w - η) (c + w + η) ×ˢ Ioo (-d' - 1) b₁ :=
        ⟨hx, by linarith, by linarith⟩
      have e2 : φ q = φ₀ q := by
        rw [hφapply, hχ0 q.2 hq0, hρ1 q.2 (by linarith), hκ]
        ring
      rw [e2]
      exact (hmem q hqO).2
  · -- from the row `(b₀ + b₁) / 2` on
    rw [hφapply, hχ1 q.2 (by rw [hbm]; exact hq)]
    ring
  · -- between the rows `-d' - 1 / 2` and `b₁`
    have hqO : (c + κ₀ (q.1 - c), q.2) ∈ Ioo (c - w - η) (c + w + η) ×ˢ Ioo (-d' - 1) b₁ :=
      ⟨hκmem q.1, by simp only; linarith, hq1⟩
    refine ⟨φ₀ (c + κ₀ (q.1 - c), q.2), (hmem _ hqO).1.2, (hmem _ hqO).2, ?_⟩
    rw [hφapply, hρ1 q.2 hq, ← hbm, ← hχ]
    ring

/-- **Levelling the columns of two bands that agree near the top.** Let the smooth functions
`H` and `H'` of the plane increase along the columns of the bands `[c - w, c + w] × [-d, 0]`
and `[c - w, c + w] × [-d₁, 0]` and be `(x, t) ↦ t + d` and `(x, t) ↦ t + d₁` below the rows
`μ - d` and `μ - d₁`, and let them agree from the row `-m₀` on. Let the row `e` of the band lie
above the height `b₁ + d'` and the row `-m₀` below the height `r + d'`, where
`-m₀ ≤ r ≤ b₀ < b₁ < e`, `e - b₀ < b₂ - b₁`, `b₂ ≤ 0` and `-d' ≤ b₀`. Then there are smooth
functions `φ` and `φ'` of the plane that increase along every column, are `(x, t) ↦ t` from the
row `b₂` on and `(x, t) ↦ t + d' - d` and `(x, t) ↦ t + d' - d₁` on the rows below both
`μ - d'` and `b₀`, and level the two bands below the row `b₀`, also on a slightly wider band:
there `H (x, φ (x, t)) = t + d'` and `H' (x, φ' (x, t)) = t + d'`. From the row `r` on they
agree and take values above `-m₀`. -/
theorem exists_height_reparam₂ {H H' : ℝ × ℝ → ℝ} (hH : ContDiff ℝ ∞ H)
    (hH' : ContDiff ℝ ∞ H') {c w d d₁ d' μ b₀ b₁ e b₂ r m₀ : ℝ} (hw : 0 ≤ w) (hd : 0 < d)
    (hd₁ : 0 < d₁) (hμ : 0 < μ) (hμd : μ ≤ d) (hμd₁ : μ ≤ d₁) (hd' : -d' ≤ b₀) (h01 : b₀ < b₁)
    (h1e : b₁ < e) (hgap : e - b₀ < b₂ - b₁) (h2 : b₂ ≤ 0)
    (hmono : ∀ q ∈ Icc (c - w) (c + w) ×ˢ Icc (-d) 0, 0 < fderiv ℝ H q (0, 1))
    (hmono' : ∀ q ∈ Icc (c - w) (c + w) ×ˢ Icc (-d₁) 0, 0 < fderiv ℝ H' q (0, 1))
    (hfoot : ∀ q : ℝ × ℝ, q.2 < μ - d → H q = q.2 + d)
    (hfoot' : ∀ q : ℝ × ℝ, q.2 < μ - d₁ → H' q = q.2 + d₁)
    (hthin : ∀ x ∈ Icc (c - w) (c + w), b₁ + d' < H (x, e))
    (hagree : ∀ q : ℝ × ℝ, -m₀ ≤ q.2 → H' q = H q) (hr : -d' - 1 / 2 ≤ r) (hrb : r ≤ b₀)
    (hm₀ : -m₀ ≤ r) (hlow : ∀ x ∈ Icc (c - w) (c + w), H (x, -m₀) < r + d') :
    ∃ φ φ' : ℝ × ℝ → ℝ,
      (ContDiff ℝ ∞ φ ∧ (∀ q : ℝ × ℝ, b₂ ≤ q.2 → φ q = q.2) ∧
        (∀ q : ℝ × ℝ, q.2 + d' < μ → q.2 ≤ b₀ → φ q = q.2 + d' - d) ∧
        ∀ q : ℝ × ℝ, 0 < fderiv ℝ φ q (0, 1)) ∧
      (ContDiff ℝ ∞ φ' ∧ (∀ q : ℝ × ℝ, b₂ ≤ q.2 → φ' q = q.2) ∧
        (∀ q : ℝ × ℝ, q.2 + d' < μ → q.2 ≤ b₀ → φ' q = q.2 + d' - d₁) ∧
        ∀ q : ℝ × ℝ, 0 < fderiv ℝ φ' q (0, 1)) ∧
      (∃ η > 0, ∀ q : ℝ × ℝ, |q.1 - c| < w + η → q.2 ≤ b₀ →
        H (q.1, φ q) = q.2 + d' ∧ H' (q.1, φ' q) = q.2 + d') ∧
      ∀ q : ℝ × ℝ, r ≤ q.2 → φ' q = φ q ∧ -m₀ < φ q := by
  -- a wider band for both functions
  have hPo : IsOpen {x : ℝ | b₁ + d' < H (x, e) ∧ H (x, -m₀) < r + d'} :=
    (isOpen_lt continuous_const (hH.continuous.comp (continuous_id.prodMk continuous_const))).inter
      (isOpen_lt (hH.continuous.comp (continuous_id.prodMk continuous_const)) continuous_const)
  have hPw : Icc (c - w) (c + w) ⊆ {x : ℝ | b₁ + d' < H (x, e) ∧ H (x, -m₀) < r + d'} :=
    fun x hx => ⟨hthin x hx, hlow x hx⟩
  obtain ⟨η₁, hη₁, hw₁⟩ := exists_width hH hw hd hμ hPo hmono hfoot hPw
  obtain ⟨η₂, hη₂, hw₂⟩ := exists_width hH' hw hd₁ hμ hPo hmono' hfoot' hPw
  obtain ⟨η, hηdef⟩ : ∃ η : ℝ, η = min η₁ η₂ := ⟨_, rfl⟩
  have hη : 0 < η := by
    rw [hηdef]
    exact lt_min hη₁ hη₂
  obtain ⟨hpos, hP⟩ := hw₁ η hη (by rw [hηdef]; exact min_le_left _ _)
  obtain ⟨hpos', -⟩ := hw₂ η hη (by rw [hηdef]; exact min_le_right _ _)
  have hb1 : b₁ < b₂ := by linarith
  have hthinH : ∀ x ∈ Ioo (c - w - η) (c + w + η), b₁ + d' < H (x, e) := fun x hx => (hP hx).1
  have hthinH' : ∀ x ∈ Ioo (c - w - η) (c + w + η), b₁ + d' < H' (x, e) := fun x hx => by
    rw [hagree (x, e) (by simp only; linarith)]
    exact (hP hx).1
  -- the cutoffs
  obtain ⟨θ, hθs, hθd, hθ1, hθ2⟩ := SmoothReparam.exists_contDiff_deriv_pos_eq_affine
    (a := b₁) (b := b₂) (α₀ := 1) (β₀ := e - b₀) (α₁ := 1) (β₁ := 0) hb1 one_pos one_pos
    (by linarith)
  obtain ⟨κ₀, hκs, -, hκid, hκb⟩ := SmoothReparam.exists_clamp (a := w + η / 2) (b := w + η)
    (by linarith) (by linarith)
  obtain ⟨φ, hφs, hφtop, hφlow, hφpos, hφH, hφθ, hφmid⟩ := exists_height_reparam_of_cutoffs hH
    hd hμ hμd hd' h01 h1e hgap h2 hη hpos hfoot hthinH hθs hθd hθ1 hθ2 hκs hκid hκb
  obtain ⟨φ', hφ's, hφ'top, hφ'low, hφ'pos, hφ'H, hφ'θ, hφ'mid⟩ :=
    exists_height_reparam_of_cutoffs hH' hd₁ hμ hμd₁ hd' h01 h1e hgap h2 hη hpos' hfoot'
      hthinH' hθs hθd hθ1 hθ2 hκs hκid hκb
  refine ⟨φ, φ', ⟨hφs, hφtop, hφlow, hφpos⟩, ⟨hφ's, hφ'top, hφ'low, hφ'pos⟩,
    ⟨η / 2, half_pos hη, fun q hq hq0 => ⟨hφH q hq hq0, hφ'H q hq hq0⟩⟩, fun q hq => ?_⟩
  rcases le_or_gt ((b₀ + b₁) / 2) q.2 with hge | hlt
  · rw [hφθ q hge, hφ'θ q hge]
    refine ⟨rfl, ?_⟩
    have h1 : θ ((b₀ + b₁) / 2) ≤ θ q.2 := (strictMono_of_deriv_pos hθd).monotone hge
    rw [hθ1 ((b₀ + b₁) / 2) (by linarith)] at h1
    linarith
  · have hq1 : q.2 < b₁ := by linarith
    obtain ⟨s, hsη, hsH, hs⟩ := hφmid q (by linarith) hq1
    obtain ⟨s', hs'η, hs'H, hs'⟩ := hφ'mid q (by linarith) hq1
    have hx : c + κ₀ (q.1 - c) ∈ Ioo (c - w - η) (c + w + η) := by
      have := abs_lt.1 (hκb (q.1 - c))
      exact ⟨by linarith [this.1], by linarith [this.2]⟩
    have hsm := strictMonoOn_column hH (hpos _ hx)
    have hsm' := strictMonoOn_column hH' (hpos' _ hx)
    have hm₀η : -m₀ < η := by linarith
    have hsm₀ : -m₀ < s := by
      by_contra hcon
      have h1 : H (c + κ₀ (q.1 - c), s) ≤ H (c + κ₀ (q.1 - c), -m₀) :=
        hsm.monotoneOn (mem_Iic.2 hsη.le) (mem_Iic.2 hm₀η.le) (not_lt.1 hcon)
      rw [hsH] at h1
      linarith [(hP hx).2]
    have hss' : s' = s := by
      refine hsm'.injOn (mem_Iic.2 hs'η.le) (mem_Iic.2 hsη.le) ?_
      show H' (c + κ₀ (q.1 - c), s') = H' (c + κ₀ (q.1 - c), s)
      rw [hs'H, hagree (c + κ₀ (q.1 - c), s) hsm₀.le, hsH]
    rw [hs', hs, hss']
    refine ⟨rfl, ?_⟩
    have p0 := SmoothReparam.step_nonneg b₀ ((b₀ + b₁) / 2) q.2
    have p1 := SmoothReparam.step_le_one b₀ ((b₀ + b₁) / 2) q.2
    have hθq : -m₀ < θ q.2 := by
      rw [hθ1 q.2 hq1.le]
      linarith
    rcases le_or_gt (SmoothReparam.step b₀ ((b₀ + b₁) / 2) q.2) (1 / 2) with hhalf | hhalf
    · have r1 : 0 < (1 - SmoothReparam.step b₀ ((b₀ + b₁) / 2) q.2) * (s + m₀) :=
        mul_pos (by linarith) (by linarith)
      have r2 : 0 ≤ SmoothReparam.step b₀ ((b₀ + b₁) / 2) q.2 * (θ q.2 + m₀) :=
        mul_nonneg p0 (by linarith)
      nlinarith
    · have r1 : 0 ≤ (1 - SmoothReparam.step b₀ ((b₀ + b₁) / 2) q.2) * (s + m₀) :=
        mul_nonneg (by linarith) (by linarith)
      have r2 : 0 < SmoothReparam.step b₀ ((b₀ + b₁) / 2) q.2 * (θ q.2 + m₀) :=
        mul_pos (by linarith) (by linarith)
      nlinarith

/-- **A narrow band is thin.** If the smooth function `H` of the plane increases along the
column `c` between the rows `-d` and `0`, and `-d ≤ b₁ < e ≤ 0`, then on all columns close to
`c` the row `e` lies above the height of the column `c` at the row `b₁`. -/
theorem exists_thin {H : ℝ × ℝ → ℝ} (hH : ContDiff ℝ ∞ H) {c d b₁ e : ℝ} (hb : -d ≤ b₁)
    (h1e : b₁ < e) (he : e ≤ 0) (hmono : ∀ t ∈ Icc (-d) 0, 0 < fderiv ℝ H (c, t) (0, 1)) :
    ∃ ε > 0, ∀ x, |x - c| ≤ ε → H (c, b₁) < H (x, e) := by
  have hsm : StrictMonoOn (fun t => H (c, t)) (Icc (-d) 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (hH.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn fun t ht => ?_
    rw [ParametricMorse.deriv_eq_fderiv_apply hH c t]
    exact hmono t (interior_subset ht)
  have h0 : H (c, b₁) < H (c, e) := hsm ⟨hb, by linarith⟩ ⟨by linarith, he⟩ h1e
  have hopen : IsOpen {x : ℝ | H (c, b₁) < H (x, e)} :=
    isOpen_lt continuous_const (hH.continuous.comp (continuous_id.prodMk continuous_const))
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen c h0
  refine ⟨ε / 2, half_pos hε, fun x hx => hball ?_⟩
  rw [Metric.mem_ball, Real.dist_eq]
  linarith

/-- **From the identity to a change of parameter along the columns.** Let `φ` be a smooth
function of the plane that increases along every column, is `(x, t) ↦ t` from the row `b₂` on
and `(x, t) ↦ t + δ` below the row `t₀`. Then there is a smooth family `Ξ (s, ·)` of such
functions, with the translation `smoothTransition s * δ` near the lower edge, which is the
family of the identities for `s ≤ 0` and the constant family `φ` for `1 ≤ s`: the function
`Ξ (s, ·)` is `φ` after the inverse, along the columns, of the mean of `φ` and the identity with
the weights `1 - smoothTransition s` and `smoothTransition s`. -/
theorem exists_reparam_family {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hpos : ∀ q : ℝ × ℝ, 0 < fderiv ℝ φ q (0, 1)) {b₂ t₀ δ : ℝ}
    (htop : ∀ q : ℝ × ℝ, b₂ ≤ q.2 → φ q = q.2) (hbot : ∀ q : ℝ × ℝ, q.2 < t₀ → φ q = q.2 + δ) :
    ∃ Ξ : ℝ × (ℝ × ℝ) → ℝ, ContDiff ℝ ∞ Ξ ∧
      (∀ (s : ℝ) (q : ℝ × ℝ), 0 < fderiv ℝ (fun q => Ξ (s, q)) q (0, 1)) ∧
      (∀ (s : ℝ) (q : ℝ × ℝ), b₂ ≤ q.2 → Ξ (s, q) = q.2) ∧
      (∀ (s : ℝ) (q : ℝ × ℝ), q.2 < t₀ + (1 - Real.smoothTransition s) * δ →
        Ξ (s, q) = q.2 + Real.smoothTransition s * δ) ∧
      (∀ s : ℝ, s ≤ 0 → ∀ q : ℝ × ℝ, Ξ (s, q) = q.2) ∧
      ∀ s : ℝ, 1 ≤ s → ∀ q : ℝ × ℝ, Ξ (s, q) = φ q := by
  have hς0 : ∀ s, 0 ≤ Real.smoothTransition s := Real.smoothTransition.nonneg
  have hς1 : ∀ s, Real.smoothTransition s ≤ 1 := Real.smoothTransition.le_one
  have hderivφ : ∀ x y, HasDerivAt (fun y' => φ (x, y')) (fderiv ℝ φ (x, y) (0, 1)) y := by
    intro x y
    have h₁ : HasFDerivAt φ (fderiv ℝ φ (x, y)) (x, y) :=
      (hφ.differentiable (by simp)).differentiableAt.hasFDerivAt
    have h₂ : HasDerivAt (fun y' : ℝ => (x, y')) ((0 : ℝ), (1 : ℝ)) y :=
      (hasDerivAt_const y x).prodMk (hasDerivAt_id y)
    exact h₁.comp_hasDerivAt y h₂
  -- the mean of `φ` and the identity, minus the value to be taken
  obtain ⟨F, hF⟩ : ∃ F : (ℝ × (ℝ × ℝ)) × ℝ → ℝ, F = fun z =>
      (1 - Real.smoothTransition z.1.1) * φ (z.1.2.1, z.2) + Real.smoothTransition z.1.1 * z.2 -
        z.1.2.2 := ⟨_, rfl⟩
  have hFs : ContDiff ℝ ∞ F := by
    rw [hF]
    have h1 : ContDiff ℝ ∞ fun z : (ℝ × (ℝ × ℝ)) × ℝ => Real.smoothTransition z.1.1 :=
      Real.smoothTransition.contDiff.comp (contDiff_fst.comp contDiff_fst)
    have h2 : ContDiff ℝ ∞ fun z : (ℝ × (ℝ × ℝ)) × ℝ => φ (z.1.2.1, z.2) :=
      hφ.comp (((contDiff_fst.comp contDiff_snd).comp contDiff_fst).prodMk contDiff_snd)
    exact (((contDiff_const.sub h1).mul h2).add (h1.mul contDiff_snd)).sub
      ((contDiff_snd.comp contDiff_snd).comp contDiff_fst)
  have hFapply : ∀ (p : ℝ × (ℝ × ℝ)) (y : ℝ), F (p, y) =
      (1 - Real.smoothTransition p.1) * φ (p.2.1, y) + Real.smoothTransition p.1 * y - p.2.2 :=
    fun p y => by rw [hF]
  have hFd : ∀ (p : ℝ × (ℝ × ℝ)) (y : ℝ), HasDerivAt (fun y' => F (p, y'))
      ((1 - Real.smoothTransition p.1) * fderiv ℝ φ (p.2.1, y) (0, 1) +
        Real.smoothTransition p.1) y := by
    intro p y
    have e : (fun y' => F (p, y')) = fun y' =>
        (1 - Real.smoothTransition p.1) * φ (p.2.1, y') + Real.smoothTransition p.1 * y' -
          p.2.2 := funext (hFapply p)
    rw [e]
    have h1 := ((hderivφ p.2.1 y).const_mul (1 - Real.smoothTransition p.1)).add
      ((hasDerivAt_id y).const_mul (Real.smoothTransition p.1))
    simpa using h1.sub_const p.2.2
  have hFpos : ∀ (p : ℝ × (ℝ × ℝ)) (y : ℝ),
      0 < (1 - Real.smoothTransition p.1) * fderiv ℝ φ (p.2.1, y) (0, 1) +
        Real.smoothTransition p.1 := by
    intro p y
    have h1 := hpos (p.2.1, y)
    rcases le_or_gt (Real.smoothTransition p.1) (1 / 2) with h | h
    · have := mul_pos (show 0 < 1 - Real.smoothTransition p.1 by linarith) h1
      linarith [hς0 p.1]
    · have := mul_nonneg (show 0 ≤ 1 - Real.smoothTransition p.1 by linarith [hς1 p.1]) h1.le
      linarith
  have hFmono : ∀ p : ℝ × (ℝ × ℝ), StrictMono fun y => F (p, y) := fun p =>
    strictMono_of_deriv_pos fun y => by
      rw [(hFd p y).deriv]
      exact hFpos p y
  have hFcont : ∀ p : ℝ × (ℝ × ℝ), Continuous fun y => F (p, y) := fun p =>
    hFs.continuous.comp (continuous_const.prodMk continuous_id)
  -- the root
  have hroot : ∀ p : ℝ × (ℝ × ℝ), ∃ y, F (p, y) = 0 := by
    intro p
    obtain ⟨y₀, hy₀⟩ : ∃ y₀, F (p, y₀) ≤ 0 := by
      refine ⟨min (t₀ - 1) (p.2.2 - (1 - Real.smoothTransition p.1) * δ), ?_⟩
      rw [hFapply, hbot (p.2.1, _) (by
        simp only
        linarith [min_le_left (t₀ - 1) (p.2.2 - (1 - Real.smoothTransition p.1) * δ)])]
      have := min_le_right (t₀ - 1) (p.2.2 - (1 - Real.smoothTransition p.1) * δ)
      nlinarith
    obtain ⟨y₁, hy₁⟩ : ∃ y₁, 0 ≤ F (p, y₁) := by
      refine ⟨max b₂ p.2.2, ?_⟩
      rw [hFapply, htop (p.2.1, _) (le_max_left _ _)]
      have := le_max_right b₂ p.2.2
      nlinarith
    have hle : y₀ ≤ y₁ := by
      by_contra hcon
      have : F (p, y₁) < F (p, y₀) := hFmono p (not_le.1 hcon)
      linarith
    obtain ⟨y, -, hy⟩ := intermediate_value_Icc hle (hFcont p).continuousOn
      (show (0 : ℝ) ∈ Icc (F (p, y₀)) (F (p, y₁)) from ⟨hy₀, hy₁⟩)
    exact ⟨y, hy⟩
  choose τ hτ using hroot
  have huniq : ∀ (p : ℝ × (ℝ × ℝ)) (y : ℝ), F (p, y) = 0 → y = τ p := fun p y hy =>
    (hFmono p).injective (show F (p, y) = F (p, τ p) by rw [hy, hτ p])
  have hτs : ContDiff ℝ ∞ τ := by
    rw [contDiff_iff_contDiffAt]
    intro p
    refine contDiffAt_of_eventually_root (f := F) (by simp) hFs.contDiffAt ?_ (hτ p)
      (Filter.Eventually.of_forall fun z hz => huniq z.1 z.2 hz)
    rw [← ParametricMorse.deriv_eq_fderiv_apply hFs p (τ p), (hFd p (τ p)).deriv]
    exact (hFpos p (τ p)).ne'
  obtain ⟨Ξ, hΞ⟩ : ∃ Ξ : ℝ × (ℝ × ℝ) → ℝ, Ξ = fun p => φ (p.2.1, τ p) := ⟨_, rfl⟩
  have hΞs : ContDiff ℝ ∞ Ξ := by
    rw [hΞ]
    exact hφ.comp ((contDiff_fst.comp contDiff_snd).prodMk hτs)
  have hΞapply : ∀ p : ℝ × (ℝ × ℝ), Ξ p = φ (p.2.1, τ p) := fun p => by rw [hΞ]
  refine ⟨Ξ, hΞs, fun s q => ?_, fun s q hq => ?_, fun s q hq => ?_, fun s hs q => ?_,
    fun s hs q => ?_⟩
  · -- the columns increase
    have hsm : ContDiff ℝ ∞ fun q : ℝ × ℝ => Ξ (s, q) :=
      hΞs.comp (contDiff_const.prodMk contDiff_id)
    rw [← ParametricMorse.deriv_eq_fderiv_apply hsm q.1 q.2]
    have hτd : HasDerivAt (fun t => τ (s, (q.1, t))) (deriv (fun t => τ (s, (q.1, t))) q.2) q.2 :=
      ((hτs.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))).differentiable
        (by simp)).differentiableAt.hasDerivAt
    -- differentiate the equation of the root
    have h1 : HasDerivAt (fun t => (1 - Real.smoothTransition s) * φ (q.1, τ (s, (q.1, t))) +
        Real.smoothTransition s * τ (s, (q.1, t)))
        ((1 - Real.smoothTransition s) * (fderiv ℝ φ (q.1, τ (s, (q.1, q.2))) (0, 1) *
          deriv (fun t => τ (s, (q.1, t))) q.2) +
            Real.smoothTransition s * deriv (fun t => τ (s, (q.1, t))) q.2) q.2 :=
      ((HasDerivAt.comp q.2 (h₂ := fun y => φ (q.1, y)) (h := fun t => τ (s, (q.1, t)))
        (hderivφ q.1 _) hτd).const_mul _).add (hτd.const_mul _)
    have h2 : (fun t => (1 - Real.smoothTransition s) * φ (q.1, τ (s, (q.1, t))) +
        Real.smoothTransition s * τ (s, (q.1, t))) = fun t => t := by
      funext t
      have := hτ (s, (q.1, t))
      rw [hFapply] at this
      simp only at this
      linarith
    rw [h2] at h1
    have h3 := h1.unique (hasDerivAt_id q.2)
    have h4 : 0 < deriv (fun t => τ (s, (q.1, t))) q.2 := by
      have h5 := hFpos (s, (q.1, q.2)) (τ (s, (q.1, q.2)))
      simp only at h5
      have h6 : ((1 - Real.smoothTransition s) * fderiv ℝ φ (q.1, τ (s, (q.1, q.2))) (0, 1) +
          Real.smoothTransition s) * deriv (fun t => τ (s, (q.1, t))) q.2 = 1 := by
        linear_combination h3
      exact (mul_pos_iff_of_pos_left h5).1 (by rw [h6]; exact one_pos)
    have h7 : HasDerivAt (fun t => Ξ (s, (q.1, t)))
        (fderiv ℝ φ (q.1, τ (s, (q.1, q.2))) (0, 1) * deriv (fun t => τ (s, (q.1, t))) q.2)
        q.2 := by
      have e : (fun t => Ξ (s, (q.1, t))) = fun t => φ (q.1, τ (s, (q.1, t))) :=
        funext fun t => hΞapply _
      rw [e]
      exact HasDerivAt.comp q.2 (h₂ := fun y => φ (q.1, y)) (h := fun t => τ (s, (q.1, t)))
        (hderivφ q.1 _) hτd
    rw [h7.deriv]
    exact mul_pos (hpos _) h4
  · -- the identity from the row `b₂` on
    have h1 : q.2 = τ (s, q) := huniq (s, q) q.2 (by
      rw [hFapply, htop (q.1, q.2) hq]
      ring)
    rw [hΞapply, ← h1]
    exact htop _ hq
  · -- the translation near the lower edge
    have h0 : q.2 - (1 - Real.smoothTransition s) * δ < t₀ := by linarith
    have h1 : q.2 - (1 - Real.smoothTransition s) * δ = τ (s, q) := huniq (s, q) _ (by
      rw [hFapply, hbot (q.1, _) h0]
      ring)
    rw [hΞapply, ← h1, hbot (q.1, _) h0]
    ring
  · -- the identity for `s ≤ 0`
    have h1 := hτ (s, q)
    rw [hFapply, Real.smoothTransition.zero_of_nonpos hs] at h1
    rw [hΞapply]
    simp only at h1
    linarith
  · -- the function `φ` for `1 ≤ s`
    have h1 := hτ (s, q)
    rw [hFapply, Real.smoothTransition.one_of_one_le hs] at h1
    simp only at h1
    have h2 : τ (s, q) = q.2 := by linarith
    rw [hΞapply, h2]

end LevelReparam

end
