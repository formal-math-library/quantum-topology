/-
A function of Green's functions that is constant off the sheet of the pole, and near the pole.
-/
import Canon.Lemmas.BareCurves.Sheets.GreenSheets
import Canon.Lemmas.BareCurves.Sheets.Threshold
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Points that are close in a window

Two points of a window are close if Green's function is large there.

## Main definitions

* `BareCurves.Sheets.IsNear W δ ψ A A'`: two surfaces with functions that are close, off `W`.
* `BareCurves.Sheets.ratio A q p`: the threshold of Green's function, divided by Green's function.
* `BareCurves.Sheets.closeness A q p`: a smooth function of the ratio.

## Main results

* `BareCurves.Sheets.IsWindow.exists_forall_abs_ratio_sub_le`: the ratio is stable.
* `BareCurves.Sheets.mem_connectedComponentIn_of_closeness_ne_zero`: close points lie on one sheet.
-/

open BorderedRiemannSurface EuclideanHalfSpace Filter Metric Set TopologicalSpace Topology
open scoped Manifold ContDiff

noncomputable section

namespace BareCurves.Sheets

/-- The cut-off function that is `1` up to `1 / 4` and `0` from `1 / 2` on. -/
def cutoff (x : ℝ) : ℝ := Real.smoothTransition (2 - 4 * x)

theorem cutoff_eq_one {x : ℝ} (h : x ≤ 1 / 4) : cutoff x = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem cutoff_eq_zero {x : ℝ} (h : 1 / 2 ≤ x) : cutoff x = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem cutoff_nonneg (x : ℝ) : 0 ≤ cutoff x := Real.smoothTransition.nonneg _

theorem cutoff_le_one (x : ℝ) : cutoff x ≤ 1 := Real.smoothTransition.le_one _

theorem uniformContinuous_cutoff : UniformContinuous cutoff := by
  have h1 : UniformContinuous fun x : Icc (0 : ℝ) 1 => Real.smoothTransition x :=
    CompactSpace.uniformContinuous_of_continuous
      (Real.smoothTransition.continuous.comp continuous_subtype_val)
  have h2 : UniformContinuous fun x : ℝ => 2 - 4 * x :=
    uniformContinuous_const.sub (Real.uniformContinuous_const_mul (x := 4))
  have h3 := h1.comp ((LipschitzWith.projIcc (zero_le_one (α := ℝ))).uniformContinuous.comp h2)
  have h4 (x : ℝ) : Real.smoothTransition (projIcc (0 : ℝ) 1 zero_le_one (2 - 4 * x)) = cutoff x :=
    Real.smoothTransition.projIcc
  exact (funext h4 : _ = cutoff) ▸ h3

variable {S T : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [TopologicalSpace T] [ChartedSpace (EuclideanHalfSpace 2) T]

/-- The map `ψ` embeds `S` but its part `W` in `T`; there `A'` is close to `A`, and on the rest of
`T` it is close to the values of `A` on `W`. -/
structure IsNear (W : Set S) (δ : ℝ) (ψ : S → T) (A : S → ℝ) (A' : T → ℝ) : Prop where
  isPieceOff : IsPieceOff W ψ
  abs_sub_le : ∀ p ∉ W, |A' (ψ p) - A p| ≤ δ
  exists_abs_sub_le : ∀ y ∉ ψ '' Wᶜ, ∃ p ∈ W, |A' y - A p| ≤ δ

theorem IsNear.mono {W W' : Set S} {δ δ' : ℝ} {ψ : S → T} {A : S → ℝ} {A' : T → ℝ}
    (h : IsNear W δ ψ A A') (hW : W ⊆ W') (hδ : δ ≤ δ') : IsNear W' δ' ψ A A' := by
  refine ⟨h.isPieceOff.mono hW, fun p hp => (h.abs_sub_le p fun h => hp (hW h)).trans hδ,
    fun y hy => ?_⟩
  by_cases hy' : y ∈ ψ '' Wᶜ
  · obtain ⟨p, hp, rfl⟩ := hy'
    exact ⟨p, not_not.1 fun h => hy ⟨p, h, rfl⟩, (h.abs_sub_le p hp).trans hδ⟩
  · obtain ⟨p, hp, h1⟩ := h.exists_abs_sub_le y hy'
    exact ⟨p, hW hp, h1.trans hδ⟩

theorem isNear_id [BorderedRiemannSurface S] {A : S → ℝ} : IsNear ∅ 0 id A A :=
  ⟨isPieceOff_id, fun p _ => by simp, fun y hy => (hy ⟨y, notMem_empty y, rfl⟩).elim⟩

/-- Green's function of the window `A` with the pole `q`. -/
def green (A : S → ℝ) (q : S) : S → ℝ :=
  open Classical in if h : ∃ V, IsGreen A q V then h.choose else 0

/-- The threshold of Green's function, divided by Green's function. -/
def ratio (A : S → ℝ) (q p : S) : ℝ := (threshold A (green A q) + 1) * (green A q p)⁻¹

/-- A function of Green's function of the window `A` with the pole `q`: it is `1` near the pole, and
`0` where Green's function is less than twice its threshold. -/
def closeness (A : S → ℝ) (q p : S) : ℝ := cutoff (ratio A q p)

theorem closeness_nonneg {A : S → ℝ} {q p : S} : 0 ≤ closeness A q p := cutoff_nonneg _

section Green

variable [BorderedRiemannSurface S] [CompactSpace S] {A : S → ℝ} {q : S} (hA : IsWindow A)
  (hq : A q < -1)

include hA hq

theorem isGreen_green : IsGreen A q (green A q) := by
  have h := hA.exists_isGreen (hq.trans (by norm_num))
  rw [green, dif_pos h]
  exact h.choose_spec

theorem continuous_ratio : Continuous (ratio A q) :=
  continuous_const.mul ((isGreen_green hA hq).continuous_inv (hA.mem_interior (by linarith)))

theorem closeness_self : closeness A q q = 1 := by
  rw [closeness, ratio, (isGreen_green hA hq).self, inv_zero, mul_zero, cutoff_eq_one (by norm_num)]

theorem closeness_eq_zero {p : S} (hp : green A q p ≤ threshold A (green A q)) (hpq : p ≠ q) :
    closeness A q p = 0 := by
  have h1 := ((isGreen_green hA hq).off p hpq).one_le
  refine cutoff_eq_zero ?_
  rw [ratio, ← div_eq_mul_inv, le_div_iff₀ (by linarith)]
  linarith

/-- Points close to the pole lie on its sheet. -/
theorem mem_connectedComponentIn_of_closeness_ne_zero {p : S} (h : closeness A q p ≠ 0) :
    p ∈ connectedComponentIn {x | A x < 0} q := by
  have hV := isGreen_green hA hq
  have hq0 : A q < 0 := by linarith
  rcases eq_or_ne p q with rfl | hpq
  · exact mem_connectedComponentIn hq0
  · by_contra h1
    exact h (closeness_eq_zero hA hq (hV.le_of_notMem hA (hV.one_le_threshold hA hq)
      (fun y _ hy => hV.le_threshold hA hq hy) hq0 h1) hpq)

end Green

variable [BorderedRiemannSurface S] [CompactSpace S]

/-- The function `ratio` is stable under changes of the surface near finitely many points. -/
theorem IsWindow.exists_forall_abs_ratio_sub_le {A : S → ℝ} (hA : IsWindow A) {P : Finset S}
    {q₀ : S} (hq₀ : q₀ ∉ P) (hq₀A : A q₀ < -1) {O : Set S} (hO : IsOpen O) (hPO : ↑P ⊆ O) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ W, IsOpen W ∧ ↑P ⊆ W ∧ ∃ δ > 0, ∃ U ∈ 𝓝 q₀, ∀ {T : Type} [TopologicalSpace T]
      [ChartedSpace (EuclideanHalfSpace 2) T] [BorderedRiemannSurface T] [CompactSpace T]
      {ψ : S → T} {A' : T → ℝ} {q : S}, IsNear W δ ψ A A' → IsWindow A' → A' (ψ q) < -1 → q ∈ U →
        ∀ p ∉ O, |ratio A' (ψ q) (ψ p) - ratio A q₀ p| ≤ ε := by
  have hV := isGreen_green hA hq₀A
  simp only [ratio]
  set V := green A q₀
  set t := threshold A V
  have ht : 1 ≤ t := hV.one_le_threshold hA hq₀A
  set ε₁ := ε / (t + 3) with hε₁
  have hε₁0 : 0 < ε₁ := by positivity
  obtain ⟨W₁, hW₁, hPW₁, δ₁, hδ₁, U₁, hU₁, h1⟩ :=
    hA.exists_forall_abs_inv_sub_le hq₀ (by linarith) hV hO hPO hε₁0
  obtain ⟨W₂, hW₂, hPW₂, δ₂, hδ₂, U₂, hU₂, h2⟩ :=
    hA.exists_forall_abs_threshold_sub_le hq₀ hq₀A hV hε₁0
  refine ⟨W₁ ∩ W₂, hW₁.inter hW₂, subset_inter hPW₁ hPW₂, min δ₁ δ₂, lt_min hδ₁ hδ₂, U₁ ∩ U₂,
    inter_mem hU₁ hU₂, ?_⟩
  intro T _ _ _ _ ψ A' q hψ hA' hq' hq p hp
  have hV' := isGreen_green hA' hq'
  have hn1 := hψ.mono inter_subset_left (min_le_left δ₁ δ₂)
  have hn2 := hψ.mono inter_subset_right (min_le_right δ₁ δ₂)
  have h3 := h1 hn1.isPieceOff hA' hn1.abs_sub_le hq.1 hV' p hp
  have h4 := h2 hn2.isPieceOff hA' hn2.abs_sub_le hn2.exists_abs_sub_le hq.2 hV'
  have h5 : 0 ≤ (green A' (ψ q) (ψ p))⁻¹ ∧ (green A' (ψ q) (ψ p))⁻¹ ≤ 1 := by
    by_cases h : ψ p = ψ q
    · rw [h, hV'.self]
      simp
    · have h6 := (hV'.off _ h).one_le
      exact ⟨inv_nonneg.2 (by linarith), inv_le_one_of_one_le₀ h6⟩
  have h6 : (threshold A' (green A' (ψ q)) + 1) * (green A' (ψ q) (ψ p))⁻¹ - (t + 1) * (V p)⁻¹ =
      (threshold A' (green A' (ψ q)) - t) * (green A' (ψ q) (ψ p))⁻¹ +
        (t + 1) * ((green A' (ψ q) (ψ p))⁻¹ - (V p)⁻¹) := by ring
  rw [h6]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg h5.1, abs_of_pos (by linarith : 0 < t + 1)]
  have h7 := mul_le_mul h4 h5.2 h5.1 hε₁0.le
  have h8 := mul_le_mul_of_nonneg_left h3 (by linarith : 0 ≤ t + 1)
  have h9 : ε₁ * (t + 3) = ε := by rw [hε₁, div_mul_cancel₀ _ (by linarith)]
  linarith

end BareCurves.Sheets
