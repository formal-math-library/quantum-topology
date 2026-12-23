/-
Squares across a vertical made upright by isotopies which keep the vertical.
-/
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Cube.Straighten
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Straightening squares across a vertical

A positively embedded square which a vertical of the plane crosses along one of its own verticals
is carried onto a small upright rectangle by an isotopy which keeps the vertical and its two sides.

## Main definitions

* `DefectTQFT.FRS.CrossesLine g ℓ x₀`: the square crosses the vertical `ℓ` along its line at `x₀`.

## Main results

* `DefectTQFT.FRS.exists_isotopy_upright_line`: the isotopy.
-/

open Set Filter Function RibbonGraphB Metric
open scoped Manifold ContDiff Topology

noncomputable section

namespace DefectTQFT.FRS

/-- The square crosses the vertical `ℓ` along its vertical at `x₀`, with its left part left of
it. -/
def CrossesLine (g : ℝ × ℝ → ℝ × ℝ) (ℓ x₀ : ℝ) : Prop :=
  ∀ q ∈ unitSquare, ((g q).1 < ℓ ↔ q.1 < x₀) ∧ ((g q).1 = ℓ ↔ q.1 = x₀)

/-- The points of a square across a vertical which are right of it. -/
theorem CrossesLine.lt_iff {g : ℝ × ℝ → ℝ × ℝ} {ℓ x₀ : ℝ} (h : CrossesLine g ℓ x₀) {q : ℝ × ℝ}
    (hq : q ∈ unitSquare) : ℓ < (g q).1 ↔ x₀ < q.1 := by
  obtain ⟨h1, h2⟩ := h q hq
  constructor <;> intro h'
  · exact lt_of_le_of_ne (not_lt.1 fun e => (h1.2 e).not_gt h') fun e => (h2.2 e.symm).not_gt h'
  · exact lt_of_le_of_ne (not_lt.1 fun e => (h1.1 e).not_gt h') fun e => (h2.1 e.symm).not_gt h'

/-- A map which keeps the vertical through `(x₀, ·)` and moves to the right across it lies on the
sides of its arguments near that vertical. -/
theorem sign_eventually_of_deriv_pos {G : ℝ × ℝ → ℝ × ℝ} (hG : ContDiff ℝ ∞ G) {ℓ x₀ t₀ : ℝ}
    (hline : ∀ t, (G (x₀, t)).1 = ℓ) (hpos : 0 < (fderiv ℝ G (x₀, t₀) (1, 0)).1) :
    ∀ᶠ q in 𝓝 (x₀, t₀), ((G q).1 < ℓ ↔ q.1 < x₀) ∧ ((G q).1 = ℓ ↔ q.1 = x₀) := by
  have hU : IsOpen {q : ℝ × ℝ | 0 < (fderiv ℝ G q (1, 0)).1} :=
    isOpen_lt continuous_const (((hG.continuous_fderiv (by simp)).clm_apply continuous_const).fst)
  obtain ⟨ρ, hρ, hsub⟩ := Metric.isOpen_iff.1 hU _ hpos
  filter_upwards [ball_mem_nhds _ hρ] with q hq
  have hq' := hq
  rw [mem_ball, Prod.dist_eq, max_lt_iff] at hq'
  have hmono : StrictMonoOn (fun s => (G (s, q.2)).1) (ball x₀ ρ) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (f' := fun s => (fderiv ℝ G (s, q.2) (1, 0)).1)
      (convex_ball _ _) ((hG.continuous.comp (by fun_prop)).fst.continuousOn) (fun s hs => ?_)
      fun s hs => ?_
    · exact ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s
        ((hG.differentiable (by simp) _).hasFDerivAt
        |>.comp_hasDerivAt s ((hasDerivAt_id s).prodMk (hasDerivAt_const s q.2)))).hasDerivWithinAt
    · rw [isOpen_ball.interior_eq] at hs
      exact hsub (by rw [mem_ball, Prod.dist_eq]; exact max_lt hs hq'.2)
  have h0 : x₀ ∈ ball x₀ ρ := mem_ball_self hρ
  have e := hline q.2
  exact ⟨by rw [← e]; exact hmono.lt_iff_lt hq'.1 h0,
    by rw [← e]; exact hmono.injOn.eq_iff hq'.1 h0⟩

/-- **A square across a vertical is straightened.**  It is carried onto an upright rectangle
inside it, as narrow as desired, by an isotopy supported near it which keeps the vertical and its
sides. -/
theorem exists_isotopy_upright_line {g : ℝ × ℝ → ℝ × ℝ} (hg : ContDiffOn ℝ ∞ g unitSquare)
    (hinj : InjOn g unitSquare)
    (hdet : ∀ q ∈ unitSquare, 0 < planeArea (fderivWithin ℝ g unitSquare q (1, 0))
      (fderivWithin ℝ g unitSquare q (0, 1)))
    {ℓ x₀ : ℝ} (hx₀ : x₀ ∈ Ioo (0 : ℝ) 1) (hside : CrossesLine g ℓ x₀)
    {B V : Set (ℝ × ℝ)} (hB : IsClosed B) (hV : IsOpen V) (hgV : g '' unitSquare ⊆ V)
    (hgB : Disjoint (g '' unitSquare) B) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (ψ : Clasper.SupportedIsotopy 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) (l r b t : ℝ), ψ.support ⊆ V ∧
      (∀ u, ∀ x ∈ B, ψ.toFun u x = x) ∧ (∀ u x, SameSide ℓ (ψ.toFun u x) x) ∧
      l < ℓ ∧ ℓ < r ∧ r ≤ ℓ + δ ∧ b < t ∧ Icc l r ×ˢ Icc b t ⊆ g '' unitSquare ∧
      ∀ q ∈ unitSquare, ψ.toFun 1 (g q) = (l + (r - l) * q.1, b + (t - b) * q.2) := by
  obtain ⟨G₀, -, hG₀, -, hG₀g, -, -⟩ := exists_square_extension hg hinj hdet
  -- the extension with the line kept
  set G : ℝ × ℝ → ℝ × ℝ := fun q => G₀ q - ((G₀ (x₀, q.2)).1 - ℓ, 0) with hGdef
  have hG : ContDiff ℝ ∞ G :=
    hG₀.sub ((((hG₀.comp (contDiff_const.prodMk contDiff_snd)).fst).sub contDiff_const).prodMk
      contDiff_const)
  have hline : ∀ t, (G (x₀, t)).1 = ℓ := fun t => by simp [hGdef]
  have hGg : EqOn G g unitSquare := fun q hq => by
    have hq' : (x₀, q.2) ∈ unitSquare := ⟨Ioo_subset_Icc_self hx₀, hq.2⟩
    simp [hGdef, hG₀g hq', hG₀g hq, (hside _ hq').2.2 rfl]
  have hd : ∀ q ∈ unitSquare, 0 < planeArea (fderiv ℝ G q (1, 0)) (fderiv ℝ G q (0, 1)) :=
    fun q hq => by rw [fderiv_eq_of_eqOn_square hG hGg hq]; exact hdet q hq
  have hmid : ∀ t ∈ Icc (0 : ℝ) 1, 0 < (fderiv ℝ G (x₀, t) (1, 0)).1 ∧
      (fderiv ℝ G (x₀, t) (0, 1)).1 = 0 := by
    intro t ht
    have h2 : (fderiv ℝ G (x₀, t) (0, 1)).1 = 0 := by
      have h : HasDerivAt (fun s => (G (x₀, s)).1) (fderiv ℝ G (x₀, t) (0, 1)).1 t :=
        (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t
            ((hG.differentiable (by simp) _).hasFDerivAt
          |>.comp_hasDerivAt t ((hasDerivAt_const t x₀).prodMk (hasDerivAt_id t)))
      rw [funext hline] at h
      exact h.unique (hasDerivAt_const t ℓ)
    refine ⟨lt_of_le_of_ne ?_ fun e => ?_, h2⟩
    · have h : HasDerivAt (fun s => (G (s, t)).1) (fderiv ℝ G (x₀, t) (1, 0)).1 x₀ :=
        (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt x₀
            ((hG.differentiable (by simp) _).hasFDerivAt
          |>.comp_hasDerivAt x₀ ((hasDerivAt_id x₀).prodMk (hasDerivAt_const x₀ t)))
      refine ge_of_tendsto ((hasDerivAt_iff_tendsto_slope.1 h).mono_left
        (nhdsWithin_mono _ (s := Ioi x₀) fun s hs => ne_of_gt hs)) ?_
      filter_upwards [Ioo_mem_nhdsGT hx₀.2] with s hs
      have hs' : (s, t) ∈ unitSquare := ⟨⟨by linarith [hx₀.1, hs.1], hs.2.le⟩, ht⟩
      rw [slope_def_field, hline]
      refine div_nonneg (sub_nonneg.2 ?_) (sub_nonneg.2 hs.1.le)
      rw [hGg hs']
      exact ((hside.lt_iff hs').2 hs.1).le
    · have h3 := hd (x₀, t) ⟨Ioo_subset_Icc_self hx₀, ht⟩
      rw [planeArea, ← e, h2] at h3
      simp at h3
  obtain ⟨η, hη, hGinj, hGdet, hGside⟩ := exists_box_embedding hG (hinj.congr hGg.symm) hd
    (W := interior {q | ((G q).1 < ℓ ↔ q.1 < x₀) ∧ ((G q).1 = ℓ ↔ q.1 = x₀)}) isOpen_interior
    fun q hq => by
      rw [mem_interior_iff_mem_nhds]
      obtain ⟨h1, h2⟩ := hside q hq
      rw [← hGg hq] at h1 h2
      have hc : Continuous fun q => (G q).1 := hG.continuous.fst
      rcases lt_trichotomy q.1 x₀ with h | h | h
      · filter_upwards [(isOpen_lt hc continuous_const).mem_nhds (h1.2 h),
          (isOpen_lt continuous_fst continuous_const).mem_nhds h] with p hp hp'
        exact ⟨iff_of_true hp hp', iff_of_false (ne_of_lt hp) (ne_of_lt hp')⟩
      · obtain ⟨a, t⟩ := q
        obtain rfl : a = x₀ := h
        exact sign_eventually_of_deriv_pos hG hline (hmid t hq.2).1
      · have h' : ℓ < (G q).1 := by rw [hGg hq]; exact (hside.lt_iff hq).2 h
        filter_upwards [(isOpen_lt continuous_const hc).mem_nhds h',
          (isOpen_lt continuous_const continuous_fst).mem_nhds h] with p hp hp'
        exact ⟨iff_of_false (lt_asymm hp) (lt_asymm hp'),
          iff_of_false (ne_of_gt hp) (ne_of_gt hp')⟩
  set c : ℝ × ℝ := (x₀, 1 / 2) with hc
  have hcS : c ∈ interior unitSquare := by
    rw [unitSquare, interior_prod_eq, interior_Icc]
    exact ⟨hx₀, by norm_num, by norm_num⟩
  set L := fderiv ℝ G c with hL
  obtain ⟨ha, hb⟩ : 0 < (L (1, 0)).1 ∧ (L (0, 1)).1 = 0 := hmid _ ⟨by norm_num, by norm_num⟩
  have hd' : 0 < (L (0, 1)).2 := by
    have h := hd c (interior_subset hcS)
    rw [← hL, planeArea, hb, mul_zero, sub_zero] at h
    exact (mul_pos_iff_of_pos_left ha).1 h
  set P : ℝ → ℝ × ℝ →L[ℝ] ℝ × ℝ := fun u =>
    imageMap ((1 - u) + u * (L (1, 0)).1, u * (L (1, 0)).2) (0, (1 - u) + u * (L (0, 1)).2) with hP
  have hP1 : ∀ u ∈ Icc (0 : ℝ) 1,
      0 < (1 - u) + u * (L (1, 0)).1 ∧ 0 < (1 - u) + u * (L (0, 1)).2 := fun u hu => by
    constructor <;> rcases hu.1.eq_or_lt with e | e <;> nlinarith [hu.2]
  have hcℓ : (G c).1 = ℓ := hline _
  have hgsq : G '' unitSquare = g '' unitSquare := image_congr hGg
  obtain ⟨ψ, lam, hlam, hlamδ, hψV, hψB, hrect, hψ, hψℓ⟩ := exists_isotopy_scaled hG hη hGinj
    hGdet hcS (P := P) (contDiff_imageMap (by fun_prop) (by fun_prop))
    (fun w => by simp [hP, imageMap_apply])
    (ContinuousLinearMap.ext fun w => by
      have e : w = w.1 • ((1, 0) : ℝ × ℝ) + w.2 • ((0, 1) : ℝ × ℝ) := by simp
      conv_rhs => rw [e, map_add, map_smul, map_smul]
      simp [hP, imageMap_apply, Prod.ext_iff, ← hL, hb])
    (fun u hu => injective_of_planeArea_pos (by
      simp only [planeArea, hP, imageMap_apply, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
        Prod.smul_snd, smul_eq_mul, one_mul, zero_mul, add_zero, zero_add, mul_zero, sub_zero]
      exact mul_pos (hP1 u hu).1 (hP1 u hu).2))
    hB hV (hgsq ▸ hgV) (hgsq ▸ hgB) hδ
  have hψ' := hψℓ (fun q hq => by rw [hcℓ]; exact interior_subset (s := {q |
      ((G q).1 < ℓ ↔ q.1 < x₀) ∧ ((G q).1 = ℓ ↔ q.1 = x₀)}) (hGside hq)) fun u hu w => by
    have e : (P u w).1 = w.1 * ((1 - u) + u * (L (1, 0)).1) := by simp [hP, imageMap_apply]
    have hp := (hP1 u hu).1
    rw [e]
    exact ⟨⟨fun h => by nlinarith, fun h => mul_neg_of_neg_of_pos h hp⟩,
      ⟨fun h => (mul_eq_zero.1 h).resolve_right hp.ne', fun h => by rw [h, zero_mul]⟩⟩
  rw [hcℓ] at hψ' hrect
  refine ⟨ψ, ℓ - lam * c.1, ℓ + lam * (1 - c.1), (G c).2 - lam * c.2,
    (G c).2 + lam * (1 - c.2), hψV, hψB, hψ', by nlinarith [hx₀.1], by nlinarith [hx₀.2],
    by nlinarith [hx₀.1], by nlinarith, hgsq ▸ hrect, fun q hq => ?_⟩
  rw [← hGg hq, hψ q hq]
  ext <;> simp [hcℓ] <;> ring

end DefectTQFT.FRS

end
