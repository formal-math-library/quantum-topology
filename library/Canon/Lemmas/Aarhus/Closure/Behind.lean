/-
A string picture closed behind its strings presents the closure of the string link.
-/
import Canon.Lemmas.Aarhus.Closure.Behind.Squashed
import Canon.Lemmas.Aarhus.Closure.Behind.Turns
import Canon.Lemmas.Aarhus.Closure.Glue

/-!
# The closure behind the strings

The link presented by the squashed picture of a string link with returning edges behind the
strings is a closure of the string link: stretched to the box, its components give a picture whose
part in the box is the string link up to fixed-end isotopy, and the returning arcs behind the
strings may be replaced by those of any closure.

* `Aarhus.Closure.IsNormal.exists_glue`: a normal picture with a given part in the box.
* `Aarhus.Closure.isotopicB_behind`: the link is isotopic to every closure.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff Real

noncomputable section

namespace Aarhus.Closure

open Kontsevich Kontsevich.Milnor Kontsevich.Closing Kontsevich.LinkInvariance

variable {m : ℕ} {p : Fin m → ℝ} {h δ : ℝ} {γ μ : Fin m → ℝ → ℝ × ℝ × ℝ}

/-- **Another part in the box.** A normal picture may be given the part in the box of link curves
that run down the same lines with unit speed near the marks. -/
theorem IsNormal.exists_glue (hN : IsNormal p h δ γ) (hμ : IsLinkCurves μ)
    (h0 : ∀ i, ∀ᶠ t in 𝓝 (0 : ℝ), μ i t = (p i, 0, h - t))
    (hπ : ∀ i, ∀ᶠ t in 𝓝 π, μ i t = (p i, 0, π - t))
    (hin : ∀ i, ∀ t ∈ Ioo 0 π, μ i t ∈ TangleB.openBox 1 h) :
    ∃ (γ' : Fin m → ℝ → ℝ × ℝ × ℝ) (δ' : ℝ), IsNormal p h δ' γ' ∧
      (∀ i, EqOn (μ i) (γ' i) (Icc 0 π)) ∧
      ∀ i, (μ i =ᶠ[𝓝 π] γ' i) ∧ μ i =ᶠ[𝓝 (2 * π)] γ' i := by
  obtain ⟨γ', δ', hN', he⟩ := hN.exists_glue_arcs hμ.contDiff (fun i t _ => hμ.deriv_ne i t)
    (fun i j s hs t ht he => by
      obtain ⟨rfl, k, hk⟩ := hμ.injective i j s t he
      have h1 : (k : ℝ) * (2 * π) < 1 * (2 * π) := by
        rw [← hk]; linarith [hs.2, ht.1, Real.pi_pos]
      have h2 : (-1 : ℝ) * (2 * π) < k * (2 * π) := by
        rw [← hk]; linarith [hs.1, ht.2, Real.pi_pos]
      have h3 : k < 1 := by exact_mod_cast lt_of_mul_lt_mul_right h1 Real.two_pi_pos.le
      have h4 : -1 < k := by exact_mod_cast lt_of_mul_lt_mul_right h2 Real.two_pi_pos.le
      obtain rfl : k = 0 := by omega
      exact ⟨rfl, by simpa [sub_eq_zero] using hk⟩) h0 hπ hin
  refine ⟨γ', δ', hN', he, fun i => ⟨?_, ?_⟩⟩
  · filter_upwards [hπ i, Metric.ball_mem_nhds π hN'.delta_pos] with t h1 h2
    rw [Metric.mem_ball, Real.dist_eq] at h2
    rw [h1, hN'.bottom_line i t h2.le]
  · have hsub : Tendsto (fun t : ℝ => t - 2 * π) (𝓝 (2 * π)) (𝓝 0) := by
      simpa using (continuous_sub_right (2 * π)).tendsto (2 * π)
    filter_upwards [hsub.eventually (h0 i),
      hsub.eventually (Metric.ball_mem_nhds (0 : ℝ) hN'.delta_pos)] with t h1 h2
    rw [dist_zero_right, Real.norm_eq_abs] at h2
    rw [← (hμ.periodic i).sub_eq t, ← (hN'.picture.isLink.periodic i).sub_eq t, h1,
      hN'.top_line i _ h2.le]

/-- Curves stretched in the height give an isotopic link. -/
theorem curveIsotopic_stretched (hγ : IsLinkCurves γ) (hh : 0 < h) :
    CurveIsotopic γ fun i t => stretched h (γ i t) := by
  set c : ℝ := 5 * h / 2 with hc
  set Γ : ℝ → Fin m → ℝ → ℝ × ℝ × ℝ := fun u i t => ((γ i t).1, (γ i t).2.1,
    (1 - u + u * c) * (γ i t).2.2 + u * (c / 5)) with hΓ
  have hlink : ∀ u ∈ Icc (0 : ℝ) 1, IsLinkCurves (Γ u) := by
    intro u hu
    have hk : 0 < 1 - u + u * c := by
      have hcp : 0 < c := by positivity
      rcases hu.2.eq_or_lt with rfl | h1
      · simpa using hcp
      · have := mul_nonneg hu.1 hcp.le
        linarith
    refine ⟨fun i => (contDiff_fst.comp (hγ.contDiff i)).prodMk
      ((contDiff_fst.comp (contDiff_snd.comp (hγ.contDiff i))).prodMk
        ((contDiff_const.mul (contDiff_height (hγ.contDiff i))).add contDiff_const)),
      fun i t => by simp only [hΓ, hγ.periodic i t], fun i t hd => ?_, fun i j s t he => ?_⟩
    · have hγd := (((hγ.contDiff i).differentiable (by simp)) t).hasDerivAt
      obtain ⟨hx, hy, hz⟩ := TangleB.hasDerivAt_coords hγd
      have hD : HasDerivAt (Γ u i) _ t :=
        hx.prodMk (hy.prodMk ((hz.const_mul (1 - u + u * c)).add_const (u * (c / 5))))
      rw [hD.deriv] at hd
      simp only [Prod.ext_iff, Prod.fst_zero, Prod.snd_zero, mul_eq_zero, hk.ne', false_or] at hd
      exact hγ.deriv_ne i t (Prod.ext hd.1 (Prod.ext hd.2.1 hd.2.2))
    · simp only [hΓ, Prod.mk.injEq, add_left_inj, mul_right_inj' hk.ne'] at he
      exact hγ.injective i j s t (Prod.ext he.1 (Prod.ext he.2.1 he.2.2))
  have key := curveIsotopic_of_family Γ (fun i =>
    (contDiff_fst.comp ((hγ.contDiff i).comp contDiff_snd)).prodMk
      ((contDiff_fst.comp (contDiff_snd.comp ((hγ.contDiff i).comp contDiff_snd))).prodMk
        ((((contDiff_const.sub contDiff_fst).add (contDiff_fst.mul contDiff_const)).mul
          ((contDiff_height (hγ.contDiff i)).comp contDiff_snd)).add
          (contDiff_fst.mul contDiff_const)))) hlink
  have e0 : Γ 0 = γ := by funext i t; simp [hΓ]
  have e1 : Γ 1 = fun i t => stretched h (γ i t) := by
    funext i t
    simp only [hΓ, stretched]
    exact Prod.ext rfl (Prod.ext rfl (by ring))
  rwa [e0, e1] at key

/-- **The closure behind the strings is the closure.** A link presented by the squashed picture of
a string link closed behind its strings is isotopic to every closure of the string link, with the
numbering and the orientations of the components. -/
theorem isotopicB_behind {T : TangleB m 0} {M : StringPicture m} {S : ℝ}
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m} {K : Link3 m} (hp : T.IsStringLink p)
    (hMT : M.Presents T) (hM : M.IsMorseLike T.height fun i => (p i : ℂ)) (hS : 1 ≤ S)
    (hK : ((insertFamily M T.height 1 (behindFamily (fun i => (p i : ℂ)) S) fun _ => 1).pic
      0).Presents K) (hL : T.ClosesTo L) : L.IsotopicB K := by
  choose a b τ₁ τ₂ hW using exists_window hp hMT hM hS hK
  set γK : Fin m → ℝ → ℝ × ℝ × ℝ := fun i t => TangleB.spaceEquiv.symm (K i t) with hγK
  have hlK : IsLinkCurves γK := isLinkCurves_coords K
  have hh := T.height_pos
  obtain ⟨_, hlA, hiA⟩ := curveIsotopic_stretched hlK hh
  set γA : Fin m → ℝ → ℝ × ℝ × ℝ := fun i t => stretched T.height (γK i t) with hγA
  set c : ℝ := 5 * T.height / 2 with hc
  have hcp : 0 < c := by positivity
  have hzA : ∀ i t, height (γA i) t = c * (height (γK i) t + 1 / 5) := fun _ _ => rfl
  have hdA : ∀ i t, deriv (height (γA i)) t = c * deriv (height (γK i)) t := fun i t => by
    rw [show height (γA i) = fun t => c * (height (γK i) t + 1 / 5) from rfl]
    exact (((((contDiff_height (hlK.contDiff i)).differentiable (by simp)) t).hasDerivAt.add_const
      (1 / 5)).const_mul c).deriv
  have hvA : ∀ i, IsVerticalAt (γA i) (p i) (a i) ∧ IsVerticalAt (γA i) (p i) (b i) := fun i =>
    ⟨⟨by rw [hdA]; exact mul_neg_of_pos_of_neg hcp (hW i).vertical.1.1, (hW i).vertical.1.2⟩,
      by rw [hdA]; exact mul_neg_of_pos_of_neg hcp (hW i).vertical.2.1, (hW i).vertical.2.2⟩
  choose φ hφs hφd hφp hφa hφb hφ0 hφπ using fun i =>
    exists_unit_param (hlA.contDiff i) (hW i).a_lt_b
      (((hW i).b_lt.trans (hW i).τ_lt).trans (hW i).τ₂_lt) (hvA i).1 (hvA i).2
  obtain ⟨_, hlμ, hiμ⟩ := hlA.exists_reparam hφs hφd hφp
  set μ : Fin m → ℝ → ℝ × ℝ × ℝ := fun i t => γA i (φ i t) with hμ
  have hm : ∀ i, StrictMono (φ i) := fun i => strictMono_of_deriv_pos (hφd i)
  have hφ2 : ∀ i, φ i (2 * π) = a i + 2 * π := fun i => by
    rw [← hφa i, ← hφp i 0, zero_add]
  have hza : ∀ i, height (γA i) (a i) = T.height ∧ height (γA i) (b i) = 0 := fun i => by
    rw [hzA, hzA]
    simp only [height, hγK, (hW i).top, (hW i).bottom]
    exact ⟨by simp only [hc]; ring, by ring⟩
  obtain ⟨γ₀, δ₀, hN₀, hT₀, hi₀⟩ := exists_normal_of_closesTo hp hL
  obtain ⟨γ', δ', hN', hμγ, hends⟩ := hN₀.exists_glue hlμ
    (fun i => (hφ0 i).mono fun t ht => by rw [hμ]; simp only; rw [ht, (hza i).1])
    (fun i => (hφπ i).mono fun t ht => by rw [hμ]; simp only; rw [ht, (hza i).2, zero_add])
    fun i t ht => by
      obtain ⟨h1, ⟨h2, h3⟩, h4, h5⟩ := (hW i).inside (φ i t)
        ⟨hφa i ▸ hm i ht.1, hφb i ▸ hm i ht.2⟩
      replace h1 : height (γK i) (φ i t) ∈ Ioo (-(1 / 5)) (1 / 5) := h1
      refine ⟨h2, h3, h4, h5, ?_, ?_⟩
      · show 0 < c * (height (γK i) (φ i t) + 1 / 5)
        exact mul_pos hcp (by linarith [h1.1])
      have := mul_lt_mul_of_pos_left
        (show height (γK i) (φ i t) + 1 / 5 < 2 / 5 by linarith [h1.2]) hcp
      show c * (height (γK i) (φ i t) + 1 / 5) < T.height
      linarith
  -- the strings
  have hT' : T.FixedEndIsotopic hN'.picture.tangle :=
    fixedEndIsotopic_of_windows hp hMT hM hW hlK.contDiff hφs hφd hφa hφb hN'
      fun i => (hμγ i).symm
  obtain ⟨η, δη, hNη, hiη, heη⟩ := exists_eqOn_interval hN₀ hN' (hT₀.symm.trans hT')
  have hiγ : CurveIsotopic γ₀ γ' := hiη.trans (hNη.curveIsotopic hN' heη)
  -- the returning arcs
  obtain ⟨δr, hR⟩ := hN'.eventually_isRoomy.exists
  have hturn : ∀ i, ∃ u₁ u₂, IsTurning (p i) T.height (μ i) u₁ u₂ := by
    intro i
    have hπ := Real.pi_pos
    have hcont : ContinuousOn (φ i) (Icc π (2 * π)) := (hφs i).continuous.continuousOn
    obtain ⟨u₁, hu₁, e₁⟩ := intermediate_value_Ioo (show π ≤ 2 * π by linarith) hcont
      (show τ₁ i ∈ Ioo (φ i π) (φ i (2 * π)) by
        rw [hφb, hφ2]; exact ⟨(hW i).b_lt, (hW i).τ_lt.trans (hW i).τ₂_lt⟩)
    obtain ⟨u₂, hu₂, e₂⟩ := intermediate_value_Ioo (show π ≤ 2 * π by linarith) hcont
      (show τ₂ i ∈ Ioo (φ i π) (φ i (2 * π)) by
        rw [hφb, hφ2]; exact ⟨(hW i).b_lt.trans (hW i).τ_lt, (hW i).τ₂_lt⟩)
    have hdμ : ∀ t, deriv (height (μ i)) t = c * deriv (height (γK i)) (φ i t) * deriv (φ i) t :=
      fun t => by
        rw [← hdA]
        exact (((contDiff_height (hlA.contDiff i)).differentiable (by simp) _).hasDerivAt.comp t
          (((hφs i).differentiable (by simp)) t).hasDerivAt).deriv
    have hzμ : ∀ t, height (μ i) t = c * (height (γK i) (φ i t) + 1 / 5) := fun _ => rfl
    refine ⟨u₁, u₂, ⟨hu₁.1, (hm i).lt_iff_lt.1 (e₁.trans_lt ((hW i).τ_lt.trans_eq e₂.symm)),
      hu₂.2, fun t ht => (hW i).plane _ ⟨hφb i ▸ hm i ht.1, hφ2 i ▸ hm i ht.2⟩,
      fun t ht => ?_, fun t ht => ?_, fun t ht => ?_, fun t ht => ?_, fun t ht => ?_,
      fun t ht hz => ?_⟩⟩
    · rw [hdμ]
      exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hcp
        ((hW i).down _ ⟨hφb i ▸ hm i ht.1, e₁ ▸ hm i ht.2⟩)) (hφd i t)
    · rw [hdμ]
      exact mul_pos (mul_pos hcp ((hW i).up _ ⟨e₁ ▸ hm i ht.1, e₂ ▸ hm i ht.2⟩)) (hφd i t)
    · rw [hdμ]
      exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hcp
        ((hW i).down' _ ⟨e₂ ▸ hm i ht.1, hφ2 i ▸ hm i ht.2⟩)) (hφd i t)
    · rw [hzμ]
      exact mul_neg_of_pos_of_neg hcp (by
        linarith [(hW i).below (φ i t) ⟨hφb i ▸ hm i ht.1, e₁ ▸ (hm i).monotone ht.2⟩])
    · rw [hzμ]
      have := mul_lt_mul_of_pos_left (show 2 / 5 < height (γK i) (φ i t) + 1 / 5 by
        linarith [(hW i).above (φ i t) ⟨e₂ ▸ (hm i).monotone ht.1, hφ2 i ▸ hm i ht.2⟩]) hcp
      linarith
    · rw [hzμ] at hz
      have hlo : 0 ≤ height (γK i) (φ i t) + 1 / 5 := (mul_nonneg_iff_of_pos_left hcp).1 hz.1
      have hhi : c * (height (γK i) (φ i t) + 1 / 5) ≤ c * (2 / 5) := by linarith [hz.2]
      refine hS.trans ((hW i).depth _ ⟨hφb i ▸ hm i ht.1, hφ2 i ▸ hm i ht.2⟩
        ⟨by linarith, by linarith [le_of_mul_le_mul_left hhi hcp]⟩).ge
  obtain ⟨_, _, hiγ'⟩ := hiγ.trans (hR.curveIsotopic_turning hlμ hμγ hends hturn)
  refine ((hi₀.trans hiγ').trans (hiA.trans hiμ).symm).trans ?_
  exact Knot.Link.IsotopicB.of_eq (link_coords K)

end Aarhus.Closure

end
