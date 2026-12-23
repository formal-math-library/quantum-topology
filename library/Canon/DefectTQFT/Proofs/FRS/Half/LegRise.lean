/-
An arc to the bottom of an obstacle made to rise.
-/
import Canon.DefectTQFT.Proofs.FRS.NormalForm.ChordStraighten
import Canon.Lemmas.Analysis.MorseModel
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Half.LegArc

/-!
# A leg made rising

The part of an arc before its crossing with a ramp around an obstacle is carried, in the
coordinates of the strip right of the ramp, onto an arc with the same germs at its ends whose
height rises.  These coordinates keep heights, so the moved arc rises everywhere.

## Main results

* `DefectTQFT.FRS.exists_rising_squareArc`: the rising arc in the square.
* `DefectTQFT.FRS.IsLegArc.exists_isotopy_rising`: the isotopy.
-/

open Set Filter Function Metric
open scoped ContDiff Manifold Topology

noncomputable section

namespace DefectTQFT.FRS

/-- The coordinates in which the strip right of the curve `x = ρ t` above `e` is the square. -/
def stripCoord (ρ : ℝ → ℝ) (e : ℝ) (q : ℝ × ℝ) : ℝ × ℝ :=
  (2 * ((q.1 - ρ q.2) / (1 - ρ q.2)) - 1, 2 * ((q.2 - e) / (1 - e)) - 1)

/-- The point of given coordinates in the strip. -/
def riseStripPoint (ρ : ℝ → ℝ) (e : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (ρ (e + (1 - e) * ((p.2 + 1) / 2)) + (1 - ρ (e + (1 - e) * ((p.2 + 1) / 2))) * ((p.1 + 1) / 2),
    e + (1 - e) * ((p.2 + 1) / 2))

section Coord

variable {ρ : ℝ → ℝ} {e : ℝ}

theorem contDiff_stripCoord (hρ : ContDiff ℝ ∞ ρ) (hρ1 : ∀ t, ρ t < 1) :
    ContDiff ℝ ∞ (stripCoord ρ e) := by
  have h : ContDiff ℝ ∞ fun q : ℝ × ℝ => ρ q.2 := hρ.comp contDiff_snd
  exact ((contDiff_const.mul ((contDiff_fst.sub h).div (contDiff_const.sub h)
    fun q => (sub_pos.2 (hρ1 _)).ne')).sub contDiff_const).prodMk
      ((contDiff_const.mul ((contDiff_snd.sub contDiff_const).div_const _)).sub contDiff_const)

theorem contDiff_riseStripPoint (hρ : ContDiff ℝ ∞ ρ) : ContDiff ℝ ∞ (riseStripPoint ρ e) := by
  unfold riseStripPoint
  fun_prop

theorem stripCoord_riseStripPoint (hρ1 : ∀ t, ρ t < 1) (he : e < 1) (p : ℝ × ℝ) :
    stripCoord ρ e (riseStripPoint ρ e p) = p := by
  have h1 := (sub_pos.2 he).ne'
  have h2 := (sub_pos.2 (hρ1 (e + (1 - e) * ((p.2 + 1) / 2)))).ne'
  simp only [stripCoord, riseStripPoint, add_sub_cancel_left, mul_div_cancel_left₀ _ h1,
    mul_div_cancel_left₀ _ h2]
  ext <;> simp <;> ring

theorem riseStripPoint_stripCoord (hρ1 : ∀ t, ρ t < 1) (he : e < 1) (q : ℝ × ℝ) :
    riseStripPoint ρ e (stripCoord ρ e q) = q := by
  have h1 := (sub_pos.2 he).ne'
  have h3 : e + (1 - e) * ((2 * ((q.2 - e) / (1 - e)) - 1 + 1) / 2) = q.2 := by
    field_simp
    ring
  have h2 := (sub_pos.2 (hρ1 q.2)).ne'
  simp only [stripCoord, riseStripPoint, h3]
  refine Prod.ext ?_ rfl
  field_simp
  ring

/-- The square stands for the strip right of the curve, between the heights `e` and `1`. -/
theorem stripCoord_mem (hρ1 : ∀ t, ρ t < 1) (he : e < 1) {q : ℝ × ℝ} :
    stripCoord ρ e q ∈ Plane.openSquare ↔ (ρ q.2 < q.1 ∧ q.1 < 1) ∧ e < q.2 ∧ q.2 < 1 := by
  have h1 := sub_pos.2 he
  have h2 := sub_pos.2 (hρ1 q.2)
  simp only [stripCoord, Plane.openSquare, mem_prod, mem_Ioo]
  constructor
  · rintro ⟨⟨a, b⟩, c, d⟩
    have a' : 0 < (q.1 - ρ q.2) / (1 - ρ q.2) := by linarith
    have b' : (q.1 - ρ q.2) / (1 - ρ q.2) < 1 := by linarith
    have c' : 0 < (q.2 - e) / (1 - e) := by linarith
    have d' : (q.2 - e) / (1 - e) < 1 := by linarith
    rw [div_pos_iff_of_pos_right h2] at a'
    rw [div_pos_iff_of_pos_right h1] at c'
    rw [div_lt_one h2] at b'
    rw [div_lt_one h1] at d'
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  · rintro ⟨⟨a, b⟩, c, d⟩
    have a' : 0 < (q.1 - ρ q.2) / (1 - ρ q.2) := div_pos (by linarith) h2
    have b' : (q.1 - ρ q.2) / (1 - ρ q.2) < 1 := (div_lt_one h2).2 (by linarith)
    have c' : 0 < (q.2 - e) / (1 - e) := div_pos (by linarith) h1
    have d' : (q.2 - e) / (1 - e) < 1 := (div_lt_one h1).2 (by linarith)
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

end Coord

/-- **A rising arc with given germs.**  An arc across the square from the bottom side to the left
side, rising at both ends, is carried by an isotopy supported in the square onto an arc which
rises. -/
theorem exists_rising_squareArc {g : ℝ → ℝ × ℝ} {U : Set ℝ} (hU : IsOpen U) (hIU : Icc 0 1 ⊆ U)
    (hgU : ContDiffOn ℝ ∞ g U)
    (hne : ∀ u ∈ Ioo (0 : ℝ) 1, deriv g u ≠ 0) (hinj : InjOn g (Icc 0 1))
    (hin : ∀ u ∈ Ioo (0 : ℝ) 1, g u ∈ Plane.openSquare)
    (h00 : (g 0).1 ∈ Ioo (-1 : ℝ) 1) (h01 : (g 0).2 = -1) (h10 : (g 1).1 = -1)
    (h11 : (g 1).2 ∈ Ioo (-1 : ℝ) 1) (hr0 : 0 < (deriv g 0).2) (hr1 : 0 < (deriv g 1).2)
    (hl1 : (deriv g 1).1 < 0) :
    ∃ φ : Clasper.SupportedIsotopy 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ), φ.support ⊆ Plane.openSquare ∧
      ∀ u ∈ Ioo (0 : ℝ) 1, 0 < (deriv (φ.toFun 1 ∘ g) u).2 := by
  have hg : ∀ u ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ g u := fun u hu =>
    hgU.contDiffAt (hU.mem_nhds (hIU hu))
  have h0m : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1m : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hd : ∀ u ∈ Icc (0 : ℝ) 1, HasDerivAt g (deriv g u) u := fun u hu =>
    ((hg u hu).differentiableAt (by simp)).hasDerivAt
  have hd₂ : ∀ u ∈ Icc (0 : ℝ) 1, HasDerivAt (fun u => (g u).2) (deriv g u).2 u := fun u hu =>
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt u (hd u hu)
  -- heights with the germs of the arc
  have hgerm : ∀ u₀ ∈ Icc (0 : ℝ) 1, 0 < (deriv g u₀).2 →
      ∀ᶠ u in 𝓝 u₀, ContDiffAt ℝ ∞ (fun u => (g u).2) u ∧ 0 < deriv (fun u => (g u).2) u := by
    intro u₀ hu₀ hpos
    have hdc : ContinuousAt (deriv fun u => (g u).2) u₀ :=
      (hgU.snd.continuousOn_deriv_of_isOpen hU (by simp)).continuousAt (hU.mem_nhds (hIU hu₀))
    rw [← (hd₂ u₀ hu₀).deriv] at hpos
    filter_upwards [hU.mem_nhds (hIU hu₀), hdc.eventually (lt_mem_nhds hpos)] with u h1 h2
    exact ⟨hgU.snd.contDiffAt (hU.mem_nhds h1), h2⟩
  obtain ⟨τ, hτ, hτd, hτ0, hτ1⟩ := MorseModel.exists_contDiff_deriv_pos_eventuallyEq zero_lt_one
    (hgerm 0 h0m hr0) (hgerm 1 h1m hr1) (by rw [h01]; exact h11.1)
  have hτm : StrictMono τ := strictMono_of_deriv_pos hτd
  have hτe0 : τ 0 = (g 0).2 := hτ0.eq_of_nhds
  have hτe1 : τ 1 = (g 1).2 := hτ1.eq_of_nhds
  set v : ℝ → ℝ × ℝ := fun u => ((g u).1, τ u) with hv
  have hv0 : v =ᶠ[𝓝 0] g := hτ0.mono fun u hu => by simp [hv, hu]
  have hv1 : v =ᶠ[𝓝 1] g := hτ1.mono fun u hu => by simp [hv, hu]
  have hvd : ∀ u ∈ Icc (0 : ℝ) 1, HasDerivAt v ((deriv g u).1, deriv τ u) u := fun u hu =>
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt u (hd u hu)).prodMk
      ((hτ.differentiable (by simp)) u).hasDerivAt
  have hvin : ∀ u ∈ Ioo (0 : ℝ) 1, v u ∈ Plane.openSquare := fun u hu => by
    refine ⟨(hin u hu).1, ?_, (hτm hu.2).trans (hτe1 ▸ h11.2)⟩
    have := hτm hu.1
    rw [hτe0, h01] at this
    exact this
  have hvinj : InjOn v (Icc 0 1) := fun x _ y _ e => hτm.injective (congrArg Prod.snd e)
  -- both are arcs across the square
  have harc : ∀ {γ : ℝ → ℝ × ℝ}, (∀ u ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ γ u) →
      (∀ u ∈ Ioo (0 : ℝ) 1, deriv γ u ≠ 0) → InjOn γ (Icc 0 1) →
      (∀ u ∈ Ioo (0 : ℝ) 1, γ u ∈ Plane.openSquare) → γ =ᶠ[𝓝 0] g → γ =ᶠ[𝓝 1] g →
      Plane.IsSquareArc γ := by
    intro γ hγ hγne hγinj hγin e0 e1
    have hden0 : Plane.discDenom (g 0) ≠ 0 := by
      have := Plane.one_sub_sq_pos h00
      simp [Plane.discDenom, Plane.sideProduct, h01]
      intro e
      linarith
    have hden1 : Plane.discDenom (g 1) ≠ 0 := by
      have := Plane.one_sub_sq_pos h11
      simp [Plane.discDenom, Plane.sideProduct, h10]
      intro e
      linarith
    have hsd : ∀ u ∈ Icc (0 : ℝ) 1, HasDerivAt (fun u => Plane.sideProduct (g u))
        (-2 * (g u).1 * (deriv g u).1 * (1 - (g u).2 ^ 2) +
          (1 - (g u).1 ^ 2) * (-2 * (g u).2 * (deriv g u).2)) u := fun u hu => by
      have a1 := (((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt u (hd u hu)).pow
        2).const_sub 1
      have a2 := ((hd₂ u hu).pow 2).const_sub 1
      exact (a1.mul a2).congr_deriv (by simp)
    have htr : ∀ t₀ ∈ Icc (0 : ℝ) 1, Plane.discDenom (g t₀) ≠ 0 →
        Plane.sideProduct (g t₀) = 0 → deriv (fun u => Plane.sideProduct (g u)) t₀ ≠ 0 →
        γ =ᶠ[𝓝 t₀] g → ∀ᶠ t in 𝓝[Ioo 0 1] t₀,
          deriv (fun x => Complex.normSq (Plane.squareToDisc (γ x))) t ≠ 0 := by
      intro t₀ ht₀ hG hE hE' e
      have h := Plane.eventually_deriv_normSq_ne (hg t₀ ht₀) hG hE hE'
      filter_upwards [nhdsWithin_le_nhds h, nhdsWithin_le_nhds e.eventuallyEq_nhds,
        self_mem_nhdsWithin] with t ht hte htI
      show deriv ((fun p => Complex.normSq (Plane.squareToDisc p)) ∘ γ) t ≠ 0
      rw [(hte.fun_comp fun p => Complex.normSq (Plane.squareToDisc p)).deriv_eq]
      exact ht (hte.eq_of_nhds ▸ hγin t htI)
    refine ⟨fun u hu => (hγ u hu).continuousAt.continuousWithinAt,
      fun u hu => (hγ u (Ioo_subset_Icc_self hu)).contDiffWithinAt, hγne, hγinj, hγin,
      fun t₀ ht₀ => ?_, ?_, fun t₀ ht₀ => ?_⟩
    · rcases ht₀ with rfl | rfl
      · rw [e0.eq_of_nhds]
        exact ⟨hden0, by simp [Plane.sideProduct, h01]⟩
      · rw [e1.eq_of_nhds]
        exact ⟨hden1, by simp [Plane.sideProduct, h10]⟩
    · rw [e0.eq_of_nhds, e1.eq_of_nhds]
      intro e
      have e' := congrArg Complex.im e
      simp only [Plane.squareToDisc, Complex.real_smul, Complex.mul_im, Complex.add_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
        zero_mul, zero_add, add_zero, h01, h10] at e'
      have hpos : 0 < Plane.discDenom (g 0) :=
        lt_of_le_of_ne (by unfold Plane.discDenom; positivity) hden0.symm
      have := mul_pos (inv_pos.2 (Real.sqrt_pos.2 hpos)) (Plane.one_sub_sq_pos h00)
      linarith
    · rcases ht₀ with rfl | rfl
      · refine htr 0 h0m hden0 (by simp [Plane.sideProduct, h01]) ?_ e0
        rw [(hsd 0 h0m).deriv, h01]
        have := mul_pos (Plane.one_sub_sq_pos h00) hr0
        intro e
        nlinarith
      · refine htr 1 h1m hden1 (by simp [Plane.sideProduct, h10]) ?_ e1
        rw [(hsd 1 h1m).deriv, h10]
        have := mul_neg_of_pos_of_neg (Plane.one_sub_sq_pos h11) hl1
        intro e
        nlinarith
  have hvs : ∀ u ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ v u := fun u hu =>
    (hg u hu).fst.prodMk hτ.contDiffAt
  obtain ⟨δ, hδ, hδh, hδend⟩ : ∃ δ > 0, δ < 1 / 2 ∧
      ∀ u ∈ Icc (0 : ℝ) 1, u ≤ δ ∨ 1 - δ ≤ u → v u = g u := by
    obtain ⟨ε₀, hε₀, h0⟩ := Metric.eventually_nhds_iff.1 hv0
    obtain ⟨ε₁, hε₁, h1⟩ := Metric.eventually_nhds_iff.1 hv1
    refine ⟨min (1 / 3) (min (ε₀ / 2) (ε₁ / 2)),
      lt_min (by norm_num) (lt_min (half_pos hε₀) (half_pos hε₁)),
      (min_le_left _ _).trans_lt (by norm_num), fun u hu hue => ?_⟩
    have m0 := (min_le_right (1 / 3 : ℝ) _).trans (min_le_left (ε₀ / 2) (ε₁ / 2))
    have m1 := (min_le_right (1 / 3 : ℝ) _).trans (min_le_right (ε₀ / 2) (ε₁ / 2))
    rcases hue with h | h
    · exact h0 (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hu.1])
    · exact h1 (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hu.2])
  obtain ⟨φ, hφ, hφg⟩ := Plane.exists_isotopy_squareArcs (harc hg hne hinj hin (.refl _ _)
      (.refl _ _)) (harc hvs (fun u hu => by
        rw [(hvd u (Ioo_subset_Icc_self hu)).deriv]
        exact fun e => (hτd u).ne' (congrArg Prod.snd e)) hvinj hvin hv0 hv1)
    hv0.eq_of_nhds hv1.eq_of_nhds hδ hδh fun u hu hue =>
      ⟨⟨u, hu, hδend u hu hue⟩, ⟨u, hu, (hδend u hu hue).symm⟩⟩
  refine ⟨φ, hφ, fun u hu => ?_⟩
  set h : ℝ → ℝ × ℝ := φ.toFun 1 ∘ g with hh
  have hφs := (φ.contMDiff 1).contDiff
  have hhd : HasDerivAt h (fderiv ℝ (φ.toFun 1) (g u) (deriv g u)) u :=
    (hφs.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt u
      (hd u (Ioo_subset_Icc_self hu))
  rw [hhd.deriv]
  set W := fderiv ℝ (φ.toFun 1) (g u) (deriv g u) with hW
  have hWne : W ≠ 0 := fun e => by
    have hφi := (φ.contMDiff_inv 1).contDiff
    have hc : HasDerivAt (φ.invFun 1 ∘ h) (fderiv ℝ (φ.invFun 1) (h u) W) u :=
      (hφi.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt u hhd
    rw [e, map_zero] at hc
    refine hne u hu (hc.congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)).deriv
    exact (φ.left_inv 1 (g x)).symm
  have hmem : ∀ x ∈ Icc (0 : ℝ) 1, ∃ y ∈ Icc (0 : ℝ) 1, h x = v y := fun x hx => by
    obtain ⟨y, hy, e⟩ := hφg.subset ⟨g x, mem_image_of_mem g hx, rfl⟩
    exact ⟨y, hy, e.symm⟩
  -- on the image the first coordinate varies less than a multiple of the height
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : ℝ, ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
      |(v x).1 - (v y).1| ≤ Λ * |τ x - τ y| := by
    have h1 : ContDiffOn ℝ 1 (fun u => (g u).1) (Icc (0 : ℝ) 1) := fun u hu =>
      ((hg u hu).fst.of_le (by simp)).contDiffWithinAt
    obtain ⟨K, hK⟩ := h1.exists_lipschitzOnWith one_ne_zero (convex_Icc _ _) isCompact_Icc
    obtain ⟨m, hm, hmd⟩ := isCompact_Icc.exists_forall_le' (a := 0)
      ((hτ.continuous_deriv (by simp)).continuousOn (s := Icc (0 : ℝ) 1)) fun u _ => hτd u
    refine ⟨(K : ℝ) / m, fun x hx y hy => ?_⟩
    have hlip : |(g x).1 - (g y).1| ≤ (K : ℝ) * |x - y| := by
      simpa [Real.dist_eq] using hK.dist_le_mul x hx y hy
    have hexp : m * |x - y| ≤ |τ x - τ y| := by
      have key : ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, a ≤ b → m * (b - a) ≤ τ b - τ a :=
        (convex_Icc _ _).mul_sub_le_image_sub_of_le_deriv hτ.continuous.continuousOn
          (hτ.differentiable (by simp)).differentiableOn fun c hc => hmd c (interior_subset hc)
      rcases le_total x y with hxy | hxy
      · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hxy), abs_sub_comm,
          abs_of_nonneg (sub_nonneg.2 (hτm.monotone hxy))]
        exact key x hx y hy hxy
      · rw [abs_of_nonneg (sub_nonneg.2 hxy), abs_of_nonneg (sub_nonneg.2 (hτm.monotone hxy))]
        exact key y hy x hx hxy
    rw [div_mul_eq_mul_div, le_div_iff₀ hm]
    calc |(g x).1 - (g y).1| * m ≤ (K : ℝ) * |x - y| * m :=
          mul_le_mul_of_nonneg_right hlip hm.le
      _ = (K : ℝ) * (m * |x - y|) := by ring
      _ ≤ (K : ℝ) * |τ x - τ y| := mul_le_mul_of_nonneg_left hexp K.coe_nonneg
  -- the height increases
  have hfix : ∀ x, g x ∉ Plane.openSquare → h x = g x := fun x hx =>
    φ.fixed 1 _ fun hs => hx (hφ hs)
  have hmono : StrictMonoOn (fun x => (h x).2) (Icc 0 1) := by
    refine ContinuousOn.strictMonoOn_of_injOn_Icc zero_le_one ?_
      ((hφs.continuous.comp_continuousOn fun x hx => (hg x hx).continuousAt.continuousWithinAt
        ).snd) fun x hx y hy e => ?_
    · rw [hfix 0 fun hm => by simp [Plane.openSquare, h01] at hm,
        hfix 1 fun hm => by simp [Plane.openSquare, h10] at hm, h01]
      exact h11.1.le
    · obtain ⟨a, ha, ea⟩ := hmem x hx
      obtain ⟨b, hb, eb⟩ := hmem y hy
      obtain rfl : a = b := hτm.injective (by simpa [ea, eb, hv] using e)
      exact hinj hx hy (LeftInverse.injective (φ.left_inv 1) (ea.trans eb.symm))
  have hsl := hasDerivAt_iff_tendsto_slope.1 hhd
  have huI := Ioo_subset_Icc_self hu
  have hnear : ∀ᶠ x in 𝓝[≠] u, x ∈ Icc (0 : ℝ) 1 :=
    nhdsWithin_le_nhds (Icc_mem_nhds hu.1 hu.2)
  have hsl2 : Tendsto (fun x => slope (fun x => (h x).2) u x) (𝓝[≠] u) (𝓝 W.2) :=
    ((continuous_snd.tendsto W).comp hsl).congr fun x => by
      simp [slope_def_module]
  have hsl1 : Tendsto (fun x => slope (fun x => (h x).1) u x) (𝓝[≠] u) (𝓝 W.1) :=
    ((continuous_fst.tendsto W).comp hsl).congr fun x => by
      simp [slope_def_module]
  have hW2 : 0 ≤ W.2 := by
    refine ge_of_tendsto hsl2 ?_
    filter_upwards [hnear, self_mem_nhdsWithin] with x hx hxu
    rcases lt_or_gt_of_ne (show x ≠ u from hxu) with hlt | hlt
    · rw [slope_def_field]
      exact div_nonneg_of_nonpos (sub_nonpos.2 (hmono hx huI hlt).le) (sub_nonpos.2 hlt.le)
    · rw [slope_def_field]
      exact div_nonneg (sub_nonneg.2 (hmono huI hx hlt).le) (sub_nonneg.2 hlt.le)
  refine hW2.lt_of_ne fun e0 => hWne (Prod.ext ?_ e0.symm)
  have hle : |W.1| ≤ Λ * |W.2| := by
    refine le_of_tendsto_of_tendsto hsl1.abs (hsl2.abs.const_mul Λ) ?_
    filter_upwards [hnear] with x hx
    obtain ⟨a, ha, ea⟩ := hmem x hx
    obtain ⟨b, hb, eb⟩ := hmem u huI
    simp only [slope_def_field, abs_div, ← mul_div_assoc, ea, eb]
    exact div_le_div_of_nonneg_right (hΛ a ha b hb) (abs_nonneg _)
  rw [← e0, abs_zero, mul_zero] at hle
  exact abs_nonpos_iff.1 hle

/-- **The leg made rising.** -/
theorem IsLegArc.exists_isotopy_rising {L R B T e s₀ s₁ : ℝ} {γ : ℝ → ℝ × ℝ}
    (h : IsLegArc L R B T e s₀ s₁ γ) :
    ∃ ψ : Clasper.SupportedIsotopy 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ), ψ.support ⊆ legRegion L R B T e ∧
      ∀ s ∈ Icc s₁ 1, 0 < (derivWithin (ψ.toFun 1 ∘ γ) (Icc s₀ 1) s).2 := by
  obtain ⟨w, sE, hw, hwe, hsE, hzero, hfall, hpos, hneg, hgermr⟩ := h.exists_crossing
  set ρ := ramp L R B T w with hρdef
  have hρ : ContDiff ℝ ∞ ρ := contDiff_ramp
  have hρm : ∀ t, ρ t ∈ Icc L R := ramp_mem h.left_lt.le
  have hρ1 : ∀ t, ρ t < 1 := fun t => (hρm t).2.trans_lt h.lt_one
  have he1 : e < 1 := by
    have := (h.inside sE hsE).1.2
    linarith [this.1, this.2]
  set D := derivWithin γ (Icc s₀ 1) with hDdef
  set c := sE - s₁ with hcdef
  have hc : 0 < c := sub_pos.2 hsE.1
  set aff : ℝ → ℝ := fun u => s₁ + u * c with haff
  have haffI : ∀ u ∈ Icc (0 : ℝ) 1, aff u ∈ Icc s₁ sE := fun u hu => by
    constructor <;> simp only [haff, hcdef] <;> nlinarith [hu.1, hu.2]
  have haffo : ∀ u ∈ Icc (0 : ℝ) 1, aff u ∈ Ioo s₀ 1 := fun u hu =>
    ⟨h.start_lt.trans_le (haffI u hu).1, (haffI u hu).2.trans_lt hsE.2⟩
  have haffd : ∀ u, HasDerivAt aff c u := fun u => by
    simpa [haff] using ((hasDerivAt_id u).mul_const c).const_add s₁
  set g : ℝ → ℝ × ℝ := fun u => stripCoord ρ e (γ (aff u)) with hgdef
  have hS := contDiff_stripCoord (e := e) hρ hρ1
  have hgd : ∀ u ∈ Icc (0 : ℝ) 1, HasDerivAt g
      (fderiv ℝ (stripCoord ρ e) (γ (aff u)) (c • D (aff u))) u := fun u hu =>
    (hS.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt u
      ((h.hasDerivAt (haffo u hu)).scomp u (haffd u))
  have hgne : ∀ u ∈ Ioo (0 : ℝ) 1, deriv g u ≠ 0 := fun u hu e0 => by
    have huI := Ioo_subset_Icc_self hu
    have h1 : HasDerivAt g 0 u := e0 ▸ (hgd u huI).differentiableAt.hasDerivAt
    have h2 : HasDerivAt (riseStripPoint ρ e ∘ g) (fderiv ℝ (riseStripPoint ρ e) (g u) 0) u :=
      ((contDiff_riseStripPoint hρ).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt u h1
    rw [map_zero] at h2
    have h3 : riseStripPoint ρ e ∘ g = fun u => γ (aff u) :=
      funext fun x => riseStripPoint_stripCoord hρ1 he1 _
    rw [h3] at h2
    have h4 := h2.unique ((h.hasDerivAt (haffo u huI)).scomp u (haffd u))
    exact h.regular (aff u) ⟨(haffI u huI).1, (haffo u huI).2.le⟩
      ((smul_eq_zero.1 h4.symm).resolve_left hc.ne')
  have hginj : InjOn g (Icc 0 1) := fun x hx y hy e0 => by
    have e1 := congrArg (riseStripPoint ρ e) e0
    simp only [hgdef, riseStripPoint_stripCoord hρ1 he1] at e1
    have := h.injOn ⟨(haffI x hx).1, (haffo x hx).2.le⟩ ⟨(haffI y hy).1, (haffo y hy).2.le⟩ e1
    simpa [haff, hc.ne'] using this
  have hgin : ∀ u ∈ Ioo (0 : ℝ) 1, g u ∈ Plane.openSquare := fun u hu => by
    have h1 : aff u ∈ Ioo s₁ sE := by
      constructor <;> simp only [haff, hcdef] <;> nlinarith [hu.1, hu.2]
    obtain ⟨⟨⟨-, hx⟩, ht⟩, -⟩ := h.inside _ ⟨h1.1, h1.2.trans hsE.2⟩
    exact (stripCoord_mem hρ1 he1).2 ⟨⟨hpos _ ⟨h1.1.le, h1.2⟩, hx⟩, ht⟩
  have haff0 : aff 0 = s₁ := by simp [haff]
  have haff1 : aff 1 = sE := by simp [haff, hcdef]
  have hρe : ρ e = L := ramp_eq_lower hw (Or.inl hwe)
  obtain ⟨⟨⟨-, -⟩, hEe, hE1⟩, -⟩ := h.inside sE hsE
  have hgd₂ : ∀ u ∈ Icc (0 : ℝ) 1, (deriv g u).2 = 2 * (c * (D (aff u)).2 / (1 - e)) := fun u hu =>
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt u
      (hgd u hu).differentiableAt.hasDerivAt).unique
      (((((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt u
        ((h.hasDerivAt (haffo u hu)).scomp u (haffd u))).sub_const e).div_const
          (1 - e)).const_mul 2 |>.sub_const 1)
  have hgd₁ : (deriv g 1).1 < 0 := by
    have h1I : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
    have hq := (h.hasDerivAt (haffo 1 h1I)).scomp 1 (haffd 1)
    have hr : HasDerivAt (fun u => ρ (γ (aff u)).2)
        (deriv ρ (γ (aff 1)).2 * (c • D (aff 1)).2) 1 :=
      (hρ.differentiable (by simp) _).hasDerivAt.comp 1
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 1 hq)
    have hden := (sub_pos.2 (hρ1 (γ (aff 1)).2)).ne'
    have hfst : HasDerivAt (fun u => (g u).1) _ 1 :=
      (((((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 1 hq).sub hr).div
        (hr.const_sub 1) hden).const_mul 2).sub_const 1
    rw [show (deriv g 1).1 = _ from ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 1
      (hgd 1 h1I).differentiableAt.hasDerivAt).unique hfst]
    simp only [haff1, comp_apply, ContinuousLinearMap.coe_fst', Pi.sub_apply, hzero, sub_self,
      zero_mul, sub_zero, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    refine mul_neg_of_pos_of_neg two_pos (div_neg_of_neg_of_pos ?_ (sq_pos_of_ne_zero ?_))
    · exact mul_neg_of_neg_of_pos (by nlinarith) (sub_pos.2 (hρ1 _))
    · exact (sub_pos.2 (hρ1 _)).ne'
  obtain ⟨φ, hφ, hφr⟩ := exists_rising_squareArc (g := g) (U := aff ⁻¹' Ioo s₀ 1)
    (isOpen_Ioo.preimage (continuous_const.add (continuous_id.mul continuous_const))) haffo
    (fun u hu => (hS.contDiffAt.comp u (((h.contDiffOn (aff u) (Ioo_subset_Icc_self hu)).contDiffAt
      (Icc_mem_nhds hu.1 hu.2)).comp u
        (contDiff_const.add (contDiff_id.mul contDiff_const)).contDiffAt)).contDiffWithinAt)
    hgne hginj hgin
    (by
      simp only [hgdef, haff0, stripCoord, h.start_snd, hρe, mem_Ioo]
      have h1 := h.start_fst
      have h2 : (0 : ℝ) < 1 - L := by linarith [h.left_lt, h.lt_one]
      have h3 : 0 < ((γ s₁).1 - L) / (1 - L) := div_pos (by linarith [h1.1]) h2
      have h4 : ((γ s₁).1 - L) / (1 - L) < 1 := (div_lt_one h2).2 (by linarith [h1.2])
      constructor <;> linarith)
    (by simp [hgdef, haff0, stripCoord, h.start_snd])
    (by simp [hgdef, haff1, stripCoord, hzero])
    (by
      simp only [hgdef, haff1, stripCoord, mem_Ioo]
      have h2 : (0 : ℝ) < 1 - e := sub_pos.2 he1
      have h3 : 0 < ((γ sE).2 - e) / (1 - e) := div_pos (by linarith) h2
      have h4 : ((γ sE).2 - e) / (1 - e) < 1 := (div_lt_one h2).2 (by linarith)
      constructor <;> linarith)
    (by
      rw [hgd₂ 0 (left_mem_Icc.2 zero_le_one), haff0]
      exact mul_pos two_pos (div_pos (mul_pos hc h.start_rises) (sub_pos.2 he1)))
    (by
      rw [hgd₂ 1 (right_mem_Icc.2 zero_le_one), haff1]
      exact mul_pos two_pos
        (div_pos (mul_pos hc (hgermr sE (left_mem_Icc.2 hsE.2.le))) (sub_pos.2 he1)))
    hgd₁
  obtain ⟨ψ, hψs, hψt, -⟩ := φ.exists_push (j := riseStripPoint ρ e) isOpen_univ
    (fun _ _ => BoundarylessManifold.isInteriorPoint)
    (contDiff_riseStripPoint hρ).contMDiff.contMDiffOn
    ((LeftInverse.injective (stripCoord_riseStripPoint hρ1 he1)).injOn) (fun p _ => by
      have hinj : Injective (fderiv ℝ (riseStripPoint ρ e) p) := by
        have hcomp := ((hS.differentiable (by simp) _).hasFDerivAt.comp p
          ((contDiff_riseStripPoint (e := e) hρ).differentiable (by simp) p).hasFDerivAt).unique
          ((hasFDerivAt_id p).congr_of_eventuallyEq
            (Eventually.of_forall (stripCoord_riseStripPoint hρ1 he1)))
        exact LeftInverse.injective (g := fderiv ℝ (stripCoord ρ e) (riseStripPoint ρ e p))
          fun v => DFunLike.congr_fun hcomp v
      rw [mfderiv_eq_fderiv]
      exact ⟨hinj, (LinearMap.injective_iff_surjective
        (f := (fderiv ℝ (riseStripPoint ρ e) p).toLinearMap)).1 hinj⟩)
    (subset_univ _)
  have hsupp : ∀ q ∈ ψ.support, (ρ q.2 < q.1 ∧ q.1 < 1) ∧ e < q.2 ∧ q.2 < 1 := by
    rw [hψs]
    rintro _ ⟨p, hp, rfl⟩
    exact (stripCoord_mem hρ1 he1).1 ((stripCoord_riseStripPoint hρ1 he1 p).symm ▸ hφ hp)
  refine ⟨ψ, fun q hq => ?_, fun s hs => ?_⟩
  · obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hsupp q hq
    refine ⟨⟨⟨(hρm _).1.trans_lt h1, h2⟩, h3, h4⟩, fun hobs => ?_⟩
    rw [hρdef, ramp_eq_upper hw hobs.2] at h1
    exact h1.not_ge hobs.1.2
  have hus : UniqueDiffWithinAt ℝ (Icc s₀ 1) s :=
    uniqueDiffOn_Icc (h.start_lt.trans h.start_lt_one) s ⟨h.start_lt.le.trans hs.1, hs.2⟩
  -- off the support nothing changes
  have hoff : γ s ∉ ψ.support →
      derivWithin (ψ.toFun 1 ∘ γ) (Icc s₀ 1) s = D s := fun hns => by
    refine EventuallyEq.derivWithin_eq ?_ (ψ.fixed 1 _ hns)
    filter_upwards [((h.contDiffOn.continuousOn s ⟨h.start_lt.le.trans hs.1, hs.2⟩).tendsto
      ).eventually (ψ.isCompact_support.isClosed.isOpen_compl.mem_nhds hns)] with x hx
    exact ψ.fixed 1 _ hx
  rcases hs.1.eq_or_lt with rfl | hs1
  · rw [hoff fun h' => by linarith [(hsupp _ h').2.1, h.start_snd]]
    exact h.start_rises
  rcases le_or_gt sE s with hsE' | hsE'
  · rw [hoff fun h' => ?_]
    · exact hgermr s ⟨hsE', hs.2⟩
    · rcases hsE'.eq_or_lt with rfl | hlt
      · exact (hsupp _ h').1.1.ne' hzero
      · exact (hsupp _ h').1.1.not_gt (hneg s ⟨hlt, hs.2⟩)
  · set u := (s - s₁) / c with hu
    have huI : u ∈ Ioo (0 : ℝ) 1 :=
      ⟨div_pos (by linarith) hc, (div_lt_one hc).2 (by rw [hcdef]; linarith)⟩
    have hW := hφr u huI
    set W := deriv (φ.toFun 1 ∘ g) u
    have hφg : HasDerivAt (φ.toFun 1 ∘ g) W u :=
      (((φ.contMDiff 1).contDiff.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt u
        (hgd u (Ioo_subset_Icc_self huI))).differentiableAt.hasDerivAt
    have hback : HasDerivAt (fun x => (x - s₁) / c) (1 / c) s :=
      ((hasDerivAt_id s).sub_const s₁).div_const c
    have hh : HasDerivAt (fun x => (ψ.toFun 1 (γ x)).2) ((1 - e) * (1 / c * W.2 / 2)) s := by
      have e1 : (fun x => (ψ.toFun 1 (γ x)).2) = fun x =>
          e + (1 - e) * (((φ.toFun 1 (g ((x - s₁) / c))).2 + 1) / 2) := funext fun x => by
        have ex : aff ((x - s₁) / c) = x := by
          simp [haff]
          field_simp
          ring
        show (ψ.toFun 1 (γ x)).2 = _
        rw [show γ x = riseStripPoint ρ e (stripCoord ρ e (γ x)) from
            (riseStripPoint_stripCoord hρ1 he1 _).symm, hψt 1 _ (mem_univ _)]
        simp only [riseStripPoint, hgdef, ex]
      rw [e1]
      have h1 : HasDerivAt (fun x => (φ.toFun 1 (g ((x - s₁) / c))).2) (1 / c * W.2) s :=
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s
          (hφg.scomp_of_eq s hback hu)).congr_deriv (by simp)
      exact (((h1.add_const 1).div_const 2).const_mul (1 - e)).const_add e
    have hd : HasDerivWithinAt (ψ.toFun 1 ∘ γ)
        (derivWithin (ψ.toFun 1 ∘ γ) (Icc s₀ 1) s) (Icc s₀ 1) s :=
      (((ψ.contMDiff 1).contDiff.differentiable (by simp) _).comp_differentiableWithinAt s
        ((h.contDiffOn s ⟨h.start_lt.le.trans hs.1, hs.2⟩).differentiableWithinAt
          (by simp))).hasDerivWithinAt
    rw [show (derivWithin (ψ.toFun 1 ∘ γ) (Icc s₀ 1) s).2 = (1 - e) * (1 / c * W.2 / 2) from
      hus.eq_deriv _ ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt s hd)
        hh.hasDerivWithinAt]
    exact mul_pos (sub_pos.2 he1) (div_pos (mul_pos (one_div_pos.2 hc) hW) two_pos)

end DefectTQFT.FRS

end
