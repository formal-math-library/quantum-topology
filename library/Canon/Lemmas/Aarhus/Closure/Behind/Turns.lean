/-
Curves that return behind the strings give the link of a normal picture with the same strands.
-/
import Canon.Lemmas.Aarhus.Closure.Behind.Return
import Canon.Lemmas.Aarhus.Closure.Unique

/-!
# Returning behind the strings

A curve whose returning part turns twice, below and above the box, and passes the box behind the
strings is turned by a change of parameter at prescribed times. Its returning arcs then are of the
kind `Aarhus.Closure.IsBehind`, so that its link is the one of every normal picture with the same
part in the box.

* `Aarhus.Closure.IsTurning`: such a returning part of one curve.
* `Aarhus.Closure.IsTurning.exists_param`: the change of parameter.
* `Aarhus.Closure.IsRoomy.curveIsotopic_turning`: the isotopy.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff Real

noncomputable section

namespace Aarhus.Closure

/-- During the times of `(π, 2π)` the curve runs in the plane `x = x₀`, down below the height `0`
until `u₁`, up behind the box until `u₂` and down again above the height `h`. -/
structure IsTurning (x₀ h : ℝ) (μ : ℝ → ℝ × ℝ × ℝ) (u₁ u₂ : ℝ) : Prop where
  pi_lt : π < u₁
  lt : u₁ < u₂
  lt_two_pi : u₂ < 2 * π
  plane : ∀ t ∈ Ioo π (2 * π), (μ t).1 = x₀
  down : ∀ t ∈ Ioo π u₁, deriv (height μ) t < 0
  up : ∀ t ∈ Ioo u₁ u₂, 0 < deriv (height μ) t
  down' : ∀ t ∈ Ioo u₂ (2 * π), deriv (height μ) t < 0
  below : ∀ t ∈ Ioc π u₁, height μ t < 0
  above : ∀ t ∈ Ico u₂ (2 * π), h < height μ t
  depth : ∀ t ∈ Ioo π (2 * π), height μ t ∈ Icc 0 h → 1 ≤ (μ t).2.1

/-- The affine function of positive slope through `(c, u)`. -/
theorem exists_affine {s : ℝ} (hs : 0 < s) (c u : ℝ) :
    ∃ ℓ : ℝ → ℝ, ContDiff ℝ ∞ ℓ ∧ (∀ t, 0 < deriv ℓ t) ∧ ∀ t, ℓ t = u + s * (t - c) := by
  refine ⟨fun t => u + s * (t - c),
    contDiff_const.add (contDiff_const.mul (contDiff_id.sub contDiff_const)), fun t => ?_,
    fun _ => rfl⟩
  have hd : HasDerivAt (fun t => u + s * (t - c)) s t :=
    ((((hasDerivAt_id' t).sub_const c).const_mul s).congr_deriv (mul_one _)).const_add u
  rwa [hd.deriv]

/-- **The turns at prescribed times.** -/
theorem IsTurning.exists_param {x₀ h : ℝ} {μ : ℝ → ℝ × ℝ × ℝ} {u₁ u₂ : ℝ}
    (hμ : IsTurning x₀ h μ u₁ u₂) (hc : ContDiff ℝ ∞ μ) {δ : ℝ} (hδ : 0 < δ) (hδπ : 8 * δ ≤ π) :
    ∃ (θ : ℝ → ℝ) (d : ℝ), 0 < d ∧ ContDiff ℝ ∞ θ ∧ (∀ t, 0 < deriv θ t) ∧
      (∀ t, θ (t + 2 * π) = θ t + 2 * π) ∧
      (∀ t ∈ Icc 0 (2 * π), t ≤ π + d ∨ 2 * π - d ≤ t → θ t = t) ∧
      (∀ t ∈ Ioc π (π + 2 * δ), θ t ∈ Ioo π u₁) ∧
      (∀ t ∈ Icc (π + 3 * δ) (2 * π - 3 * δ), θ t ∈ Ioo u₁ u₂) ∧
      (∀ t ∈ Ico (2 * π - 2 * δ) (2 * π), θ t ∈ Ioo u₂ (2 * π)) ∧
      (∀ t ∈ Ioc π (π + 3 * δ), height μ (θ t) < 0) ∧
      ∀ t ∈ Ico (2 * π - 3 * δ) (2 * π), h < height μ (θ t) := by
  have hπ := Real.pi_pos
  have h1 := hμ.pi_lt
  have h2 := hμ.lt
  have h3 := hμ.lt_two_pi
  have hZ : ContDiff ℝ ∞ (height μ) := contDiff_height hc
  obtain ⟨κ, ⟨hk1, hk2, hk3, hk4, hk5⟩, hκ⟩ : ∃ κ : ℝ, (π < u₁ - κ ∧ u₁ + κ < u₂ - κ ∧
      u₂ + κ < 2 * π ∧ height μ (u₁ + κ) < 0 ∧ h < height μ (u₂ - κ)) ∧ 0 < κ := by
    have hev : ∀ᶠ κ in 𝓝 (0 : ℝ), π < u₁ - κ ∧ u₁ + κ < u₂ - κ ∧ u₂ + κ < 2 * π ∧
        height μ (u₁ + κ) < 0 ∧ h < height μ (u₂ - κ) := by
      refine ((continuous_const.sub continuous_id).continuousAt.eventually_const_lt
        (by simpa using h1)).and ((((continuous_const.add continuous_id).sub
          (continuous_const.sub continuous_id)).continuousAt.eventually_lt_const
            (show u₁ + (0 : ℝ) - (u₂ - 0) < 0 by linarith)).mono (fun _ h' => sub_neg.1 h')
        |>.and (((continuous_const.add continuous_id).continuousAt.eventually_lt_const
          (by simpa using h3)).and
        (((hZ.continuous.comp (continuous_const.add continuous_id)).continuousAt
          |>.eventually_lt_const (by simpa using hμ.below u₁ ⟨h1, le_rfl⟩)).and
        ((hZ.continuous.comp (continuous_const.sub continuous_id)).continuousAt
          |>.eventually_const_lt (by simpa using hμ.above u₂ ⟨le_rfl, h3⟩)))))
    exact ((hev.filter_mono (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).and
      self_mem_nhdsWithin).exists
  have hs : 0 < 2 * κ / δ := by positivity
  obtain ⟨ℓ₁, hℓ₁, hℓ₁d, hℓ₁e⟩ := exists_affine hs (π + 5 * δ / 2) u₁
  obtain ⟨ℓ₂, hℓ₂, hℓ₂d, hℓ₂e⟩ := exists_affine hs (2 * π - 5 * δ / 2) u₂
  have e1 : ℓ₁ (π + 2 * δ) = u₁ - κ := by rw [hℓ₁e]; field_simp; ring
  have e1' : ℓ₁ (π + 3 * δ) = u₁ + κ := by rw [hℓ₁e]; field_simp; ring
  have e2 : ℓ₂ (2 * π - 3 * δ) = u₂ - κ := by rw [hℓ₂e]; field_simp; ring
  have e2' : ℓ₂ (2 * π - 2 * δ) = u₂ + κ := by rw [hℓ₂e]; field_simp; ring
  obtain ⟨f₁, d₁, hd₁, hf₁, hf₁d, hl₁, hr₁⟩ := exists_join contDiff_id (fun t => by simp)
    hℓ₁ hℓ₁d (show π < π + 2 * δ by linarith) (by rw [e1]; exact hk1)
  have f₁3 : f₁ (π + 3 * δ) = u₁ + κ := by rw [hr₁ _ (by linarith), e1']
  obtain ⟨f₂, d₂, hd₂, hf₂, hf₂d, hl₂, hr₂⟩ := exists_join hf₁ hf₁d hℓ₂ hℓ₂d
    (show π + 3 * δ < 2 * π - 3 * δ by linarith) (by rw [f₁3, e2]; exact hk2)
  have f₂2 : f₂ (2 * π - 2 * δ) = u₂ + κ := by rw [hr₂ _ (by linarith), e2']
  obtain ⟨f, d₃, hd₃, hf, hfd, hl₃, hr₃⟩ := exists_join hf₂ hf₂d contDiff_id (fun t => by simp)
    (show 2 * π - 2 * δ < 2 * π by linarith) (by rw [f₂2]; exact hk3)
  have hlow : ∀ t, t ≤ π + min d₁ δ → f t = t := fun t ht => by
    have := min_le_left d₁ δ
    have := min_le_right d₁ δ
    rw [hl₃ t (by linarith), hl₂ t (by linarith), hl₁ t (by linarith)]
    rfl
  obtain ⟨θ, hθ, hθd, hθp, hθe⟩ := exists_periodic_param hf (fun t _ => hfd t)
    (lt_min (lt_min hd₁ hδ) hd₃) fun t ht => by
      rw [abs_lt] at ht
      have := min_le_left (min d₁ δ) d₃
      have := min_le_right (min d₁ δ) d₃
      rw [hr₃ _ (by linarith), hlow t (by linarith)]
      rfl
  have hm : StrictMono θ := strictMono_of_deriv_pos hθd
  have hat : ∀ t ∈ Icc 0 (2 * π), θ t = f t := fun t ht => hθe ht
  have v0 : θ π = π := by rw [hat π ⟨hπ.le, by linarith⟩, hlow π (by linarith [lt_min hd₁ hδ])]
  have v1 : θ (π + 2 * δ) = u₁ - κ := by
    rw [hat _ ⟨by linarith, by linarith⟩, hl₃ _ (by linarith), hl₂ _ (by linarith),
      hr₁ _ (by linarith), e1]
  have v1' : θ (π + 3 * δ) = u₁ + κ := by
    rw [hat _ ⟨by linarith, by linarith⟩, hl₃ _ (by linarith), hl₂ _ (by linarith), f₁3]
  have v2 : θ (2 * π - 3 * δ) = u₂ - κ := by
    rw [hat _ ⟨by linarith, by linarith⟩, hl₃ _ (by linarith), hr₂ _ (by linarith), e2]
  have v2' : θ (2 * π - 2 * δ) = u₂ + κ := by
    rw [hat _ ⟨by linarith, by linarith⟩, hl₃ _ (by linarith), f₂2]
  have v3 : θ (2 * π) = 2 * π := by
    rw [hat _ ⟨by linarith, le_rfl⟩, hr₃ _ (by linarith)]
    rfl
  have hmid : StrictMonoOn (height μ) (Icc u₁ u₂) := strictMonoOn_of_deriv_pos (convex_Icc _ _)
    hZ.continuous.continuousOn (fun x hx => hμ.up x (by rwa [interior_Icc] at hx))
  refine ⟨θ, min (min d₁ δ) d₃, lt_min (lt_min hd₁ hδ) hd₃, hθ, hθd, hθp, fun t ht h' => ?_,
    fun t ht => ⟨v0 ▸ hm ht.1, by linarith [v1 ▸ hm.monotone ht.2]⟩,
    fun t ht => ⟨by linarith [v1' ▸ hm.monotone ht.1], by linarith [v2 ▸ hm.monotone ht.2]⟩,
    fun t ht => ⟨by linarith [v2' ▸ hm.monotone ht.1], v3 ▸ hm ht.2⟩, fun t ht => ?_,
    fun t ht => ?_⟩
  · rw [hat t ht]
    rcases h' with h' | h'
    · exact hlow t (by linarith [min_le_left (min d₁ δ) d₃])
    · rw [hr₃ t (by linarith [min_le_right (min d₁ δ) d₃])]
      rfl
  · have hup : θ t ≤ u₁ + κ := v1' ▸ hm.monotone ht.2
    rcases le_or_gt (θ t) u₁ with h' | h'
    · exact hμ.below _ ⟨v0 ▸ hm ht.1, h'⟩
    · exact (hmid.monotoneOn ⟨h'.le, by linarith⟩ ⟨by linarith, by linarith⟩ hup).trans_lt hk4
  · have hlo : u₂ - κ ≤ θ t := v2 ▸ hm.monotone ht.1
    rcases le_or_gt u₂ (θ t) with h' | h'
    · exact hμ.above _ ⟨h', v3 ▸ hm ht.2⟩
    · exact hk5.trans_le (hmid.monotoneOn ⟨by linarith, by linarith⟩ ⟨by linarith, h'.le⟩ hlo)

variable {n : ℕ} {p : Fin n → ℝ} {h δ : ℝ} {γ μ : Fin n → ℝ → ℝ × ℝ × ℝ}

/-- **Closing behind the strings gives the same link.** Curves which turn behind the strings and
agree with a normal picture on the marked times and near them give a link isotopic to the one of
the picture. -/
theorem IsRoomy.curveIsotopic_turning (hR : IsRoomy p h δ γ) (hμ : IsLinkCurves μ)
    (he : ∀ i, EqOn (μ i) (γ i) (Icc 0 π))
    (hends : ∀ i, (μ i =ᶠ[𝓝 π] γ i) ∧ μ i =ᶠ[𝓝 (2 * π)] γ i)
    (hturn : ∀ i, ∃ u₁ u₂, IsTurning (p i) h (μ i) u₁ u₂) : CurveIsotopic γ μ := by
  have hP := hR.normal.picture
  have hδ := hR.delta_pos
  have hN : IsNormal p h δ γ := hR.normal.mono hδ (by linarith)
  choose u₁ u₂ hu using hturn
  choose θ d hd hθ hθd hθp hθid hm₁ hm₂ hm₃ hlo hhi using fun i =>
    (hu i).exists_param (hμ.contDiff i) hδ hR.le_pi
  set η : Fin n → ℝ → ℝ × ℝ × ℝ := fun i t => μ i (θ i t) with hη
  obtain ⟨_, hηl, hiso⟩ := hμ.exists_reparam hθ hθd hθp
  have hm : ∀ i, StrictMono (θ i) := fun i => strictMono_of_deriv_pos (hθd i)
  have hfix : ∀ i, θ i π = π ∧ θ i (2 * π) = 2 * π := fun i =>
    ⟨hθid i π ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩ (Or.inl (by linarith [hd i])),
      hθid i _ ⟨Real.two_pi_pos.le, le_rfl⟩ (Or.inr (by linarith [hd i]))⟩
  have hmaps : ∀ i, ∀ t ∈ Ioo π (2 * π), θ i t ∈ Ioo π (2 * π) := fun i t ht =>
    ⟨(hfix i).1 ▸ hm i ht.1, (hfix i).2 ▸ hm i ht.2⟩
  have hderiv : ∀ i t, deriv (height (η i)) t = deriv (height (μ i)) (θ i t) * deriv (θ i) t :=
    fun i t => (((contDiff_height (hμ.contDiff i)).differentiable (by simp) _).hasDerivAt.comp t
      (((hθ i).differentiable (by simp)) t).hasDerivAt).deriv
  have hB : IsBehind p h δ η :=
    { plane := fun i t ht => (hu i).plane _ (hmaps i t ht)
      first := fun i t ht => by
        rw [hderiv]; exact mul_neg_of_neg_of_pos ((hu i).down _ (hm₁ i t ht)) (hθd i t)
      second := fun i t ht => by
        rw [hderiv]; exact mul_pos ((hu i).up _ (hm₂ i t ht)) (hθd i t)
      third := fun i t ht => by
        rw [hderiv]; exact mul_neg_of_neg_of_pos ((hu i).down' _ (hm₃ i t ht)) (hθd i t)
      below := hlo
      above := hhi
      depth := fun i t ht hz => (hu i).depth _ (hmaps i t ht) hz }
  obtain ⟨σ, ⟨hσd, hσe⟩, hσ⟩ : ∃ σ : ℝ, ((σ ≤ δ / 4 ∧ σ ≤ π) ∧ ∀ i, σ ≤ d i ∧
      (∀ t, |t - π| < σ → μ i t = γ i t) ∧ ∀ t, |t - 2 * π| < σ → μ i t = γ i t) ∧ 0 < σ := by
    have hev : ∀ᶠ σ in 𝓝[>] (0 : ℝ), (σ ≤ δ / 4 ∧ σ ≤ π) ∧ ∀ i, σ ≤ d i ∧
        (∀ t, |t - π| < σ → μ i t = γ i t) ∧ ∀ t, |t - 2 * π| < σ → μ i t = γ i t := by
      have hle : ∀ {c : ℝ}, 0 < c → ∀ᶠ σ in 𝓝[>] (0 : ℝ), σ ≤ c := fun hc =>
        (eventually_le_nhds hc).filter_mono nhdsWithin_le_nhds
      refine ((hle (by linarith)).and (hle Real.pi_pos)).and (eventually_all.2 fun i => ?_)
      obtain ⟨e₁, he₁, hb₁⟩ := Metric.eventually_nhds_iff.1 (hends i).1
      obtain ⟨e₂, he₂, hb₂⟩ := Metric.eventually_nhds_iff.1 (hends i).2
      filter_upwards [hle (hd i), hle he₁, hle he₂] with σ s1 s2 s3
      exact ⟨s1, fun t ht => hb₁ (by rw [Real.dist_eq]; linarith),
        fun t ht => hb₂ (by rw [Real.dist_eq]; linarith)⟩
    exact (hev.and self_mem_nhdsWithin).exists
  have hnear : ∀ i, ∀ t ∈ Ioo π (π + σ) ∪ Ioo (2 * π - σ) (2 * π), η i t = γ i t := by
    intro i t ht
    obtain ⟨s1, s2, s3⟩ := hσe i
    have hI : t ∈ Icc 0 (2 * π) := by
      rcases ht with ht | ht <;>
        exact ⟨by linarith [ht.1, Real.pi_pos, hσd.2], by linarith [ht.2, hσd.2]⟩
    simp only [hη]
    rcases ht with ht | ht
    · rw [hθid i t hI (Or.inl (by linarith [ht.2]))]
      exact s2 t (abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    · rw [hθid i t hI (Or.inr (by linarith [ht.1]))]
      exact s3 t (abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  obtain ⟨ε, hε, hsep, hεp⟩ := exists_spacing hP.inj hP.mem
  obtain ⟨η₀, η₁, hη₀, hη₁, hi⟩ := hR.returnIsotopic_standard hε hsep hεp
  obtain ⟨η', η₁', hη', hη₁', hi'⟩ :=
    hB.returnIsotopic hN hR.le_pi hε hsep hηl hσ hσd.1 hnear
  have hret : IsReturn γ η η := ⟨hηl, fun i => ⟨fun t ht => by
    show μ i (θ i t) = _
    rw [hθid i t ⟨ht.1, by linarith [ht.2, Real.pi_pos]⟩ (Or.inl (by linarith [ht.2, hd i]))]
    exact he i ht, fun _ _ => rfl⟩⟩
  obtain rfl := hη₀.unique hR.normal.isReturn (fun _ _ _ => rfl) fun _ _ _ => rfl
  obtain rfl := hη'.unique hret (fun _ _ _ => rfl) fun _ _ _ => rfl
  obtain rfl := hη₁.unique hη₁' (fun _ _ _ => rfl) fun _ _ _ => rfl
  exact (hi.trans hi'.symm).trans ⟨hηl, hμ, hiso.symm⟩

end Aarhus.Closure

end
