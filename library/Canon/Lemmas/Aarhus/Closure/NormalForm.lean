/-
The normal form of a closure picture.
-/
import Canon.Lemmas.Aarhus.Closure.Vertical
import Canon.Lemmas.Analysis.MonotoneInterpolation

/-!
# Normal closure pictures

In a normal picture the marks are `0` and `π` and near them the curve runs down the vertical line
through `p i` with unit speed.

* `Aarhus.Closure.IsNormal`: normal pictures.
* `Aarhus.Closure.exists_normal`: a picture that is vertical at the faces becomes normal by a
  change of parameter.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff Real

noncomputable section

namespace Aarhus.Closure

variable {n : ℕ}

/-- A picture with the marks `0` and `π` that runs straight down with unit speed within the time
`δ` of them. -/
structure IsNormal (p : Fin n → ℝ) (h δ : ℝ) (γ : Fin n → ℝ → ℝ × ℝ × ℝ) : Prop where
  picture : IsClosurePicture p h γ (fun _ => 0) (fun _ => π)
  delta_pos : 0 < δ
  top_line : ∀ i t, |t| ≤ δ → γ i t = (p i, 0, h - t)
  bottom_line : ∀ i t, |t - π| ≤ δ → γ i t = (p i, 0, π - t)

theorem IsNormal.mono {p : Fin n → ℝ} {h δ δ' : ℝ} {γ : Fin n → ℝ → ℝ × ℝ × ℝ}
    (hN : IsNormal p h δ γ) (h0 : 0 < δ') (hle : δ' ≤ δ) : IsNormal p h δ' γ :=
  ⟨hN.picture, h0, fun i t ht => hN.top_line i t (ht.trans hle),
    fun i t ht => hN.bottom_line i t (ht.trans hle)⟩

/-- A function with negative derivative at `τ` is, near `τ`, the decreasing affine function of a
parameter. -/
theorem exists_affine_param {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {τ : ℝ} (hd : deriv f τ < 0)
    (c₀ : ℝ) : ∃ ψ : ℝ → ℝ, TangleB.IsIncrDiffeo ψ ∧ ψ c₀ = τ ∧
      ∀ᶠ t in 𝓝 c₀, f (ψ t) = f τ + c₀ - t := by
  have hU : IsOpen {x | deriv f x < 0} :=
    isOpen_lt (hf.continuous_deriv (by simp)) continuous_const
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU τ hd
  have hIU : Icc (τ - ε / 2) (τ + ε / 2) ⊆ {x | deriv f x < 0} := fun x hx =>
    hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hx.1, hx.2])
  have hd' : ∀ x, deriv (fun x => f τ + c₀ - f x) x = -deriv f x := fun x =>
    ((((hf.differentiable (by simp)) x).hasDerivAt).const_sub (f τ + c₀)).deriv
  obtain ⟨g, hg, hgf⟩ := TangleB.IsIncrDiffeo.exists_extension
    (show τ - ε / 2 ≤ τ + ε / 2 by linarith) hU hIU ((contDiff_const.sub hf).contDiffOn)
    (fun x hx => by rw [hd']; exact neg_pos.2 (hIU hx))
  have hτI : τ ∈ Icc (τ - ε / 2) (τ + ε / 2) := ⟨by linarith, by linarith⟩
  have hψτ : invFun g c₀ = τ := by
    have e : g τ = c₀ := by rw [hgf hτI]; simp
    rw [← e, hg.invFun_apply]
  refine ⟨invFun g, hg.invFun, hψτ, ?_⟩
  filter_upwards [hg.invFun.contDiff.continuous.continuousAt.eventually_mem
    (show Icc (τ - ε / 2) (τ + ε / 2) ∈ 𝓝 (invFun g c₀) by
      rw [hψτ]; exact Icc_mem_nhds (by linarith) (by linarith))] with t ht
  have e := hg.apply_invFun t
  rw [hgf ht] at e
  linarith

/-- Two increasing diffeomorphisms are joined by a third if the first is below the second at the
chosen times. -/
theorem exists_join {ψ₀ ψ₁ : ℝ → ℝ} (hs₀ : ContDiff ℝ ∞ ψ₀) (hd₀ : ∀ t, 0 < deriv ψ₀ t)
    (hs₁ : ContDiff ℝ ∞ ψ₁) (hd₁ : ∀ t, 0 < deriv ψ₁ t) {c₀ c₁ : ℝ} (hc : c₀ < c₁)
    (h : ψ₀ c₀ < ψ₁ c₁) :
    ∃ (φ : ℝ → ℝ) (d : ℝ), 0 < d ∧ ContDiff ℝ ∞ φ ∧ (∀ t, 0 < deriv φ t) ∧
      (∀ t ≤ c₀ + d, φ t = ψ₀ t) ∧ ∀ t, c₁ - d ≤ t → φ t = ψ₁ t := by
  set m := ψ₁ c₁ - ψ₀ c₀ with hm
  have hmp : 0 < m := sub_pos.2 h
  set L := c₁ - c₀ with hL
  have hLp : 0 < L := sub_pos.2 hc
  set ℓ : ℝ → ℝ := fun t => ψ₀ c₀ + m / 3 + m / (3 * L) * (t - c₀) with hℓ
  have hℓs : ContDiff ℝ ∞ ℓ :=
    contDiff_const.add (contDiff_const.mul (contDiff_id.sub contDiff_const))
  have hℓd : ∀ t, 0 < deriv ℓ t := by
    intro t
    have hD : HasDerivAt ℓ (m / (3 * L)) t :=
      (((hasDerivAt_id' t).sub_const c₀).const_mul _ |>.const_add _).congr_deriv (mul_one _)
    rw [hD.deriv]
    positivity
  have hev : ∀ᶠ d in 𝓝 (0 : ℝ), ψ₀ (c₀ + 2 * d) < ψ₀ c₀ + m / 3 ∧
      ψ₁ c₁ - m / 3 < ψ₁ (c₁ - 2 * d) ∧ 4 * d < L := by
    refine ((hs₀.continuous.comp (continuous_const.add
        (continuous_const.mul continuous_id))).continuousAt.eventually_lt_const ?_).and
      (((hs₁.continuous.comp (continuous_const.sub
        (continuous_const.mul continuous_id))).continuousAt.eventually_const_lt ?_).and
        ((continuous_const.mul continuous_id).continuousAt.eventually_lt_const ?_)) <;>
      simp [hmp, hLp]
  obtain ⟨d, ⟨h1, h2, h3⟩, hd⟩ :=
    ((hev.filter_mono (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).and self_mem_nhdsWithin).exists
  have hlow : ∀ t, c₀ ≤ t → ψ₀ c₀ + m / 3 ≤ ℓ t := fun t ht =>
    le_add_of_nonneg_right (mul_nonneg (by positivity) (sub_nonneg.2 ht))
  have hup : ∀ t, t ≤ c₁ → ℓ t ≤ ψ₁ c₁ - m / 3 := by
    intro t ht
    have : m / (3 * L) * (t - c₀) ≤ m / (3 * L) * L :=
      mul_le_mul_of_nonneg_left (by rw [hL]; linarith) (by positivity)
    have e : m / (3 * L) * L = m / 3 := by field_simp
    simp only [hℓ]
    linarith [hm]
  have hmono₀ : StrictMono ψ₀ := strictMono_of_deriv_pos hd₀
  have hmono₁ : StrictMono ψ₁ := strictMono_of_deriv_pos hd₁
  obtain ⟨φ₁, hφs, hφd, hφl, hφr⟩ := MonotoneInterpolation.exists_contDiff_deriv_pos_of_le
    (show c₀ + d < c₀ + 2 * d by linarith) isOpen_univ isOpen_univ (subset_univ _) (subset_univ _)
    hs₀.contDiffOn hℓs.contDiffOn (fun t _ => hd₀ t) (fun t _ => hℓd t)
    (fun t ht => ((hmono₀.monotone ht.2).trans h1.le).trans (hlow t (by linarith [ht.1])))
  obtain ⟨φ, hs, hd', hl, hr⟩ := MonotoneInterpolation.exists_contDiff_deriv_pos_of_le
    (show c₁ - 2 * d < c₁ - d by linarith) isOpen_univ isOpen_univ (subset_univ _) (subset_univ _)
    hφs.contDiffOn hs₁.contDiffOn (fun t _ => hφd t) (fun t _ => hd₁ t)
    (fun t ht => by
      rw [hφr t (by linarith [ht.1, hL])]
      exact ((hup t (by linarith [ht.2])).trans h2.le).trans (hmono₁.monotone ht.1))
  exact ⟨φ, d, hd, hs, hd', fun t ht => (hl t (by linarith [hL])).trans (hφl t ht), hr⟩

/-- A point of a curve at a marked time is a point of the arc of the tangle. -/
theorem IsClosurePicture.mem_image_arc {p : Fin n → ℝ} {h : ℝ} {γ : Fin n → ℝ → ℝ × ℝ × ℝ}
    {a b : Fin n → ℝ} (hP : IsClosurePicture p h γ a b) (i : Fin n) {t : ℝ}
    (ht : t ∈ Icc (a i) (b i)) : γ i t ∈ hP.tangle.arc i '' Icc (0 : ℝ) 1 := by
  have hpos : 0 < b i - a i := sub_pos.2 (hP.a_lt_b i)
  refine ⟨(t - a i) / (b i - a i),
    ⟨div_nonneg (sub_nonneg.2 ht.1) hpos.le, (div_le_one hpos).2 (by linarith [ht.2])⟩, ?_⟩
  rw [IsClosurePicture.tangle_arc, IsClosurePicture.time, mul_div_cancel₀ _ hpos.ne',
    add_sub_cancel]

/-- **Unit speed on the vertical lines.** A periodic curve that runs down vertical lines at the
times `a` and `b` does so with unit speed near `0` and `π` after a change of parameter. -/
theorem exists_unit_param {γ : ℝ → ℝ × ℝ × ℝ} (hγ : ContDiff ℝ ∞ γ) {x₀ a b : ℝ} (hab : a < b)
    (hb : b < a + 2 * π) (ha : IsVerticalAt γ x₀ a) (hb' : IsVerticalAt γ x₀ b) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ (∀ t, 0 < deriv φ t) ∧
      (∀ t, φ (t + 2 * π) = φ t + 2 * π) ∧ φ 0 = a ∧ φ π = b ∧
      (∀ᶠ t in 𝓝 (0 : ℝ), γ (φ t) = (x₀, 0, height γ a - t)) ∧
      ∀ᶠ t in 𝓝 π, γ (φ t) = (x₀, 0, height γ b + π - t) := by
  have hz := contDiff_height hγ
  obtain ⟨ψ₀, hψ₀, hψ₀0, hψ₀e⟩ := exists_affine_param hz ha.1 0
  obtain ⟨ψ₁, hψ₁, hψ₁π, hψ₁e⟩ := exists_affine_param hz hb'.1 π
  set ψ₂ : ℝ → ℝ := fun t => ψ₀ (t - 2 * π) + 2 * π with hψ₂
  have hψ₂s : ContDiff ℝ ∞ ψ₂ :=
    (hψ₀.contDiff.comp (contDiff_id.sub contDiff_const)).add contDiff_const
  have hψ₂d : ∀ t, 0 < deriv ψ₂ t := fun t => by
    rw [hψ₂, deriv_add_const, deriv_comp_sub_const]
    exact hψ₀.deriv_pos _
  obtain ⟨φA, dA, hdA, hAs, hAd, hAl, hAr⟩ := exists_join hψ₀.contDiff hψ₀.deriv_pos
    hψ₁.contDiff hψ₁.deriv_pos Real.pi_pos (by rw [hψ₀0, hψ₁π]; exact hab)
  obtain ⟨φB, dB, hdB, hBs, hBd, hBl, hBr⟩ := exists_join hAs hAd hψ₂s hψ₂d
    (show π < 2 * π by linarith [Real.pi_pos]) (by
      rw [hAr π (by linarith), hψ₁π]
      simpa [hψ₂, hψ₀0] using hb)
  obtain ⟨σ, hσ, hσA, hσB, hσπ⟩ : ∃ σ : ℝ, 0 < σ ∧ σ ≤ dA ∧ σ ≤ dB ∧ σ ≤ π :=
    ⟨min dA (min dB π), lt_min hdA (lt_min hdB Real.pi_pos), min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  obtain ⟨φ, hφs, hφpos, hper, heq⟩ := exists_periodic_param hBs (fun t _ => hBd t) hσ
    fun t ht => by
      rw [abs_lt] at ht
      rw [hBr _ (by linarith), hBl t (by linarith [Real.pi_pos]), hAl t (by linarith)]
      simp [hψ₂]
  have hnear : ∀ t, |t| < σ → φ t = ψ₀ t := by
    intro t ht
    rw [abs_lt] at ht
    by_cases h0 : 0 ≤ t
    · rw [heq ⟨h0, by linarith⟩, hBl t (by linarith [Real.pi_pos]), hAl t (by linarith)]
    · have e := hper t
      rw [heq (x := t + 2 * π) ⟨by linarith, by linarith [not_le.1 h0]⟩, hBr _ (by linarith)] at e
      simp only [hψ₂, add_sub_cancel_right] at e
      linarith
  have hmid : ∀ t, |t - π| < σ → φ t = ψ₁ t := by
    intro t ht
    rw [abs_lt] at ht
    rw [heq ⟨by linarith, by linarith⟩, hBl t (by linarith), hAr t (by linarith)]
  have h0 : φ 0 = a := by rw [hnear 0 (by simpa using hσ), hψ₀0]
  have hπ : φ π = b := by rw [hmid π (by simpa using hσ), hψ₁π]
  refine ⟨φ, hφs, hφpos, hper, h0, hπ, ?_, ?_⟩
  · filter_upwards [hψ₀e, Metric.ball_mem_nhds (0 : ℝ) hσ,
      (hφs.continuous.tendsto' 0 a h0).eventually ha.2] with t ht htb hv
    refine Prod.ext hv.1 (Prod.ext hv.2 ?_)
    show height γ (φ t) = _
    rw [hnear t (by rwa [Metric.mem_ball, Real.dist_eq, sub_zero] at htb), ht, add_zero]
  · filter_upwards [hψ₁e, Metric.ball_mem_nhds π hσ,
      (hφs.continuous.tendsto' π b hπ).eventually hb'.2] with t ht htb hv
    refine Prod.ext hv.1 (Prod.ext hv.2 ?_)
    show height γ (φ t) = _
    rw [hmid t (by rwa [Metric.mem_ball, Real.dist_eq] at htb), ht]

/-- A picture vertical at the crossings becomes normal by a change of parameter. -/
theorem exists_normal {p : Fin n → ℝ} {h : ℝ} {γ : Fin n → ℝ → ℝ × ℝ × ℝ} {a b : Fin n → ℝ}
    (hP : IsClosurePicture p h γ a b)
    (hv : ∀ i, IsVerticalAt (γ i) (p i) (a i) ∧ IsVerticalAt (γ i) (p i) (b i)) :
    ∃ (γ' : Fin n → ℝ → ℝ × ℝ × ℝ) (δ : ℝ) (hN : IsNormal p h δ γ'),
      hP.tangle.FixedEndIsotopic hN.picture.tangle ∧ CurveIsotopic γ γ' := by
  choose φ hφs hφd hφp hφ0 hφπ hφtop hφbot using fun i =>
    exists_unit_param (hP.isLink.contDiff i) (hP.a_lt_b i) (hP.b_lt i) (hv i).1 (hv i).2
  set γ' : Fin n → ℝ → ℝ × ℝ × ℝ := fun i t => γ i (φ i t) with hγ'
  have hI := hP.isLink.exists_reparam hφs hφd hφp
  have hmono : ∀ i, StrictMono (φ i) := fun i => strictMono_of_deriv_pos (hφd i)
  have h2π : ∀ i, φ i (0 + 2 * π) = a i + 2 * π := fun i => by rw [hφp, hφ0]
  have hP' : IsClosurePicture p h γ' (fun _ => 0) (fun _ => π) := by
    obtain ⟨-, h', -⟩ := hI
    exact ⟨h', hP.height_pos, hP.inj, hP.mem, fun _ => Real.pi_pos,
      fun _ => by linarith [Real.pi_pos],
      fun i => by simp [hγ', hφ0, hP.top], fun i => by simp [hγ', hφπ, hP.bottom],
      fun i t ht => hP.inside i _ ⟨hφ0 i ▸ hmono i ht.1, hφπ i ▸ hmono i ht.2⟩,
      fun i t ht => hP.outside i _ ⟨hφπ i ▸ hmono i ht.1, h2π i ▸ hmono i ht.2⟩⟩
  have hline : ∀ i, (∀ᶠ t in 𝓝 (0 : ℝ), γ' i t = (p i, 0, h - t)) ∧
      ∀ᶠ t in 𝓝 π, γ' i t = (p i, 0, π - t) := by
    intro i
    refine ⟨(hφtop i).mono fun t ht => ?_, (hφbot i).mono fun t ht => ?_⟩
    · simpa [hγ', height, hP.top] using ht
    · simpa [hγ', height, hP.bottom] using ht
  obtain ⟨ε₀, hε₀, hball₀⟩ := Metric.eventually_nhds_iff.1
    (eventually_all.2 fun i => (hline i).1)
  obtain ⟨ε₁, hε₁, hball₁⟩ := Metric.eventually_nhds_iff.1
    (eventually_all.2 fun i => (hline i).2)
  have hN : IsNormal p h (min ε₀ ε₁ / 2) γ' := by
    have hm0 := min_le_left ε₀ ε₁
    have hm1 := min_le_right ε₀ ε₁
    have hm := lt_min hε₀ hε₁
    exact ⟨hP', half_pos hm,
      fun i t ht => hball₀ (by rw [Real.dist_eq, sub_zero]; linarith) i,
      fun i t ht => hball₁ (by rw [Real.dist_eq]; linarith) i⟩
  refine ⟨γ', _, hN, (isReparam_of_image_subset (T := hP.tangle) (T' := hP'.tangle) rfl rfl
    (fun i => (hP'.tangle_arc_zero i).trans (hP.tangle_arc_zero i).symm)
    (fun i => (hP'.tangle_arc_one i).trans (hP.tangle_arc_one i).symm)
    fun i => ?_).fixedEndIsotopic, hI⟩
  rintro _ ⟨s, hs, rfl⟩
  have ht := hP'.time_mem_Icc i hs
  exact hP.mem_image_arc i
    ⟨hφ0 i ▸ (hmono i).monotone ht.1, hφπ i ▸ (hmono i).monotone ht.2⟩

end Aarhus.Closure

end
