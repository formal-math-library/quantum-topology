/-
Lemmas only: the triangular region between two low graphs at one crossing of a band.
-/
import Canon.Lemmas.FloerAnalysis.HS.Proofs.TranslateRegion

/-!
# The small triangle between two graphs

A strand crosses the core of a positive band.  Low graphs `f` and `h` of small slopes meet over an
angle `θ` and at no other of an interval, `h` rising faster.  In the coordinates sheared by `f` the
first is the axis and the strand a graph over the height again, so the strand and the two graphs
bound a triangular region of a small translate, in a neighbourhood and below bounds that do not
depend on the graphs.

## Main results

* `FarFloer.Signs.exists_inverse_shear`: the strand in sheared coordinates.
* `FarFloer.Signs.exists_translateRegion_pushed`: the region.
-/

open Set Metric Filter Topology Function Complex HeegaardFloer HeegaardFloer.ClassMaslov
open HeegaardFloer.CurveFamily Manifold3 FloerAnalysis FloerAnalysis.HS
open scoped Manifold ContDiff Real ComplexConjugate

noncomputable section

namespace FarFloer.Signs

/-- **The strand after a shear.**  Where `σ` and `f` have slopes with products below a half, the
heights `t - f (σ t)` determine `t`, differentiably. -/
theorem exists_inverse_shear {σ f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) {r : ℝ} (hr : 0 < r)
    (hσ : ∀ t ∈ Ioo (-(3 * r)) (3 * r), DifferentiableAt ℝ σ t ∧
      |deriv f (σ t) * deriv σ t| < 1 / 2)
    (hsmall : ∀ s, |f s| < r) :
    ∃ ψ : ℝ → ℝ, (∀ t ∈ Ioo (-r) r, |ψ t| < 2 * r ∧ ψ t - f (σ (ψ t)) = t ∧
        HasDerivAt ψ (1 - deriv f (σ (ψ t)) * deriv σ (ψ t))⁻¹ t) ∧
      ∀ t, |t| < 2 * r → |t - f (σ t)| < r → ψ (t - f (σ t)) = t := by
  set φ : ℝ → ℝ := fun t => t - f (σ t)
  have hsub : ∀ {t}, t ∈ Icc (-(2 * r)) (2 * r) → t ∈ Ioo (-(3 * r)) (3 * r) := fun ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hd : ∀ t ∈ Ioo (-(3 * r)) (3 * r),
      HasDerivAt φ (1 - deriv f (σ t) * deriv σ t) t := fun t ht =>
    (hasDerivAt_id t).sub
      (((hf.differentiable one_ne_zero) _).hasDerivAt.comp t (hσ t ht).1.hasDerivAt)
  have hpos : ∀ t ∈ Ioo (-(3 * r)) (3 * r), 0 < 1 - deriv f (σ t) * deriv σ t := fun t ht => by
    linarith [(abs_lt.1 (hσ t ht).2).2]
  have hc : ContinuousOn φ (Icc (-(2 * r)) (2 * r)) := fun t ht =>
    (hd t (hsub ht)).continuousAt.continuousWithinAt
  have hmono : StrictMonoOn φ (Icc (-(2 * r)) (2 * r)) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _) hc fun t ht => by
      rw [interior_Icc] at ht
      rw [(hd t (hsub (Ioo_subset_Icc_self ht))).deriv]
      exact hpos t (hsub (Ioo_subset_Icc_self ht))
  have hend : Icc (-r) r ⊆ φ '' Ioo (-(2 * r)) (2 * r) := fun t ht => by
    have h1 := (abs_lt.1 (hsmall (σ (-(2 * r))))).1
    have h2 := (abs_lt.1 (hsmall (σ (2 * r)))).2
    exact intermediate_value_Ioo (by linarith) hc
      ⟨by simp only [φ]; linarith [ht.1], by simp only [φ]; linarith [ht.2]⟩
  set ψ := invFunOn φ (Ioo (-(2 * r)) (2 * r))
  have hinv : ∀ t ∈ Icc (-r) r, ψ t ∈ Ioo (-(2 * r)) (2 * r) ∧ φ (ψ t) = t := fun t ht =>
    ⟨invFunOn_mem (hend ht), invFunOn_eq (hend ht)⟩
  have hleft : ∀ t ∈ Ioo (-(2 * r)) (2 * r), φ t ∈ Icc (-r) r → ψ (φ t) = t := fun t ht ht' =>
    hmono.injOn (Ioo_subset_Icc_self (hinv _ ht').1) (Ioo_subset_Icc_self ht) (hinv _ ht').2
  refine ⟨ψ, fun t ht => ?_, fun t ht ht' => hleft t (abs_lt.1 ht)
    (abs_le.1 (le_of_lt ht') : φ t ∈ Icc (-r) r)⟩
  obtain ⟨hψ, hφψ⟩ := hinv t (Ioo_subset_Icc_self ht)
  refine ⟨abs_lt.2 hψ, hφψ, ?_⟩
  have hcont : ContinuousAt ψ t := by
    have hmonoψ : StrictMonoOn ψ (Ioo (-r) r) := fun x hx y hy hxy => by
      by_contra hle
      have := hmono.monotoneOn (Ioo_subset_Icc_self (hinv y (Ioo_subset_Icc_self hy)).1)
        (Ioo_subset_Icc_self (hinv x (Ioo_subset_Icc_self hx)).1) (not_lt.1 hle)
      rw [(hinv x (Ioo_subset_Icc_self hx)).2, (hinv y (Ioo_subset_Icc_self hy)).2] at this
      linarith
    refine hmonoψ.continuousAt_of_image_mem_nhds (isOpen_Ioo.mem_nhds ht) ?_
    refine mem_of_superset (inter_mem
      (isOpen_Ioo.mem_nhds hψ : Ioo (-(2 * r)) (2 * r) ∈ 𝓝 (ψ t))
      ((hd _ (hsub (Ioo_subset_Icc_self hψ))).continuousAt.preimage_mem_nhds
        (isOpen_Ioo.mem_nhds (show φ (ψ t) ∈ Ioo (-r) r by rwa [hφψ])))) fun s hs => ?_
    exact ⟨φ s, hs.2, hleft s hs.1 (Ioo_subset_Icc_self hs.2)⟩
  exact (hd _ (hsub (Ioo_subset_Icc_self hψ))).of_local_left_inverse hcont
    (hpos _ (hsub (Ioo_subset_Icc_self hψ))).ne'
    (eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun s hs => (hinv s (Ioo_subset_Icc_self hs)).2)

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}

/-- A shear keeps the area of band coordinates. -/
theorem bandArea_shear {G : ℝ × ℝ → S} (hG : Isotopy.IsBand G) {f : ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) {x₀ : S} {p : ℝ × ℝ}
    (hx : G (p.1, p.2 + f p.1) ∈ (chartAt ℂ x₀).source) :
    bandArea (fun q => G (q.1, q.2 + f q.1)) x₀ p = bandArea G x₀ (p.1, p.2 + f p.1) := by
  set Γ := fun r => chartAt ℂ x₀ (G r)
  set L : ℝ × ℝ →L[ℝ] ℝ × ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
    (ContinuousLinearMap.snd ℝ ℝ ℝ + deriv f p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ)
  have hs : HasFDerivAt (fun q : ℝ × ℝ => (q.1, q.2 + f q.1)) L p := by
    refine hasFDerivAt_fst.prodMk (hasFDerivAt_snd.add ?_)
    exact (((hf.differentiable one_ne_zero) p.1).hasDerivAt.comp_hasFDerivAt p hasFDerivAt_fst)
  have hΓ : DifferentiableAt ℝ Γ (p.1, p.2 + f p.1) :=
    (contDiffAt_chart_band hG hx).differentiableAt (by simp)
  have hcomp : fderiv ℝ (fun r => chartAt ℂ x₀ (G (r.1, r.2 + f r.1))) p =
      (fderiv ℝ Γ (p.1, p.2 + f p.1)).comp L :=
    (HasFDerivAt.comp p (f := fun q : ℝ × ℝ => (q.1, q.2 + f q.1)) hΓ.hasFDerivAt hs).fderiv
  unfold bandArea
  rw [hcomp]
  set A := fderiv ℝ Γ (p.1, p.2 + f p.1)
  have e1 : L (1, 0) = (1, 0) + deriv f p.1 • (0, 1) := by simp [L]
  have e2 : L (0, 1) = (0, 1) := by simp [L]
  simp only [ContinuousLinearMap.comp_apply, e1, e2, map_add, map_smul, signedArea]
  simp [mul_comm, mul_add, Complex.mul_im]
  ring

variable [PreconnectedSpace S]

/-- **The triangle between two graphs.**  For the strand `a k` through `G (s₀, 0)` there are a
neighbourhood `N` and a bound `τ` such that for all graphs of `f` and `h` below `τ` with slopes
below `τ` that meet over `θ` alone, `h` rising faster, every common point of the first and the
strand in `N` and every one of the second are the first and second vertex of a region between. -/
theorem exists_translateRegion_pushed {G : ℝ × ℝ → S} (hG : Isotopy.IsBand G)
    (hpos : Isotopy.IsPositiveAt G 0) {a : Fin d → Circle → S} (ha : IsCurveFamily a) (k : Fin d)
    {core : Circle → S}
    (hcore1 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => core (Circle.exp θ))
    (hcore : ∀ s : ℝ, core (Circle.exp s) = G (s, 0)) {u₀ : Circle} {s₀ : ℝ}
    (h₀ : a k u₀ = G (s₀, 0))
    (htr : (conj (velocity (a k) u₀) * velocity core (Circle.exp s₀)).im ≠ 0)
    {lo hi θ : ℝ} (hwidth : hi - lo ≤ 2 * π) (hθ : θ ∈ Ioo lo hi) (hs₀ : s₀ ∈ Ioo lo hi)
    (hne : s₀ ≠ θ) :
    ∃ N ∈ 𝓝 (G (s₀, 0)), ∃ τ > 0, ∀ f h : ℝ → ℝ, ContDiff ℝ 1 f → ContDiff ℝ 1 h →
      Periodic f (2 * π) → Periodic h (2 * π) → (∀ s, |f s| < τ ∧ |deriv f s| < τ) →
      (∀ s, |h s| < τ ∧ |deriv h s| < τ) → f θ = h θ → deriv f θ < deriv h θ →
      (∀ s ∈ Ioo lo hi, s ≠ θ → f s ≠ h s) →
      ∀ β γ : Circle → S, (∀ s : ℝ, β (Circle.exp s) = G (s, f s)) →
      (∀ s : ℝ, γ (Circle.exp s) = G (s, h s)) →
      ∀ x ∈ range (a k) ∩ range β, x ∈ N → ∀ v ∈ range (a k) ∩ range γ, v ∈ N →
      ∃ (K E : Set S) (Φ : S → ℂ) (Ψ : ℂ → S) (φ : OpenPartialHomeomorph S ℂ),
        IsTranslateRegion (circleSet a) (a k) β γ K E Φ Ψ φ ∧
        K ⊆ G '' {p | p.1 ∈ Ioo lo hi ∧ |p.2| ≤ 2 * |f p.1| + |h p.1| ∧ |p.2| < 1} ∧
        Ψ (-I) = x ∧ Ψ I = v ∧ Ψ (-1) = G (θ, f θ) := by
  obtain ⟨θ₀, rfl⟩ := Circle.exp_surjective u₀
  set m := (lo + hi) / 2
  set half := (hi - lo) / 2
  have hm : ∀ {u : ℝ}, u ∈ Ioo lo hi ↔ |u - m| < half := fun {u} => by
    simp only [mem_Ioo, abs_lt, m, half]
    constructor <;> intro h' <;> constructor <;> linarith [h'.1, h'.2]
  set δ := min (|s₀ - θ| / 2) ((half - |s₀ - m|) / 2)
  have hδ : 0 < δ := lt_min (half_pos (abs_pos.2 (sub_ne_zero.2 hne)))
    (half_pos (sub_pos.2 (hm.1 hs₀)))
  obtain ⟨σ, ε, ⟨hε, hεδ⟩, r, ⟨hr, hr1⟩, Ls, hσ0, hσ, hσ', huniq, hrun⟩ :=
    exists_strand hG (ha.injective k) (ha.contMDiff k) hcore1 hcore h₀ htr hδ
  have hε1 : ε ≤ |s₀ - θ| / 2 := hεδ.trans (min_le_left _ _)
  have hε2 : ε ≤ (half - |s₀ - m|) / 2 := hεδ.trans (min_le_right _ _)
  obtain ⟨r', hr'r, hr'⟩ : ∃ r', 5 * r' = r ∧ 0 < r' := ⟨r / 5, by ring, by linarith⟩
  have h3r : ∀ t ∈ Ioo (-(3 * r')) (3 * r'), t ∈ Ioo (-r) r := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  set A := max |θ - m| (|s₀ - m| + ε)
  have hA : A < half := max_lt (hm.1 hθ) (by linarith [hm.1 hs₀])
  set W : Set (ℝ × ℝ) := Ioo lo hi ×ˢ Ioo (-1) 1
  set B : Set (ℝ × ℝ) := Ioo (s₀ - ε) (s₀ + ε) ×ˢ Ioo (-r') r'
  have hBW : B ⊆ W := fun p hp => ⟨hm.2 (by
      have h1 : |p.1 - s₀| < ε := abs_lt.2 ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩
      linarith [abs_sub_le p.1 s₀ m, hm.1 hs₀]),
    by linarith [hp.2.1], by linarith [hp.2.2]⟩
  have hinjW : InjOn G W := hG.injOn (fun p hp => abs_lt.2 hp.2) fun p hp q hq => by
    rw [abs_lt]
    constructor <;> linarith [hp.1.1, hp.1.2, hq.1.1, hq.1.2]
  have hBo : IsOpen (G '' B) :=
    hG.isOpen_image (isOpen_Ioo.prod isOpen_Ioo) fun p hp => abs_lt.2 (hBW hp).2
  have hbox : ∀ p ∈ B, |p.1 - s₀| < ε ∧ |p.2| < r := fun p hp =>
    ⟨abs_lt.2 ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, (abs_lt.2 hp.2).trans_le (by linarith)⟩
  refine ⟨G '' B, hBo.mem_nhds ⟨(s₀, 0), ⟨⟨by linarith, by linarith⟩, by linarith, hr'⟩, rfl⟩,
    min (r' / 3) (1 / (8 * (|Ls| + 1))), lt_min (by linarith) (by positivity), ?_⟩
  rintro f h hf hh hfper hhper hfs hhs hfθ hslope hnz β γ hβ hγ x ⟨hxa, hxb⟩ ⟨p₀, hp₀, rfl⟩ v
    ⟨hva, hvc⟩ ⟨p₁, hp₁, rfl⟩
  have hfv : ∀ s, |f s| < r' / 3 := fun s => (hfs s).1.trans_le (min_le_left _ _)
  have hhv : ∀ s, |h s| < r' / 3 := fun s => (hhs s).1.trans_le (min_le_left _ _)
  have hLs : ∀ {d' : ℝ}, |d'| < min (r' / 3) (1 / (8 * (|Ls| + 1))) → ∀ {t}, t ∈ Ioo (-r) r →
      |d' * deriv σ t| < 1 / 8 := fun {d'} hd' {t} ht => by
    rw [abs_mul]
    calc |d'| * |deriv σ t| ≤ 1 / (8 * (|Ls| + 1)) * |Ls| :=
          mul_le_mul ((hd'.le).trans (min_le_right _ _))
            ((hσ t ht).2.2.1.trans (le_abs_self _)) (abs_nonneg _) (by positivity)
      _ < 1 / 8 := by
        rw [div_mul_eq_mul_div, one_mul, div_lt_div_iff₀ (by positivity) (by norm_num)]
        linarith
  -- the strand over the heights above `f`
  obtain ⟨ψ, hψ, hψuniq⟩ := exists_inverse_shear (σ := σ) hf hr'
    (fun t ht => ⟨(hσ t (h3r t ht)).2.1, (hLs (hfs _).2 (h3r t ht)).trans (by norm_num)⟩)
    (fun s => (hfv s).trans (by linarith))
  set τf : ℝ → ℝ := fun t => σ (ψ t)
  have hψr : ∀ t ∈ Ioo (-r') r', ψ t ∈ Ioo (-r) r := fun t ht =>
    ⟨by linarith [(abs_lt.1 (hψ t ht).1).1], by linarith [(abs_lt.1 (hψ t ht).1).2]⟩
  have hτd : ∀ t ∈ Ioo (-r') r', HasDerivAt τf
      (deriv σ (ψ t) * (1 - deriv f (σ (ψ t)) * deriv σ (ψ t))⁻¹) t := fun t ht =>
    (hσ _ (hψr t ht)).2.1.hasDerivAt.comp t (hψ t ht).2.2
  have hrec : ∀ p : ℝ × ℝ, |p.1 - s₀| < ε → |p.2| < r' → |p.2 + f p.1| < 2 * r' →
      G (p.1, p.2 + f p.1) ∈ range (a k) → p.1 = τf p.2 := fun p h1 h2 h3 hmem => by
    have e : p.1 = σ (p.2 + f p.1) := huniq (p.1, p.2 + f p.1) h1 (h3.trans_le (by linarith)) hmem
    have e' := hψuniq (p.2 + f p.1) h3 (by rw [← e, add_sub_cancel_right]; exact h2)
    rw [← e, add_sub_cancel_right] at e'
    simp only [τf, e']
    exact e
  -- the two graphs at the crossing
  obtain ⟨u, hu⟩ := hxb
  obtain ⟨s', rfl⟩ := Circle.exp_surjective u
  have hp₀2 : p₀.2 = f p₀.1 := eq_apply_of_band_eq hG hfper (abs_lt.2 (hBW hp₀).2)
    ((hfv s').trans (by linarith)) (hu.symm.trans (hβ s'))
  obtain ⟨u', hu'⟩ := hvc
  obtain ⟨s'', rfl⟩ := Circle.exp_surjective u'
  have hp₁2 : p₁.2 = h p₁.1 := eq_apply_of_band_eq hG hhper (abs_lt.2 (hBW hp₁).2)
    ((hhv s'').trans (by linarith)) (hu'.symm.trans (hγ s''))
  set g : ℝ → ℝ := fun s => h s - f s
  set s₁ := p₁.1
  have hgv : ∀ s, |g s| < r' := fun s => by
    obtain ⟨c₁, c₂⟩ := abs_lt.1 (hhv s)
    obtain ⟨c₃, c₄⟩ := abs_lt.1 (hfv s)
    exact abs_lt.2 ⟨by simp only [g]; linarith, by simp only [g]; linarith⟩
  have hx₀ : p₀.1 = τf 0 := hrec (p₀.1, 0) (hbox p₀ hp₀).1 (by simpa using hr')
    (by rw [zero_add]; exact (hfv _).trans (by linarith))
    (by rw [zero_add, ← hp₀2]; exact hxa)
  have hv₀ : s₁ = τf (g s₁) := hrec (s₁, g s₁) (hbox p₁ hp₁).1 (hgv _)
    (by simp only [g, sub_add_cancel]; exact (hhv _).trans (by linarith))
    (by simp only [g, sub_add_cancel]; rw [← hp₁2]; exact hva)
  have hτε : ∀ t ∈ Ioo (-r') r', |τf t - s₀| < ε := fun t ht => (hσ _ (hψr t ht)).1
  have hseg : ∀ t ∈ Ioo (-r') r', ∀ p ∈ Icc (0 : ℝ) 1, |θ + p * (τf t - θ) - m| ≤ A := by
    intro t ht p hp
    have h1 : |τf t - m| ≤ A := le_max_of_le_right (by
      linarith [abs_sub_le (τf t) s₀ m, hτε t ht])
    have h2 : |θ - m| ≤ A := le_max_left _ _
    rw [show θ + p * (τf t - θ) - m = (1 - p) * (θ - m) + p * (τf t - m) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.2 hp.2), abs_of_nonneg hp.1]
    nlinarith [hp.1, hp.2]
  have hside : ∀ t ∈ Ioo (-r') r', 0 < (s₁ - θ) * (τf t - θ) := by
    intro t ht
    have h1 := hτε t ht
    have h2 := (hbox p₁ hp₁).1
    rw [abs_lt] at h1 h2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [abs_of_neg (sub_neg.2 hlt)] at hε1
      exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
    · rw [abs_of_pos (sub_pos.2 hgt)] at hε1
      exact mul_pos (by linarith) (by linarith)
  have hgc : ContDiff ℝ 1 g := hh.sub hf
  have hgd : ∀ s, deriv g s = deriv h s - deriv f s := fun s =>
    deriv_fun_sub (hh.differentiable one_ne_zero _) (hf.differentiable one_ne_zero _)
  have hg0 : g θ = 0 := by simp [g, hfθ]
  have hgslope : 0 < deriv g θ := by rw [hgd]; linarith
  have hsign : ∀ t ∈ Ioo (-r') r', ∀ p ∈ Ioc (0 : ℝ) 1,
      0 < (s₁ - θ) * g (θ + p * (τf t - θ)) := by
    intro t ht p hp
    have hmem : θ + p * (τf t - θ) ∈ Ioo lo hi :=
      hm.2 ((hseg t ht p ⟨hp.1.le, hp.2⟩).trans_lt hA)
    have hd := hside t ht
    have hne' : τf t - θ ≠ 0 := fun e => by rw [e, mul_zero] at hd; exact lt_irrefl _ hd
    have hpos' := mul_sub_pos_of_deriv_pos hgc.continuous hθ hg0 hgslope
      (fun s hs hsθ => sub_ne_zero.2 (hnz s hs hsθ).symm) hmem
      (by simpa using mul_ne_zero hp.1.ne' hne')
    rw [add_sub_cancel_left] at hpos'
    by_contra hneg
    nlinarith [mul_pos hd hpos', mul_nonneg (mul_nonneg hp.1.le (sq_nonneg (τf t - θ)))
      (neg_nonneg.2 (not_lt.1 hneg))]
  have hslopes : ∀ t ∈ Ioo (-r') r', |deriv g (τf t) * deriv τf t| < 1 := fun t ht => by
    have a1 := hLs (hfs (σ (ψ t))).2 (hψr t ht)
    have a2 := hLs (hhs (σ (ψ t))).2 (hψr t ht)
    obtain ⟨b1, b2⟩ := abs_lt.1 a1
    obtain ⟨c1, c2⟩ := abs_lt.1 a2
    rw [(hτd t ht).deriv, hgd, show τf t = σ (ψ t) from rfl, ← mul_assoc, abs_mul, abs_inv,
      abs_of_pos (show 0 < 1 - deriv f (σ (ψ t)) * deriv σ (ψ t) by linarith),
      mul_inv_lt_iff₀ (by linarith), one_mul, sub_mul, abs_lt]
    constructor <;> linarith
  have hD : IsShapeData θ s₁ τf g (Ioo (-r') r') :=
    { convex := convex_Ioo _ _
      zero_mem := ⟨by linarith, hr'⟩
      top_mem := abs_lt.1 (hgv _)
      zero := hg0
      corner := hv₀.symm
      diff_strand := fun t ht => (hτd t ht).differentiableAt
      side := hside
      diff_graph := fun t _ p _ => (hgc.differentiable one_ne_zero) _
      pos := hsign
      height_mem := fun t _ p _ => abs_lt.1 (hgv _)
      flat := hslopes }
  set G' : ℝ × ℝ → S := fun p => G (p.1, p.2 + f p.1)
  have hwedge : ∀ p ∈ wedge θ s₁ τf g,
      |p.1 - m| ≤ A ∧ p.2 ∈ Ioo (-r') r' ∧ |p.2| ≤ |g p.1| := fun p hp => by
    obtain ⟨t, ht, p', hp', e, hp2, hle⟩ := hD.exists_of_mem_wedge hp
    exact ⟨e ▸ hseg t ht p' hp', hp2, hle⟩
  set W' : Set (ℝ × ℝ) := Ioo lo hi ×ˢ Ioo (-(1 / 4)) (1 / 4)
  have hshW : ∀ p ∈ W', (p.1, p.2 + f p.1) ∈ W := fun p hp => by
    obtain ⟨c₁, c₂⟩ := abs_lt.1 (hfv p.1)
    exact ⟨hp.1, by linarith [hp.2.1], by linarith [hp.2.2]⟩
  have hsubW : wedge θ s₁ τf g ⊆ W' := fun p hp =>
    ⟨hm.2 ((hwedge p hp).1.trans_lt hA), by linarith [(hwedge p hp).2.1.1],
      by linarith [(hwedge p hp).2.1.2]⟩
  have hG'1 : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) 1 G' := (hG.contMDiff.of_le (by simp)).comp
    (contDiff_fst.prodMk (contDiff_snd.add (hf.comp contDiff_fst))).contMDiff
  have hinjW' : InjOn G' W' := fun p hp q hq e => by
    have e' := hinjW (hshW p hp) (hshW q hq) e
    simp only [Prod.mk.injEq] at e'
    exact Prod.ext e'.1 (by rw [e'.1] at e'; linarith [e'.2])
  have hpos' : ∀ p ∈ W', 0 < bandArea G' (G' p) p := fun p hp => by
    rw [bandArea_shear hG hf (mem_chart_source ℂ _)]
    exact hG.bandArea_pos hpos (abs_lt.2 (hshW p hp).2)
  set V := G '' B
  obtain ⟨Φ, Ψ, pos, hR, hc, hmaps, hΨ, hx', hv, hy, hright, hupper, hlower⟩ :=
    exists_wedgeRegion (isOpen_Ioo.prod isOpen_Ioo) hG'1.contMDiffOn hinjW' hpos' hD hsubW
      (A := range (a k) ∩ V) (B := range β ∪ range γ)
      (fun p hp hpA => by
        obtain ⟨q, hq, hqp⟩ := hpA.2
        obtain rfl := hinjW (hBW hq) (hshW p (hsubW hp)) hqp
        exact hrec p (hbox _ hq).1 (abs_lt.2 (hwedge p hp).2.1)
          ((abs_lt.2 hq.2).trans (by linarith)) hpA.1)
      fun p hp hpB => by
        rcases hpB with ⟨w, hw⟩ | ⟨w, hw⟩ <;> obtain ⟨s, rfl⟩ := Circle.exp_surjective w
        · have := eq_apply_of_band_eq hG hfper (p := (p.1, p.2 + f p.1))
            (abs_lt.2 (hshW p (hsubW hp)).2) ((hfv s).trans (by linarith)) (hw.symm.trans (hβ s))
          exact Or.inl (by simpa using this)
        · have := eq_apply_of_band_eq hG hhper (p := (p.1, p.2 + f p.1))
            (abs_lt.2 (hshW p (hsubW hp)).2) ((hhv s).trans (by linarith)) (hw.symm.trans (hγ s))
          exact Or.inr (by simp only [g] at this ⊢; linarith)
  -- the short side
  set E : Set S := Ψ '' (closedBall 0 1 ∩ {z : ℂ | ‖z‖ = 1 ∧ 0 ≤ z.re})
  have hEpos : ∀ q ∈ E, ∃ p ∈ wedge θ s₁ τf g, G' p = q ∧ p.2 ∈ Ioo (-r') r' ∧ p.1 = τf p.2 := by
    rintro _ ⟨z, ⟨hz, hz1, hre⟩, rfl⟩
    exact ⟨pos z, hmaps hz, (hΨ z hz).symm, hright z hz1 hre⟩
  have hstrand : ∀ p : ℝ × ℝ, p.2 ∈ Ioo (-r') r' → p.1 = τf p.2 →
      (p.1, p.2 + f p.1) = (σ (ψ p.2), ψ p.2) := fun p hp e => by
    have := (hψ p.2 hp).2.1
    rw [show σ (ψ p.2) = p.1 from e.symm] at this ⊢
    exact Prod.ext rfl (by linarith)
  have hEA : E ⊆ range (a k) ∩ V := fun q hq => by
    obtain ⟨p, hp, rfl, ht, e⟩ := hEpos q hq
    obtain ⟨hε', -, -, hmem⟩ := hσ _ (hψr _ ht)
    refine ⟨by simp only [G']; rw [hstrand p ht e]; exact hmem,
      ⟨(p.1, p.2 + f p.1), ⟨?_, ?_⟩, rfl⟩⟩
    · have := abs_lt.1 (hτε _ ht)
      rw [← e] at this
      exact ⟨by linarith [this.1], by linarith [this.2]⟩
    · have hb := abs_le.1 ((hwedge p hp).2.2)
      obtain ⟨c₁, c₂⟩ := abs_lt.1 (hfv p.1)
      obtain ⟨c₃, c₄⟩ := abs_lt.1 (hhv p.1)
      rcases abs_choice (g p.1) with e' | e' <;> rw [e'] at hb <;> simp only [g] at hb <;>
        exact ⟨by linarith [hb.1, hb.2], by linarith [hb.1, hb.2]⟩
  -- a chart and the directions
  obtain ⟨A₂, hA₂, hA₂'⟩ : ∃ A₂, A < A₂ ∧ A₂ < half := exists_between hA
  have hA0 : 0 ≤ A := (abs_nonneg _).trans (le_max_left _ _)
  have hKW : Icc (m - A₂) (m + A₂) ×ˢ Icc (-(3 / 4) : ℝ) (3 / 4) ⊆ W := fun p hp =>
    ⟨hm.2 (by rw [abs_lt]; constructor <;> linarith [hp.1.1, hp.1.2]), by linarith [hp.2.1],
      by linarith [hp.2.2]⟩
  obtain ⟨φ, hφ, hsrc⟩ := Isotopy.exists_chart_of_injOn (G := G)
    (K := Icc (m - A₂) (m + A₂) ×ˢ Icc (-(3 / 4)) (3 / 4)) (isCompact_Icc.prod isCompact_Icc)
    ((convex_Icc _ _).prod (convex_Icc _ _))
    ⟨(m, 0), by rw [interior_prod_eq, interior_Icc, interior_Icc]; constructor <;> constructor <;>
      linarith⟩
    hG.contMDiff.continuous.continuousOn (hinjW.mono hKW)
  rw [interior_prod_eq, interior_Icc, interior_Icc] at hsrc
  set O : Set (ℝ × ℝ) := Ioo (m - A₂) (m + A₂) ×ˢ Ioo (-(1 / 4)) (1 / 4)
  set P : Set (ℝ × ℝ) := Icc (m - A) (m + A) ×ˢ Icc (-r') r'
  have hPO : P ⊆ O := fun p hp =>
    ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, by linarith [hp.2.1], by linarith [hp.2.2]⟩
  have hsubP : wedge θ s₁ τf g ⊆ P := fun p hp => by
    obtain ⟨h1, h2, -⟩ := hwedge p hp
    rw [abs_le] at h1
    exact ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, Ioo_subset_Icc_self h2⟩
  have hOsrc : ∀ p ∈ O, G' p ∈ φ.source := fun p hp => by
    obtain ⟨c₁, c₂⟩ := abs_lt.1 (hfv p.1)
    exact hsrc ⟨(p.1, p.2 + f p.1), ⟨hp.1, by linarith [hp.2.1], by linarith [hp.2.2]⟩, rfl⟩
  have hτ' : ContinuousOn (deriv τf) (Ioo (-r') r') := by
    have hψc : ContinuousOn ψ (Ioo (-r') r') := fun t ht =>
      (hψ t ht).2.2.continuousAt.continuousWithinAt
    have hσc : ContinuousOn (fun t => deriv σ (ψ t)) (Ioo (-r') r') := hσ'.comp hψc hψr
    have hτc : ContinuousOn τf (Ioo (-r') r') := fun t ht =>
      (hτd t ht).continuousAt.continuousWithinAt
    refine ContinuousOn.congr (hσc.mul ((continuousOn_const.sub
      ((hf.continuous_deriv_one.comp_continuousOn hτc).mul hσc)).inv₀ fun t ht => ?_))
        fun t ht => (hτd t ht).deriv
    have := (abs_lt.1 (hLs (hfs (σ (ψ t))).2 (hψr t ht))).2
    exact sub_ne_zero.2 (by simp only [Pi.mul_apply, comp_apply, τf]; linarith)
  have hdir := exists_wedgeDirections hφ (isOpen_Ioo.prod isOpen_Ioo) hPO
    (isCompact_Icc.prod isCompact_Icc) ((convex_Icc _ _).prod (convex_Icc _ _))
    hG'1.contMDiffOn hOsrc
    (fun p hp => hpos' p ⟨hm.2 (by rw [abs_lt]; constructor <;> linarith [hp.1.1, hp.1.2]),
      by linarith [hp.2.1], by linarith [hp.2.2]⟩)
    hD hsubP hc hmaps hΨ hv hy hright hupper hlower hτ'
    hgc.continuous_deriv_one.continuousOn hgslope (α := a k) (β := β) (γ := γ)
    (fun p _ hp e => by
      obtain ⟨u, hu⟩ := (hσ _ (hψr _ hp)).2.2.2
      obtain ⟨q, μ, hμ, hq, hq0, hev⟩ := hrun _ (hψr _ hp) u hu
      set κ := 1 - deriv f (σ (ψ p.2)) * deriv σ (ψ p.2)
      have hκ : κ ≠ 0 := by
        have := (abs_lt.1 (hLs (hfs (σ (ψ p.2))).2 (hψr _ hp))).2
        simp only [κ]
        exact sub_ne_zero.2 (by linarith)
      have hpe := hstrand p hp e
      refine ⟨u, by simp only [G']; rw [hpe]; exact hu,
        fun φ => ((q φ).1, (q φ).2 - f (q φ).1), μ * κ, mul_ne_zero hμ hκ, ?_, ?_, ?_⟩
      · have h1 := (hasFDerivAt_fst.comp_hasDerivAt 0 hq)
        have h2 := (hasFDerivAt_snd.comp_hasDerivAt 0 hq)
        have h3 := ((hf.differentiable one_ne_zero) (q 0).1).hasDerivAt.comp (0 : ℝ) h1
        refine (h1.prodMk (h2.sub h3)).congr_deriv ?_
        simp only [hq0, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', Prod.smul_mk,
          smul_eq_mul, Prod.mk.injEq, (hτd _ hp).deriv, κ]
        refine ⟨?_, by ring⟩
        field_simp
        rw [mul_div_assoc, div_self (fun e0 => hκ (by simp only [κ]; linarith)), mul_one]
      · simp only [hq0, ← hpe]
        simp
      · filter_upwards [hev] with φ hφ
        simp only [G', comp_apply] at hφ ⊢
        rw [sub_add_cancel, Prod.mk.eta]
        exact hφ)
    (fun p _ hp => by
      have := runsAlong_of_graph (G := G') (c := β) (s := p.1) (w := fun _ => 0)
        (Eventually.of_forall fun s => by simp [G', hβ]) (hasDerivAt_const _ _)
      rwa [show (p.1, (0 : ℝ)) = p from Prod.ext rfl hp.symm] at this)
    fun p _ hp => by
      have := runsAlong_of_graph (G := G') (c := γ)
        (Eventually.of_forall fun s => by simp [G', g, hγ])
        ((hgc.differentiable one_ne_zero) p.1).hasDerivAt
      rwa [show (p.1, g p.1) = p from Prod.ext rfl hp.symm] at this
  refine ⟨G' '' wedge θ s₁ τf g, E, Φ, Ψ, φ,
    ⟨{ hR with side_right := fun q hq hqE => hR.side_right q hq (hEA hqE) }, ?_,
      fun q hq => ?_, ?_, ?_, hφ, ?_, hdir⟩,
    ?_, ?_, ?_, ?_⟩
  · exact (((isCompact_closedBall (0 : ℂ) 1).inter_right
      ((isClosed_eq continuous_norm continuous_const).inter
        (isClosed_le continuous_const Complex.continuous_re)))).image_of_continuousOn
      (hR.inv_continuousOn.mono inter_subset_left)
  · obtain ⟨p, hp, rfl, -⟩ := hEpos q hq
    exact ⟨(hEA hq).1, mem_image_of_mem G' hp⟩
  · exact mem_image_of_mem Ψ ⟨by simp, by simp, by simp⟩
  · have hclosed : IsClosed (circleSet a) :=
      isClosed_iUnion_of_finite fun j => (isCompact_range (ha.continuous j)).isClosed
    have hVo : IsOpen (V \ ⋃ j ∈ ({k}ᶜ : Set (Fin d)), range (a j)) :=
      hBo.sdiff ((toFinite _).isClosed_biUnion fun j _ =>
        (isCompact_range (ha.continuous j)).isClosed)
    have hK : IsClosed (G' '' wedge θ s₁ τf g) := (hR.image_eq ▸
      (isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn hR.inv_continuousOn).isClosed
    rw [show (circleSet a ∩ G' '' wedge θ s₁ τf g) \ E = (circleSet a ∩ G' '' wedge θ s₁ τf g) ∩
      (V \ ⋃ j ∈ ({k}ᶜ : Set (Fin d)), range (a j))ᶜ from ?_]
    · exact (hclosed.inter hK).inter hVo.isClosed_compl
    ext q
    refine ⟨fun ⟨hq, hqE⟩ => ⟨hq, fun ⟨hqV, hqo⟩ => hqE ?_⟩, fun ⟨hq, hqV⟩ => ⟨hq, fun hqE => ?_⟩⟩
    · obtain ⟨j, hj⟩ := mem_iUnion.1 hq.1
      obtain rfl : j = k := by
        by_contra hjk
        exact hqo (mem_biUnion (show j ∈ ({k}ᶜ : Set (Fin d)) from hjk) hj)
      obtain ⟨h1, h2⟩ := hR.side_right q hq.2 ⟨hj, hqV⟩
      exact ⟨Φ q, ⟨hR.mapsTo hq.2, h1, h2⟩, hR.left_inv q hq.2⟩
    · refine hqV ⟨(hEA hqE).2, fun hqo => ?_⟩
      obtain ⟨j, hjk, hj⟩ := mem_iUnion₂.1 hqo
      exact disjoint_left.1 (ha.disjoint (show j ≠ k from hjk)) hj (hEA hqE).1
  · rintro _ ⟨p, hp, rfl⟩
    exact hOsrc p (hPO (hsubP hp))
  · rintro _ ⟨p, hp, rfl⟩
    refine ⟨(p.1, p.2 + f p.1), ⟨(hsubW hp).1, ?_, abs_lt.2 (hshW p (hsubW hp)).2⟩, rfl⟩
    have h1 := (hwedge p hp).2.2
    simp only [g] at h1
    linarith [abs_add_le p.2 (f p.1), abs_sub (h p.1) (f p.1)]
  · rw [hΨ _ (by simp), hx', ← hx₀]
    show G (p₀.1, 0 + f p₀.1) = G p₀
    rw [zero_add, ← hp₀2]
  · rw [hΨ _ (by simp), hv]
    show G (s₁, g s₁ + f s₁) = G p₁
    simp only [g, sub_add_cancel, ← hp₁2, s₁, Prod.mk.eta]
  · rw [hΨ _ (by simp), hy]
    show G (θ, 0 + f θ) = _
    rw [zero_add]

end FarFloer.Signs

end
