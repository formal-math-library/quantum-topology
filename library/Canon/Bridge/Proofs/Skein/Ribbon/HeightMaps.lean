import Canon.Lemmas.Analysis.ReparamGluing

/-!
# Changes of height

Increasing changes of the height that take a band to a given one and keep the heights near the
faces of a slab. Near a turning point a strand has two arms, on each of which the height increases
or decreases in the horizontal coordinate. A change of height prescribed beyond a level is continued
towards the turning point so that a part of an arm goes to the corresponding part of a translated
arm.

## Main results

* `RibbonSkein.OtherBridge.exists_height`: a band goes affinely to another inside a slab.
* `RibbonSkein.OtherBridge.exists_arm_height`, `RibbonSkein.OtherBridge.exists_arm_height'`: the
  changes of height along an arm at a turning point.
-/

noncomputable section

open Set Function Filter
open scoped ContDiff Topology

namespace RibbonSkein.OtherBridge

/-- A strict inequality of continuous functions at `0` holds at small positive arguments. -/
theorem eventually_lt_at_zero {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : f 0 < g 0) : ∀ᶠ t in 𝓝[>] (0 : ℝ), f t < g t :=
  ((hf.tendsto 0).eventually_lt (hg.tendsto 0) h).filter_mono nhdsWithin_le_nhds

/-- Two increasing maps of the line, the first lower at a point than the second at a later one,
are parts of one increasing map. -/
theorem exists_deriv_pos_glue {t₀ t₁ : ℝ} (ht : t₀ < t₁) {f₀ f₁ : ℝ → ℝ}
    (h₀ : ContDiff ℝ ∞ f₀) (d₀ : ∀ t, 0 < deriv f₀ t) (h₁ : ContDiff ℝ ∞ f₁)
    (d₁ : ∀ t, 0 < deriv f₁ t) (hlt : f₀ t₀ < f₁ t₁) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ (∀ t, 0 < deriv g t) ∧ EqOn g f₀ (Iic t₀) ∧
      EqOn g f₁ (Ici t₁) := by
  obtain ⟨φ, hφ, hφd, he₀, he₁⟩ := MonotoneInterpolation.exists_contDiff_deriv_pos_between ht
    (.of_forall fun _ => h₀.contDiffAt) (.of_forall fun _ => h₁.contDiffAt) hlt (d₀ t₀) (d₁ t₁)
  set g : ℝ → ℝ := fun t => if t ≤ t₀ then f₀ t else if t₁ ≤ t then f₁ t else φ t
  have hl : EqOn g f₀ (Iic t₀) := fun t h => if_pos h
  have hr : EqOn g f₁ (Ici t₁) := fun t h => by
    simp [g, not_le.2 (ht.trans_le h), mem_Ici.1 h]
  have hm : EqOn g φ (Ioo t₀ t₁) := fun t h => by simp [g, not_le.2 h.1, not_le.2 h.2]
  have key : ∀ t, ∃ f, ContDiff ℝ ∞ f ∧ (∀ s, 0 < deriv f s) ∧ g =ᶠ[𝓝 t] f := by
    intro t
    rcases lt_trichotomy t t₀ with h | rfl | h
    · exact ⟨f₀, h₀, d₀, hl.eventuallyEq_of_mem (Iic_mem_nhds h)⟩
    · refine ⟨f₀, h₀, d₀, ?_⟩
      filter_upwards [he₀, Iio_mem_nhds ht] with s hs hs'
      rcases le_or_gt s t with h | h
      · exact hl h
      · exact (hm ⟨h, hs'⟩).trans hs
    rcases lt_trichotomy t t₁ with h' | rfl | h'
    · exact ⟨φ, hφ, hφd, hm.eventuallyEq_of_mem (Ioo_mem_nhds h h')⟩
    · refine ⟨f₁, h₁, d₁, ?_⟩
      filter_upwards [he₁, Ioi_mem_nhds h] with s hs hs'
      rcases le_or_gt t s with h' | h'
      · exact hr h'
      · exact (hm ⟨hs', h'⟩).trans hs
    · exact ⟨f₁, h₁, d₁, hr.eventuallyEq_of_mem (Ici_mem_nhds h')⟩
  refine ⟨g, contDiff_iff_contDiffAt.2 fun t => ?_, fun t => ?_, hl, hr⟩
  · obtain ⟨f, hf, -, he⟩ := key t
    exact hf.contDiffAt.congr_of_eventuallyEq he
  · obtain ⟨f, -, hfd, he⟩ := key t
    exact he.deriv_eq ▸ hfd t

variable {c1 c2 : ℝ}

/-- **Heights in a slab.** A band goes affinely to another one by an increasing change of height
that is the identity near and beyond the two faces. -/
theorem exists_height {a b d1 d2 : ℝ} (hac : a < c1) (hc : c1 ≤ c2) (hcb : c2 < b) (had : a < d1)
    (hd : d1 ≤ d2) (hdb : d2 < b) (hiff : c1 = c2 ↔ d1 = d2) :
    ∃ (g : ℝ → ℝ) (η β : ℝ), ContDiff ℝ ∞ g ∧ (∀ t, 0 < deriv g t) ∧ 0 < η ∧ 0 < β ∧
      EqOn g id (Iic (a + η)) ∧ EqOn g id (Ici (b - η)) ∧
      EqOn g (fun t => d1 + β * (t - c1)) (Ioo (c1 - η) (c2 + η)) ∧ g c1 = d1 ∧ g c2 = d2 := by
  obtain ⟨β, hβ, hβd⟩ : ∃ β : ℝ, 0 < β ∧ β * (c2 - c1) = d2 - d1 := by
    rcases hc.eq_or_lt with h | h
    · exact ⟨1, one_pos, by rw [h, hiff.1 h]; ring⟩
    · have h' : d1 < d2 := lt_of_le_of_ne hd (fun he => h.ne (hiff.2 he))
      exact ⟨(d2 - d1) / (c2 - c1), div_pos (sub_pos.2 h') (sub_pos.2 h),
        div_mul_cancel₀ _ (sub_pos.2 h).ne'⟩
  set ℓ : ℝ → ℝ := fun t => d1 + β * (t - c1) with hℓ
  have hℓs : ContDiff ℝ ∞ ℓ := by fun_prop
  have hℓd : ∀ t, 0 < deriv ℓ t := fun t => by
    rw [(show HasDerivAt ℓ (β * 1) t from
      (((hasDerivAt_id t).sub_const c1).const_mul β).const_add d1).deriv, mul_one]
    exact hβ
  obtain ⟨η, hη, hηc, hηb, hηl, hηr⟩ : ∃ η : ℝ, 0 < η ∧ a + η < c1 - η ∧ c2 + η < b - η ∧
      a + η < ℓ (c1 - η) ∧ ℓ (c2 + η) < b - η :=
    (eventually_mem_nhdsWithin.and
      ((eventually_lt_at_zero (f := fun η => a + η) (g := fun η => c1 - η) (by fun_prop)
          (by fun_prop) (by simpa using hac)).and
        ((eventually_lt_at_zero (f := fun η => c2 + η) (g := fun η => b - η) (by fun_prop)
          (by fun_prop) (by simpa using hcb)).and
        ((eventually_lt_at_zero (f := fun η => a + η) (g := fun η => ℓ (c1 - η)) (by fun_prop)
          (by fun_prop) (by simpa [hℓ] using had)).and
        (eventually_lt_at_zero (f := fun η => ℓ (c2 + η)) (g := fun η => b - η) (by fun_prop)
          (by fun_prop) (by simpa [hℓ, hβd] using hdb)))))).exists
  obtain ⟨g₁, hg₁, hg₁', hl, hm⟩ := exists_deriv_pos_glue hηc contDiff_id (by simp) hℓs hℓd hηl
  obtain ⟨g, hg, hg', hgl, hgr⟩ := exists_deriv_pos_glue hηb hg₁ hg₁' contDiff_id (by simp)
    (by rw [hm (show c1 - η ≤ c2 + η by linarith)]; exact hηr)
  have hband : EqOn g ℓ (Ioo (c1 - η) (c2 + η)) := fun t ht =>
    (hgl (show t ≤ c2 + η from ht.2.le)).trans (hm (show c1 - η ≤ t from ht.1.le))
  refine ⟨g, η, β, hg, hg', hη, hβ, fun t ht => ?_, hgr, hband, ?_, ?_⟩
  · rw [hgl (show t ≤ c2 + η by linarith [mem_Iic.1 ht])]
    exact hl ht
  · rw [hband ⟨by linarith, by linarith⟩]; simp [hℓ]
  · rw [hband ⟨by linarith, by linarith⟩, hℓ]; dsimp only; rw [hβd]; ring

/-- On an interval where two functions increase or decrease together the second is an increasing
change of the first. -/
theorem exists_isIncrDiffeo_comp_eq {p q σ : ℝ} (hpq : p ≤ q) {H K : ℝ → ℝ}
    (hH : ContDiff ℝ ∞ H) (hK : ContDiff ℝ ∞ K)
    (hd : ∀ x ∈ Icc p q, 0 < σ * deriv H x ∧ 0 < σ * deriv K x) :
    ∃ u : ℝ → ℝ, TangleB.IsIncrDiffeo u ∧ ∀ x ∈ Icc p q, u (H x) = K x := by
  have key : ∀ {p q : ℝ} {H K : ℝ → ℝ}, p ≤ q → ContDiff ℝ ∞ H → ContDiff ℝ ∞ K →
      (∀ x ∈ Icc p q, 0 < deriv H x ∧ 0 < deriv K x) →
      ∃ u : ℝ → ℝ, TangleB.IsIncrDiffeo u ∧ ∀ x ∈ Icc p q, u (H x) = K x := by
    intro p q H K hpq hH hK hd
    obtain ⟨H', hH', hHe⟩ := TangleB.IsIncrDiffeo.exists_extension hpq isOpen_univ
      (subset_univ _) hH.contDiffOn fun x hx => (hd x hx).1
    obtain ⟨K', hK', hKe⟩ := TangleB.IsIncrDiffeo.exists_extension hpq isOpen_univ
      (subset_univ _) hK.contDiffOn fun x hx => (hd x hx).2
    exact ⟨_, hK'.comp hH'.invFun, fun x hx => by
      rw [← hHe hx, hH'.invFun_apply, hKe hx]⟩
  rcases lt_trichotomy σ 0 with hσ | rfl | hσ
  · obtain ⟨u, hu, hue⟩ := key (H := fun x => H (-x)) (K := fun x => K (-x)) (neg_le_neg hpq)
      (hH.comp contDiff_neg) (hK.comp contDiff_neg) fun x hx => by
        obtain ⟨h1, h2⟩ := hd (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
        rw [deriv_comp_neg, deriv_comp_neg]
        exact ⟨neg_pos.2 (neg_of_mul_pos_right h1 hσ.le),
          neg_pos.2 (neg_of_mul_pos_right h2 hσ.le)⟩
    exact ⟨u, hu, fun x hx => by
      simpa using hue (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩⟩
  · exact absurd (hd p (left_mem_Icc.2 hpq)).1 (by simp)
  · exact key hpq hH hK fun x hx =>
      ⟨pos_of_mul_pos_right (hd x hx).1 hσ.le, pos_of_mul_pos_right (hd x hx).2 hσ.le⟩

variable {g H Hs : ℝ → ℝ} {m x₀ xs σ ε η : ℝ}

/-- **The left arm.** A change of height given beyond a level continues towards the turning point
so as to take a part of the left arm to its translate. -/
theorem exists_arm_height (hg : ContDiff ℝ ∞ g) (hg' : ∀ t, 0 < deriv g t)
    (hH : ContDiff ℝ ∞ H) (hHs : ContDiff ℝ ∞ Hs) (hσ : σ = 1 ∨ σ = -1) (hε : 0 < ε) (hη : 0 < η)
    (hm : H x₀ = m) (hms : Hs xs = g m)
    (hdH : ∀ x ∈ Ico (x₀ - ε) x₀, σ * deriv H x < 0)
    (hdHs : ∀ x ∈ Ico (x₀ - ε) x₀, σ * deriv Hs (x + (xs - x₀)) < 0) :
    ∃ ε' ∈ Ioc 0 ε, σ * (H (x₀ - ε') - m) < η ∧ ∀ ε'' ∈ Ioo 0 ε', ∃ g₀ : ℝ → ℝ,
      ContDiff ℝ ∞ g₀ ∧ (∀ t, 0 < deriv g₀ t) ∧
      (∀ x ∈ Icc (x₀ - ε') (x₀ - ε''), g₀ (H x) = Hs (x + (xs - x₀))) ∧
      ∀ h, η ≤ σ * (h - m) → g₀ h = g h := by
  set K : ℝ → ℝ := fun x => Hs (x + (xs - x₀)) with hK
  have hKs : ContDiff ℝ ∞ K := hHs.comp (contDiff_id.add contDiff_const)
  have hmono : ∀ x ∈ Icc (x₀ - ε) x₀, ∀ y ∈ Icc (x₀ - ε) x₀, x ≤ y → σ * H y ≤ σ * H x :=
    fun x hx y hy hxy => (strictAntiOn_of_deriv_neg (f := fun x => σ * H x) (convex_Icc _ _)
      (continuousOn_const.mul hH.continuous.continuousOn) fun z hz => by
        rw [interior_Icc] at hz
        rw [deriv_const_mul_field]
        exact hdH z ⟨hz.1.le, hz.2⟩).antitoneOn hx hy hxy
  have hgm : σ * g m < σ * g (m + σ * η) := by
    have hmg := strictMono_of_deriv_pos hg'
    rcases hσ with rfl | rfl
    · simpa using hmg (lt_add_of_pos_right m hη)
    · simpa using hmg (add_lt_iff_neg_left.2 (neg_neg_of_pos hη))
  obtain ⟨ε', hε', hεε, hηH, hηK⟩ : ∃ ε' : ℝ, 0 < ε' ∧ ε' < ε ∧
      σ * (H (x₀ - ε') - m) < η ∧ σ * K (x₀ - ε') < σ * g (m + σ * η) :=
    (eventually_mem_nhdsWithin.and
      ((eventually_lt_at_zero (f := fun t => t) (g := fun _ => ε) (by fun_prop) (by fun_prop)
          hε).and
        ((eventually_lt_at_zero (f := fun t => σ * (H (x₀ - t) - m)) (g := fun _ => η)
          (by fun_prop) (by fun_prop) (by simpa [hm] using hη)).and
        (eventually_lt_at_zero (f := fun t => σ * K (x₀ - t))
          (g := fun _ => σ * g (m + σ * η)) (by fun_prop) (by fun_prop)
          (by simpa [hK, hms] using hgm))))).exists
  refine ⟨ε', ⟨hε', hεε.le⟩, hηH, fun ε'' hε'' => ?_⟩
  have hp : x₀ - ε' ≤ x₀ - ε'' := by linarith [hε''.2]
  obtain ⟨u, hu, hue⟩ := exists_isIncrDiffeo_comp_eq (σ := -σ) hp hH hKs fun x hx => by
    have hx' : x ∈ Ico (x₀ - ε) x₀ := ⟨by linarith [hx.1], by linarith [hx.2, hε''.1]⟩
    constructor
    · linarith [hdH x hx']
    · rw [hK, deriv_comp_add_const]
      linarith [hdHs x hx']
  have hu₀ := hue _ (left_mem_Icc.2 hp)
  have hle : ∀ x ∈ Icc (x₀ - ε') (x₀ - ε''), σ * H x ≤ σ * H (x₀ - ε') := fun x hx =>
    hmono _ ⟨by linarith, by linarith⟩ x ⟨by linarith [hx.1], by linarith [hx.2, hε''.1]⟩ hx.1
  rcases hσ with rfl | rfl
  · obtain ⟨g₀, hg₀, hg₀', hl, hr⟩ := exists_deriv_pos_glue
      (show H (x₀ - ε') < m + η by linarith) hu.contDiff hu.deriv_pos hg hg'
      (by rw [hu₀]; simpa using hηK)
    exact ⟨g₀, hg₀, hg₀', fun x hx => (hl (show H x ≤ _ by simpa using hle x hx)).trans (hue x hx),
      fun h hh => hr (show m + η ≤ h by linarith)⟩
  · obtain ⟨g₀, hg₀, hg₀', hl, hr⟩ := exists_deriv_pos_glue
      (show m - η < H (x₀ - ε') by linarith) hg hg' hu.contDiff hu.deriv_pos
      (by rw [hu₀]; simpa [sub_eq_add_neg] using hηK)
    exact ⟨g₀, hg₀, hg₀', fun x hx =>
        (hr (show H (x₀ - ε') ≤ H x by simpa using hle x hx)).trans (hue x hx),
      fun h hh => hl (show h ≤ m - η by linarith)⟩

/-- **The right arm.** -/
theorem exists_arm_height' (hg : ContDiff ℝ ∞ g) (hg' : ∀ t, 0 < deriv g t)
    (hH : ContDiff ℝ ∞ H) (hHs : ContDiff ℝ ∞ Hs) (hσ : σ = 1 ∨ σ = -1) (hε : 0 < ε) (hη : 0 < η)
    (hm : H x₀ = m) (hms : Hs xs = g m)
    (hdH : ∀ x ∈ Ioc x₀ (x₀ + ε), 0 < σ * deriv H x)
    (hdHs : ∀ x ∈ Ioc x₀ (x₀ + ε), 0 < σ * deriv Hs (x + (xs - x₀))) :
    ∃ ε' ∈ Ioc 0 ε, σ * (H (x₀ + ε') - m) < η ∧ ∀ ε'' ∈ Ioo 0 ε', ∃ g₀ : ℝ → ℝ,
      ContDiff ℝ ∞ g₀ ∧ (∀ t, 0 < deriv g₀ t) ∧
      (∀ x ∈ Icc (x₀ + ε'') (x₀ + ε'), g₀ (H x) = Hs (x + (xs - x₀))) ∧
      ∀ h, η ≤ σ * (h - m) → g₀ h = g h := by
  obtain ⟨ε', hε', hηH, h⟩ := exists_arm_height (H := fun x => H (-x)) (Hs := fun x => Hs (-x))
    (x₀ := -x₀) (xs := -xs) hg hg' (hH.comp contDiff_neg) (hHs.comp contDiff_neg) hσ hε hη
    (by simpa using hm) (by simpa using hms)
    (fun x hx => by
      rw [deriv_comp_neg]
      linarith [hdH (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩])
    (fun x hx => by
      rw [deriv_comp_neg, show -(x + (-xs - -x₀)) = -x + (xs - x₀) by ring]
      linarith [hdHs (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩])
  rw [show -(-x₀ - ε') = x₀ + ε' by ring] at hηH
  refine ⟨ε', hε', hηH, fun ε'' hε'' => ?_⟩
  obtain ⟨g₀, h1, h2, h3, h4⟩ := h ε'' hε''
  refine ⟨g₀, h1, h2, fun x hx => ?_, h4⟩
  have := h3 (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
  rwa [neg_neg, show -(-x + (-xs - -x₀)) = x + (xs - x₀) by ring] at this

end RibbonSkein.OtherBridge
