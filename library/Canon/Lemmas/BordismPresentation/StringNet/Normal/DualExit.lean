import Canon.Lemmas.BordismPresentation.StringNet.Cells.Germ
import Canon.Lemmas.BordismPresentation.StringNet.Cells.HalfBall
import Canon.Lemmas.BordismPresentation.StringNet.Local.DiscInverse
import Canon.Lemmas.BordismPresentation.StringNet.Normal.Discs
import Canon.Lemmas.BordismPresentation.StringNet.Surgery.StarDisc

/-!
# Where a dual graph leaves the polygons

An edge of a dual graph crosses its edge of the decomposition from the polygon on the left of the
positive dart to the one on the right: in the coordinates of the cone over the side it reaches
the interval along a straight segment from above.

## Main definitions and results

* `BordismPresentation.StringNets.sideCone`: the cone over the side of a dart, from the centre.
* `BordismPresentation.StringNets.eventually_upper_of_middle`: the upper half of a disc whose
  middle line runs forwards along the axis of a plane chart is above the axis.
* `BordismPresentation.StringNets.IsExit`: a half-edge reaches the side of a dart from above.
* `BordismPresentation.StringNets.exists_isExit`: it does at a crossing.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Set Filter Topology Function
open _root_.BordismPresentation.StringNet
open scoped Manifold

universe s v u t

variable {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {U : Set S}

/-- Round a point of a plane chart a small square is a disc. -/
theorem exists_square_disc {Ψ : ℂ → S} {O : Set ℂ} (hΨ : IsPlaneChart σ Ψ O) {p : ℂ}
    (hp : p ∈ O) :
    ∃ (r : ℝ) (A : ℂ →ᵃ[ℝ] ℂ), 0 < r ∧ IsEmbeddedDisc σ (Ψ '' O) (Ψ ∘ A) ∧
      A '' unitSquare ⊆ O ∧ Injective A ∧ ∀ z, A (squareCentre + z) = p + r • z := by
  obtain ⟨r₀, hr₀, hball⟩ := Metric.isOpen_iff.1 hΨ.isOpen p hp
  set r : ℝ := r₀ / 2 with hr
  have hrpos : 0 < r := half_pos hr₀
  set A : ℂ →ᵃ[ℝ] ℂ := similarity (r : ℂ) (p - (r : ℂ) * squareCentre) with hA
  have hAinj : Injective A := by
    intro x y e
    simp only [hA, similarity_apply, add_left_inj] at e
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hrpos.ne') e
  have hAO : A '' unitSquare ⊆ O := by
    rintro _ ⟨z, ⟨⟨a, b⟩, c, d⟩, rfl⟩
    refine hball ?_
    have hn : ‖z - squareCentre‖ ≤ 1 := by
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      have h1 : |(z - squareCentre).re| ≤ 1 / 2 := by
        rw [abs_le]; constructor <;> simp [squareCentre] <;> linarith
      have h2 : |(z - squareCentre).im| ≤ 1 / 2 := by
        rw [abs_le]; constructor <;> simp [squareCentre] <;> linarith
      linarith
    rw [Metric.mem_ball, dist_eq_norm,
      show A z - p = (r : ℂ) * (z - squareCentre) by simp [hA]; ring, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hrpos]
    calc r * ‖z - squareCentre‖ ≤ r * 1 := mul_le_mul_of_nonneg_left hn hrpos.le
      _ < r₀ := by linarith
  exact ⟨r, A, hrpos, hΨ.disc A (det_similarity_linear_pos
    (Complex.ofReal_ne_zero.2 hrpos.ne') _) hAO, hAO, hAinj,
    fun z => by simp [hA, Complex.real_smul]; ring⟩

/-- **The upper half of a disc is above the axis** of a plane chart along which the middle line of
the disc runs forwards. -/
theorem eventually_upper_of_middle {Ψ : ℂ → S} {O : Set ℂ} (hΨ : IsPlaneChart σ Ψ O) {h : ℂ → S}
    (hd : IsEmbeddedDisc σ U h) {φ : ℝ → ℝ} (hφ : StrictMonoOn φ (Icc 0 1))
    (hφc : ContinuousOn φ (Icc 0 1)) (ht : ((φ (1 / 2) : ℝ) : ℂ) ∈ O)
    (hh : ∀ u ∈ Icc (0 : ℝ) 1, ((φ u : ℝ) : ℂ) ∈ O → h ⟨u, 1 / 2⟩ = Ψ (φ u : ℝ)) :
    ∀ᶠ v in 𝓝[<] (1 / 2 : ℝ), ∃ z ∈ O, 0 < z.im ∧ h ⟨1 / 2, 1 - v⟩ = Ψ z := by
  classical
  have hhalf : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by constructor <;> norm_num
  set t := φ (1 / 2) with htdef
  -- a square round the crossing as a disc
  obtain ⟨r, A, hrpos, hkd, hAO, hAinj, hAe⟩ := exists_square_disc hΨ ht
  have hAc : A squareCentre = t := by simpa using hAe 0
  set k : ℂ → S := Ψ ∘ A with hk
  have hc : squareCentre ∈ openUnitSquare := squareCentre_mem
  have hcS : squareCentre ∈ unitSquare := openUnitSquare_subset hc
  have hhc : h squareCentre = Ψ t := hh (1 / 2) hhalf ht
  have hkc : k squareCentre = Ψ t := by simp [hk, hAc]
  -- the change of coordinates near the centre
  set g : ℂ → ℂ := fun z => invFunOn k unitSquare (h z) with hg
  set f : ℂ → ℂ := fun z => A (g z) with hf
  obtain ⟨e, he, hte⟩ := σ.exists_chart (Ψ t)
  obtain ⟨u₁, hu₁, A₁, hA₁, hsel₁⟩ := hd.positive squareCentre hc e he (hhc.symm ▸ hte)
  obtain ⟨u₂, hu₂, A₂, hA₂, hsel₂⟩ :=
    isSignedAffineSelectionAt_invFunOn hkd hc he (hkc.symm ▸ hte)
  have hcont : ContinuousAt h squareCentre := (continuousOn_disc hd).continuousAt
    (mem_of_superset (isOpen_openUnitSquare.mem_nhds hc) openUnitSquare_subset)
  have hev : ∀ᶠ z in 𝓝 squareCentre, z ∈ u₁ ∧ z ∈ openUnitSquare ∧
      h z ∈ e.source ∩ k '' openUnitSquare ∧ e (h z) ∈ u₂ := by
    refine Eventually.and (p := (· ∈ u₁)) hu₁ (Eventually.and (p := (· ∈ openUnitSquare))
      (isOpen_openUnitSquare.mem_nhds hc) (Eventually.and ?_ ?_))
    · exact hcont.eventually (((e.open_source.inter
        (isOpen_image_disc hkd isOpen_openUnitSquare Subset.rfl))).mem_nhds
        ⟨hhc.symm ▸ hte, squareCentre, hc, hkc.trans hhc.symm⟩)
    · have h2 : u₂ ∈ 𝓝 (e (h squareCentre)) := by rwa [hhc, ← hkc]
      exact (ContinuousAt.comp (e.continuousAt (hhc.symm ▸ hte)) hcont).eventually h2
  obtain ⟨ρ, hρ, hB⟩ := Metric.eventually_nhds_iff_ball.1 hev
  have hfΨ : ∀ z ∈ Metric.ball squareCentre ρ, f z ∈ O ∧ Ψ (f z) = h z := fun z hz => by
    obtain ⟨-, -, ⟨-, y, hy, hye⟩, -⟩ := hB z hz
    have hgy : g z = y := by
      rw [hg]; simp only [← hye, invFunOn_disc_eq hkd (openUnitSquare_subset hy)]
    refine ⟨hAO (mem_image_of_mem A (hgy.symm ▸ openUnitSquare_subset hy)), ?_⟩
    show k (g z) = h z
    rw [hgy, hye]
  have hfinj : InjOn f (Metric.ball squareCentre ρ) := fun z hz z' hz' e => hd.injOn
    (openUnitSquare_subset (hB z hz).2.1) (openUnitSquare_subset (hB z' hz').2.1)
    (by rw [← (hfΨ z hz).2, ← (hfΨ z' hz').2, e])
  have hfc : ContinuousOn f (Metric.ball squareCentre ρ) :=
    A.continuous_of_finiteDimensional.comp_continuousOn
      ((continuousOn_invFunOn_disc hkd).comp ((continuousOn_disc hd).mono fun z hz =>
        openUnitSquare_subset (hB z hz).2.1) fun z hz => (hB z hz).2.2.1.2)
  have hsel : ∀ z ∈ Metric.ball squareCentre ρ,
      ∃ T ∈ (Finset.image₂ (fun b a => b.comp a) A₂ A₁).image (A.comp ·), f z = T z := by
    intro z hz
    obtain ⟨hz1, -, ⟨hzs, -⟩, hz2⟩ := hB z hz
    obtain ⟨a, ha, e1⟩ := hsel₁ z hz1
    obtain ⟨b, hb, e2⟩ := hsel₂ _ hz2
    refine ⟨A.comp (b.comp a), Finset.mem_image_of_mem _ (Finset.mem_image₂_of_mem hb ha), ?_⟩
    simp only [Function.comp_apply, id, e.left_inv hzs] at e2
    simp only [Function.comp_apply, id] at e1
    simp only [hf, hg, e2, e1, AffineMap.comp_apply]
  have hdet : ∀ T ∈ (Finset.image₂ (fun b a => b.comp a) A₂ A₁).image (A.comp ·),
      0 < LinearMap.det T.linear := by
    intro T hT
    obtain ⟨c, hc', rfl⟩ := Finset.mem_image.1 hT
    obtain ⟨b, hb, a, ha, rfl⟩ := Finset.mem_image₂.1 hc'
    have hb' := hA₂ b hb
    have ha' := hA₁ a ha
    simp only [Units.val_one, Int.cast_one, one_mul] at ha' hb'
    simp only [AffineMap.comp_linear, LinearMap.det_comp]
    have hA1 : A.linear 1 = (r : ℂ) := by
      have h1 : A ((1 : ℂ) +ᵥ squareCentre) = A.linear 1 +ᵥ A squareCentre := A.map_vadd _ _
      rw [vadd_eq_add, vadd_eq_add, add_comm (1 : ℂ), hAe, hAc] at h1
      simp only [Complex.real_smul, mul_one] at h1
      exact add_right_cancel (h1.symm.trans (add_comm _ _))
    have hAI : A.linear Complex.I = (r : ℂ) * Complex.I := by
      have h1 : A (Complex.I +ᵥ squareCentre) = A.linear Complex.I +ᵥ A squareCentre :=
        A.map_vadd _ _
      rw [vadd_eq_add, vadd_eq_add, add_comm Complex.I, hAe, hAc] at h1
      simp only [Complex.real_smul] at h1
      exact add_right_cancel (h1.symm.trans (add_comm _ _))
    have hAdet : 0 < LinearMap.det A.linear := by
      rw [det_eq_cross, hA1, hAI]
      simp only [cross, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im,
        Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero]
      positivity
    positivity
  -- on the middle line it is the parameter
  obtain ⟨δ, hδ, hδρ, hδ2, hδO⟩ : ∃ δ > 0, δ < ρ ∧ δ ≤ 1 / 2 ∧
      ∀ u ∈ Icc (1 / 2 - δ) (1 / 2 + δ), ((φ u : ℝ) : ℂ) ∈ O := by
    obtain ⟨δ, hδ, hδ'⟩ := Metric.mem_nhdsWithin_iff.1
      ((Complex.continuous_ofReal.continuousAt.comp_continuousWithinAt (hφc _ hhalf))
        (hΨ.isOpen.mem_nhds ht))
    refine ⟨min (min (δ / 2) (ρ / 2)) (1 / 2),
      lt_min (lt_min (half_pos hδ) (half_pos hρ)) (by norm_num),
      (min_le_left _ _).trans_lt ((min_le_right _ _).trans_lt (half_lt_self hρ)),
      min_le_right _ _, fun u hu => hδ' ⟨?_, ?_⟩⟩
    · rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      have := (min_le_left (min (δ / 2) (ρ / 2)) (1 / 2)).trans (min_le_left _ _)
      constructor <;> linarith [hu.1, hu.2]
    · have := min_le_right (min (δ / 2) (ρ / 2)) (1 / 2 : ℝ)
      constructor <;> linarith [hu.1, hu.2]
  have hI : Icc (1 / 2 - δ) (1 / 2 + δ) ⊆ Icc (0 : ℝ) 1 :=
    Icc_subset_Icc (by linarith) (by linarith)
  have hmid : ∀ u ∈ Icc (1 / 2 - δ) (1 / 2 + δ),
      (⟨u, 1 / 2⟩ : ℂ) ∈ Metric.ball squareCentre ρ ∧ f ⟨u, 1 / 2⟩ = φ u := by
    intro u hu
    have hb : (⟨u, 1 / 2⟩ : ℂ) ∈ Metric.ball squareCentre ρ := by
      rw [Metric.mem_ball, dist_eq_norm,
        show (⟨u, 1 / 2⟩ : ℂ) - squareCentre = ((u - 1 / 2 : ℝ) : ℂ) by
          apply Complex.ext <;> simp [squareCentre],
        Complex.norm_real, Real.norm_eq_abs, abs_lt]
      constructor <;> linarith [hu.1, hu.2]
    exact ⟨hb, hΨ.injOn (hfΨ _ hb).1 (hδO u hu) ((hfΨ _ hb).2.trans (hh u (hI hu) (hδO u hu)))⟩
  have hlo : φ (1 / 2 - δ) < t := hφ (hI ⟨le_rfl, by linarith⟩) hhalf (by linarith)
  have hhi : t < φ (1 / 2 + δ) := hφ hhalf (hI ⟨by linarith, le_rfl⟩) (by linarith)
  -- so near the centre only the middle line goes to the axis
  have hfc₀ : f squareCentre = t := by
    have := (hmid (1 / 2) ⟨by linarith, by linarith⟩).2
    exact this
  obtain ⟨η, hη, hηρ, haxis⟩ : ∃ η > 0, η ≤ ρ ∧
      ∀ z ∈ Metric.ball squareCentre η, (f z).im = 0 → z.im = 1 / 2 := by
    have hre : ∀ᶠ z in 𝓝 squareCentre, (f z).re ∈ Ioo (φ (1 / 2 - δ)) (φ (1 / 2 + δ)) :=
      (Complex.continuous_re.continuousAt.comp
        (hfc.continuousAt (Metric.ball_mem_nhds _ hρ))).eventually
          (Ioo_mem_nhds (by simpa [hfc₀] using hlo) (by simpa [hfc₀] using hhi))
    obtain ⟨η, hη, hη'⟩ := Metric.eventually_nhds_iff_ball.1 hre
    refine ⟨min η ρ, lt_min hη hρ, min_le_right _ _, fun z hz h0 => ?_⟩
    obtain ⟨u, hu, hue⟩ := intermediate_value_Icc (by linarith) (hφc.mono hI)
      (Ioo_subset_Icc_self (hη' z (Metric.ball_subset_ball (min_le_left _ _) hz)))
    obtain ⟨hb, hfu⟩ := hmid u hu
    have : z = ⟨u, 1 / 2⟩ := hfinj (Metric.ball_subset_ball (min_le_right _ _) hz) hb
      (hfu.symm ▸ Complex.ext hue.symm h0)
    rw [this]
  -- one point above is sent above
  obtain ⟨η', hη', hη'η, hη'δ⟩ : ∃ η' > 0, η' ≤ η ∧ η' ≤ δ :=
    ⟨min η δ, lt_min hη hδ, min_le_left _ _, min_le_right _ _⟩
  set H : Set ℂ := Metric.ball squareCentre η ∩ {z | 1 / 2 < z.im} with hH
  set m : ℂ := ((1 / 2 : ℝ) : ℂ) * Complex.I with hm
  have hshift : ∀ w ∈ Icc (1 / 2 - η' / 4) (1 / 2 + η' / 4) ×ℂ Icc 0 (η' / 4),
      w + m ∈ Metric.ball squareCentre η := by
    rintro w ⟨⟨a, b⟩, c, d⟩
    rw [Metric.mem_ball, dist_eq_norm]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
    have h1 : |(w + m - squareCentre).re| ≤ η' / 4 := by
      rw [abs_le]; constructor <;> simp [hm, squareCentre] <;> linarith
    have h2 : |(w + m - squareCentre).im| ≤ η' / 4 := by
      rw [abs_le]; constructor <;> simp [hm, squareCentre] <;> linarith
    linarith
  obtain ⟨x, hx, ρ', hρ', T, hT, hfT⟩ := exists_halfBall_affine
    (f := fun w => f (w + m)) (show 1 / 2 - η' / 4 < 1 / 2 + η' / 4 by linarith)
    (show (0 : ℝ) < η' / 4 by linarith)
    (hfc.comp (continuous_id.add continuous_const).continuousOn fun w hw =>
      Metric.ball_subset_ball hηρ (hshift w hw))
    (((Finset.image₂ (fun b a => b.comp a) A₂ A₁).image (A.comp ·)).image fun T =>
      T.comp ((AffineMap.id ℝ ℂ) + AffineMap.const ℝ ℂ m))
    (fun w hw => by
      obtain ⟨T, hT, e⟩ := hsel _ (Metric.ball_subset_ball hηρ (hshift w hw))
      exact ⟨_, Finset.mem_image_of_mem _ hT, by simpa using e⟩)
    (fun w hw => by
      refine ⟨(· + m) ⁻¹' Metric.ball squareCentre ρ,
        (continuous_add_const m).continuousAt.preimage_mem_nhds
        (Metric.isOpen_ball.mem_nhds (Metric.ball_subset_ball hηρ (hshift w
          ⟨Ioo_subset_Icc_self hw.1, Ioo_subset_Icc_self hw.2⟩))),
        ((Finset.image₂ (fun b a => b.comp a) A₂ A₁).image (A.comp ·)).image fun T =>
          T.comp ((AffineMap.id ℝ ℂ) + AffineMap.const ℝ ℂ m), fun T hT => ?_, fun y hy => ?_⟩
      · obtain ⟨T', hT', rfl⟩ := Finset.mem_image.1 hT
        simpa [AffineMap.comp_linear] using hdet T' hT'
      · obtain ⟨T', hT', e⟩ := hsel (y + m) hy
        exact ⟨_, Finset.mem_image_of_mem _ hT', by simpa using e⟩)
  -- on the axis it is increasing
  have hTreal : ∀ y ∈ Icc (1 / 2 - η' / 4) (1 / 2 + η' / 4), |y - x| < ρ' →
      T (y : ℝ) = φ y := by
    intro y hy hyx
    rw [← hfT y (by rw [← Complex.ofReal_sub, Complex.norm_real]; exact hyx) (by simp),
      show ((y : ℂ) + m) = ⟨y, 1 / 2⟩ by apply Complex.ext <;> simp [hm]]
    exact (hmid y ⟨by linarith [hy.1], by linarith [hy.2]⟩).2
  obtain ⟨s, hs, hsρ, hsx, hsc⟩ : ∃ s > 0, s < ρ' ∧ x + s ≤ 1 / 2 + η' / 4 ∧ s ≤ η' / 4 :=
    ⟨min (min (ρ' / 2) (1 / 2 + η' / 4 - x)) (η' / 4),
      lt_min (lt_min (half_pos hρ') (by linarith [hx.2])) (by linarith),
      ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hρ'),
      by linarith [(min_le_left (min (ρ' / 2) (1 / 2 + η' / 4 - x)) (η' / 4)).trans
            (min_le_right _ _)], min_le_right _ _⟩
  have hx0 : T (x : ℝ) = φ x := hTreal x (Ioo_subset_Icc_self hx) (by simpa using hρ')
  have hxs : T ((x + s : ℝ) : ℂ) = φ (x + s) :=
    hTreal (x + s) ⟨by linarith [hx.1], hsx⟩ (by simpa [abs_of_pos hs] using hsρ)
  have hφxs : φ x < φ (x + s) :=
    hφ (hI ⟨by linarith [hx.1], by linarith [hx.2]⟩) (hI ⟨by linarith [hx.1], by linarith⟩)
      (by linarith)
  have hlin : ∀ w : ℂ, T ((x : ℂ) + w) = T.linear w + φ x := fun w => by
    rw [add_comm (x : ℂ) w, show T (w + (x : ℂ)) = T.linear w + T x from T.map_vadd x w, hx0]
  have hT1 : T.linear 1 = (((φ (x + s) - φ x) / s : ℝ) : ℂ) := by
    have h1 := hlin (s • (1 : ℂ))
    rw [show (x : ℂ) + s • (1 : ℂ) = ((x + s : ℝ) : ℂ) by simp, hxs, map_smul,
      Complex.real_smul] at h1
    have hs' : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs.ne'
    rw [Complex.ofReal_div, Complex.ofReal_sub, eq_div_iff hs', h1]
    ring
  have hTI : 0 < (T.linear Complex.I).im := by
    have h1 := hT
    rw [det_eq_cross, hT1] at h1
    simp only [cross, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at h1
    exact pos_of_mul_pos_right h1 (div_nonneg (by linarith) hs.le)
  have hup : ∀ z ∈ H, 0 < (f z).im := by
    set z₀ : ℂ := (x : ℂ) + (s : ℂ) * Complex.I + m with hz₀
    have hz₀H : z₀ ∈ H := by
      refine ⟨hshift _ ⟨by simpa using Ioo_subset_Icc_self hx, ?_⟩, ?_⟩
      · simpa using ⟨hs.le, hsc⟩
      · simp [hz₀, hm, hs]
    have hz₀f : 0 < (f z₀).im := by
      rw [hz₀, hfT ((x : ℂ) + (s : ℂ) * Complex.I)
        (by simpa [abs_of_pos hs] using hsρ) (by simp [hs.le]), hlin,
        ← Complex.real_smul, map_smul]
      simpa using mul_pos hs hTI
    intro z hz
    by_contra hle
    obtain ⟨y, hy, hy0⟩ := ((convex_ball _ _).inter
      (convex_halfSpace_im_gt (1 / 2))).isPreconnected.intermediate_value hz hz₀H
        (Complex.continuous_im.comp_continuousOn (hfc.mono fun y hy =>
          Metric.ball_subset_ball hηρ hy.1)) ⟨not_lt.1 hle, hz₀f.le⟩
    exact (ne_of_gt hy.2) (haxis y hy.1 hy0)
  filter_upwards [Ioo_mem_nhdsLT (show 1 / 2 - η < (1 / 2 : ℝ) by linarith)] with v hv
  have hzH : (⟨1 / 2, 1 - v⟩ : ℂ) ∈ H := by
    refine ⟨?_, show 1 / 2 < 1 - v by linarith [hv.2]⟩
    rw [Metric.mem_ball, dist_eq_norm,
      show (⟨1 / 2, 1 - v⟩ : ℂ) - squareCentre = ((1 / 2 - v : ℝ) : ℂ) * Complex.I by
        apply Complex.ext <;> simp [squareCentre]; ring,
      norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs, abs_lt]
    constructor <;> linarith [hv.1, hv.2]
  obtain ⟨hO', hΨ'⟩ := hfΨ _ (Metric.ball_subset_ball hηρ hzH.1)
  exact ⟨_, hO', hup _ hzH, hΨ'.symm⟩

variable {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F}
  {base : {b : F → D // ∀ f, M.face (b f) = f}}

/-- The cone from the centre over the side of a dart in the polygon on its left. -/
noncomputable def sideCone (base : {b : F → D // ∀ f, M.face (b f) = f}) (d : D) : ℂ → ℂ :=
  rimCone squareCentre (sideStart base d) (sideStart base d + sideDuration base d)

/-- The times of a side lie on the rim. -/
theorem sideStart_mem (d : D) : 0 ≤ sideStart base d ∧
    sideStart base d < sideStart base d + sideDuration base d ∧
      sideStart base d + sideDuration base d ≤ 1 := by
  obtain ⟨h0, h1, h2⟩ := side_interval (sideIndex base d)
  rw [sideStart, sideDuration, ← add_div]
  exact ⟨h0, h1, h2⟩

variable (Δ : CellDecomposition σ M base)

/-- Above the interval the kite of an edge is the cone in the polygon on the left. -/
theorem edgeKite_eq_sideCone (d : D) {z : ℂ} (hz : 0 ≤ z.im) :
    edgeKite Δ d z = Δ.cell (M.face d) (sideCone base d z) := by
  rw [edgeKite, edgeMap, if_pos hz, sideCone, sideStart, sideDuration, ← add_div]

/-- On the interval the kite of an edge is the edge. -/
theorem edgeKite_real (d : D) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : edgeKite Δ d x = Δ.arc d x :=
  edgeMap_real Δ (get_sideIndex d) hx

variable {C : Type u}

/-- The half-edge `a` reaches the side of the dart `d` at the time `τ` at the place `p`, along a
straight segment in the direction `-v` in the cone over the side, and is in the polygon before. -/
structure IsExit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] (G : GraphData C S)
    (d : D) (a : Fin G.numEdges × Bool) (p τ δ : ℝ) (v : ℂ) : Prop where
  pos : 0 < δ
  le_time : δ ≤ τ
  time_lt : τ < 1
  place_mem : p ∈ Ioo (0 : ℝ) 1
  im_pos : 0 < v.im
  mem_triangle : ∀ x ∈ Icc (0 : ℝ) δ, (p : ℂ) + x • v ∈ coneTriangle
  germ_eq : ∀ x ∈ Icc (0 : ℝ) δ,
    G.germ a (τ - x) = Δ.cell (M.face d) (sideCone base d ((p : ℂ) + x • v))
  mem_cell : ∀ x ∈ Ico (0 : ℝ) τ, G.germ a x ∈ Δ.cell (M.face d) '' openUnitSquare
  mem_skeleton_iff : ∀ x ∈ Icc (0 : ℝ) 1, G.germ a x ∈ Δ.skeleton ↔ x = τ

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {U' : Set S}
variable {Δ} in
/-- An exit is one for a shorter segment too. -/
theorem IsExit.mono {G : GraphData C S} {d : D} {a : Fin G.numEdges × Bool} {p τ δ δ' : ℝ}
    {v : ℂ} (H : IsExit Δ G d a p τ δ v) (h0 : 0 < δ') (hle : δ' ≤ δ) :
    IsExit Δ G d a p τ δ' v :=
  ⟨h0, hle.trans H.le_time, H.time_lt, H.place_mem, H.im_pos,
    fun x hx => H.mem_triangle x ⟨hx.1, hx.2.trans hle⟩,
    fun x hx => H.germ_eq x ⟨hx.1, hx.2.trans hle⟩, H.mem_cell, H.mem_skeleton_iff⟩

/-- The path of a half-edge is piecewise linear. -/
theorem isPLPath_germ (G : ColouredGraph C σ U') (a : Fin G.numEdges × Bool) :
    IsPLPath (G.germ a) := by
  obtain ⟨e, b⟩ := a
  cases b
  · exact isPLPath_reverse (G.isPLPath e)
  · exact G.isPLPath e

/-- **A half-edge that crosses an edge from its left exits there.** -/
theorem exists_isExit (G : ColouredGraph C σ U') {d : D} {a : Fin G.numEdges × Bool} {h : ℂ → S}
    (hd : IsEmbeddedDisc σ U h) {φ χ : ℝ → ℝ} (hφ : StrictMonoOn φ (Icc 0 1))
    (hφc : ContinuousOn φ (Icc 0 1)) (hφI : MapsTo φ (Icc 0 1) (Icc 0 1))
    (hχ : StrictMonoOn χ (Icc 0 1)) (hχc : ContinuousOn χ (Icc 0 1))
    (hχI : MapsTo χ (Icc 0 1) (Icc 0 1))
    (hon : ∀ u ∈ Icc (0 : ℝ) 1,
      Δ.arc d (φ u) = h ⟨u, 1 / 2⟩ ∧ G.germ a (χ u) = h ⟨1 / 2, 1 - u⟩)
    (hskel : ∀ x ∈ Icc (0 : ℝ) 1, G.germ a x ∈ Δ.skeleton ↔ x = χ (1 / 2)) :
    ∃ δ v, IsExit Δ G.toGraphData d a (φ (1 / 2)) (χ (1 / 2)) δ v := by
  have hhalf : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by constructor <;> norm_num
  have hinside : ∀ {g : ℝ → ℝ}, StrictMonoOn g (Icc 0 1) → MapsTo g (Icc 0 1) (Icc 0 1) →
      g (1 / 2) ∈ Ioo (0 : ℝ) 1 := fun hg hgI =>
    ⟨(hgI (left_mem_Icc.2 zero_le_one)).1.trans_lt
        (hg (left_mem_Icc.2 zero_le_one) hhalf (by norm_num)),
      (hg hhalf (right_mem_Icc.2 zero_le_one) (by norm_num)).trans_le
        (hgI (right_mem_Icc.2 zero_le_one)).2⟩
  set p := φ (1 / 2) with hpdef
  set τ := χ (1 / 2) with hτdef
  have hp : p ∈ Ioo (0 : ℝ) 1 := hinside hφ hφI
  have hτ : τ ∈ Ioo (0 : ℝ) 1 := hinside hχ hχI
  have hΨ := isPlaneChart_edgeKite Δ d
  have hpO : ((p : ℝ) : ℂ) ∈ edgeRhombus := ⟨by simpa using hp.1, by simpa using hp.2⟩
  obtain ⟨r, A, hr, hkd, hAO, -, hAe⟩ := exists_square_disc hΨ hpO
  have hcross : G.germ a τ = edgeKite Δ d p := by
    rw [(hon _ hhalf).2, edgeKite_real Δ d (Ioo_subset_Icc_self hp), (hon _ hhalf).1]
    norm_num
  obtain ⟨ε, ⟨hε, hε1⟩, w, hw⟩ := exists_straight_path hkd (isPLPath_germ G a) (t := τ) (d := -τ)
    (by rw [add_neg_cancel, uIcc_of_ge hτ.1.le]; exact Icc_subset_Icc le_rfl hτ.2.le)
    squareCentre_mem (by rw [hcross]; simp [show A squareCentre = p by simpa using hAe 0])
  set δ := ε * τ with hδdef
  set v : ℂ := (r / τ) • w with hvdef
  have hδ : 0 < δ := mul_pos hε hτ.1
  have hδτ : δ ≤ τ := mul_le_of_le_one_left hτ.1.le hε1
  have hline : ∀ x ∈ Icc (0 : ℝ) δ,
      (p : ℂ) + x • v ∈ edgeRhombus ∧ G.germ a (τ - x) = edgeKite Δ d ((p : ℂ) + x • v) := by
    intro x hx
    obtain ⟨hm, he⟩ := hw (x / τ) ⟨div_nonneg hx.1 hτ.1.le, (div_le_iff₀ hτ.1).2 hx.2⟩
    have hA' : A (squareCentre + (x / τ) • w) = p + x • v := by
      rw [hAe, hvdef, smul_smul, smul_smul]
      congr 2
      ring
    refine ⟨hA' ▸ hAO (mem_image_of_mem A (openUnitSquare_subset hm)), ?_⟩
    rw [show τ + x / τ * -τ = τ - x by field_simp [hτ.1.ne']; ring, Function.comp_apply, hA'] at he
    exact he
  -- just before the crossing it is above
  have hup := eventually_upper_of_middle hΨ hd hφ hφc hpO fun u hu _ => by
    rw [edgeKite_real Δ d (hφI hu), (hon u hu).1]
  have hI : Icc (0 : ℝ) 1 ∈ 𝓝[<] (1 / 2 : ℝ) :=
    mem_of_superset (Ioo_mem_nhdsLT (show (0 : ℝ) < 1 / 2 by norm_num)) fun x hx =>
      ⟨hx.1.le, by linarith [hx.2]⟩
  have hnear : ∀ᶠ u in 𝓝[<] (1 / 2 : ℝ), u ∈ Icc (0 : ℝ) 1 ∧ χ u ∈ Ioo (τ - δ) τ := by
    filter_upwards [hI, self_mem_nhdsWithin,
      ((hχc (1 / 2) hhalf).mono_of_mem_nhdsWithin hI).eventually
        (Ioi_mem_nhds (show τ - δ < χ (1 / 2) by linarith))] with u hu hlt hgt
    exact ⟨hu, hgt, hχ hu hhalf hlt⟩
  obtain ⟨u, ⟨z, hzO, hz0, hze⟩, hu, hχu⟩ := (hup.and hnear).exists
  have hxI : τ - χ u ∈ Icc (0 : ℝ) δ := ⟨by linarith [hχu.2], by linarith [hχu.1]⟩
  obtain ⟨hxO, hxe⟩ := hline _ hxI
  rw [sub_sub_cancel, (hon u hu).2, hze] at hxe
  have hv : 0 < v.im := by
    rw [hΨ.injOn hzO hxO hxe] at hz0
    simp only [Complex.add_im, Complex.ofReal_im, zero_add, Complex.smul_im, smul_eq_mul] at hz0
    exact pos_of_mul_pos_right hz0 hxI.1
  have htri : ∀ x ∈ Icc (0 : ℝ) δ, (p : ℂ) + x • v ∈ coneTriangle ∧
      G.germ a (τ - x) = Δ.cell (M.face d) (sideCone base d ((p : ℂ) + x • v)) := fun x hx => by
    have him : 0 ≤ ((p : ℂ) + x • v).im := by simpa using mul_nonneg hx.1 hv.le
    exact ⟨mem_coneTriangle (hline x hx).1 him,
      (hline x hx).2.trans (edgeKite_eq_sideCone Δ d him)⟩
  refine ⟨δ, v, hδ, hδτ, hτ.2, hp, hv, fun x hx => (htri x hx).1, fun x hx => (htri x hx).2,
    fun x hx => ?_, hskel⟩
  -- before the crossing it stays in one polygon
  have hopen : ∀ f, IsOpen (Δ.cell f '' openUnitSquare) := fun f =>
    (isPlaneChart_cell Δ f).isOpen_image
  have hcont : ContinuousOn (G.germ a) (Ico 0 τ) :=
    (continuousOn_iff_continuous_domRestrict.2 (isPLPath_germ G a).1).mono fun y hy =>
      ⟨hy.1, hy.2.le.trans hτ.2.le⟩
  have hcov : G.germ a '' Ico 0 τ ⊆ Δ.cell (M.face d) '' openUnitSquare ∪
      ⋃ g ∈ ({M.face d}ᶜ : Set F), Δ.cell g '' openUnitSquare := by
    rintro _ ⟨y, hy, rfl⟩
    rcases Δ.cover (G.germ a y) with h' | h'
    · exact absurd ((hskel y ⟨hy.1, hy.2.le.trans hτ.2.le⟩).1 h') hy.2.ne
    · obtain ⟨g, hg⟩ := mem_iUnion.1 h'
      rcases eq_or_ne g (M.face d) with rfl | hne
      · exact .inl hg
      · exact .inr (mem_biUnion (t := fun g => Δ.cell g '' openUnitSquare) hne hg)
  refine (isPreconnected_Ico.image _ hcont).subset_left_of_subset_union (hopen _)
    (isOpen_biUnion fun g _ => hopen g) ?_ hcov
    ⟨_, mem_image_of_mem _ (show τ - δ ∈ Ico 0 τ from ⟨by linarith, by linarith⟩),
      _, (rimCone_mem squareCentre_mem (sideStart_mem d).1 (sideStart_mem d).2.1
        (sideStart_mem d).2.2 (htri δ ⟨hδ.le, le_rfl⟩).1).2 (by simpa using mul_pos hδ hv),
      (htri δ ⟨hδ.le, le_rfl⟩).2.symm⟩ (mem_image_of_mem _ hx)
  rw [disjoint_iUnion₂_right]
  rintro g (hg : g ≠ M.face d)
  exact disjoint_left.2 fun y ⟨w, hw, hwy⟩ ⟨w', hw', hwy'⟩ =>
    Δ.cell_disjoint _ _ hg.symm w hw w' hw' (hwy.trans hwy'.symm)

end BordismPresentation.StringNets
