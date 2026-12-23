/-
Rectangles in the band about a lower circle.
-/
import Canon.Lemmas.FloerAnalysis.SpinClass.LowerAnnulus
import Canon.Lemmas.FloerAnalysis.SpinClass.SpinorLift

/-!
# A band about a lower circle less a rectangle

The exit of a short cylinder about a saddle carries a strip onto a band about the lower circle.
A rectangle in it is a disc of the level.  A function without zeros on the band less the open
rectangle has a logarithm there when it turns zero times along the two edges of the band.

## Main results

* `FloerAnalysis.SpinClass.exists_log_descend`: logarithms pass to images of compact sets.
* `FloerAnalysis.SpinClass.exists_log_loop`: periodic logarithms of loops which turn zero times.
* `FloerAnalysis.SpinClass.LowerFlow.exists_band_disc`: the band and the disc.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Metric Function PoleDegree

noncomputable section

namespace FloerAnalysis.SpinClass

/-- A continuous function of a compact set that is constant on the fibres of a continuous map
passes to the image. -/
theorem exists_log_descend {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    {R : Set X} (hR : IsCompact R) {A : X → Y} (hA : ContinuousOn A R) {l : X → ℂ}
    (hl : ContinuousOn l R) {f : Y → ℂ} (he : ∀ a ∈ R, Complex.exp (l a) = f (A a))
    (hfib : ∀ a ∈ R, ∀ b ∈ R, A a = A b → l a = l b) :
    ∃ L : Y → ℂ, ContinuousOn L (A '' R) ∧ ∀ y ∈ A '' R, Complex.exp (L y) = f y := by
  classical
  let L : Y → ℂ := fun y => if h : y ∈ A '' R then l h.choose else 0
  have hL : ∀ a ∈ R, L (A a) = l a := fun a ha => by
    have h : A a ∈ A '' R := mem_image_of_mem A ha
    show dite _ _ _ = _
    rw [dif_pos h]
    exact hfib _ h.choose_spec.1 _ ha h.choose_spec.2
  refine ⟨L, continuousOn_iff_isClosed.2 fun C hC => ?_, ?_⟩
  · obtain ⟨C', hC', e⟩ := continuousOn_iff_isClosed.1 hl C hC
    refine ⟨A '' (C' ∩ R), ((hR.inter_left hC').image_of_continuousOn
      (hA.mono inter_subset_right)).isClosed, ?_⟩
    ext y
    constructor
    · rintro ⟨hy, a, ha, rfl⟩
      rw [mem_preimage, hL a ha] at hy
      exact ⟨⟨a, e ▸ ⟨hy, ha⟩, rfl⟩, a, ha, rfl⟩
    · rintro ⟨⟨a, ha, rfl⟩, -⟩
      rw [← e] at ha
      exact ⟨by rw [mem_preimage, hL a ha.2]; exact ha.1, a, ha.2, rfl⟩
  · rintro _ ⟨a, ha, rfl⟩
    rw [hL a ha, he a ha]

/-- A loop without zeros which turns zero times has a periodic logarithm. -/
theorem exists_log_loop {g : ℝ → ℂ} (hp : Periodic g (2 * π)) (h : Winds g 0) :
    ∃ l : ℝ → ℂ, Continuous l ∧ (∀ θ, Complex.exp (l θ) = g θ) ∧ Periodic l (2 * π) := by
  obtain ⟨l, hl, he, hn⟩ := h
  refine ⟨l, hl, he, fun θ => ?_⟩
  have e := log_sub_eq (hl.comp (continuous_add_const (2 * π))) hl (fun t => by
    simp only [comp_apply, he]; exact hp t) θ
  simp only [comp_apply, zero_add] at e
  push_cast at hn
  linear_combination e + hn

/-- A function without zeros of a rectangle has a logarithm there. -/
theorem exists_log_rect {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) {f : ℝ × ℝ → ℂ}
    (hf : ContinuousOn f (Icc a b ×ˢ Icc c d)) (h0 : ∀ p ∈ Icc a b ×ˢ Icc c d, f p ≠ 0) :
    ∃ l : ℝ × ℝ → ℂ, Continuous l ∧ ∀ p ∈ Icc a b ×ˢ Icc c d, Complex.exp (l p) = f p := by
  set r : ℝ × ℝ → ℝ × ℝ := fun p =>
    ((projIcc a b hab p.1 : ℝ), (projIcc c d hcd p.2 : ℝ))
  have hr : ∀ p, r p ∈ Icc a b ×ˢ Icc c d := fun p =>
    ⟨(projIcc a b hab p.1).2, (projIcc c d hcd p.2).2⟩
  have hrc : Continuous r :=
    (continuous_subtype_val.comp (continuous_projIcc.comp continuous_fst)).prodMk
      (continuous_subtype_val.comp (continuous_projIcc.comp continuous_snd))
  obtain ⟨l, hl, he⟩ := CircleLog.exists_continuous_log (fun p => f (r p))
    (hf.comp_continuous hrc hr) fun p => h0 _ (hr p)
  refine ⟨l, hl, fun p hp => ?_⟩
  rw [he]
  simp only [r, projIcc_of_mem hab hp.1, projIcc_of_mem hcd hp.2]

/-- A set open at each of its points in a subspace is cut from it by an open set. -/
theorem exists_isOpen_inter {X : Type*} [TopologicalSpace X] {S O : Set X} (hOS : O ⊆ S)
    (h : ∀ p ∈ O, O ∈ 𝓝[S] p) : ∃ U, IsOpen U ∧ O = U ∩ S := by
  choose U hU hpU hUO using fun p (hp : p ∈ O) => mem_nhdsWithin.1 (h p hp)
  refine ⟨⋃ (p) (hp : p ∈ O), U p hp, isOpen_iUnion fun p => isOpen_iUnion fun hp => hU p hp,
    Subset.antisymm (fun p hp => ⟨mem_iUnion₂.2 ⟨p, hp, hpU p hp⟩, hOS hp⟩) fun q hq => ?_⟩
  obtain ⟨p, hp, hq'⟩ := mem_iUnion₂.1 hq.1
  exact hUO p hp ⟨hq', hq.2⟩

/-- The boundary of a rectangle is preconnected. -/
theorem isPreconnected_rim {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    IsPreconnected ({a} ×ˢ Icc c d ∪ Icc a b ×ˢ {c} ∪ {b} ×ˢ Icc c d ∪ Icc a b ×ˢ {d} :
      Set (ℝ × ℝ)) := by
  have h1 := isPreconnected_singleton (x := a) |>.prod (isPreconnected_Icc (a := c) (b := d))
  have h2 := (isPreconnected_Icc (a := a) (b := b)).prod (isPreconnected_singleton (x := c))
  have h3 := isPreconnected_singleton (x := b) |>.prod (isPreconnected_Icc (a := c) (b := d))
  have h4 := (isPreconnected_Icc (a := a) (b := b)).prod (isPreconnected_singleton (x := d))
  have hc : c ∈ Icc c d := left_mem_Icc.2 hcd
  have hd : d ∈ Icc c d := right_mem_Icc.2 hcd
  have ha : a ∈ Icc a b := left_mem_Icc.2 hab
  have hb : b ∈ Icc a b := right_mem_Icc.2 hab
  have i1 := h1.union (a, c) (mk_mem_prod (mem_singleton a) hc)
    (mk_mem_prod ha (mem_singleton c)) h2
  have i2 := i1.union (b, c) (Or.inr (mk_mem_prod hb (mem_singleton c)))
    (mk_mem_prod (mem_singleton b) hc) h3
  exact i2.union (b, d) (Or.inr (mk_mem_prod (mem_singleton b) hd))
    (mk_mem_prod hb (mem_singleton d)) h4

/-- Cylinder points are equal only at one height and at angles differing by whole turns. -/
theorem cylPoint_eq_iff {R δ θ δ' θ' : ℝ} (hR : R ≠ 0) (h : cylPoint R δ θ = cylPoint R δ' θ') :
    δ = δ' ∧ ∃ n : ℤ, θ' = θ + n * (2 * π) := by
  refine ⟨congrArg (fun v : R3 => v 0) h, ?_⟩
  have hc : Real.Angle.cos (θ' : Real.Angle) = Real.Angle.cos (θ : Real.Angle) := by
    simpa [cylPoint, hR] using (congrArg (fun v : R3 => v 1) h).symm
  have hs : Real.Angle.sin (θ' : Real.Angle) = Real.Angle.sin (θ : Real.Angle) := by
    simpa [cylPoint, hR] using (congrArg (fun v : R3 => v 2) h).symm
  obtain ⟨n, hn⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1
    (Real.Angle.cos_sin_inj (by simpa using hc) (by simpa using hs) :
      (θ' : Real.Angle) = θ)
  exact ⟨n, by linear_combination hn⟩

namespace LowerFlow

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace R3 M]
  [IsManifold (𝓡 3) ∞ M] {g : ℕ} {w : ∀ q : M, TangentSpace (𝓡 3) q}
  (F : LowerFlow w g) (i : Fin g) {R ε η θ₀ : ℝ}

/-- The band about a circle of the level, open. -/
def openBand (R ε : ℝ) : Set M := F.annulus i R '' (Ioo (-ε) ε ×ˢ univ)

/-- The band about a circle of the level, closed. -/
def band (R ε : ℝ) : Set M := F.annulus i R '' (Icc (-ε) ε ×ˢ univ)

/-- The open rectangle of the band. -/
def openRect (R ε θ₀ η : ℝ) : Set M :=
  F.annulus i R '' (Ioo (-ε) ε ×ˢ Ioo (θ₀ - η) (θ₀ + η))

/-- The closed rectangle of the band. -/
def rect (R ε θ₀ η : ℝ) : Set M :=
  F.annulus i R '' (Icc (-ε) ε ×ˢ Icc (θ₀ - η) (θ₀ + η))

omit [T2Space M] in
/-- The annulus repeats itself after a turn. -/
theorem annulus_add_int (δ θ : ℝ) (n : ℤ) :
    F.annulus i R (δ, θ + n * (2 * π)) = F.annulus i R (δ, θ) := by
  have h := (show Periodic (cylPoint R δ) (2 * π) from cylPoint_add_two_pi R δ).int_mul n θ
  simp only [annulus, cyl, h]

/-- **The band and the disc.**  The rectangle is a disc of the level, and on the band less the
open rectangle a function which turns zero times along both edges has a logarithm. -/
theorem exists_band_disc (hR : F.IsRadius i R) (hε0 : 0 < ε) (hε : ε ≤ R / 2)
    (hcr : ∀ δ θ, |δ| ≤ ε → F.cyl i R (δ, θ) ∈ F.crossing)
    (hinj : ∀ δ θ δ' θ', |δ| ≤ ε → |δ'| ≤ ε → F.annulus i R (δ, θ) = F.annulus i R (δ', θ') →
      cylPoint R δ θ = cylPoint R δ' θ')
    (hη0 : 0 < η) (hη : η < π) :
    IsCompact (F.band i R ε) ∧ F.band i R ε ⊆ F.level ∧
      (∃ U, IsOpen U ∧ F.openBand i R ε = U ∩ F.level) ∧
      (∀ θ, F.annulus i R (0, θ) ∈ F.openBand i R ε) ∧
      F.annulus i R (0, θ₀) ∈ F.openRect i R ε θ₀ η ∧
      (∃ U, IsOpen U ∧ F.openRect i R ε θ₀ η = U ∩ F.level) ∧
      (IsCompact (F.rect i R ε θ₀ η) ∧ F.rect i R ε θ₀ η ⊆ F.band i R ε ∧
        IsPreconnected (F.rect i R ε θ₀ η \ F.openRect i R ε θ₀ η) ∧
        (F.rect i R ε θ₀ η \ F.openRect i R ε θ₀ η).Nonempty ∧
        ∀ f : M → ℂ, ContinuousOn f (F.rect i R ε θ₀ η) →
          (∀ p ∈ F.rect i R ε θ₀ η, f p ≠ 0) →
          ∃ l : M → ℂ, ContinuousOn l (F.rect i R ε θ₀ η) ∧
            ∀ p ∈ F.rect i R ε θ₀ η, Complex.exp (l p) = f p) ∧
      (∀ δ, |δ| = ε → ∀ θ, F.annulus i R (δ, θ) ∈
        F.band i R ε \ F.openBand i R ε) ∧
      (∀ δ, |δ| ≤ ε → Continuous fun θ => F.annulus i R (δ, θ)) ∧
      ∀ μ : M → ℂ, ContinuousOn μ (F.band i R ε \ F.openRect i R ε θ₀ η) →
        (∀ p ∈ F.band i R ε \ F.openRect i R ε θ₀ η, μ p ≠ 0) →
        (∀ δ, |δ| = ε → Winds (fun θ => μ (F.annulus i R (δ, θ))) 0) →
        ∃ h : M → ℂ, ContinuousOn h (F.band i R ε \ F.openRect i R ε θ₀ η) ∧
          ∀ p ∈ F.band i R ε \ F.openRect i R ε θ₀ η, Complex.exp (h p) = μ p := by
  set A := F.annulus i R with hA
  have hπ := Real.pi_pos
  have hAc : ContinuousOn A (Icc (-ε) ε ×ˢ univ) := fun p hp =>
    ((F.continuousAt_exit (hcr p.1 p.2 (abs_le.2 hp.1))).comp (f := F.cyl i R) (x := p)
      (continuousAt_cyl hR (by linarith [abs_le.2 hp.1, hR.1]))).continuousWithinAt
  have hAcl : ∀ δ, |δ| ≤ ε → Continuous fun θ => A (δ, θ) := fun δ hδ =>
    hAc.comp_continuous (continuous_const.prodMk continuous_id) fun θ => ⟨abs_le.1 hδ, mem_univ _⟩
  have hlev : F.band i R ε ⊆ F.level := by
    rintro _ ⟨⟨δ, θ⟩, ⟨hδ, -⟩, rfl⟩
    exact F.exit_mem_level (hcr δ θ (abs_le.2 hδ))
  -- representatives of the angles
  have hrep : ∀ a δ θ : ℝ, ∃ θ' ∈ Ico a (a + 2 * π), A (δ, θ) = A (δ, θ') := fun a δ θ => by
    refine ⟨toIcoMod Real.two_pi_pos a θ, toIcoMod_mem_Ico Real.two_pi_pos a θ, ?_⟩
    conv_lhs => rw [← toIcoMod_add_toIcoDiv_zsmul Real.two_pi_pos a θ]
    rw [zsmul_eq_mul]
    exact F.annulus_add_int i δ _ _
  have hinj' : ∀ {δ θ δ' θ' : ℝ}, δ ∈ Icc (-ε) ε → δ' ∈ Icc (-ε) ε → A (δ, θ) = A (δ', θ') →
      δ = δ' ∧ ∃ n : ℤ, θ' = θ + n * (2 * π) := fun hδ hδ' e =>
    cylPoint_eq_iff hR.1.ne' (hinj _ _ _ _ (abs_le.2 hδ) (abs_le.2 hδ') e)
  have hn0 : ∀ {θ θ' : ℝ} {n : ℤ}, θ' = θ + n * (2 * π) → |θ' - θ| < 2 * π → θ' = θ :=
    fun {θ θ' n} e h => by
      rw [e, add_sub_cancel_left, abs_mul, abs_of_pos Real.two_pi_pos,
        mul_lt_iff_lt_one_left Real.two_pi_pos] at h
      have : n = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h)
      simp [e, this]
  -- the open band
  have hband : ∀ p ∈ F.openBand i R ε, F.openBand i R ε ∈ 𝓝[F.level] p := by
    rintro _ ⟨⟨δ, θ⟩, ⟨hδ, -⟩, rfl⟩
    exact image_annulus_mem_nhdsWithin hR hε hcr (abs_lt.2 hδ)
  have hobl : F.openBand i R ε ⊆ F.band i R ε :=
    image_mono (prod_mono Ioo_subset_Icc_self le_rfl)
  -- the complementary strip
  set θ₁ := θ₀ + η with hθ₁
  set θ₂ := θ₀ - η + 2 * π with hθ₂
  have h12 : θ₁ ≤ θ₂ := by linarith
  set Rest := A '' (Icc (-ε) ε ×ˢ Icc θ₁ θ₂) with hRest
  have hRestc : IsCompact Rest := (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
    (hAc.mono (prod_mono le_rfl (subset_univ _)))
  have hrect : ∀ {δ δ' θ θ' : ℝ}, δ ∈ Icc (-ε) ε → δ' ∈ Icc (-ε) ε →
      θ ∈ Ioo (θ₀ - η) (θ₀ + η) → θ' ∈ Icc θ₁ θ₂ → A (δ, θ) ≠ A (δ', θ') :=
    fun {δ δ' θ θ'} hδ hδ' hθ hθ' e => by
      obtain ⟨-, n, hn⟩ := hinj' hδ hδ' e
      have := hn0 hn (abs_lt.2 ⟨by linarith [hθ.2, hθ'.1], by linarith [hθ.1, hθ'.2]⟩)
      linarith [hθ.2, hθ'.1]
  have hOeq : F.openRect i R ε θ₀ η = F.openBand i R ε \ Rest := by
    ext q
    constructor
    · rintro ⟨⟨δ, θ⟩, ⟨hδ, hθ⟩, rfl⟩
      refine ⟨mem_image_of_mem _ ⟨hδ, mem_univ _⟩, ?_⟩
      rintro ⟨⟨δ', θ'⟩, ⟨hδ', hθ'⟩, e⟩
      exact hrect (Ioo_subset_Icc_self hδ) hδ' hθ hθ' e.symm
    · rintro ⟨⟨⟨δ, θ⟩, ⟨hδ, -⟩, rfl⟩, hr⟩
      obtain ⟨θ', hθ', e⟩ := hrep (θ₀ - η) δ θ
      rcases hθ'.1.eq_or_lt with h0 | h0
      · exfalso
        refine hr ⟨(δ, θ₂), ⟨Ioo_subset_Icc_self hδ, h12, le_rfl⟩, ?_⟩
        show A (δ, θ₂) = A (δ, θ)
        rw [e, ← h0, hθ₂, show 2 * π = ((1 : ℤ) : ℝ) * (2 * π) by simp]
        exact F.annulus_add_int i δ _ _
      · rcases lt_or_ge θ' (θ₀ + η) with h1 | h1
        · exact ⟨(δ, θ'), ⟨hδ, h0, h1⟩, e.symm⟩
        · exact absurd ⟨(δ, θ'), ⟨Ioo_subset_Icc_self hδ, h1, hθ'.2.le⟩, e.symm⟩ hr
  have hOO : F.openRect i R ε θ₀ η ⊆ F.openBand i R ε := hOeq ▸ sdiff_subset
  have hdomD : Icc (-ε) ε ×ˢ Icc (θ₀ - η) (θ₀ + η) ⊆ Icc (-ε) ε ×ˢ univ :=
    prod_mono le_rfl (subset_univ _)
  have hinjD : InjOn A (Icc (-ε) ε ×ˢ Icc (θ₀ - η) (θ₀ + η)) := by
    rintro ⟨δ, θ⟩ ⟨hδ, hθ⟩ ⟨δ', θ'⟩ ⟨hδ', hθ'⟩ e
    obtain ⟨rfl, n, hn⟩ := hinj' hδ hδ' e
    rw [hn0 hn (abs_lt.2 ⟨by linarith [hθ.2, hθ'.1], by linarith [hθ.1, hθ'.2]⟩)]
  have hDrim : F.rect i R ε θ₀ η \ F.openRect i R ε θ₀ η = A '' ({-ε} ×ˢ Icc (θ₀ - η) (θ₀ + η) ∪
      Icc (-ε) ε ×ˢ {θ₀ - η} ∪ {ε} ×ˢ Icc (θ₀ - η) (θ₀ + η) ∪ Icc (-ε) ε ×ˢ {θ₀ + η}) := by
    rw [rect, openRect, ← hA, ← hinjD.image_sdiff_subset
      (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)]
    congr 1
    ext ⟨δ, θ⟩
    simp only [Set.mem_sdiff, mem_prod, mem_Icc, mem_Ioo, mem_union, mem_singleton_iff, not_and,
      not_lt]
    constructor
    · rintro ⟨⟨⟨a, b⟩, c, d⟩, h⟩
      rcases a.eq_or_lt with a' | a'
      · exact Or.inl (Or.inl (Or.inl ⟨a'.symm, c, d⟩))
      rcases b.eq_or_lt with b' | b'
      · exact Or.inl (Or.inr ⟨b', c, d⟩)
      rcases c.eq_or_lt with c' | c'
      · exact Or.inl (Or.inl (Or.inr ⟨⟨a, b⟩, c'.symm⟩))
      exact Or.inr ⟨⟨a, b⟩, le_antisymm d (h ⟨a', b'⟩ c')⟩
    · rintro (((⟨rfl, c, d⟩ | ⟨⟨a, b⟩, rfl⟩) | ⟨rfl, c, d⟩) | ⟨⟨a, b⟩, rfl⟩)
      · exact ⟨⟨⟨le_rfl, by linarith⟩, c, d⟩, fun h => absurd h.1 (lt_irrefl _)⟩
      · exact ⟨⟨⟨a, b⟩, le_rfl, by linarith⟩, fun _ h => absurd h (lt_irrefl _)⟩
      · exact ⟨⟨⟨by linarith, le_rfl⟩, c, d⟩, fun h => absurd h.2 (lt_irrefl _)⟩
      · exact ⟨⟨⟨a, b⟩, by linarith, le_rfl⟩, fun _ _ => le_rfl⟩
  have hbandc : IsCompact (F.band i R ε) := by
    rw [show F.band i R ε = A '' (Icc (-ε) ε ×ˢ Icc θ₁ (θ₁ + 2 * π)) from Subset.antisymm ?_
      (image_mono (prod_mono le_rfl (subset_univ _)))]
    · exact (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
        (hAc.mono (prod_mono le_rfl (subset_univ _)))
    · rintro _ ⟨⟨δ, θ⟩, ⟨hδ, -⟩, rfl⟩
      obtain ⟨θ', hθ', e⟩ := hrep θ₁ δ θ
      exact ⟨(δ, θ'), ⟨hδ, hθ'.1, hθ'.2.le⟩, e.symm⟩
  refine ⟨hbandc, hlev, exists_isOpen_inter (hobl.trans hlev) hband,
    fun θ => mem_image_of_mem _ ⟨⟨by linarith, hε0⟩, mem_univ _⟩,
    ⟨(0, θ₀), ⟨⟨by linarith, hε0⟩, by linarith, by linarith⟩, rfl⟩,
    exists_isOpen_inter (hOO.trans (hobl.trans hlev)) fun p hp => ?_, ⟨?_, ?_, ?_, ?_, ?_⟩,
    fun δ hδ θ => ?_, hAcl, ?_⟩
  · rw [hOeq] at hp ⊢
    exact inter_mem (hband p hp.1)
      (mem_nhdsWithin_of_mem_nhds (hRestc.isClosed.isOpen_compl.mem_nhds hp.2))
  · exact (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn (hAc.mono hdomD)
  · exact image_mono hdomD
  · rw [hDrim]
    refine (isPreconnected_rim (by linarith) (by linarith)).image A (hAc.mono ?_)
    rintro ⟨δ, θ⟩ (((⟨h, -⟩ | ⟨h, -⟩) | ⟨h, -⟩) | ⟨h, -⟩) <;> refine ⟨?_, mem_univ _⟩
    exacts [by rw [show δ = -ε from h]; exact ⟨le_rfl, by linarith⟩, h,
      by rw [show δ = ε from h]; exact ⟨by linarith, le_rfl⟩, h]
  · rw [hDrim]
    exact ⟨A (ε, θ₀ + η), mem_image_of_mem _
      (Or.inr ⟨⟨by linarith, le_rfl⟩, rfl⟩)⟩
  · intro f hf hf0
    obtain ⟨l, hl, he⟩ := exists_log_rect (show -ε ≤ ε by linarith)
      (show θ₀ - η ≤ θ₀ + η by linarith) (f := f ∘ A)
      (hf.comp (hAc.mono hdomD) (mapsTo_image _ _)) fun p hp => hf0 _ (mem_image_of_mem _ hp)
    exact exists_log_descend (isCompact_Icc.prod isCompact_Icc) (hAc.mono hdomD) hl.continuousOn he
      fun a ha b hb e => congrArg l (hinjD ha hb e)
  · refine ⟨mem_image_of_mem _ ⟨abs_le.1 hδ.le, mem_univ _⟩, ?_⟩
    rintro ⟨⟨δ', θ'⟩, ⟨hδ', -⟩, e⟩
    obtain ⟨rfl, -⟩ := hinj' (abs_le.1 hδ.le) (Ioo_subset_Icc_self hδ') e.symm
    exact (abs_lt.2 hδ').ne hδ
  intro μ hμ hμ0 hw
  -- the parameters of the band less the rectangle
  set Dom : Set (ℝ × ℝ) :=
    Icc (-ε) ε ×ˢ Icc θ₁ θ₂ ∪ ({-ε, ε} : Set ℝ) ×ˢ Icc θ₁ (θ₁ + 2 * π) with hDom
  have h2 : θ₂ ≤ θ₁ + 2 * π := by linarith
  have hmm : ∀ δ ∈ ({-ε, ε} : Set ℝ), |δ| = ε := by
    rintro δ (rfl | rfl)
    exacts [by rw [abs_neg, abs_of_pos hε0], abs_of_pos hε0]
  have hDsub : Dom ⊆ Icc (-ε) ε ×ˢ univ := by
    rintro ⟨δ, θ⟩ (⟨h, -⟩ | ⟨h, -⟩)
    exacts [⟨h, mem_univ _⟩, ⟨abs_le.1 (hmm δ h).le, mem_univ _⟩]
  have himage : A '' Dom = F.band i R ε \ F.openRect i R ε θ₀ η := by
    ext q
    constructor
    · rintro ⟨⟨δ, θ⟩, hp, rfl⟩
      refine ⟨mem_image_of_mem _ (hDsub hp), fun h => ?_⟩
      rcases hp with hp | ⟨hδ, -⟩
      · exact (hOeq ▸ h : A (δ, θ) ∈ F.openBand i R ε \ Rest).2 (mem_image_of_mem _ hp)
      · obtain ⟨⟨δ', θ'⟩, ⟨hδ', -⟩, e⟩ := h
        obtain ⟨rfl, -⟩ := hinj' (Ioo_subset_Icc_self hδ') (abs_le.1 (hmm δ hδ).le) e
        exact (abs_lt.2 hδ').ne (hmm δ' hδ)
    · rintro ⟨⟨⟨δ, θ⟩, ⟨hδ, -⟩, rfl⟩, hq⟩
      by_cases hδ' : |δ| = ε
      · obtain ⟨θ', hθ', e⟩ := hrep θ₁ δ θ
        refine ⟨(δ, θ'), Or.inr ⟨?_, hθ'.1, hθ'.2.le⟩, e.symm⟩
        rcases abs_choice δ with h | h <;> rw [h] at hδ'
        exacts [Or.inr hδ', Or.inl (by linarith)]
      · have h' : A (δ, θ) ∈ F.openBand i R ε :=
          mem_image_of_mem _ ⟨abs_lt.1 (lt_of_le_of_ne (abs_le.2 hδ) hδ'), mem_univ _⟩
        obtain ⟨p, hp, e⟩ := by_contra fun hr => hq (hOeq ▸ ⟨h', hr⟩)
        exact ⟨p, Or.inl hp, e⟩
  obtain ⟨lS, hlS, heS⟩ := exists_log_rect (show -ε ≤ ε by linarith) h12 (f := μ ∘ A)
    (hμ.comp (hAc.mono (prod_mono le_rfl (subset_univ _)))
      fun p hp => himage ▸ mem_image_of_mem A (Or.inl hp))
    fun p hp => hμ0 _ (himage ▸ mem_image_of_mem A (Or.inl hp))
  -- logarithms along the edges
  have hedge : ∀ δ ∈ ({-ε, ε} : Set ℝ), ∃ l : ℝ → ℂ, Continuous l ∧ Periodic l (2 * π) ∧
      (∀ θ, Complex.exp (l θ) = μ (A (δ, θ))) ∧ ∀ θ ∈ Icc θ₁ θ₂, l θ = lS (δ, θ) := by
    intro δ hδ
    have hδI : δ ∈ Icc (-ε) ε := abs_le.1 (hmm δ hδ).le
    have hp : Periodic (fun θ => μ (A (δ, θ))) (2 * π) := fun θ => congrArg μ (by
      simpa using F.annulus_add_int i δ θ (1 : ℤ))
    obtain ⟨l, hl, he, hper⟩ := exists_log_loop hp (hw δ (hmm δ hδ))
    set c := lS (δ, θ₁) - l θ₁ with hc
    have hexp : Complex.exp c = 1 := by
      rw [Complex.exp_sub, heS _ ⟨hδI, le_rfl, h12⟩, he, comp_apply,
        div_self (hμ0 _ (himage ▸ mem_image_of_mem A (Or.inl ⟨hδI, le_rfl, h12⟩)))]
    refine ⟨fun θ => l θ + c, hl.add continuous_const, fun θ => by simp [hper θ],
      fun θ => by rw [Complex.exp_add, hexp, mul_one, he], fun θ hθ => ?_⟩
    set P : ℝ → ℝ := fun t => projIcc θ₁ θ₂ h12 t with hP
    have hPc : Continuous P := continuous_subtype_val.comp continuous_projIcc
    have e := congrFun (Complex.eq_of_forall_exp_eq_exp
      ((hl.comp hPc).add (continuous_const (y := c)))
      (hlS.comp ((continuous_const (y := δ)).prodMk hPc)) (fun t => by
        show Complex.exp (l (P t) + c) = Complex.exp (lS (δ, P t))
        rw [Complex.exp_add, hexp, mul_one, he, heS _ ⟨hδI, (projIcc θ₁ θ₂ h12 t).2⟩]
        rfl) (x₀ := θ₁) (by simp [hP, hc])) θ
    simpa [hP, projIcc_of_mem h12 hθ] using e
  choose! le hlec hlep hlee hleS using hedge
  classical
  let ℓ : ℝ × ℝ → ℂ := fun p => if p.2 ≤ θ₂ then lS p else le p.1 p.2
  have hℓE : ∀ δ ∈ ({-ε, ε} : Set ℝ), ∀ θ ∈ Icc θ₁ (θ₁ + 2 * π), ℓ (δ, θ) = le δ θ :=
    fun δ hδ θ hθ => by
      show (if θ ≤ θ₂ then _ else _) = _
      split_ifs with h
      exacts [(hleS δ hδ θ ⟨hθ.1, h⟩).symm, rfl]
  have hℓS : ∀ p ∈ Icc (-ε) ε ×ˢ Icc θ₁ θ₂, ℓ p = lS p := fun p hp => if_pos hp.2.2
  have hℓc : ContinuousOn ℓ Dom := by
    refine (hlS.continuousOn.congr hℓS).union_of_isClosed ?_
      (isClosed_Icc.prod isClosed_Icc) ((toFinite _).isClosed.prod isClosed_Icc)
    rintro ⟨δ, θ⟩ hp
    have hcl : ∀ δ' ∈ ({-ε, ε} : Set ℝ),
        ContinuousWithinAt ℓ ({δ'} ×ˢ Icc θ₁ (θ₁ + 2 * π)) (δ, θ) := fun δ' hδ' => by
      by_cases hd : δ = δ'
      · subst hd
        refine ((hlec δ hδ').comp continuous_snd).continuousWithinAt.congr (fun q hq => ?_) ?_
        · obtain ⟨q₁, q₂⟩ := q
          obtain ⟨rfl, hq⟩ := hq
          exact hℓE _ hδ' q₂ hq
        · exact hℓE _ hδ' θ hp.2
      · refine continuousWithinAt_of_notMem_closure fun h => hd ?_
        rw [(isClosed_singleton.prod isClosed_Icc).closure_eq] at h
        exact h.1
    rw [show ({-ε, ε} : Set ℝ) = {-ε} ∪ {ε} from insert_eq _ _, union_prod]
    exact (hcl _ (Or.inl rfl)).union (hcl _ (Or.inr rfl))
  have hDomc : IsCompact Dom :=
    (isCompact_Icc.prod isCompact_Icc).union ((toFinite _).isCompact.prod isCompact_Icc)
  obtain ⟨h, hh, hhe⟩ := exists_log_descend hDomc (hAc.mono hDsub) hℓc (f := μ)
    (fun p hp => by
      rcases hp with hp | ⟨hδ, hθ⟩
      exacts [(hℓS p hp).symm ▸ heS p hp, (hℓE _ hδ _ hθ).symm ▸ hlee _ hδ _])
    fun p hp q hq e => by
      obtain ⟨δ, θ⟩ := p
      obtain ⟨δ', θ'⟩ := q
      obtain ⟨rfl, n, hn⟩ := hinj' (hDsub hp).1 (hDsub hq).1 e
      by_cases hδ : δ ∈ ({-ε, ε} : Set ℝ)
      · have hθ : ∀ {t}, (δ, t) ∈ Dom → t ∈ Icc θ₁ (θ₁ + 2 * π) := fun h => h.elim
          (fun h => ⟨h.2.1, h.2.2.trans h2⟩) fun h => h.2
        rw [hℓE δ hδ θ (hθ hp), hℓE δ hδ θ' (hθ hq), hn]
        exact ((hlep δ hδ).int_mul n θ).symm
      · have hp' := hp.resolve_right fun h => hδ h.1
        have hq' := hq.resolve_right fun h => hδ h.1
        rw [hn0 hn (abs_lt.2 ⟨by linarith [hp'.2.2, hq'.2.1], by linarith [hp'.2.1, hq'.2.2]⟩)]
  exact himage ▸ ⟨h, hh, hhe⟩

end LowerFlow

end FloerAnalysis.SpinClass
