/-
A height on a sheet that is the sign of the side on the rim and increases along the field.
-/
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Between.Data
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.EdgeFlow
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.CutEuler.AdaptedFlows
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Cut.Sheet
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Step.Differentials
import Mathlib.Analysis.SpecialFunctions.PolynomialExp

/-!
# A height that is the sign on the rim

On a compact set a field crosses the part in the edge in proportion to `-s`, `s` increases along
it at its zeros there, and a function `g` increases along it off a closed set inside the open
side.  Then so does `s exp(-M h) κ(h) + ν θ(M h) g` for large `M` and small `ν`, with steps `κ` and
`θ`: the first term increases up to heights of order `M ^ (-1/2)` and is exponentially small
beyond, and the second term does not enter the edge.  So the height is `s` on the edge.

Near the edge one needs for each point one of the edge next to it on the same set, in proportion
to the height; a sheet has them along a field across its rim.

## Main results

* `Canon.Sutured.exists_height_rim`
* `Canon.Sutured.Piece.IsSheet.exists_rim_projection`
* `Canon.Sutured.Piece.IsSheet.exists_height_rim`
-/

noncomputable section

open Set Filter Topology Function Real
open scoped Manifold ContDiff

namespace Canon.Sutured

/-- The derivative of the smooth step is bounded, and zero outside the unit interval. -/
private theorem exists_bound_deriv_smoothTransition :
    ∃ T : ℝ, 0 < T ∧ (∀ t, |deriv smoothTransition t| ≤ T) ∧
      ∀ t, t ∉ Ioo (0 : ℝ) 1 → deriv smoothTransition t = 0 := by
  have hc : Continuous (deriv smoothTransition) :=
    (smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl
  have hz : ∀ t, t ∉ Icc (0 : ℝ) 1 → deriv smoothTransition t = 0 := fun t ht => by
    rcases lt_or_gt_of_ne (show t ≠ 0 from fun h => ht ⟨h.ge, h ▸ zero_le_one⟩) with h | h
    · have he : smoothTransition =ᶠ[𝓝 t] fun _ => 0 :=
        (eventually_lt_nhds h).mono fun r hr => smoothTransition.zero_of_nonpos hr.le
      exact he.deriv_eq.trans (deriv_const _ _)
    · have h1 : 1 < t := lt_of_not_ge fun h1 => ht ⟨h.le, h1⟩
      have he : smoothTransition =ᶠ[𝓝 t] fun _ => 1 :=
        (eventually_gt_nhds h1).mono fun r hr => smoothTransition.one_of_one_le hr.le
      exact he.deriv_eq.trans (deriv_const _ _)
  have hends : ∀ t, t = 0 ∨ t = 1 → deriv smoothTransition t = 0 := by
    rintro t (rfl | rfl)
    · exact tendsto_nhds_unique ((hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Iio 0)))
        (tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun r (hr : r < 0) =>
          (hz r fun h => hr.not_ge h.1).symm))
    · exact tendsto_nhds_unique ((hc.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Ioi 1)))
        (tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun r (hr : 1 < r) =>
          (hz r fun h => hr.not_ge h.2).symm))
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨max C 1, by positivity, fun t => ?_, fun t ht => ?_⟩
  · by_cases h : t ∈ Icc (0 : ℝ) 1
    · exact le_trans (by simpa using hC t h) (le_max_left _ _)
    · rw [hz t h, abs_zero]
      positivity
  · by_cases h : t ∈ Icc (0 : ℝ) 1
    · exact hends t (by
        rcases h.1.eq_or_lt with h0 | h0
        · exact Or.inl h0.symm
        · exact Or.inr (le_antisymm h.2 (not_lt.1 fun h1 => ht ⟨h0, h1⟩)))
    · exact hz t h

/-- `(1 + R ^ 2) ^ 2` times a falling exponential of `R` becomes small. -/
private theorem tendsto_sq_mul_exp {η : ℝ} (hη : 0 < η) :
    Tendsto (fun R : ℝ => (1 + R ^ 2) ^ 2 * exp (-(η * R))) atTop (𝓝 0) := by
  have hR : Tendsto (fun R : ℝ => η * R) atTop atTop := tendsto_id.const_mul_atTop hη
  have h : ∀ n : ℕ, Tendsto (fun R : ℝ => R ^ n * exp (-(η * R))) atTop (𝓝 0) := fun n => by
    have h1 := ((tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp hR).const_mul (η ^ n)⁻¹
    rw [mul_zero] at h1
    refine h1.congr fun R => ?_
    simp only [comp_apply, mul_pow]
    field_simp
  refine ((h 0).add (((h 2).const_mul 2).add (h 4))).congr' ?_ |>.trans_eq (by simp)
  exact Eventually.of_forall fun R => by ring

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N]

/-- Next to the edge the product `s dh` is at most quadratic in the height, and negative where `s`
does not increase. -/
private theorem exists_band {h s c : N → ℝ} {K : Set N} {X : N → EuclideanSpace ℝ (Fin 3)}
    (hX : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) N))
    (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) (hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ s) (hK : IsCompact K)
    (hK0 : ∀ x ∈ K, 0 ≤ h x) {δ : ℝ} {pr : N → N} (hδ : 0 < δ)
    (hpr : ∀ x ∈ K, h x ≤ δ → pr x ∈ K ∧ h (pr x) = 0)
    (hlip : ∀ u : N → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u →
      ∃ C, ∀ x ∈ K, h x ≤ δ → |u x - u (pr x)| ≤ C * h x)
    (hc : Continuous c) (hrc : ∀ x ∈ K, h x = 0 → 0 < c x ∧ rateAlong X h x = -(c x * s x))
    (hsign : ∀ x ∈ K, h x = 0 → s x = 0 → 0 < rateAlong X s x) :
    ∃ m σ L δ' : ℝ, 0 < m ∧ 0 < σ ∧ 0 < L ∧ 0 < δ' ∧ ∀ x ∈ K, h x ≤ δ' →
      (rateAlong X s x ≤ m / 2 → σ ≤ -(s x * rateAlong X h x)) ∧
        s x * rateAlong X h x ≤ L * h x ^ 2 := by
  have hcA : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (rateAlong X h) := contMDiff_rateAlong hh hX
  have hdS : Continuous (rateAlong X s) := (contMDiff_rateAlong hs hX).continuous
  have hsub : ∀ {φ : N → ℝ}, Continuous φ → ∀ r, IsCompact (K ∩ {x | φ x ≤ r}) := fun hφ r =>
    hK.inter_right (isClosed_le hφ continuous_const)
  have hE : IsCompact (K ∩ {x | h x = 0}) :=
    hK.inter_right (isClosed_eq hh.continuous continuous_const)
  -- constants on the edge
  obtain ⟨c₀, hc₀, hcle⟩ := hE.exists_forall_le' hc.continuousOn
    (a := 0) fun x hx => (hrc x hx.1 hx.2).1
  obtain ⟨m, hm, hmle⟩ := (hE.inter_right (isClosed_eq hs.continuous
    (continuous_const (y := (0 : ℝ))))).exists_forall_le' hdS.continuousOn
    (a := 0) fun x hx => hsign x hx.1.1 hx.1.2 hx.2
  obtain ⟨Ca, hCa⟩ := hlip _ hcA
  obtain ⟨Cs, hCs⟩ := hlip _ hs
  obtain ⟨Cc, hCc⟩ := hE.exists_bound_of_continuousOn hc.continuousOn
  -- the product `s dh` is at most quadratic in the height
  set L : ℝ := max 1 ((|Ca| + |Cc| * |Cs|) ^ 2 / (4 * c₀) + |Cs| * |Ca|)
  have hL1 : 1 ≤ L := le_max_left _ _
  have hquad : ∀ x ∈ K, h x ≤ δ → s x * rateAlong X h x ≤ L * h x ^ 2 := fun x hx hxd => by
    obtain ⟨hp, hp0⟩ := hpr x hx hxd
    have hA := hCa x hx hxd
    have hS := hCs x hx hxd
    have hh0 := hK0 x hx
    have hcp := hcle _ ⟨hp, hp0⟩
    have hcC : |c (pr x)| ≤ |Cc| := le_trans (by simpa using hCc _ ⟨hp, hp0⟩) (le_abs_self _)
    set a := s x - s (pr x)
    set b := rateAlong X h x - rateAlong X h (pr x)
    have ha : |a| ≤ |Cs| * h x := hS.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hh0)
    have hb : |b| ≤ |Ca| * h x := hA.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hh0)
    have he : s x * rateAlong X h x =
        -(c (pr x) * s (pr x) ^ 2) + s (pr x) * (b - c (pr x) * a) + a * b := by
      have := (hrc _ hp hp0).2
      simp only [a, b]
      rw [this]
      ring
    have h1 : s (pr x) * (b - c (pr x) * a) ≤ |s (pr x)| * ((|Ca| + |Cc| * |Cs|) * h x) := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans ?_) (abs_nonneg _)
      rw [abs_mul]
      nlinarith [abs_nonneg a, abs_nonneg (c (pr x)), mul_le_mul hcC ha (abs_nonneg a)
        (abs_nonneg Cc)]
    have h2 : a * b ≤ |Cs| * |Ca| * h x ^ 2 := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      nlinarith [mul_le_mul ha hb (abs_nonneg b) (mul_nonneg (abs_nonneg Cs) hh0)]
    have h3 : -(c (pr x) * s (pr x) ^ 2) ≤ -(c₀ * |s (pr x)| ^ 2) := by
      rw [sq_abs]
      nlinarith [sq_nonneg (s (pr x))]
    have h4 : -(c₀ * |s (pr x)| ^ 2) + |s (pr x)| * ((|Ca| + |Cc| * |Cs|) * h x) ≤
        (|Ca| + |Cc| * |Cs|) ^ 2 / (4 * c₀) * h x ^ 2 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg (2 * c₀ * |s (pr x)| - (|Ca| + |Cc| * |Cs|) * h x)]
    calc s x * rateAlong X h x
        ≤ (|Ca| + |Cc| * |Cs|) ^ 2 / (4 * c₀) * h x ^ 2 + |Cs| * |Ca| * h x ^ 2 := by
          rw [he]; linarith
      _ = ((|Ca| + |Cc| * |Cs|) ^ 2 / (4 * c₀) + |Cs| * |Ca|) * h x ^ 2 := by ring
      _ ≤ L * h x ^ 2 := mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)
  -- off the zeros of the sign the product is negative
  obtain ⟨δ₁, hδ₁, hneg⟩ : ∃ δ₁ > 0, ∀ x ∈ K, rateAlong X s x ≤ m / 2 → h x ≤ δ₁ →
      s x * rateAlong X h x < 0 := by
    have hbad : IsCompact (K ∩ {x | rateAlong X s x ≤ m / 2} ∩
        {x | 0 ≤ s x * rateAlong X h x}) :=
      (hsub hdS (m / 2)).inter_right
        (isClosed_le continuous_const (hs.continuous.mul hcA.continuous))
    obtain ⟨δ₁, hδ₁, hle⟩ := hbad.exists_forall_le' hh.continuous.continuousOn (a := 0)
      fun x hx => (hK0 x hx.1.1).lt_of_ne fun h0 => by
        have hsx : s x ≠ 0 := fun hs0 => by
          have := hmle x ⟨⟨hx.1.1, h0.symm⟩, hs0⟩
          have := hx.1.2
          simp only [mem_ofPred_eq] at this
          linarith
        obtain ⟨hcx, hAx⟩ := hrc x hx.1.1 h0.symm
        have hnn := hx.2
        simp only [mem_ofPred_eq, hAx] at hnn
        nlinarith [mul_pos hcx (mul_self_pos.2 hsx)]
    exact ⟨δ₁ / 2, half_pos hδ₁, fun x hx hS hx1 => not_le.1 fun hn => by
      linarith [hle x ⟨⟨hx, hS⟩, hn⟩]⟩
  obtain ⟨σ, hσ, hσle⟩ := ((hsub hdS (m / 2)).inter_right
    (isClosed_le hh.continuous (continuous_const (y := δ₁)))).exists_forall_le'
    (hs.continuous.mul hcA.continuous).neg.continuousOn (a := 0)
    fun x hx => neg_pos.2 (hneg x hx.1.1 hx.1.2 hx.2)
  exact ⟨m, σ, L, min δ δ₁, hm, hσ, one_pos.trans_le hL1, lt_min hδ hδ₁, fun x hx hxd =>
    ⟨fun hS => hσle x ⟨⟨hx, hS⟩, hxd.trans (min_le_right _ _)⟩,
      hquad x hx (hxd.trans (min_le_left _ _))⟩⟩

/-- Numbers in the band where the first term increases: the second term does no harm. -/
private theorem pos_of_band {e m b ν θ d E P : ℝ} (hm : 0 < m) (he : e ≤ E) (hq : m / 4 ≤ b)
    (he0 : 0 < e) (hν : 0 ≤ ν * θ * d) (hP : |P| < e * (m / 4)) :
    0 < E * b + (ν * θ * d + P) := by
  have h1 : e * (m / 4) ≤ E * b := mul_le_mul he hq (by linarith) (he0.le.trans he)
  linarith [neg_abs_le P]

/-- Numbers in the band: the first term increases. -/
private theorem band_quotient {m σ L η M C a P hx : ℝ} (hm : 0 < m) (hM : 0 < M) (hL : 0 < L)
    (hη : L * η ^ 2 = m / 4) (hC : |a| ≤ C) (hσ : C + m ≤ σ * M) (hM2 : M * hx ^ 2 ≤ η ^ 2)
    (h1 : a ≤ m / 2 → σ ≤ -P) (h2 : P ≤ L * hx ^ 2) : m / 4 ≤ a - M * P := by
  by_cases ha : a ≤ m / 2
  · have := mul_le_mul_of_nonneg_left (h1 ha) hM.le
    linarith [neg_abs_le a]
  · have h3 := mul_le_mul_of_nonneg_left h2 hM.le
    have h4 := mul_le_mul_of_nonneg_left hM2 hL.le
    linarith

/-- Numbers beyond the band: the first term is small. -/
private theorem pos_of_far {E e A B C M ν g d k : ℝ} (hE : 0 ≤ E) (hEe : E ≤ e) (hM : 0 < M)
    (hν : ν = k / (1 + M)) (hA : |A| ≤ C) (hB : |B| ≤ C) (hg : g ≤ d) (hk : 0 < k)
    (hfar : C * ((1 + M) ^ 2 * e) < k * g) : 0 < E * (A - M * B) + (ν * d) := by
  have h1 : |A - M * B| ≤ C * (1 + M) := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_pos hM, mul_add, mul_one, mul_comm C M]
    exact add_le_add hA (mul_le_mul_of_nonneg_left hB hM.le)
  have h2 : |E * (A - M * B)| ≤ e * (C * (1 + M)) := by
    rw [abs_mul, abs_of_nonneg hE]
    exact mul_le_mul hEe h1 (abs_nonneg _) (hE.trans hEe)
  have h3 : e * (C * (1 + M)) < ν * g := by
    rw [hν, div_mul_eq_mul_div, lt_div_iff₀ (by linarith)]
    calc e * (C * (1 + M)) * (1 + M) = C * ((1 + M) ^ 2 * e) := by ring
      _ < k * g := hfar
  have h4 : ν * g ≤ ν * d := mul_le_mul_of_nonneg_left hg (by rw [hν]; positivity)
  linarith [neg_abs_le (E * (A - M * B))]

/-- **A height that is the sign on the edge.** -/
theorem exists_height_rim [T2Space N] {h s g : N → ℝ} {K Z : Set N}
    {X : N → EuclideanSpace ℝ (Fin 3)}
    (hX : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) N))
    (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) (hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ s)
    (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g) (hK : IsCompact K) (hK0 : ∀ x ∈ K, 0 ≤ h x)
    (hZ : IsClosed Z) (hZ0 : ∀ x ∈ K ∩ Z, 0 < h x)
    (hproj : ∃ (δ : ℝ) (pr : N → N), 0 < δ ∧
      (∀ x ∈ K, h x ≤ δ → pr x ∈ K ∧ h (pr x) = 0) ∧
      ∀ u : N → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u →
        ∃ C, ∀ x ∈ K, h x ≤ δ → |u x - u (pr x)| ≤ C * h x)
    (hrate : ∃ c : N → ℝ, Continuous c ∧
      ∀ x ∈ K, h x = 0 → 0 < c x ∧ rateAlong X h x = -(c x * s x))
    (hsign : ∀ x ∈ K, h x = 0 → s x = 0 → 0 < rateAlong X s x)
    (hinc : ∀ x ∈ K \ Z, 0 < rateAlong X g x) :
    ∃ f, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f ∧ (∀ x ∈ K, h x = 0 → f x = s x) ∧
      ∀ x ∈ K \ Z, 0 < rateAlong X f x := by
  obtain ⟨δ, pr, hδ, hpr, hlip⟩ := hproj
  obtain ⟨c, hc, hrc⟩ := hrate
  obtain ⟨m, σ, L, δ', hm, hσ, hL, hδ', hband⟩ := exists_band hX hh hs hK hK0 hδ hpr
    hlip hc hrc hsign
  have hcA : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (rateAlong X h) := contMDiff_rateAlong hh hX
  have hdS : Continuous (rateAlong X s) := (contMDiff_rateAlong hs hX).continuous
  have hdg : Continuous (rateAlong X g) := (contMDiff_rateAlong hg hX).continuous
  have hsub : ∀ {φ : N → ℝ}, Continuous φ → ∀ r, IsCompact (K ∩ {x | φ x ≤ r}) := fun hφ r =>
    hK.inter_right (isClosed_le hφ continuous_const)
  -- the middle band
  obtain ⟨z₀, hz₀, hzle⟩ := (hK.inter_right hZ).exists_forall_le' hh.continuous.continuousOn
    (a := 0) fun x hx => hZ0 x hx
  obtain ⟨h₀, hh₀, hh₀d, hh₀z⟩ : ∃ h₀ > 0, h₀ ≤ δ' ∧ 2 * h₀ < z₀ :=
    ⟨min δ' (z₀ / 3), lt_min hδ' (by linarith), min_le_left _ _,
      by linarith [min_le_right δ' (z₀ / 3)]⟩
  have hoff : ∀ x ∈ K, h x ≤ 2 * h₀ → x ∉ Z := fun x hx hle hxZ => by
    linarith [hzle x ⟨hx, hxZ⟩]
  obtain ⟨mg, hmg, hmgle⟩ := (hsub hh.continuous (2 * h₀)).exists_forall_le' hdg.continuousOn
    (a := 0) fun x hx => hinc x ⟨hx.1, hoff x hx.1 hx.2⟩
  -- the first term
  set κ : ℝ → ℝ := fun t => smoothTransition (2 - t / h₀)
  have hκs : ContDiff ℝ ∞ κ :=
    smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_id.div_const h₀))
  set S : N → ℝ := fun x => s x * κ (h x)
  have hSs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ S := hs.mul (hκs.contMDiff.comp hh)
  obtain ⟨C₁, hC₁⟩ := hK.exists_bound_of_continuousOn
    (contMDiff_rateAlong hSs hX).continuous.continuousOn
  obtain ⟨C₂, hC₂⟩ := hK.exists_bound_of_continuousOn
    ((hSs.continuous.mul hcA.continuous)).continuousOn
  obtain ⟨C₃, hC₃⟩ := hK.exists_bound_of_continuousOn
    ((hg.continuous.mul hcA.continuous)).continuousOn
  obtain ⟨C₄, hC₄⟩ := hK.exists_bound_of_continuousOn hdS.continuousOn
  obtain ⟨T, hT, hTb, hT0⟩ := exists_bound_deriv_smoothTransition
  set η : ℝ := Real.sqrt (m / (4 * L))
  have hη : 0 < η := Real.sqrt_pos.2 (by positivity)
  have hη2 : L * η ^ 2 = m / 4 := by
    rw [Real.sq_sqrt (by positivity)]
    field_simp
  set k : ℝ := exp (-1) * (m / 2) / (2 * ((|C₃| + 1) * T))
  have hk : 0 < k := by positivity
  -- the large parameter
  obtain ⟨R, hR0, hR1, hRh, hRM, hfar⟩ : ∃ R : ℝ, 0 < R ∧ 1 ≤ η * R ∧ η < h₀ * R ∧
      |C₄| + m ≤ σ * R ^ 2 ∧ (|C₁| + |C₂| + 1) * ((1 + R ^ 2) ^ 2 * exp (-(η * R))) < k * mg := by
    have e1 : ∀ᶠ R : ℝ in atTop, (|C₁| + |C₂| + 1) * ((1 + R ^ 2) ^ 2 * exp (-(η * R))) < k * mg :=
      ((tendsto_sq_mul_exp hη).const_mul _).eventually_lt_const (by
        rw [mul_zero]; positivity)
    obtain ⟨R, h1, h2, h3, h4, h5⟩ := ((eventually_gt_atTop (0 : ℝ)).and
      ((tendsto_id.const_mul_atTop hη).eventually_ge_atTop 1 |>.and
      ((tendsto_id.const_mul_atTop hh₀).eventually_gt_atTop η |>.and
      (((tendsto_pow_atTop two_ne_zero).const_mul_atTop hσ).eventually_ge_atTop (|C₄| + m)
        |>.and e1)))).exists
    exact ⟨R, h1, h2, h3, h4, h5⟩
  set M : ℝ := R ^ 2
  have hM : 0 < M := by positivity
  set ν : ℝ := k / (1 + M)
  have hν : 0 < ν := by positivity
  set G : N → ℝ := fun x => S x * exp (-(M * h x))
  set W : N → ℝ := fun x => ν * smoothTransition (M * h x) * g x
  have hGs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ G :=
    hSs.mul ((Real.contDiff_exp.comp (contDiff_const.mul contDiff_id).neg).contMDiff.comp hh)
  have hθs : ContDiff ℝ ∞ fun t : ℝ => ν * smoothTransition (M * t) :=
    contDiff_const.mul (smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id))
  have hWs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ W := (hθs.contMDiff.comp hh).mul hg
  have hd : ∀ {u : N → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u → ∀ x,
      MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) u x := fun hu x => (hu x).mdifferentiableAt (by simp)
  have hchain : ∀ {χ : ℝ → ℝ}, ContDiff ℝ ∞ χ → ∀ x,
      rateAlong X (fun y => χ (h y)) x = deriv χ (h x) * rateAlong X h x := fun {χ} hχ x => by
    rw [rateAlong_comp X ((hχ.differentiable (by simp)) _) (hd hh x)]
    rw [show mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x (X x) = rateAlong X h x from rfl, fderiv_eq_smul_deriv,
      smul_eq_mul, mul_comm]
  have hrG : ∀ x, rateAlong X G x =
      exp (-(M * h x)) * (rateAlong X S x - M * (S x * rateAlong X h x)) := fun x => by
    have he : ContDiff ℝ ∞ fun t : ℝ => exp (-(M * t)) :=
      Real.contDiff_exp.comp (contDiff_const.mul contDiff_id).neg
    have hde : deriv (fun t : ℝ => exp (-(M * t))) (h x) = -M * exp (-(M * h x)) := by
      have h1 : HasDerivAt (fun t : ℝ => -(M * t)) (-M) (h x) := by
        simpa using ((hasDerivAt_id (h x)).const_mul M).fun_neg
      rw [h1.exp.deriv]
      ring
    show rateAlong X (fun y => S y * (fun t : ℝ => exp (-(M * t))) (h y)) x = _
    rw [rateAlong_mul X (hd hSs x) (hd (u := fun y => exp (-(M * h y)))
      (he.contMDiff.comp hh) x), hchain he, hde]
    ring
  have hrW : ∀ x, rateAlong X W x = ν * smoothTransition (M * h x) * rateAlong X g x +
      ν * (deriv smoothTransition (M * h x) * M) * (g x * rateAlong X h x) := fun x => by
    have hde : deriv (fun t : ℝ => ν * smoothTransition (M * t)) (h x) =
        ν * (deriv smoothTransition (M * h x) * M) := by
      have h1 : HasDerivAt (fun t : ℝ => M * t) M (h x) := by
        simpa using (hasDerivAt_id (h x)).const_mul M
      exact ((((smoothTransition.contDiff (n := ⊤)).differentiable (by simp) _).hasDerivAt.comp
        (h x) h1).const_mul ν).deriv
    show rateAlong X (fun y => (fun t : ℝ => ν * smoothTransition (M * t)) (h y) * g y) x = _
    rw [rateAlong_mul X (hd (u := fun y => ν * smoothTransition (M * h y))
      (hθs.contMDiff.comp hh) x) (hd hg x), hchain hθs, hde]
    ring
  refine ⟨fun x => G x + W x, hGs.add hWs, fun x hx h0 => ?_, fun x hx => ?_⟩
  · have hκ0 : κ (h x) = 1 := smoothTransition.one_of_one_le (by rw [h0]; norm_num)
    simp only [G, W, S]
    rw [hκ0, h0, mul_zero, neg_zero, exp_zero,
      smoothTransition.zero_of_nonpos le_rfl]
    ring
  rw [rateAlong_add X (hd hGs x) (hd hWs x), hrG, hrW]
  have hxK := hx.1
  have hh0 := hK0 x hxK
  have hbnd : ∀ {C : ℝ} {v : ℝ}, ‖v‖ ≤ C → |v| ≤ |C| := fun h => h.trans (le_abs_self _)
  have hθ0 : 0 ≤ smoothTransition (M * h x) := smoothTransition.nonneg _
  have hgpos : 0 < rateAlong X g x := hinc x hx
  have hνθ : 0 ≤ ν * smoothTransition (M * h x) * rateAlong X g x :=
    mul_nonneg (mul_nonneg hν.le hθ0) hgpos.le
  by_cases hmid : h x * R ≤ η
  · -- the band where the first term increases
    have hlt : h x < h₀ := lt_of_mul_lt_mul_right (hmid.trans_lt hRh) hR0.le
    have hκ1 : ∀ᶠ y in 𝓝 x, S y = s y := by
      filter_upwards [hh.continuous.continuousAt.eventually (eventually_lt_nhds hlt)] with y hy
      simp only [S, κ]
      rw [smoothTransition.one_of_one_le (by
        rw [le_sub_comm, div_le_iff₀ hh₀]; linarith), mul_one]
    have hrS : rateAlong X S x = rateAlong X s x :=
      congrArg (fun A : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => A (X x))
        (Filter.EventuallyEq.mfderiv_eq hκ1)
    rw [hrS, hκ1.self_of_nhds]
    obtain ⟨hb1, hb2⟩ := hband x hxK (by linarith)
    have hM2 : M * h x ^ 2 ≤ η ^ 2 :=
      calc M * h x ^ 2 = (h x * R) ^ 2 := by ring
        _ ≤ η ^ 2 := pow_le_pow_left₀ (mul_nonneg hh0 hR0.le) hmid 2
    have hQ := band_quotient hm hM hL hη2 (hbnd (hC₄ x hxK)) hRM hM2 hb1 hb2
    by_cases hin : M * h x ∈ Ioo (0 : ℝ) 1
    · refine pos_of_band hm (exp_le_exp.2 (show -1 ≤ -(M * h x) by linarith [hin.2])) hQ
        (exp_pos _) hνθ ?_
      have h1 : |g x * rateAlong X h x| < |C₃| + 1 :=
        lt_of_le_of_lt (hbnd (hC₃ x hxK)) (by linarith)
      have h2 : ν * M ≤ k := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
        exact mul_le_mul_of_nonneg_left (by linarith) hk.le
      calc |ν * (deriv smoothTransition (M * h x) * M) * (g x * rateAlong X h x)|
          = ν * M * |deriv smoothTransition (M * h x)| * |g x * rateAlong X h x| := by
            rw [abs_mul, abs_mul, abs_mul, abs_of_pos hν, abs_of_pos hM]; ring
        _ ≤ k * T * |g x * rateAlong X h x| :=
            mul_le_mul_of_nonneg_right (mul_le_mul h2 (hTb _) (abs_nonneg _) hk.le) (abs_nonneg _)
        _ < k * T * (|C₃| + 1) := mul_lt_mul_of_pos_left h1 (mul_pos hk hT)
        _ = exp (-1) * (m / 4) := by simp only [k]; field_simp; ring
    · rw [hT0 _ hin]
      simp only [zero_mul, mul_zero, add_zero]
      exact add_pos_of_pos_of_nonneg (mul_pos (exp_pos _) (lt_of_lt_of_le (by linarith) hQ)) hνθ
  · -- the first term is small
    rw [not_le] at hmid
    have hMh : η * R < M * h x :=
      calc η * R < h x * R * R := mul_lt_mul_of_pos_right hmid hR0
        _ = M * h x := by ring
    have h1M : 1 < M * h x := hR1.trans_lt hMh
    rw [smoothTransition.one_of_one_le h1M.le, hT0 _ fun h => h.2.not_gt h1M]
    simp only [zero_mul, mul_zero, add_zero, mul_one]
    by_cases hfarh : 2 * h₀ < h x
    · have hS0 : ∀ᶠ y in 𝓝 x, S y = 0 := by
        filter_upwards [hh.continuous.continuousAt.eventually (eventually_gt_nhds hfarh)] with y hy
        simp only [S, κ]
        rw [smoothTransition.zero_of_nonpos (by
          rw [sub_nonpos, le_div_iff₀ hh₀]; linarith), mul_zero]
      have hrS : rateAlong X S x = 0 := by
        refine (congrArg (fun A : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => A (X x))
          (Filter.EventuallyEq.mfderiv_eq hS0)).trans ?_
        simp only [mfderiv_const]
        rfl
      rw [hrS, hS0.self_of_nhds]
      simp only [zero_mul, mul_zero, sub_zero, zero_add]
      exact mul_pos hν hgpos
    · exact pos_of_far (exp_pos _).le (exp_le_exp.2 (by linarith)) hM rfl
        ((hbnd (hC₁ x hxK)).trans (by linarith [abs_nonneg C₂]))
        ((hbnd (hC₂ x hxK)).trans (by linarith [abs_nonneg C₁]))
        (hmgle x ⟨hxK, not_lt.1 hfarh⟩) hk hfar

namespace Piece.IsSheet

variable {P : Piece N} {φ : N → ℂ}

/-- Near its rim each point of a sheet has a point of the rim next to it, in proportion to the
height. -/
theorem exists_rim_projection [T2Space N] (hφ : P.IsSheet φ) :
    ∃ (δ : ℝ) (pr : N → N), 0 < δ ∧
      (∀ x ∈ P.sheet φ, P.height x ≤ δ → pr x ∈ P.sheet φ ∧ P.height (pr x) = 0) ∧
      ∀ u : N → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u →
        ∃ C, ∀ x ∈ P.sheet φ, P.height x ≤ δ → |u x - u (pr x)| ≤ C * P.height x := by
  have hh := P.isCompactSide.contMDiff
  have him := hφ.contMDiff_im
  have hre : Continuous fun y => (φ y).re := Complex.continuous_re.comp hφ.contMDiff.continuous
  have hclosed : IsClosed {x | φ x = 1} := isClosed_eq hφ.contMDiff.continuous continuous_const
  have hrim : IsCompact (P.rim φ) :=
    P.isCompactSide.isCompact_zeros.inter_right hclosed
  have hsheet : IsCompact (P.sheet φ) := P.isCompactSide.isCompact.inter_right hclosed
  obtain ⟨R, L, V, hR, hL, hR0, hV, hrV, -, hR1⟩ := exists_field_mfderiv_eq isOpen_univ
    (hh.prodMk_space him).contMDiffOn hrim (subset_univ _)
    (fun x hx => hφ.transverse x hx.1 hx.2) ((1, 0) : ℝ × ℝ)
  have hd : ∀ {u : N → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u → ∀ x,
      MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) u x := fun hu x => (hu x).mdifferentiableAt (by simp)
  have hR' : ∀ x ∈ V, rateAlong R P.height x = 1 ∧ rateAlong R (fun y => (φ y).im) x = 0 :=
    fun x hx => Prod.ext_iff.1
      ((mfderiv_pair_apply (hd hh x) (hd him x) (R x)).symm.trans (hR1 x hx))
  obtain ⟨Φ, h0, hadd, hint, -⟩ := exists_flow_of_eq_zero hR hL hR0
  have hF : IsFlowOf Φ R := ⟨contMDiff_flow_of_eq_zero hR h0 hint hL hR0, h0, hadd, hint⟩
  set O : Set (ℝ × N) := {p | Φ p.1 p.2 ∈ V ∩ {y | 0 < (φ y).re}}
  have hO : IsOpen O := (hV.inter (isOpen_lt continuous_const hre)).preimage
    hF.contMDiff.continuous
  obtain ⟨u, v, hu, hv, h0u, hrv, huv⟩ := generalized_tube_lemma
    (isCompact_singleton (x := (0 : ℝ))) hrim hO (by
      rintro ⟨t, x⟩ ⟨ht, hx⟩
      obtain rfl : t = 0 := ht
      show Φ 0 x ∈ V ∩ {y | 0 < (φ y).re}
      rw [hF.map_zero]
      exact ⟨hrV hx, show (0 : ℝ) < (φ x).re by rw [hx.2]; norm_num⟩)
  obtain ⟨ε, hε, hεu⟩ := Metric.isOpen_iff.1 hu 0 (h0u rfl)
  obtain ⟨δ, hδ, hδv⟩ : ∃ δ > 0, ∀ x ∈ P.sheet φ, P.height x ≤ δ → x ∈ v := by
    obtain ⟨δ, hδ, hle⟩ := (hsheet.diff hv).exists_forall_le' hh.continuous.continuousOn (a := 0)
      fun x hx => hx.1.1.lt_of_ne fun h => hx.2 (hrv ⟨h.symm, hx.1.2⟩)
    exact ⟨δ / 2, half_pos hδ, fun x hx hxd => by_contra fun hn => by
      linarith [hle x ⟨hx, hn⟩]⟩
  have hmem : ∀ x ∈ P.sheet φ, P.height x ≤ min δ (ε / 2) → ∀ t ∈ Icc (-P.height x) 0,
      Φ t x ∈ P.sheet φ ∧ P.height (Φ t x) = P.height x + t := by
    intro x hx hxd t ht
    have hO' : ∀ r ∈ Icc (-P.height x) 0, Φ r x ∈ V ∧ 0 < (φ (Φ r x)).re := fun r hr =>
      huv (a := (r, x)) ⟨hεu (by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonpos hr.2]
        linarith [hr.1, min_le_right δ (ε / 2)]), hδv x hx (hxd.trans (min_le_left _ _))⟩
    have hsub : uIcc 0 t ⊆ Icc (-P.height x) 0 := by
      rw [uIcc_of_ge ht.2]
      exact Icc_subset_Icc ht.1 le_rfl
    have h1 := hF.apply_eq_add_mul hh (τ := t) (x := x) (c := 1)
      fun r hr => (hR' _ (hO' r (hsub hr)).1).1
    have h2 := hF.apply_eq_add_mul him (τ := t) (x := x) (c := 0)
      fun r hr => (hR' _ (hO' r (hsub hr)).1).2
    rw [one_mul] at h1
    rw [zero_mul, add_zero, hx.2, Complex.one_im] at h2
    have h3 : 0 ≤ P.height (Φ t x) := by rw [h1]; linarith [ht.1]
    exact ⟨⟨h3, hφ.eq_one_of_im_eq_zero h3 h2 (hO' t ht).2.le⟩, h1⟩
  refine ⟨min δ (ε / 2), fun x => Φ (-P.height x) x, lt_min hδ (half_pos hε),
    fun x hx hxd => ?_, fun w hw => ?_⟩
  · have := hmem x hx hxd (-P.height x) ⟨le_rfl, neg_nonpos.2 hx.1⟩
    exact ⟨this.1, by rw [this.2, add_neg_cancel]⟩
  obtain ⟨C, hC⟩ := hsheet.exists_bound_of_continuousOn
    (contMDiff_rateAlong hw hR).continuous.continuousOn
  refine ⟨C, fun x hx hxd => ?_⟩
  have hh0 : 0 ≤ P.height x := hx.1
  have h := (convex_Icc (-P.height x) 0).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun t => w (Φ t x)) (C := C)
    (fun t _ => (hF.hasDerivAt_comp (hw.mdifferentiable (by simp)) x t).hasDerivWithinAt)
    (fun t ht => hC _ (hmem x hx hxd t ht).1) (left_mem_Icc.2 (by linarith))
    (right_mem_Icc.2 (by linarith))
  simpa [hF.map_zero, abs_of_nonneg hh0] using h

/-- **A height on the sheet that is the sign on the rim.** -/
theorem exists_height_rim [T2Space N] (hφ : P.IsSheet φ) {X : N → EuclideanSpace ℝ (Fin 3)}
    {s g : N → ℝ} {Z : Set N}
    (hX : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) N))
    (hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ s) (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g) (hZ : IsClosed Z)
    (hZ0 : ∀ x ∈ P.sheet φ ∩ Z, 0 < P.height x)
    (hrate : ∃ c : N → ℝ, Continuous c ∧
      ∀ x ∈ P.rim φ, 0 < c x ∧ rateAlong X P.height x = -(c x * s x))
    (hsign : ∀ x ∈ P.rim φ, s x = 0 → 0 < rateAlong X s x)
    (hinc : ∀ x ∈ P.sheet φ \ Z, 0 < rateAlong X g x) :
    ∃ f, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f ∧ (∀ x ∈ P.rim φ, f x = s x) ∧
      ∀ x ∈ P.sheet φ \ Z, 0 < rateAlong X f x := by
  obtain ⟨c, hc, hrc⟩ := hrate
  obtain ⟨f, hf, hfs, hfi⟩ := Canon.Sutured.exists_height_rim hX P.isCompactSide.contMDiff hs hg
    (P.isCompactSide.isCompact.inter_right
      (isClosed_eq hφ.contMDiff.continuous continuous_const))
    (fun x hx => hx.1) hZ hZ0 hφ.exists_rim_projection
    ⟨c, hc, fun x hx h0 => hrc x ⟨h0, hx.2⟩⟩ (fun x hx h0 => hsign x ⟨h0, hx.2⟩) hinc
  exact ⟨f, hf, fun x hx => hfs x ⟨hx.1.ge, hx.2⟩ hx.1, hfi⟩

end Piece.IsSheet

end Canon.Sutured
