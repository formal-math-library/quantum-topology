/-
Cut sheets have collars bent in their half-discs.
-/
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.Band.CapCollar
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.Band.CapPolarMap
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.Band.Collar
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.Band.Implant
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.Band.PoleShear

/-!
# Existence of collars bent in the half-discs

A collar whose lines are the thin radial segments in the two half-discs, followed by the bent band
and the shear at the pole, is a collar of the required form.

## Main results

* `DefectTQFT.FRS.IntervalCut.exists_capCollar`: existence of the collars.
-/

open CategoryTheory MonoidalCategory Set Filter
open scoped Manifold ContDiff Topology Real

noncomputable section

universe w v u

namespace DefectTQFT.FRS

open FlatDisc

/-- An angle of the half turn away from a quarter turn has its cosine away from `0`. -/
private theorem half_le_abs_cos {φ d : ℝ} (hd : 0 ≤ d) (hφ : φ ∈ Icc 0 π)
    (h : d ≤ |φ - π / 2|) : d / 2 ≤ |Real.cos φ| := by
  have h1 := Real.mul_abs_le_abs_sin (x := φ - π / 2)
    (abs_le.2 ⟨by linarith [hφ.1], by linarith [hφ.2]⟩)
  rw [Real.sin_sub_pi_div_two, abs_neg] at h1
  have h2 : (1 : ℝ) / 2 ≤ 2 / π := by
    rw [le_div_iff₀ Real.pi_pos]
    linarith [Real.pi_le_four]
  nlinarith [mul_le_mul h2 h hd (by positivity)]

/-- An angle at least `3 * d` off those of the half turn has its sine below `-d`. -/
private theorem sin_lt_of_notMem {φ d : ℝ} (hd : 0 < d) (hφ : φ ∈ Ioc (-(π / 2)) (3 * π / 2))
    (h : φ ∉ Ioo (-(3 * d)) (π + 3 * d)) : Real.sin φ < -d := by
  have h2 : (1 : ℝ) / 2 ≤ 2 / π := by
    rw [le_div_iff₀ Real.pi_pos]
    linarith [Real.pi_le_four]
  have key : ∀ x, 3 * d ≤ x → x ≤ π / 2 → d < Real.sin x := fun x h0 h1 => by
    have := Real.mul_le_sin (x := x) (by linarith) h1
    nlinarith [mul_le_mul h2 h0 (by linarith) (by positivity)]
  rcases not_and_or.1 h with h | h
  · have := key (-φ) (by linarith [not_lt.1 h]) (by linarith [hφ.1])
    rw [Real.sin_neg] at this
    linarith
  · have := key (φ - π) (by linarith [not_lt.1 h]) (by linarith [hφ.2])
    rw [Real.sin_sub_pi] at this
    linarith

/-- A moved point stays where the points are moved. -/
private theorem diffeo_moved {S : Set Carrier} (D : Carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ Carrier)
    (hD : ∀ x ∈ S, D x = x) {x : Carrier} (hx : D x ≠ x) : D x ∉ S := fun h =>
  hx (D.injective (hD _ h))

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  {A : C} [MonObj A] {X : WorldSheet k A} {f : ℝ × ℝ → X.carrier} {ε : ℝ} {M N : Mod C A}
  {U U' : C} {ψ : boundaryFields k M N U} {ψ' : boundaryFields k N M U'}

namespace IntervalCut

variable (Y : IntervalCut X f ε M N U U' ψ ψ')

/-- The thin radial segments in the half-discs are the lines of a collar which up to depth `5` is
away from `K`, and whose other lines are away from the part `-δ ≤ side b * z` of each. -/
theorem exists_collar_radial (hε : ε ∈ Ioo (0 : ℝ) 1) {δ : ℝ} (hδ : 0 < δ) (hδε : 4 * δ < ε)
    {K : Set Y.sheet.carrier} (hK : IsClosed K)
    (hKi : K ⊆ (𝓡∂ 2).interior Y.sheet.carrier) :
    ∃ κ₀ > (0 : ℝ), ∀ κ ∈ Ioc (0 : ℝ) κ₀, ∃ c : BoundaryCollar Y.sheet.carrier,
      ∃ bottom : Bool → ℝ → c.base.carrier,
      (∀ b, ∀ φ ∈ Icc (-(3 * δ)) (π + 3 * δ), ∀ t ∈ Icc (0 : ℝ) 5,
        c.point t (bottom b φ) = Y.cap b (capPolar b (1 - κ * t) φ)) ∧
      (∀ p, Manifold.halfLineCoord p.1 ≤ 5 → c.map p ∉ K) ∧
      ∀ m, (∀ b, ∀ φ ∈ Icc (-(3 * δ)) (π + 3 * δ), bottom b φ ≠ m) →
        ∀ t ∈ Icc (0 : ℝ) 5, ∀ b, c.point t m ∉ Y.capRegion δ b := by
  have hsub : Ico (0 : ℝ) 1 ×ˢ Ioo (-(4 * δ)) (π + 4 * δ) ⊆ capStrip ε :=
    prod_mono Subset.rfl (Ioo_subset_Ioo (by linarith) (by linarith))
  obtain ⟨κ₀, hκ₀, hκ⟩ := exists_collar_through Y.sheet.orientation Y.capPolarMap
    (fun _ => -(4 * δ)) (fun _ => π + 4 * δ) (fun _ => -(3 * δ)) (fun _ => π + 3 * δ)
    (fun _ => ⟨by linarith, by linarith [Real.pi_pos], by linarith⟩)
    (fun b => (Y.contMDiffOn_capPolarMap hε.1 b).mono hsub)
    (fun b p hp => Y.capPolarMap_mem_boundary_iff hε.1 b (hsub hp))
    (fun b p hp j p' hp' h => Y.capPolarMap_injective hε (hsub hp) (hsub hp') h)
    (fun b p hp => by
      have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ × ℝ)
          (Ico (0 : ℝ) 1 ×ˢ Ioo (-(4 * δ)) (π + 4 * δ)) p :=
        ((uniqueDiffOn_Ico 0 1).prod isOpen_Ioo.uniqueDiffOn p hp).uniqueMDiffWithinAt
      rw [mfderivWithin_subset hsub hu
        ((Y.contMDiffOn_capPolarMap hε.1 b p (hsub hp)).mdifferentiableWithinAt (by simp))]
      exact Y.injective_mfderivWithin_capPolarMap hε b (hsub hp))
    hK hKi (L := ⋃ b, Y.capRegion δ b)
    (isClosed_iUnion_of_finite fun b => Y.isClosed_capRegion (by linarith) b) (by
      rintro y ⟨hy, hyb⟩
      obtain ⟨b, p, ⟨hp, hpa⟩, rfl⟩ := mem_iUnion.1 hy
      have hpd : p ∈ discCap ε b := ⟨hp, by linarith⟩
      have h1 := (Y.cap_positive b p hpd).1.1 hyb
      set ρ := (capCoords b p).1 with hρ
      set χ := (capCoords b p).2 with hχ
      have hpe : capPolar b ρ χ = p := capPolar_capCoords b p
      have hsq := capPolar_sq b ρ χ
      rw [hpe, h1] at hsq
      have hρ0 : 0 ≤ ρ := norm_nonneg (capVec b p)
      have hρ1 : ρ = 1 := by nlinarith
      refine mem_iUnion.2 ⟨b, χ, ?_, ?_⟩
      · by_contra h
        have hs := sin_lt_of_notMem hδ (capCoords_snd_mem b p) h
        rw [← hpe, side_mul_capPolar_snd, hρ1, one_mul] at hpa
        linarith
      · show Y.cap b (capPolar b (1 - 0) χ) = Y.cap b p
        rw [sub_zero, ← hρ1, hpe])
  refine ⟨κ₀, hκ₀, fun κ hκm => ?_⟩
  obtain ⟨c, hl, hcK, hcL⟩ := hκ κ hκm
  have hne : Nonempty c.base.carrier :=
    ⟨(hl true 0 ⟨by linarith, by linarith [Real.pi_pos]⟩).choose⟩
  choose bottom hbottom using fun b φ =>
    show ∃ m, φ ∈ Icc (-(3 * δ)) (π + 3 * δ) →
        ∀ t ∈ Icc (0 : ℝ) 5, c.point t m = Y.capPolarMap b (κ * t, φ) by
      by_cases h : φ ∈ Icc (-(3 * δ)) (π + 3 * δ)
      · exact ⟨(hl b φ h).choose, fun _ => (hl b φ h).choose_spec⟩
      · exact ⟨Classical.arbitrary _, fun h' => absurd h' h⟩
  refine ⟨c, bottom, hbottom, hcK, fun m hm t ht b hb => ?_⟩
  refine hcL m (fun i φ hφ h => hm i φ hφ ?_) t ht (mem_iUnion.2 ⟨b, hb⟩)
  have h0 := hbottom i φ hφ 0 (left_mem_Icc.2 (by norm_num))
  rw [mul_zero, ← h] at h0
  exact (c.point_injective le_rfl le_rfl h0).2

/-- **Such collars exist**, away from a closed set of interior points off the caps. -/
theorem exists_capCollar (hf : IsIntervalCollar X f ε M N) {r : ℝ → ℝ} (hr : IsLineRadius r)
    {δ : ℝ} (hδ : δ ∈ Ioc (0 : ℝ) (1 / 200)) (hδε : 4 * δ < ε) {K : Set Y.sheet.carrier}
    (hK : IsClosed K) (hKi : K ⊆ (𝓡∂ 2).interior Y.sheet.carrier)
    (hKc : ∀ b, ∀ p ∈ discCap ε b, -(2 * δ) ≤ side b * p.2 → Y.cap b p ∉ K) :
    ∃ κ, ∃ C : Y.CapCollar r δ κ, ∀ q, Manifold.halfLineCoord q.1 ≤ 5 → C.collar.map q ∉ K := by
  have hπ2 := Real.two_le_pi
  have hπ4 := Real.pi_le_four
  obtain ⟨κ₀, hκ₀, hcol⟩ := Y.exists_collar_radial hf.width hδ.1 hδε hK hKi
  set κ := min κ₀ (1 / 50) with hκdef
  have hκ : κ ∈ Ioc (0 : ℝ) (1 / 50) := ⟨lt_min hκ₀ (by norm_num), min_le_right _ _⟩
  obtain ⟨c, bottom, hline, hcK, hout⟩ := hcol κ ⟨hκ.1, min_le_left _ _⟩
  let B : ∀ b, CapBand b r δ κ := fun b => (exists_capBand b hr hδ hκ).some
  -- a margin below the circle
  obtain ⟨φm, -, hmax⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 5)).exists_isMaxOn
    (nonempty_Icc.2 (by norm_num)) hr.smooth.continuous.continuousOn
  set θ := min (1 / 50) ((1 - r φm) / 10) with hθdef
  have hθ0 : 0 < θ := lt_min (by norm_num) (by linarith [(hr.mem φm).2])
  have hθ1 : θ ≤ 1 / 50 := min_le_left _ _
  have hθr : ∀ φ ∈ Icc (-1 : ℝ) 5, θ ≤ (1 - r φ) / 10 := fun φ hφ =>
    (min_le_right _ _).trans (by
      have : r φ ≤ r φm := hmax hφ
      linarith)
  choose D hD1 hD2 hD3 hD4 using fun b => exists_poleShear b hθ0
  set F : Bool → Carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ Carrier := fun b => (B b).move.trans (D b) with hFdef
  have hF : ∀ b x, side b * (flatCoord x).2 ≤ -δ → F b x = x := fun b x hx => by
    show D b ((B b).move x) = x
    rw [(B b).fixed x hx]
    exact hD1 b x (Or.inr (by linarith [hδ.1]))
  obtain ⟨Φ, hΦcap, hΦoff⟩ := Y.exists_capMove (a := δ) (by linarith [hδ.1]) F hF
  have hΦb : ∀ y, y ∈ (𝓡∂ 2).boundary Y.sheet.carrier ↔
      Φ y ∈ (𝓡∂ 2).boundary Y.sheet.carrier := fun y =>
    IsLocalDiffeomorphAt.isBoundaryPoint_iff (by simp) (Φ.isLocalDiffeomorph y)
  let C₁ : BoundaryCollar Y.sheet.carrier :=
    ⟨c.base, Φ ∘ c.map,
      fun p => IsLocalDiffeomorphAt.comp _ _ (c.isLocalDiffeomorph p) (Φ.isLocalDiffeomorph _),
      Φ.injective.comp c.injective, by
        rw [image_comp, ← c.boundary_eq]
        refine Subset.antisymm (fun y hy => ?_) ?_
        · refine ⟨Φ.symm y, (hΦb _).2 ?_, Φ.apply_symm_apply y⟩
          rwa [Φ.apply_symm_apply]
        · rintro _ ⟨y, hy, rfl⟩
          exact (hΦb y).1 hy⟩
  have hρ : ∀ t ∈ Icc (0 : ℝ) 5, 1 - κ * t ∈ Ioc (0 : ℝ) 1 := fun t ht =>
    ⟨by nlinarith [ht.2, hκ.1, hκ.2], by nlinarith [ht.1, hκ.1]⟩
  -- the lines
  have hpt : ∀ b, ∀ φ ∈ Icc (-(3 * δ)) (π + 3 * δ), ∀ t ∈ Icc (0 : ℝ) 5,
      C₁.point t (bottom b φ) =
        Y.cap b (flatCoord (D b ((B b).move (flatPt (capPolar b (1 - κ * t) φ))))) :=
    fun b φ hφ t ht => by
      have hmem : capPolar b (1 - κ * t) φ ∈ discCap ε b := by
        have h := capPolar_mem_discCap hf.width.1 b (p := (κ * t, φ))
          ⟨⟨mul_nonneg hκ.1.le ht.1, by linarith [(hρ t ht).1]⟩,
            by linarith [hφ.1, hδ.1], by linarith [hφ.2, hδ.1]⟩
        exact h
      show Φ (c.point t (bottom b φ)) = _
      have h := hΦcap b (flatPt (capPolar b (1 - κ * t) φ))
        (by rwa [flatCoord_flatPt hmem.1])
      rw [flatCoord_flatPt hmem.1] at h
      rw [hline b φ hφ t ht, h]
      rfl
  have hwide : Icc (-δ / 4) (π + δ / 4) ⊆ Icc (-(3 * δ)) (π + 3 * δ) :=
    Icc_subset_Icc (by linarith [hδ.1]) (by linarith [hδ.1])
  have hang : ∀ b t, ∀ φ ∈ Icc (-δ / 4) (π + δ / 4), (B b).angle t φ ∈ Icc (-1 : ℝ) 5 :=
    fun b t φ hφ => by
      have h1 := (B b).angle_of_le_zero (t := t) (φ := -δ / 4) (by linarith [hδ.1])
      have h2 := (B b).angle_of_pi_le (t := t) (φ := π + δ / 4) (by linarith [hδ.1])
      constructor
      · linarith [((B b).angle_mono t).monotone hφ.1, hδ.2]
      · linarith [((B b).angle_mono t).monotone hφ.2, hδ.2]
  have hrad : ∀ b, ∀ t ∈ Icc (0 : ℝ) 5, ∀ χ, (B b).radius t χ ∈ Icc (0 : ℝ) 1 :=
    fun b t ht χ => ⟨((B b).radius_pos t χ).le, ((B b).radius_zero χ) ▸
      ((B b).radius_anti χ).antitoneOn (left_mem_Icc.2 (by norm_num)) ht ht.1⟩
  have hband : ∀ b, ∀ φ ∈ Icc (-δ / 4) (π + δ / 4), ∀ t ∈ Icc (0 : ℝ) 5,
      C₁.point t (bottom b φ) = Y.cap b (flatCoord (D b (flatPt
        (capPolar b ((B b).radius t ((B b).angle t φ)) ((B b).angle t φ))))) :=
    fun b φ hφ t ht => by
      rw [hpt b φ (hwide hφ) t ht, ← (B b).move_polar t ht φ hφ, flatPt_flatCoord]
  refine ⟨κ, ⟨C₁, B, bottom, fun b φ hφ => ?_, fun b t ht φ hφ h => ?_, fun b t ht φ hφ => ?_,
    fun b => ?_, fun t ht m hm b p hp he => ?_⟩, fun q hq => ?_⟩
  · -- the bottom
    rw [hband b φ hφ 0 (left_mem_Icc.2 (by norm_num)), (B b).angle_zero, (B b).radius_zero,
      hD3 b _ (by rw [flatCoord_flatPt (capPolar_mem_disc b φ ⟨zero_le_one, le_rfl⟩),
        capPolar_sq, one_pow]), flatCoord_flatPt (capPolar_mem_disc b φ ⟨zero_le_one, le_rfl⟩)]
  · -- away from the pole
    have hd : capPolar b ((B b).radius t ((B b).angle t φ)) ((B b).angle t φ) ∈ disc :=
      capPolar_mem_disc b _ (hrad b t ht _)
    rw [hband b φ hφ t ht]
    suffices hfix : D b (flatPt (capPolar b ((B b).radius t ((B b).angle t φ))
        ((B b).angle t φ))) = flatPt (capPolar b ((B b).radius t ((B b).angle t φ))
        ((B b).angle t φ)) by rw [hfix, flatCoord_flatPt hd]
    set χ := (B b).angle t φ with hχ
    set ρ := (B b).radius t χ with hρdef
    have hρ01 : ρ ∈ Icc (0 : ℝ) 1 := hrad b t ht χ
    by_cases ht' : 1 / 10 ≤ t
    · refine hD1 b _ (Or.inr ?_)
      rw [flatCoord_flatPt hd, side_mul_capPolar_snd]
      have h1 : ρ ≤ 1 - (1 - r χ) / 10 := by
        refine (((B b).radius_anti χ).antitoneOn ⟨by norm_num, by norm_num⟩ ht ht').trans_eq ?_
        rw [(B b).radius_band (1 / 10) ⟨by norm_num, by norm_num⟩]
        ring
      have h2 := hθr χ (hang b t φ hφ)
      have h3 : ρ * Real.sin χ ≤ ρ := mul_le_of_le_one_right hρ01.1 (Real.sin_le_one χ)
      linarith
    · have hχφ : χ = φ := (B b).angle_shallow t (by linarith [not_le.1 ht']) φ
      rcases h.resolve_left ht' with h | h
      · by_cases hin : φ ∈ Icc 0 π
        · refine hD1 b _ (Or.inl ?_)
          rw [flatCoord_flatPt hd]
          show θ ≤ |ρ * Real.cos χ|
          rw [abs_mul, abs_of_nonneg hρ01.1]
          have h1 : (9 : ℝ) / 10 < ρ :=
            (B b).lt_radius_of_lt hr ⟨ht.1, not_le.1 ht'⟩ χ
          have h2 := half_le_abs_cos (d := 1 / 10) (by norm_num) hin (by
            rcases not_and_or.1 h with h | h
            · rw [abs_sub_comm]
              exact le_abs.2 (Or.inl (by linarith [not_lt.1 h]))
            · exact le_abs.2 (Or.inl (by linarith [not_lt.1 h])))
          rw [← hχφ] at h2
          nlinarith
        · refine hD1 b _ (Or.inr ?_)
          rw [flatCoord_flatPt hd, side_mul_capPolar_snd, hχφ]
          have h1 : Real.sin φ ≤ 0 := by
            rcases not_and_or.1 hin with hin | hin
            · exact Real.sin_nonpos_of_nonpos_of_neg_pi_le (le_of_not_ge hin)
                (by linarith [hφ.1, hδ.2])
            · have h2 := Real.sin_nonneg_of_nonneg_of_le_pi (x := φ - π)
                (by linarith [not_le.1 hin]) (by linarith [hφ.2, hδ.2])
              rw [Real.sin_sub_pi] at h2
              linarith
          nlinarith [hρ01.1]
      · refine hD2 b _ ?_
        rw [flatCoord_flatPt hd]
        show ρ * Real.cos χ = 0
        rw [hχφ, h, Real.cos_pi_div_two, mul_zero]
  · -- near the pole
    have ht5 : t ∈ Icc (0 : ℝ) 5 := ⟨ht.1, by linarith [ht.2]⟩
    rw [hband b φ ⟨by linarith [hφ.1, hδ.1], by linarith [hφ.2, hδ.1]⟩ t ht5,
      (B b).angle_shallow t (by linarith [ht.2]) φ]
    set ρ := (B b).radius t φ with hρdef
    have hρ1 : ρ ∈ Icc (4 / 5 : ℝ) 1 := by
      refine ⟨?_, (hrad b t ht5 φ).2⟩
      rw [hρdef, (B b).radius_band t ⟨ht.1, by linarith [ht.2]⟩]
      nlinarith [(hr.mem φ).1, (hr.mem φ).2, ht.1, ht.2]
    have hd : capPolar b ρ φ ∈ disc := capPolar_mem_disc b _ (hrad b t ht5 φ)
    set x := flatPt (capPolar b ρ φ) with hx
    by_cases hfix : D b x = x
    · exact ⟨ρ, hρ1, φ, ⟨by linarith [hφ.1], by linarith [hφ.2]⟩,
        by rw [hfix, hx, flatCoord_flatPt hd]⟩
    · have hmoved := diffeo_moved (D b) (fun z hz => hD1 b z hz) hfix
      obtain ⟨hQ1, hQ2⟩ := not_or.1 hmoved
      rw [not_le] at hQ1 hQ2
      set Q := flatCoord (D b x) with hQdef
      set ρ' := (capCoords b Q).1 with hρ'def
      set χ := (capCoords b Q).2 with hχdef
      have hQe : capPolar b ρ' χ = Q := capPolar_capCoords b Q
      have hρ'0 : 0 ≤ ρ' := norm_nonneg (capVec b Q)
      have hρ'1 : ρ' ≤ 1 := (mem_disc_iff_norm_capVec (b := b) Q).1 (flatCoord_mem _)
      rw [← hQe, side_mul_capPolar_snd] at hQ2
      rw [← hQe] at hQ1
      have hQ1' : |ρ' * Real.cos χ| < θ := hQ1
      have hs : 0 < Real.sin χ := by nlinarith
      have hρ' : 1 - θ < ρ' :=
        hQ2.trans_le (mul_le_of_le_one_right hρ'0 (Real.sin_le_one χ))
      have hχ : χ ∈ Icc 0 π := by
        obtain ⟨h1, h2⟩ := capCoords_snd_mem b Q
        constructor
        · by_contra h
          linarith [Real.sin_nonpos_of_nonpos_of_neg_pi_le (not_le.1 h).le (by linarith)]
        · by_contra h
          have h3 := Real.sin_nonneg_of_nonneg_of_le_pi (x := χ - π)
            (by linarith [not_le.1 h]) (by linarith)
          rw [Real.sin_sub_pi] at h3
          linarith
      have hclose : |χ - π / 2| ≤ 1 / 5 := by
        by_contra h
        have h1 := half_le_abs_cos (d := 1 / 5) (by norm_num) hχ (not_le.1 h).le
        rw [abs_mul, abs_of_nonneg hρ'0] at hQ1'
        nlinarith
      obtain ⟨h1, h2⟩ := abs_le.1 hclose
      exact ⟨ρ', ⟨by linarith, hρ'1⟩, χ, ⟨by linarith, by linarith⟩, by rw [hQe]⟩
  · -- verticals
    obtain ⟨u₀, hu₀, hv⟩ := hD4 b
    refine ⟨u₀, hu₀, fun a ha u hu => ?_⟩
    obtain ⟨ρ, hρm, φ, hφ, -, hcos, hsin, he⟩ := hv a ha u hu
    have hφ' : φ ∈ Icc (-δ / 4) (π + δ / 4) :=
      ⟨by linarith [hφ.1, hδ.1], by linarith [hφ.2, hδ.1]⟩
    have hgap : θ ≤ (1 - r φ) / 10 := hθr φ ⟨by linarith [hφ.1], by linarith [hφ.2]⟩
    have hr1 : 0 < 1 - r φ := by linarith [(hr.mem φ).2]
    set t := (1 - ρ) / (1 - r φ) with htdef
    have ht : t ∈ Ico (0 : ℝ) (1 / 10) := by
      refine ⟨div_nonneg (by linarith [hρm.2]) hr1.le, ?_⟩
      rw [htdef, div_lt_iff₀ hr1]
      linarith [hρm.1]
    have hpoint : C₁.point t (bottom b φ) = Y.cap b (a, side b * (√(1 - a ^ 2) - u)) := by
      rw [hband b φ hφ' t ⟨ht.1, by linarith [ht.2]⟩,
        (B b).angle_shallow t (by linarith [ht.2]) φ,
        (B b).radius_band t ⟨ht.1, by linarith [ht.2]⟩,
        show 1 - t * (1 - r φ) = ρ by rw [htdef, div_mul_cancel₀ _ hr1.ne', sub_sub_cancel], he]
    rw [← hpoint, C₁.depth_point ht.1 (by linarith [ht.2]), C₁.proj_point]
    refine ⟨by linarith [ht.2], ?_⟩
    rw [hband b φ hφ' 0 (left_mem_Icc.2 (by norm_num)), (B b).angle_zero, (B b).radius_zero,
      hD3 b _ (by rw [flatCoord_flatPt (capPolar_mem_disc b φ ⟨zero_le_one, le_rfl⟩),
        capPolar_sq, one_pow]), flatCoord_flatPt (capPolar_mem_disc b φ ⟨zero_le_one, le_rfl⟩)]
    rw [capPolar, hcos, hsin, one_mul, one_mul]
  · -- the other lines
    by_cases hm' : ∃ i, ∃ φ ∈ Icc (-(3 * δ)) (π + 3 * δ), bottom i φ = m
    · obtain ⟨i, φ, hφ, rfl⟩ := hm'
      have hφo : φ ∈ Icc (-(π / 2)) (-δ / 4) ∪ Icc (π + δ / 4) (3 * π / 2) := by
        rcases not_and_or.1 (fun h => hm i φ h rfl : φ ∉ Icc (-δ / 4) (π + δ / 4)) with h | h
        · exact Or.inl ⟨by linarith [hφ.1, hδ.2], (not_le.1 h).le⟩
        · exact Or.inr ⟨(not_le.1 h).le, by linarith [hφ.2, hδ.2]⟩
      have hlow := (B i).outside t ht φ hφo
      rw [hpt i φ hφ t ht, hD1 i _ (Or.inr (by linarith [hδ.1]))] at he
      set x := (B i).move (flatPt (capPolar i (1 - κ * t) φ)) with hx
      have hxm : flatCoord x ∈ discCap ε i := by
        refine ⟨flatCoord_mem x, ?_⟩
        by_contra h
        have h' : side i * (flatCoord x).2 ≤ -δ := by linarith [not_lt.1 h, hδ.1]
        have hfl := (B i).fixed x h'
        have hinj := (B i).move.injective hfl
        have hmem := capPolar_mem_discCap hf.width.1 i (p := (κ * t, φ))
          ⟨⟨mul_nonneg hκ.1.le ht.1, by linarith [(hρ t ht).1]⟩,
            by linarith [hφ.1, hδ.1], by linarith [hφ.2, hδ.1]⟩
        rw [hinj, flatCoord_flatPt hmem.1] at h
        exact h hmem.2
      obtain ⟨rfl, rfl⟩ := Y.cap_injective i b _ _ hxm hp he
      exact hlow
    · push Not at hm'
      have hoff := hout m hm' t ht
      have hfix : C₁.point t m = c.point t m := hΦoff _ hoff
      rw [hfix] at he
      by_contra h
      exact hoff b ⟨p, ⟨hp.1, by linarith [not_le.1 h, hδ.1]⟩, he.symm⟩
  · -- away from `K`
    show Φ (c.map q) ∉ K
    by_cases h : ∃ b, c.map q ∈ Y.capRegion δ b
    · obtain ⟨b, hb⟩ := h
      rw [Y.capRegion_eq_image] at hb
      obtain ⟨x, hx, hxe⟩ := hb
      have hmem : flatCoord x ∈ discCap ε b := flatCoord_mem_discCap (by linarith [hδ.1]) b hx
      have hFx : -δ ≤ side b * (flatCoord (F b x)).2 := by
        by_contra h
        have hfl : F b x = x := (F b).injective (hF b _ (not_le.1 h).le)
        rw [hfl] at h
        exact h hx
      rw [← hxe, Function.comp_apply, hΦcap b x hmem]
      exact hKc b _ (flatCoord_mem_discCap (by linarith [hδ.1]) b hFx) (by linarith [hδ.1])
    · push Not at h
      rw [hΦoff _ h]
      exact hcK q hq

end IntervalCut

end DefectTQFT.FRS

end
