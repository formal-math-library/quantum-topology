/-
The collar of the uncut sheet has the lines of the straight picture.
-/
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.Band.StripPicture

/-!
# The collar across a cut interval

The collar of the uncut sheet which follows a bent one has near the interval just the polar lines
of its ends.  Down to a depth below `5` their radius is at most `1/4`, whatever the radius of the
band, and a thin strip around the interval misses the insertions.

## Main results

* `DefectTQFT.FRS.IntervalCut.CapCollar.exists_chordCollar`: the collar.
* `DefectTQFT.FRS.IsIntervalCollar.exists_strip_bdryPt_ne`: the strip.
-/

open CategoryTheory MonoidalCategory Set Filter
open MonotoneInterpolation (switch switch_of_ge switch_le_one contDiff_switch)
open scoped Manifold ContDiff Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

/-- A depth below `5` down to which every line of the band comes within `1/4`. -/
theorem BandProfile.exists_depth :
    ∃ a ∈ Ico (4 : ℝ) 5, ∀ L ∈ Ioo (4 / 25 : ℝ) 1, radiusAt L a ≤ 1 / 4 := by
  have hev : ∀ᶠ t in 𝓝[<] (5 : ℝ), 19 / 20 < switch 1 5 t := by
    refine nhdsWithin_le_nhds ((contDiff_switch 1 5).continuous.continuousAt.preimage_mem_nhds
      (Ioi_mem_nhds ?_))
    rw [switch_of_ge (by norm_num) le_rfl]
    norm_num
  obtain ⟨a, ha, h4⟩ := (hev.and (Ioo_mem_nhdsLT (show (4 : ℝ) < 5 by norm_num))).exists
  refine ⟨a, ⟨h4.1.le, h4.2⟩, fun L hL => ?_⟩
  have hm : 0 < L - 4 / 25 := sub_pos.2 hL.1
  have hx : 0 ≤ (a - 1) * ((1 - L) / (L - 4 / 25)) :=
    mul_nonneg (by linarith [h4.1]) (div_nonneg (by linarith [hL.2]) hm.le)
  have hd : decay ((a - 1) * ((1 - L) / (L - 4 / 25))) ≤ 1 := by
    have hanti : StrictAnti decay := strictAnti_of_deriv_neg fun x => by
      obtain ⟨e, he, hd⟩ := exists_hasDerivAt_decay x
      rwa [hd.deriv]
    have h0 := hanti.antitone hx
    rwa [decay_of_nonpos le_rfl, sub_zero] at h0
  have h1 : (L - 4 / 25) * decay ((a - 1) * ((1 - L) / (L - 4 / 25))) ≤ 21 / 25 :=
    (mul_le_of_le_one_right hm.le hd).trans (by linarith [hL.2])
  have h2 : 0 ≤ 1 - 24 / 25 * switch 1 5 a := by linarith [switch_le_one 1 5 a]
  rw [radiusAt]
  nlinarith

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  {A : C} [MonObj A] {X : WorldSheet k A} {f : ℝ × ℝ → X.carrier} {ε : ℝ} {M N : Mod C A}

open BandProfile (radiusAt lt_radiusAt)

/-- A thin strip around the interval misses the insertions on the boundary. -/
theorem IsIntervalCollar.exists_strip_bdryPt_ne (hf : IsIntervalCollar X f ε M N) :
    ∃ η > (0 : ℝ), ∀ β, ∀ z ∈ unitDisc, |z.2| ≤ η → X.bdryPt β ≠ f z := by
  set S : Set (ℝ × ℝ) := {p ∈ discStrip ε | f p ∈ range X.bdryPt} with hS
  have hfin : S.Finite := Finite.of_finite_image
    ((finite_range X.bdryPt).subset (image_subset_iff.2 fun p hp => hp.2))
    (hf.injOn.mono fun p hp => hp.1)
  have hpos : ∀ p ∈ S, 0 < |p.2| := fun p ⟨hp, β, hβ⟩ => abs_pos.2 fun h =>
    hf.bdry_notMem β (hβ ▸ mem_image_of_mem f ⟨hp.1, h⟩)
  have hev : ∀ᶠ η in 𝓝[>] (0 : ℝ), η < ε ∧ ∀ p ∈ S, η < |p.2| :=
    nhdsWithin_le_nhds <| Eventually.and (Iio_mem_nhds hf.width.1) ((eventually_all_finite hfin).2
      fun p hp => Iio_mem_nhds (hpos p hp))
  obtain ⟨η, ⟨hηε, hη⟩, hη0⟩ := (hev.and self_mem_nhdsWithin).exists
  exact ⟨η, hη0, fun β z hz hz2 he =>
    (hη z ⟨⟨hz, hz2.trans_lt hηε⟩, β, he⟩).not_ge hz2⟩

/-- A collar with the polar lines near the ends up to the angle `δ/4`, and no others in the strip
of half width `δ/64`, is one of the straight picture at every smaller angle. -/
theorem isChordCollar_of_lines {c : BoundaryCollar X.carrier} {r : ℝ → ℝ} {a δ : ℝ}
    (hr : IsLineRadius r) (hδ : δ ∈ Ioo 0 ε) (hf : IsIntervalCollar X f ε M N)
    (ha : a ∈ Ico (4 : ℝ) 5) (hdepth : ∀ φ, radiusAt (r φ) a ≤ 1 / 4)
    {bottom : Bool → ℝ → c.base.carrier}
    (hlines : ∀ right, ∀ t ∈ Icc (0 : ℝ) a, ∀ φ ∈ Icc (-δ / 4) (δ / 4),
      c.point t (bottom right φ) = f (endPolar right (radiusAt (r φ) t) φ))
    (honly : ∀ t ∈ Icc (0 : ℝ) a, ∀ m, ∀ z ∈ unitDisc, |z.2| ≤ δ / 64 → c.point t m = f z →
      ∃ right, ∃ φ ∈ Icc (-δ / 4) (δ / 4), m = bottom right φ)
    {φ₁ : ℝ} (hφ₁ : φ₁ ∈ Ioc 0 (δ / 8)) : IsChordCollar f c r a φ₁ := by
  refine ⟨⟨ha, hdepth⟩, bottom, fun right t ht φ hφ => hlines right t ht φ
    ⟨by linarith [hφ.1, hφ₁.2, hδ.1], by linarith [hφ.2, hφ₁.2, hδ.1]⟩,
    fun t ht m z hz hz2 he => ?_⟩
  obtain ⟨s, φ, hφ, rfl⟩ := honly t ht m z hz (by linarith [hφ₁.2]) he
  refine ⟨s, φ, ?_, rfl⟩
  have hφa : |φ| ≤ δ / 4 := abs_le.2 ⟨by linarith [hφ.1], hφ.2⟩
  have hR : radiusAt (r φ) t ∈ Icc (4 / 25 : ℝ) 1 := IsChordCollar.radiusAt_mem hr ht.1 φ
  have hR' : radiusAt (r φ) t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hR.1], hR.2⟩
  have hze : z = endPolar s (radiusAt (r φ) t) φ := hf.injOn
    ⟨hz, hz2.trans_lt (by linarith [hφ₁.1, hφ₁.2, hδ.1, hδ.2])⟩
    ⟨endPolar_mem_disc s φ hR', (abs_endPolar_snd_le s φ hR').trans_lt
      (by linarith [hδ.1, hδ.2])⟩
    (he.symm.trans (hlines s t ht φ hφ))
  have hz2' : radiusAt (r φ) t * |Real.sin φ| ≤ φ₁ / 8 := by
    rw [hze] at hz2
    refine le_trans (le_of_eq ?_) hz2
    show _ = |_ * Real.sin φ|
    rw [abs_mul, abs_of_nonneg hR'.1]
  have hsin : 63 / 64 * |φ| ≤ |Real.sin φ| := by
    have h1 : |φ| ≤ 1 / 4 := hφa.trans (by linarith [hδ.2, hf.width.2])
    rcases eq_or_lt_of_le (abs_nonneg φ) with h | h
    · rw [← h, mul_zero]
      exact abs_nonneg _
    have h2 := Real.sin_gt_sub_cube h
    have h3 : |φ| ^ 2 ≤ (1 / 4) ^ 2 := pow_le_pow_left₀ h.le h1 2
    have h4 : Real.sin |φ| ≤ |Real.sin φ| := by
      rcases abs_choice φ with e | e <;> rw [e]
      · exact le_abs_self _
      · rw [Real.sin_neg]
        exact neg_le_abs _
    nlinarith
  have hprod : 4 / 25 * (63 / 64 * |φ|) ≤ φ₁ / 8 :=
    (mul_le_mul hR.1 hsin (by positivity) hR'.1).trans hz2'
  obtain ⟨h1, h2⟩ := abs_le.1 (show |φ| ≤ φ₁ by linarith [hφ₁.1])
  exact ⟨h1, h2⟩

/-- **The collar of the uncut sheet is one of the straight picture**, for a depth below `5` and
every small half width of the strip. -/
theorem IntervalCut.CapCollar.exists_chordCollar {U U' : C} {ψ : boundaryFields k M N U}
    {ψ' : boundaryFields k N M U'} {Y : IntervalCut X f ε M N U U' ψ ψ'} {r : ℝ → ℝ} {δ κ : ℝ}
    (K : Y.CapCollar r δ κ) (hr : IsLineRadius r) (hδ : δ ∈ Ioo 0 ε)
    (hf : IsIntervalCollar X f ε M N) (P : SheetPatch Y.sheet X)
    (hsrc : P.toPart.source = (⋃ b, Y.capRegion 0 b)ᶜ)
    (hP : ∀ x ∉ f '' chord, P.toPart (Y.rest x) = x) :
    ∃ (c : BoundaryCollar X.carrier) (a : ℝ), P.Follows K.collar c ∧ ∃ φ₀ ∈ Ioo 0 ε,
      ∀ φ₁ ∈ Ioc 0 φ₀, IsChordCollar f c r a φ₁ ∧
        ∀ β, ∀ z ∈ unitDisc, |z.2| ≤ φ₁ / 8 → X.bdryPt β ≠ f z := by
  obtain ⟨a, ha, hdepth⟩ := BandProfile.exists_depth
  obtain ⟨c, hF, bottom, hlines, honly⟩ := K.exists_uncutCollar hr hδ hf ha P hsrc hP
  obtain ⟨η, hη, hne⟩ := hf.exists_strip_bdryPt_ne
  refine ⟨c, a, hF, min (δ / 8) η, ⟨lt_min (by linarith [hδ.1]) hη,
    (min_le_left _ _).trans_lt (by linarith [hδ.1, hδ.2])⟩, fun φ₁ hφ₁ => ⟨?_, ?_⟩⟩
  · exact isChordCollar_of_lines hr hδ hf ha
      (fun φ => hdepth _ (IsChordCollar.radius_mem hr φ)) hlines honly
      ⟨hφ₁.1, hφ₁.2.trans (min_le_left _ _)⟩
  · exact fun β z hz hz2 => hne β z hz
      (hz2.trans (by linarith [hφ₁.1, hφ₁.2, min_le_right (δ / 8) η]))

end DefectTQFT.FRS

end
