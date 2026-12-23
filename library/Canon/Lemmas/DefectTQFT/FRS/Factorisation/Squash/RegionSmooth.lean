/-
Continuity and smoothness of the squash of a cut region.
-/
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.Squash.Region
import Canon.Lemmas.Manifold.LocalDiffeomorphAt

/-!
# The squash of a cut region is smooth inside

The squash is continuous on the closed region, a local diffeomorphism inside and, along the
vertical lines into the hemispheres over the cuts, affine in the depth.

## Main results

* `DefectTQFT.FRS.IntervalCut.IsSquashData.continuousOn_squashRegion`: continuity.
* `DefectTQFT.FRS.IntervalCut.IsSquashData.isLocalDiffeomorphAt_squashRegion`: smoothness inside.
* `DefectTQFT.FRS.IntervalCut.IsSquashData.exists_depth`: the form on the vertical lines.
-/

open CategoryTheory MonoidalCategory MonObj Set Filter Function TopologicalSpace
open DefectTQFT.FlatDisc
open scoped Manifold ContDiff Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS.IntervalCut

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  {A : C} [MonObj A] {X : WorldSheet k A} {f : ℝ × ℝ → X.carrier} {r : ℝ} {M N : Mod C A}
  {U U' : C} {ψ : boundaryFields k M N U} {ψ' : boundaryFields k N M U'}
  (Y : IntervalCut X f r M N U U' ψ ψ')

/-- The inverse of the rest is smooth on open parts. -/
theorem eventually_restInv (hf : IsIntervalCollar X f r M N) {B : Set X.carrier} (hB : IsOpen B)
    (hsub : B ⊆ (f '' chord)ᶜ) {x : X.carrier} (hx : x ∈ B) :
    Y.rest '' B ∈ 𝓝 (Y.rest x) ∧ ContMDiffAt (𝓡∂ 2) (𝓡∂ 2) ∞ Y.restInv (Y.rest x) := by
  have : Nonempty X.carrier := ⟨f 0⟩
  have hl := Y.isLocalDiffeomorphAt_rest hf (hsub hx)
  have h1 := Manifold.OpenGluing.eventually_invFunOn_eq_localInverse (U := (⟨B, hB⟩ : Opens _))
    (Y.rest_injOn.mono hsub) hx hl
  refine ⟨h1.mono fun y hy => hy.1, hl.localInverse_contMDiffAt.congr_of_eventuallyEq ?_⟩
  filter_upwards [h1] with y hy
  obtain ⟨z, hz, rfl⟩ := hy.1
  rw [Y.restInv_rest (hsub hz), ← hy.2]
  exact ((Y.rest_injOn.mono hsub).leftInvOn_invFunOn hz).symm

namespace IsSquashData

variable {Y} {h : X.carrier → ℝ} {h' : Y.sheet.carrier → ℝ} {c : ℝ} {S : ℝ → ℝ}
  {κ : Carrier → ℝ} {κ' : Bool → Carrier → ℝ} {m : X.carrier → ℝ}
  (hd : Y.IsSquashData h h' c S κ κ' m)

include hd

/-- The part of the sheet off the band. -/
theorem band_compl :
    IsOpen (f '' closedBand c)ᶜ ∧ (f '' closedBand c)ᶜ ⊆ (f '' chord)ᶜ ∧
      ∀ x ∉ f '' closedBand c, ∀ p ∈ discStrip r, |p.2| < c → f p ≠ x := by
  refine ⟨(hd.collar.isClosed_band hd.lt_width).isOpen_compl, compl_subset_compl.2
    (image_mono fun p hp => ⟨hp.1, ?_⟩), fun x hx p hp hc he => hx ⟨p, ⟨hp.1, hc.le⟩, he⟩⟩
  rw [hp.2, abs_zero]
  exact hd.profile.width.1.le

/-- Every point of the region lies over a half-disc or over the rest off the band. -/
theorem exists_piece {w : Y.sheet.carrier × ℝ} (hw : w.2 ^ 2 ≤ h' w.1) :
    (∃ b, w.1 ∈ (Y.cap b ∘ flatCoord) '' heightPart (capHeights r b)) ∨
      w.1 ∈ Y.rest '' (f '' closedBand c)ᶜ := by
  rcases hd.exists_cases hw with ⟨b, q, hq, rfl⟩ | ⟨x, -, hs, hxw⟩
  · exact Or.inl ⟨b, ((hd.cap b).lensPoint_spec hq).1.1⟩
  · refine Or.inr ⟨x, fun ⟨p, hp, e⟩ => hs ⟨p, ⟨hp.1, hp.2.trans_lt hd.lt_width⟩, e⟩, hxw⟩

/-- Over the rest off the band. -/
theorem eqOn_rest : EqOn (Y.squashRegion S κ κ' m)
    (fun w => (Y.restInv w.1, w.2 * Real.sqrt (m (Y.restInv w.1))))
    ({w | w.2 ^ 2 ≤ h' w.1} ∩ Prod.fst ⁻¹' (Y.rest '' (f '' closedBand c)ᶜ)) := by
  rintro ⟨s, t⟩ ⟨ht, x, hx, rfl⟩
  obtain ⟨-, hsub, hband⟩ := hd.band_compl
  dsimp only
  rw [Y.restInv_rest (hsub hx), hd.squashRegion_rest (hsub hx) (hband x hx) ht]

/-- Over a half-disc. -/
theorem eqOn_cap (b : Bool) : EqOn (Y.squashRegion S κ κ' m)
    (fun w => lensPoint (f ∘ flatCoord) κ
      (ballSquash S b (lensCoord (Y.cap b ∘ flatCoord) (κ' b) (capHeights r b) w)))
    ({w | w.2 ^ 2 ≤ h' w.1} ∩
      Prod.fst ⁻¹' ((Y.cap b ∘ flatCoord) '' heightPart (capHeights r b))) := by
  rintro w ⟨ht, hw⟩
  obtain ⟨hq, hqw⟩ := (hd.cap b).lensCoord_spec (w := w) ⟨hw, ht⟩
  conv_lhs => rw [← hqw]
  exact hd.squashRegion_lensPoint b hq

/-- **The squash is continuous on the region.** -/
theorem continuousOn_squashRegion :
    ContinuousOn (Y.squashRegion S κ κ' m) {w | w.2 ^ 2 ≤ h' w.1} := by
  obtain ⟨hopen, hsub, -⟩ := hd.band_compl
  refine continuousOn_of_locally_continuousOn fun w hw => ?_
  rcases hd.exists_piece hw with ⟨b, hb⟩ | hb
  · refine ⟨_, (hd.cap b).isOpen_image.preimage continuous_fst, hb,
      ContinuousOn.congr ?_ (hd.eqOn_cap b)⟩
    have h1 : ContinuousOn (ballSquash S b) (ballPart (capHeights r b)) :=
      continuous_fst.continuousOn.prodMk ((continuous_fst.comp continuous_snd).continuousOn.prodMk
        ((hd.profile.continuousOn_squashHeight b).mono fun q hq => hq.1))
    refine (hd.strip.continuousOn_lensPoint.comp h1
      (fun q hq => (hd.ballSquash_mem b hq).1)).comp (fun v hv =>
        ((hd.cap b).contMDiffAt_lensCoord hv.2).continuousAt.continuousWithinAt)
      fun v hv => ((hd.cap b).lensCoord_spec ⟨hv.2, hv.1⟩).1
  · refine ⟨Prod.fst ⁻¹' (Y.rest '' (f '' closedBand c)ᶜ),
      (isOpen_iff_mem_nhds.2 ?_).preimage continuous_fst, hb,
      ContinuousOn.congr ?_ hd.eqOn_rest⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact (Y.eventually_restInv hd.collar hopen hsub hx).1
    · rintro v ⟨-, x, hx, hxv⟩
      have h1 : ContinuousAt Y.restInv v.1 :=
        hxv ▸ (Y.eventually_restInv hd.collar hopen hsub hx).2.continuousAt
      have h2 := ContinuousAt.comp (f := Prod.fst) (x := v) h1 continuousAt_fst
      have h3 : ContinuousAt m (Y.restInv v.1) := by
        rw [← hxv, Y.restInv_rest (hsub hx)]
        exact (hd.ratio_smooth.contMDiffAt
          (hd.collar.isClosed_interval.isOpen_compl.mem_nhds (hsub hx))).continuousAt
      exact (h2.prodMk (continuousAt_snd.mul (Real.continuous_sqrt.continuousAt.comp
        (ContinuousAt.comp (f := Y.restInv ∘ Prod.fst) (x := v) h3 h2)))).continuousWithinAt

/-- **Inside, the squash is a local diffeomorphism.** -/
theorem isLocalDiffeomorphAt_squashRegion {w : Y.sheet.carrier × ℝ} (hw : w.2 ^ 2 < h' w.1) :
    IsLocalDiffeomorphAt ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞
      (Y.squashRegion S κ κ' m) w := by
  obtain ⟨hopen, hsub, -⟩ := hd.band_compl
  have hreg : IsOpen {v : Y.sheet.carrier × ℝ | v.2 ^ 2 < h' v.1} :=
    isOpen_lt (by fun_prop) (hd.defining'.contMDiff.continuous.comp continuous_fst)
  rcases hd.exists_piece hw.le with ⟨b, hb⟩ | hb
  · obtain hq := (hd.cap b).lensCoord_mem_open (w := w) ⟨hb, hw⟩
    set q := lensCoord (Y.cap b ∘ flatCoord) (κ' b) (capHeights r b) w
    have hq' : ballSquash S b q ∈ openBallPart (stripHeights r) :=
      ⟨(hd.profile.sq_squashHeight_lt b hq.1).1, (hd.ballSquash_mem b ⟨hq.1.le, hq.2⟩).1.2⟩
    have hl := (((hd.cap b).isLocalDiffeomorphAt_lensCoord hd.defining'.contMDiff.continuous
      ⟨hb, hw⟩).comp 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ) (hd.profile.isLocalDiffeomorphAt_ballSquash b
        (show q.1 ^ 2 + q.2.1 ^ 2 < 1 by nlinarith [hq.1, sq_nonneg q.2.2]))).comp
      ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (X.carrier × ℝ) (hd.strip.isLocalDiffeomorphAt_lensPoint
        hd.defining.contMDiff.continuous hq')
    refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq hl ?_
    filter_upwards [hreg.mem_nhds hw, ((hd.cap b).isOpen_image.preimage continuous_fst).mem_nhds hb]
      with v hv hvb using (hd.eqOn_cap b ⟨hv.le, hvb⟩).symm
  · have hrest : IsOpen (Y.rest '' (f '' closedBand c)ᶜ) := isOpen_iff_mem_nhds.2 (by
      rintro _ ⟨x, hx, rfl⟩
      exact (Y.eventually_restInv hd.collar hopen hsub hx).1)
    have hchord := hd.collar.isClosed_interval.isOpen_compl
    have hsqrt : ∀ x ∈ (f '' closedBand c)ᶜ, ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞
        (Real.sqrt ∘ m) x := fun x hx =>
      (Real.contDiffAt_sqrt (hd.ratio x (hsub hx)).1.ne').contMDiffAt.comp x
        (hd.ratio_smooth.contMDiffAt (hchord.mem_nhds (hsub hx)))
    refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq (isLocalDiffeomorphAt_of_inverseOn
      (f := fun v => (Y.restInv v.1, v.2 * Real.sqrt (m (Y.restInv v.1))))
      (g := fun u => (Y.rest u.1, u.2 / Real.sqrt (m u.1)))
      ((hrest.preimage continuous_fst).inter hreg)
      (V := Prod.fst ⁻¹' (f '' closedBand c)ᶜ ∩ {u : X.carrier × ℝ | u.2 ^ 2 < h u.1})
      ((hopen.preimage continuous_fst).inter
        (isOpen_lt (by fun_prop) (hd.defining.contMDiff.continuous.comp continuous_fst)))
      ?_ ?_ ⟨hb, hw⟩) ?_
    · rintro ⟨s, t⟩ ⟨⟨x, hx, rfl⟩, ht⟩
      obtain ⟨hm, hmh⟩ := hd.ratio x (hsub hx)
      dsimp only
      rw [Y.restInv_rest (hsub hx)]
      refine ⟨⟨hx, ?_⟩, Prod.ext rfl (mul_div_cancel_right₀ _ (Real.sqrt_pos.2 hm).ne'), ?_⟩
      · show (t * Real.sqrt (m x)) ^ 2 < h x
        rw [mul_pow, Real.sq_sqrt hm.le, hmh, _root_.mul_comm (m x)]
        exact mul_lt_mul_of_pos_right ht hm
      · have h1 := (Y.eventually_restInv hd.collar hopen hsub hx).2.comp (Y.rest x, t)
          (contMDiffAt_fst (I := 𝓡∂ 2) (J := 𝓘(ℝ, ℝ)))
        have hinv : Y.restInv (Y.rest x) = x := Y.restInv_rest (hsub hx)
        exact h1.prodMk (contMDiffAt_snd.mul
          (ContMDiffAt.comp (g := Real.sqrt ∘ m) (Y.rest x, t)
            (show ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ (Real.sqrt ∘ m) (Y.restInv (Y.rest x)) from
              hinv.symm ▸ hsqrt x hx) h1))
    · rintro ⟨x, t⟩ ⟨hx, ht⟩
      obtain ⟨hm, hmh⟩ := hd.ratio x (hsub hx)
      dsimp only
      rw [Y.restInv_rest (hsub hx)]
      refine ⟨⟨mem_image_of_mem _ hx, ?_⟩,
        Prod.ext rfl (div_mul_cancel₀ _ (Real.sqrt_pos.2 hm).ne'), ?_⟩
      · show (t / Real.sqrt (m x)) ^ 2 < h' (Y.rest x)
        rw [div_pow, Real.sq_sqrt hm.le, div_lt_iff₀' hm, ← hmh]
        exact ht
      · exact ((Y.rest_smooth x (hsub hx)).1.comp (x, t)
          (contMDiffAt_fst (I := 𝓡∂ 2) (J := 𝓘(ℝ, ℝ)))).prodMk (contMDiffAt_snd.div₀
            (ContMDiffAt.comp (g := Real.sqrt ∘ m) (x, t) (hsqrt x hx)
              (contMDiffAt_fst (I := 𝓡∂ 2) (J := 𝓘(ℝ, ℝ))))
            (Real.sqrt_pos.2 hm).ne')
    · filter_upwards [hreg.mem_nhds hw, (hrest.preimage continuous_fst).mem_nhds hb]
        with v hv hvb using (hd.eqOn_rest ⟨hv.le, hvb⟩).symm

/-- Inside goes inside. -/
theorem sq_lt_squashRegion {w : Y.sheet.carrier × ℝ} (hw : w.2 ^ 2 < h' w.1) :
    (Y.squashRegion S κ κ' m w).2 ^ 2 < h (Y.squashRegion S κ κ' m w).1 := by
  rcases hd.exists_cases hw.le with ⟨b, q, hq, rfl⟩ | ⟨x, hx, hs, hxw⟩
  · have hlt : q.1 ^ 2 + q.2.1 ^ 2 + q.2.2 ^ 2 < 1 :=
      lt_of_le_of_ne hq.1 fun e => hw.ne (((hd.cap b).lensPoint_eq_iff hq).2 e)
    rw [hd.squashRegion_lensPoint b hq]
    exact (hd.strip.lensPoint_mem_open
      ⟨(hd.profile.sq_squashHeight_lt b hlt).1, (hd.ballSquash_mem b hq).1.2⟩).2
  · obtain ⟨s, t⟩ := w
    subst hxw
    rw [Y.squashRegion_of_notMem hx hs]
    obtain ⟨hm, hmh⟩ := hd.ratio x hx
    show (t * Real.sqrt (m x)) ^ 2 < h x
    rw [mul_pow, Real.sq_sqrt hm.le, hmh, _root_.mul_comm (m x)]
    exact mul_lt_mul_of_pos_right hw hm

/-- On the sphere beyond the middle the ball coordinates stay. -/
theorem squashRegion_sphere (b : Bool) {q : ℝ × ℝ × ℝ}
    (hs : q.1 ^ 2 + q.2.1 ^ 2 + q.2.2 ^ 2 = 1) (hr : -r < side b * q.2.2)
    (h0 : side b * q.2.2 ≤ 0) :
    Y.squashRegion S κ κ' m (lensPoint (Y.cap b ∘ flatCoord) (κ' b) q) =
      lensPoint (f ∘ flatCoord) κ q := by
  rw [hd.squashRegion_lensPoint b ⟨hs.le, hr⟩]
  refine congrArg _ (Prod.ext rfl (Prod.ext rfl ?_))
  show squashHeight S b q.1 q.2.1 q.2.2 = q.2.2
  have hR : chordRadius q.1 q.2.1 = -(side b * q.2.2) := by
    rw [chordRadius, show 1 - q.1 ^ 2 - q.2.1 ^ 2 = (-(side b * q.2.2)) ^ 2 by
      rcases side_eq b with e | e <;> rw [e] <;> linarith, Real.sqrt_sq (neg_nonneg.2 h0)]
  rcases h0.eq_or_lt with e | e
  · have hz : q.2.2 = 0 := by
      rcases side_eq b with e' | e' <;> rw [e'] at e <;> linarith
    rw [squashHeight, hR, e, hz]
    simp
  · rw [squashHeight, hR, div_neg, div_self e.ne, hd.profile.apply_neg_one]
    rcases side_eq b with e' | e' <;> rw [e'] <;> ring

/-- **Near the tops the squash is affine in the depth.** -/
theorem exists_depth : ∃ lam > (0 : ℝ), (∀ᶠ s in 𝓝 1, S s = lam * (s - 1)) ∧
    ∃ δ > (0 : ℝ), ∀ b : Bool, ∀ x y σ : ℝ,
    x ^ 2 + y ^ 2 ≤ 1 / 2 → σ ∈ Icc 0 δ →
      ((x, y, side b * (chordRadius x y - σ)) ∈ ballPart (capHeights r b) ∧
      Y.squashRegion S κ κ' m
          (lensPoint (Y.cap b ∘ flatCoord) (κ' b) (x, y, side b * (chordRadius x y - σ))) =
        lensPoint (f ∘ flatCoord) κ (x, y, -(side b * (lam * σ)))) := by
  obtain ⟨lam, hlam, haff⟩ := hd.profile.affine
  obtain ⟨rad, hrad, hradS⟩ := Metric.eventually_nhds_iff.1 haff
  refine ⟨lam, hlam, haff, min (rad / 4) (1 / 4), by positivity, fun b x y σ hxy hσ => ?_⟩
  have hR : 1 / 2 ≤ chordRadius x y := Real.le_sqrt_of_sq_le (by linarith)
  have hσ4 : σ ≤ 1 / 4 := hσ.2.trans (min_le_right _ _)
  have hση : σ ≤ rad / 4 := hσ.2.trans (min_le_left _ _)
  have hRpos : 0 < chordRadius x y := by linarith
  have hs : side b * side b = 1 := by rcases side_eq b with e | e <;> simp [e]
  have hmem : (x, y, side b * (chordRadius x y - σ)) ∈ ballPart (capHeights r b) := by
    refine ⟨?_, ?_⟩
    · show x ^ 2 + y ^ 2 + (side b * (chordRadius x y - σ)) ^ 2 ≤ 1
      rw [mul_pow, pow_two (side b), hs, _root_.one_mul]
      have h2 : chordRadius x y ^ 2 = 1 - x ^ 2 - y ^ 2 := Real.sq_sqrt (by linarith)
      nlinarith [hσ.1]
    · show -r < side b * (side b * (chordRadius x y - σ))
      rw [← _root_.mul_assoc, hs, _root_.one_mul]
      linarith [hd.collar.width.1]
  refine ⟨hmem, ?_⟩
  rw [hd.squashRegion_lensPoint b hmem]
  refine congrArg _ (Prod.ext rfl (Prod.ext rfl ?_))
  show squashHeight S b x y (side b * (chordRadius x y - σ)) = _
  rw [squashHeight, ← _root_.mul_assoc (side b) (side b), hs, _root_.one_mul, hradS ?_]
  · field_simp
    ring
  · rw [Real.dist_eq, sub_div, div_self hRpos.ne', sub_sub_cancel_left, abs_neg, abs_div,
      abs_of_pos hRpos, abs_of_nonneg hσ.1, div_lt_iff₀ hRpos]
    nlinarith

end IsSquashData

end DefectTQFT.FRS.IntervalCut

end
