/-
The stagger of the screens about the crossings of the layers.
-/
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.Motions.CrossingGerm
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.LayerFigure.BandSquash
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.LayerFigure.FrontMotion

/-!
# The stagger about the crossings

About the centre of each crossing, in the time of the screen, the time is lowered by a multiple of
the place across, so that the screen of a crossing becomes that of its pole.  This is a motion
that changes the time alone and keeps the side of the viewer at the middle depths.

## Main definitions

* `FurtherProofs.Orbifold.staggerSlope`: the multiple at a crossing.

## Main results

* `FurtherProofs.Orbifold.abs_rayPlace_sub_half_lt`: the centres are near the middle across.
* `FurtherProofs.Orbifold.eventually_exists_staggerMotion`: the motion.
-/

open Set Filter Function Topology RibbonGraphB DefectTQFT
open FieldTheoryResults.Orbifold
open DefectTQFT.SurgeryHQFT.OpenBook.Model (mid peak one_lt_peak)
open DefectTQFT.SurgeryHQFT.OpenBook.Coordinates (straightScale straightScale_pos)
open scoped ContDiff

noncomputable section

namespace FurtherProofs.Orbifold

variable {g : ℕ}

/-- The place of the strand of a triangle is near the middle across. -/
theorem abs_rayPlace_sub_half_lt (x : RegionIndex g) :
    |rayPlace (.inl x) - 1 / 2| < 1 / 4 := by
  have hg : (0 : ℝ) ≤ g := g.cast_nonneg
  obtain ⟨hv, -⟩ := layerMiddle_bound x
  have h0 : layerRay x 0 = layerMiddle x := by simp [layerRay]
  have hw := abs_sweepWeight_le (g + 2) (layerRay x 0)
  have hσ : |outward (regionAbove x) / 210| = 1 / 210 := by
    rw [abs_div, show |outward (regionAbove x)| = 1 by cases regionAbove x <;> simp [outward],
      abs_of_pos (show (0 : ℝ) < 210 by norm_num)]
  have hbd : |layerTilted x 0 - mid (g + 2)| ≤ ((g : ℝ) + 2) / 2 + 5 / 210 := by
    have e : layerTilted x 0 - mid (g + 2) = (layerMiddle x - mid (g + 2)) +
        outward (regionAbove x) / 210 * sweepWeight (g + 2) (layerRay x 0) := by
      rw [layerTilted, h0]
      ring
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add hv ?_)
    rw [abs_mul, hσ]
    linarith [mul_le_mul_of_nonneg_left hw (show (0 : ℝ) ≤ 1 / 210 by norm_num)]
  have hs : straightScale (g + 2) * (((g : ℝ) + 2) / 2 + 5 / 210) < 1 / 8 := by
    rw [straightScale, one_div_mul_eq_div, div_lt_iff₀ (by linarith [one_lt_peak (g + 2)])]
    simp only [peak]
    push_cast
    linarith
  rw [rayPlace_eq_tilted, fanHeight, add_sub_cancel_right, abs_mul, abs_mul,
    abs_of_pos (straightScale_pos (g + 2)), abs_of_pos (show (0 : ℝ) < 4 / 3 by norm_num)]
  have := mul_le_mul_of_nonneg_left hbd (straightScale_pos (g + 2)).le
  linarith

/-- The multiple of the place across by which the time is lowered at a crossing. -/
def staggerSlope (x : RegionIndex g) (K : ℝ) : ℝ :=
  outward x.isLeft * K / raySlope x

/-- **The screen with the stagger of the pole is the pole screen.** -/
theorem staggerSlope_mul (x : RegionIndex g) (K P : ℝ) :
    staggerSlope x K * (raySlope x * P) = outward x.isLeft * K * P := by
  have h : raySlope x ≠ 0 := fun h => by simpa [h] using (raySlope_pos x).1
  rw [staggerSlope]
  field_simp

/-- **The stagger about the crossings of a region**: within three widths `w` of a centre, at the
middle depths and near the time zero, it lowers the time by the slope times the place from the
centre; it rests four widths away and far in time. -/
theorem eventually_exists_staggerMotion (g : ℕ) (K : ℝ) :
    ∀ᶠ w in 𝓝[>] (0 : ℝ), ∃ (G : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (S : Set (ℝ × ℝ × ℝ)),
      ContDiff ℝ ∞ (fun z : ℝ × ℝ × ℝ × ℝ => G z.1 z.2) ∧ IsCompact S ∧
      S ⊆ Ioo 0 1 ×ˢ Ioo 0 1 ×ˢ Icc (-(1 / 25)) (1 / 25) ∧
      (∀ y, G 0 y = y) ∧ (∀ t, ∀ y ∉ S, G t y = y) ∧ (∀ t, Injective (G t)) ∧
      (∀ t y, 0 < det3 (fderiv ℝ (G t) y (1, 0, 0)) (fderiv ℝ (G t) y (0, 1, 0))
        (fderiv ℝ (G t) y (0, 0, 1))) ∧
      (∀ t y, (G t y).1 = y.1 ∧ (G t y).2.1 = y.2.1 ∧
        (|y.1 - 1 / 2| < 1 / 4 → KeepsViewer (fderiv ℝ (G t) y))) ∧
      (∀ t (y : ℝ × ℝ × ℝ), (∀ x : RegionIndex g, 4 * w ≤ |y.2.1 - rayPlace (.inl x)|) ∨
        1 / 25 ≤ |y.2.2| → G t y = y) ∧
      (∀ t (y : ℝ × ℝ × ℝ), (∃ x : RegionIndex g, y.2.1 = rayPlace (.inl x)) → G t y = y) ∧
      ∀ (x : RegionIndex g) (y : ℝ × ℝ × ℝ), |y.1 - 1 / 2| ≤ 1 / 4 →
        |y.2.1 - rayPlace (.inl x)| ≤ 3 * w → |y.2.2| ≤ 1 / 48 →
          G 1 y = (y.1, y.2.1, y.2.2 - staggerSlope x K * (y.2.1 - rayPlace (.inl x))) := by
  classical
  set c : RegionIndex g → ℝ := fun x => rayPlace (.inl x)
  set k : RegionIndex g → ℝ := fun x => staggerSlope x K
  set χd := bandWeight (1 / 8 : ℝ) (1 / 4) (3 / 4) (7 / 8)
  set χv := bandWeight (-(1 / 25) : ℝ) (-(1 / 48)) (1 / 48) (1 / 25)
  obtain ⟨B, hB⟩ : ∃ B, ∀ v, |deriv χv v| ≤ B :=
    ((HasCompactSupport.intro (isCompact_Icc (a := (-(1 / 25) : ℝ)) (b := 1 / 25)) fun v hv =>
      bandWeight_eq_zero (by norm_num) (by norm_num) fun h => hv (Ioo_subset_Icc_self h)
      ).deriv).exists_bound_of_continuous ((contDiff_bandWeight ..).continuous_deriv (by simp))
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  set M := ∑ x : RegionIndex g, |k x|
  have hsep : ∀ᶠ w in 𝓝[>] (0 : ℝ), 4 * w * M * B < 1 ∧ 4 * w < 1 / 4 ∧
      ∀ x x', x ≠ x' → 7 * w < |c x - c x'| := by
    have hlim : ∀ a b : ℝ, 0 < b → ∀ᶠ w in 𝓝[>] (0 : ℝ), a * w < b := fun a b hb =>
      ((continuous_const.mul continuous_id).continuousAt.eventually
        (eventually_lt_nhds (by simpa using hb))).filter_mono nhdsWithin_le_nhds
    refine ((hlim (4 * M * B) 1 one_pos).mono fun w h => by linarith).and
      ((hlim 4 _ (by norm_num)).and (eventually_all.2 fun x => eventually_all.2 fun x' => ?_))
    rcases eq_or_ne x x' with rfl | h
    · simp
    exact (hlim 7 _ (abs_pos.2 (sub_ne_zero.2 fun e =>
      h (Sum.inl_injective (rayPlace_injective e))))).mono fun w hw _ => hw
  filter_upwards [hsep, self_mem_nhdsWithin] with w ⟨hMB, hw4, hfar⟩ (hw : 0 < w)
  set χu : RegionIndex g → ℝ → ℝ := fun x =>
    bandWeight (c x - 4 * w) (c x - 3 * w) (c x + 3 * w) (c x + 4 * w)
  set lam : ℝ → ℝ := Real.smoothTransition
  set U : ℝ → ℝ := fun u => ∑ x, k x * (u - c x) * χu x u
  set f : ℝ → ℝ × ℝ × ℝ → ℝ :=
    fun t y => y.2.2 - lam t * (χd y.1 * U y.2.1) * χv y.2.2 with hf
  have hUs : ContDiff ℝ ∞ U := ContDiff.sum fun x _ =>
    (contDiff_const.mul (contDiff_id.sub contDiff_const)).mul (contDiff_bandWeight ..)
  have hfs : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ × ℝ => f z.1 z.2 :=
    (contDiff_snd.comp (contDiff_snd.comp contDiff_snd)).sub
      (((Real.smoothTransition.contDiff.comp contDiff_fst).mul
        (((contDiff_bandWeight ..).comp (contDiff_fst.comp contDiff_snd)).mul
          (hUs.comp (contDiff_fst.comp (contDiff_snd.comp contDiff_snd))))).mul
        ((contDiff_bandWeight ..).comp (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))))
  have hU : ∀ u, |U u| ≤ 4 * w * M := fun u => by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (bandWeight_mem _).1]
    by_cases h : u ∈ Ioo (c x - 4 * w) (c x + 4 * w)
    · rw [mul_comm (4 * w)]
      exact (mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        (bandWeight_mem _).2).trans (mul_le_mul_of_nonneg_left
          (abs_le.2 ⟨by linarith [h.1], by linarith [h.2]⟩) (abs_nonneg _))
    · rw [bandWeight_eq_zero (by linarith) (by linarith) h, mul_zero]
      positivity
  have hd : ∀ t d u v, ∃ D, 0 < D ∧ HasDerivAt (fun s => f t (d, u, s)) D v := fun t d u v => by
    refine ⟨1 - lam t * (χd d * U u) * deriv χv v, ?_, (hasDerivAt_id v).sub
      (((show HasDerivAt χv (deriv χv v) v from
        ((contDiff_bandWeight ..).differentiable (by simp) v).hasDerivAt)).const_mul
          (lam t * (χd d * U u)))⟩
    have h : |lam t * (χd d * U u) * deriv χv v| ≤ 4 * w * M * B := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg t),
        abs_of_nonneg (bandWeight_mem d).1]
      refine mul_le_mul ?_ (hB v) (abs_nonneg _) ((abs_nonneg (U u)).trans (hU u))
      exact (mul_le_of_le_one_left (mul_nonneg (bandWeight_mem _).1 (abs_nonneg _))
        (Real.smoothTransition.le_one _)).trans
          ((mul_le_of_le_one_left (abs_nonneg _) (bandWeight_mem _).2).trans (hU u))
    linarith [(abs_le.1 h).2]
  have hdf : ∀ t, Differentiable ℝ (f t) := fun t =>
    (hfs.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
  set G : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun t y => (y.1, y.2.1, f t y) with hG
  set S : Set (ℝ × ℝ × ℝ) := Icc (1 / 8) (7 / 8) ×ˢ
    (⋃ x, Icc (c x - 4 * w) (c x + 4 * w)) ×ˢ Icc (-(1 / 25)) (1 / 25)
  have hrest : ∀ t (y : ℝ × ℝ × ℝ), y.1 ∉ Ioo (1 / 8 : ℝ) (7 / 8) ∨
      (∀ x, y.2.1 ∉ Ioo (c x - 4 * w) (c x + 4 * w)) ∨ y.2.2 ∉ Ioo (-(1 / 25) : ℝ) (1 / 25) →
      G t y = y := fun t y hy => by
    have h : χd y.1 * U y.2.1 * χv y.2.2 = 0 := by
      rcases hy with h | h | h
      · rw [show χd y.1 = 0 from bandWeight_eq_zero (by norm_num) (by norm_num) h, zero_mul,
          zero_mul]
      · rw [show U y.2.1 = 0 from Finset.sum_eq_zero fun x _ => by
          rw [show χu x y.2.1 = 0 from bandWeight_eq_zero (by linarith) (by linarith) (h x),
            mul_zero], mul_zero, zero_mul]
      · rw [show χv y.2.2 = 0 from bandWeight_eq_zero (by norm_num) (by norm_num) h, mul_zero]
    simp only [hG, hf, mul_assoc]
    rw [← mul_assoc (χd y.1), h, mul_zero, sub_zero]
  have hGv : ∀ t y v, fderiv ℝ (G t) y v = (v.1, v.2.1, fderiv ℝ (f t) y v) := fun t y v => by
    rw [(hasFDerivAt_fst.prodMk ((hasFDerivAt_fst.comp y hasFDerivAt_snd).prodMk
      (hdf t y).hasFDerivAt)).fderiv (f := G t)]
    rfl
  have hup : ∀ t y, 0 < fderiv ℝ (f t) y (0, 0, 1) := fun t y => by
    obtain ⟨D, hD, h⟩ := hd t y.1 y.2.1 y.2.2
    have h' : HasDerivAt (fun s => f t (y.1, y.2.1, s)) (fderiv ℝ (f t) y (0, 0, 1)) y.2.2 :=
      HasFDerivAt.comp_hasDerivAt (l := f t) (f := fun s => (y.1, y.2.1, s)) y.2.2
        (hdf t y).hasFDerivAt ((hasDerivAt_const _ y.1).prodMk
          ((hasDerivAt_const _ y.2.1).prodMk (hasDerivAt_id' _)))
    exact h'.unique h ▸ hD
  refine ⟨G, S, contDiff_snd.fst.prodMk ((contDiff_snd.snd.fst).prodMk hfs),
    isCompact_Icc.prod ((isCompact_iUnion fun x => isCompact_Icc).prod isCompact_Icc), ?_,
    fun y => by simp [hG, hf, lam], fun t y hy => hrest t y ?_, fun t y y' h => ?_,
    fun t y => ?_, fun t y => ⟨rfl, rfl, fun hy => ?_⟩, fun t y hy => hrest t y ?_,
    fun t y ⟨x, hy⟩ => ?_, fun x y hy hu hv => ?_⟩
  · rintro ⟨d, u, v⟩ ⟨⟨h₁, h₂⟩, hu, hv⟩
    obtain ⟨x, hx₁, hx₂⟩ := mem_iUnion.1 hu
    obtain ⟨c₁, c₂⟩ := abs_lt.1 (abs_rayPlace_sub_half_lt x)
    exact ⟨⟨lt_of_lt_of_le (by norm_num) h₁, h₂.trans_lt (by norm_num)⟩,
      ⟨lt_of_lt_of_le (by simp only [c]; linarith) hx₁,
        hx₂.trans_lt (by simp only [c]; linarith)⟩, hv⟩
  · by_contra h
    push Not at h
    obtain ⟨h₁, ⟨x, h₂⟩, h₃⟩ := h
    exact hy ⟨Ioo_subset_Icc_self h₁, mem_iUnion.2 ⟨x, Ioo_subset_Icc_self h₂⟩,
      Ioo_subset_Icc_self h₃⟩
  · obtain ⟨y₁, y₂, y₃⟩ := y
    obtain ⟨y₁', y₂', y₃'⟩ := y'
    simp only [hG, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, h⟩ := h
    exact Prod.ext rfl (Prod.ext rfl ((strictMono_of_deriv_pos fun s => by
      obtain ⟨D, hD, hd'⟩ := hd t y₁ y₂ s
      rw [hd'.deriv]
      exact hD).injective h))
  · simpa [det3, hGv] using hup t y
  · refine ⟨?_, by simp [hGv], (injective_iff_map_eq_zero _).2 fun v hv => ?_⟩
    · have hz : fderiv ℝ (f t) y (1, 0, 0) = 0 := by
        have hc : χd =ᶠ[𝓝 y.1] fun _ => 1 := by
          obtain ⟨a₁, a₂⟩ := abs_lt.1 hy
          filter_upwards [Ioo_mem_nhds (show (1 / 4 : ℝ) < y.1 by linarith)
            (show y.1 < 3 / 4 by linarith)] with d hd'
          exact bandWeight_eq_one (by norm_num) (by norm_num) (Ioo_subset_Icc_self hd')
        have h0 : HasDerivAt (fun d => f t (d, y.2.1, y.2.2)) 0 y.1 := by
          refine (hasDerivAt_const y.1 (f t y)).congr_of_eventuallyEq ?_
          filter_upwards [hc] with d hd'
          simp [hf, hd', hc.self_of_nhds]
        exact (HasFDerivAt.comp_hasDerivAt (l := f t) (f := fun d => (d, y.2.1, y.2.2)) y.1
          (hdf t y).hasFDerivAt ((hasDerivAt_id' _).prodMk ((hasDerivAt_const _ y.2.1).prodMk
            (hasDerivAt_const _ y.2.2)))).unique h0
      simp [hGv, hz]
    · rw [hGv, Prod.mk_eq_zero, Prod.mk_eq_zero] at hv
      obtain ⟨h₁, h₂, h₃⟩ := hv
      rw [show v = v.2.2 • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) from
        Prod.ext (by simp [h₁]) (Prod.ext (by simp [h₂]) (by simp)), map_smul, smul_eq_mul] at h₃
      exact Prod.ext h₁ (Prod.ext h₂ ((mul_eq_zero.1 h₃).resolve_right (hup t y).ne'))
  · rcases hy with h | h
    · exact .inr (.inl fun x hx => (h x).not_gt
        (abs_lt.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩))
    · exact .inr (.inr fun hv => h.not_gt (abs_lt.2 hv))
  · have hU0 : U y.2.1 = 0 := Finset.sum_eq_zero fun x' _ => by
      rcases eq_or_ne x' x with rfl | hne
      · simp [c, hy]
      · rw [show χu x' y.2.1 = 0 from bandWeight_eq_zero (by linarith) (by linarith) fun h => ?_,
          mul_zero]
        have h₇ := hfar x x' (Ne.symm hne)
        obtain ⟨h₁, h₂⟩ := h
        rw [hy] at h₁ h₂
        rcases abs_cases (c x - c x') with ⟨e, -⟩ | ⟨e, -⟩ <;> simp only [c] at * <;> linarith
    simp only [hG, hf, hU0, mul_zero, zero_mul, sub_zero]
  · obtain ⟨a₁, a₂⟩ := abs_le.1 hy
    obtain ⟨b₁, b₂⟩ := abs_le.1 hu
    have hU' : U y.2.1 = k x * (y.2.1 - c x) := by
      refine (Finset.sum_eq_single x (fun x' _ hne => ?_) (by simp)).trans ?_
      · rw [show χu x' y.2.1 = 0 from bandWeight_eq_zero (by linarith) (by linarith) fun h => ?_,
          mul_zero]
        have := hfar x x' (Ne.symm hne)
        obtain ⟨h₁, h₂⟩ := h
        rcases abs_cases (c x - c x') with ⟨e, -⟩ | ⟨e, -⟩ <;> simp only [c] at * <;> linarith
      · rw [show χu x y.2.1 = 1 from bandWeight_eq_one (by linarith) (by linarith)
          ⟨by simp only [c]; linarith, by simp only [c]; linarith⟩, mul_one]
    simp only [hG, hf, hU', lam, Real.smoothTransition.one,
      show χd y.1 = 1 from bandWeight_eq_one (by norm_num) (by norm_num)
        ⟨by linarith, by linarith⟩,
      show χv y.2.2 = 1 from bandWeight_eq_one (by norm_num) (by norm_num) (abs_le.1 hv), one_mul,
      mul_one, c, k]

end FurtherProofs.Orbifold

end
