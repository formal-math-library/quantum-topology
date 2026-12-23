import Canon.Lemmas.BordismPresentation.StringNet.Cells.Rim
import Canon.Lemmas.BordismPresentation.StringNet.Closed.LoopUniqueNodes
import Canon.Lemmas.BordismPresentation.StringNet.Closed.WindowPieces
import Canon.Lemmas.BordismPresentation.StringNet.Marked.CrossLoop

/-!
# Folded squares

The square with a notch in its top side that reaches below the centre, and a square round the
centre in which the notch and the part of the top side over it are a straight line below the
centre and a roof over it.

## Main definitions

* `BordismPresentation.StringNets.notchMap`: the square with the notch.
* `BordismPresentation.StringNets.pullMap`: the square round the centre.

## Main results

* `BordismPresentation.StringNets.isEmbeddedDisc_notch`,
  `BordismPresentation.StringNets.isEmbeddedDisc_pull`: they give discs.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Set Function
open _root_.BordismPresentation.StringNet
open scoped Manifold

universe s

/-- The plane folded along the vertical axis and along the line `y = K * |x|`. -/
noncomputable def foldMap (a b c d K : ℝ) (w : ℂ) : ℂ :=
  ⟨a * w.re, b * w.im + c * |w.re| + d * max (w.im - K * |w.re|) 0⟩

theorem isPositiveConeMap_foldMap {a b c d K : ℝ} (ha : 0 < a) (hb : 0 < b) (hd : 0 < b + d) :
    IsPositiveConeMap (foldMap a b c d K) := by
  have h1 : 0 < 1 + Complex.imLm ((d / b) • Complex.I) := by
    have := div_pos hd hb
    rw [add_div, div_self hb.ne'] at this
    simpa using this
  convert (isPositiveConeMap_bendDown (-((c + b * K) / a))).comp
    ((IsPositiveConeMap.shear Complex.imLm ((b - 1) • Complex.I) (by simpa using hb)).comp
      ((IsPositiveConeMap.shear Complex.reLm ((a - 1 : ℝ) : ℂ) (by simpa using ha)).comp
        ((IsPositiveConeMap.bend Complex.imLm ((d / b) • Complex.I) h1).comp
          (isPositiveConeMap_bendDown K)))) using 1
  funext w
  have h2 : |w.re + w.re * (a - 1)| = a * |w.re| := by
    rw [← abs_of_pos ha, ← abs_mul, abs_of_pos ha]
    congr 1
    ring
  apply Complex.ext
  · simp [foldMap, bendDown]
    ring
  · simp [foldMap, bendDown, h2]
    field_simp
    ring

/-- The square with a notch in its top side that reaches below the centre. -/
noncomputable def notchMap (z : ℂ) : ℂ :=
  ⟨z.re, min z.im (3 / 8 * z.im + 5 / 2 * |z.re - 1 / 2|)⟩

/-- A square round the centre, folded so that the roof over the centre becomes a part of the top
side and the line below the centre the notch. -/
noncomputable def pullMap (z : ℂ) : ℂ :=
  ⟨1 / 4 + z.re / 2, 1 / 2 + max (2 * (z.im - 1 / 2) + 2 * |z.re - 1 / 2|)
    ((z.im - 1 / 2) / 2 + 5 / 4 * |z.re - 1 / 2|)⟩

theorem mapsTo_notchMap : MapsTo notchMap unitSquare unitSquare := fun _ hz =>
  ⟨hz.1, le_min hz.2.1 (by have := hz.2.1; positivity), (min_le_left _ _).trans hz.2.2⟩

/-- The square with the notch misses the ray straight up from the centre. -/
theorem notchMap_ne {z : ℂ} (hz : z ∈ unitSquare) {y : ℝ} (hy : 0 ≤ y) :
    notchMap z ≠ ⟨1 / 2, 1 / 2 + y⟩ := fun h => by
  have h1 : z.re = 1 / 2 := congrArg Complex.re h
  have h2 := (congrArg Complex.im h).symm.trans_le (min_le_right _ _)
  rw [h1, sub_self, abs_zero] at h2
  have h3 : z.im ≤ 1 := hz.2.2
  simp only at h2
  linarith

/-- The notch moves the middle of the top side only. -/
theorem notchMap_eq_or {w : ℂ} (hw : w ∈ unitSquare \ openUnitSquare) :
    notchMap w = w ∨ (w.im = 1 ∧ |w.re - 1 / 2| ≤ 1 / 4) := by
  obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, hn⟩ := hw
  by_cases h : w.im ≤ 4 * |w.re - 1 / 2|
  · exact .inl (Complex.ext rfl (min_eq_left (by linarith)))
  · rw [not_le] at h
    have h0 := abs_nonneg (w.re - 1 / 2)
    obtain ⟨ha, hb⟩ := abs_lt.1 (show |w.re - 1 / 2| < 1 / 2 by linarith)
    have h5 : w.im = 1 := h4.antisymm (not_lt.1 fun h5 =>
      hn ⟨⟨by linarith, by linarith⟩, by linarith, h5⟩)
    exact .inr ⟨h5, by linarith⟩

/-- The second square is a cone map about the centre. -/
theorem pullMap_eq (z : ℂ) : pullMap z =
    squareCentre + foldMap (1 / 2) (1 / 2) (5 / 4) (3 / 2) (-(1 / 2)) (z - squareCentre) := by
  apply Complex.ext
  · simp [pullMap, foldMap]
    ring
  · simp only [pullMap, foldMap, Complex.add_im, Complex.sub_im, Complex.sub_re]
    rcases le_total (z.im - 1 / 2 - -(1 / 2) * |z.re - 1 / 2|) 0 with h0 | h0
    · rw [max_eq_right (by linarith), max_eq_right (by linarith)]
      ring
    · rw [max_eq_left (by linarith), max_eq_left (by linarith)]
      ring

theorem pullMap_injective : Injective pullMap := fun z z' h => by
  rw [pullMap_eq, pullMap_eq] at h
  exact sub_left_injective ((isPositiveConeMap_foldMap (by norm_num) (by norm_num)
    (by norm_num)).injective (add_left_cancel h))

theorem pullMap_mem {z : ℂ} (hz : z ∈ unitSquare) :
    (pullMap z).re ∈ Icc (1 / 4 : ℝ) (3 / 4) ∧ (pullMap z).im ∈ Icc (1 / 4 : ℝ) (5 / 2) := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hz
  have ha : |z.re - 1 / 2| ≤ 1 / 2 := abs_le.2 ⟨by linarith, by linarith⟩
  have h0 := abs_nonneg (z.re - 1 / 2)
  simp only [pullMap]
  refine ⟨⟨by linarith, by linarith⟩, ?_, ?_⟩
  · linarith [le_max_right (2 * (z.im - 1 / 2) + 2 * |z.re - 1 / 2|)
      ((z.im - 1 / 2) / 2 + 5 / 4 * |z.re - 1 / 2|)]
  · linarith [max_le (show 2 * (z.im - 1 / 2) + 2 * |z.re - 1 / 2| ≤ 2 by linarith)
      (show (z.im - 1 / 2) / 2 + 5 / 4 * |z.re - 1 / 2| ≤ 2 by linarith)]

/-- The radius straight up. -/
theorem pullMap_leg {y : ℝ} (hy : 0 ≤ y) :
    pullMap ⟨1 / 2, 1 / 2 + y⟩ = ⟨1 / 2, 1 / 2 + 2 * y⟩ := by
  apply Complex.ext
  · simp only [pullMap]
    ring
  · simp only [pullMap, sub_self, abs_zero, add_sub_cancel_left]
    rw [max_eq_left (by linarith)]
    ring

/-- The roof over the centre goes to the top side. -/
theorem pullMap_roof {x : ℝ} (hx : |x| ≤ 1 / 2) :
    pullMap ⟨1 / 2 + x, 3 / 4 - |x|⟩ = ⟨1 / 2 + x / 2, 1⟩ := by
  apply Complex.ext
  · simp only [pullMap]
    ring
  · simp only [pullMap, add_sub_cancel_left]
    rw [max_eq_left (by linarith)]
    ring

/-- The line below the centre goes to the notch. -/
theorem pullMap_strand {x : ℝ} (hx : |x| ≤ 1 / 2) :
    pullMap ⟨1 / 2 + x, 1 / 4⟩ = notchMap ⟨1 / 2 + x / 2, 1⟩ := by
  have h2 : |x / 2| = |x| / 2 := by rw [abs_div, abs_two]
  apply Complex.ext
  · simp only [pullMap, notchMap]
    ring
  · simp only [pullMap, notchMap, add_sub_cancel_left, h2]
    rw [max_eq_right (by linarith), min_eq_right (by linarith)]
    ring

/-- The square round the centre meets the frontier of the other one in the top side only. -/
theorem im_eq_one_of_pullMap {w z : ℂ} (hw : w ∈ unitSquare \ openUnitSquare) (hz : z ∈ unitSquare)
    (h : pullMap z = w ∨ pullMap z = notchMap w) : w.im = 1 ∧ |w.re - 1 / 2| ≤ 1 / 4 := by
  obtain ⟨⟨-, -, h4⟩, hn⟩ := hw
  obtain ⟨⟨h1, h2⟩, h3, -⟩ := pullMap_mem hz
  have hre : (pullMap z).re = w.re := h.elim (congrArg _) (congrArg _)
  have him : (pullMap z).im ≤ w.im :=
    h.elim (fun h => h ▸ le_rfl) fun h => (congrArg Complex.im h).trans_le (min_le_left _ _)
  refine ⟨h4.antisymm (not_lt.1 fun h5 => hn ⟨⟨?_, ?_⟩, ?_, h5⟩), abs_le.2 ⟨?_, ?_⟩⟩ <;> linarith

/-- The points in the middle of the top side. -/
theorem exists_roof {w : ℂ} (h1 : w.im = 1) (h2 : |w.re - 1 / 2| ≤ 1 / 4) :
    ∃ x : ℝ, |x| ≤ 1 / 2 ∧ w = ⟨1 / 2 + x / 2, 1⟩ :=
  ⟨2 * (w.re - 1 / 2), by rw [abs_mul, abs_two]; linarith, Complex.ext (by simp only; ring) h1⟩

/-- The part of the plane in which the folded square lies. -/
abbrev pullBox : Set ℂ :=
  Icc (-(3 / 2)) (5 / 2) ×ℂ Icc (-(3 / 2)) (5 / 2)

/-- The homothety about the centre. -/
theorem homothety_squareCentre (r : ℝ) (z : ℂ) :
    AffineMap.homothety squareCentre r z = squareCentre + r • (z - squareCentre) := by
  rw [AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add, add_comm]

theorem mapsTo_homothety_pullBox {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) (1 / 4)) :
    MapsTo (AffineMap.homothety squareCentre r) pullBox unitSquare := fun z hz => by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hz
  rw [homothety_squareCentre]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp <;> nlinarith [hr.1, hr.2]

/-- The radius straight up. -/
theorem lineMap_squareCentre_rim (s : ℝ) :
    AffineMap.lineMap squareCentre (rim (5 / 8)) s = ⟨1 / 2, 1 / 2 + s / 2⟩ := by
  rw [(rim_quarters _).2.2.1 (by norm_num) (by norm_num), AffineMap.lineMap_apply_module']
  apply Complex.ext
  · norm_num
  · simp
    ring

theorem unitSquare_subset_pullBox : unitSquare ⊆ pullBox := fun _ ⟨⟨h1, h2⟩, h3, h4⟩ =>
  ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

theorem mapsTo_pullMap : MapsTo pullMap unitSquare pullBox := fun _ hz => by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := pullMap_mem hz
  exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

theorem pullMap_squareCentre : pullMap squareCentre = squareCentre := by
  have := pullMap_leg (le_refl (0 : ℝ))
  rwa [mul_zero, add_zero] at this

theorem eq_of_pullMap_leg {z : ℂ} {y : ℝ} (hy : 0 ≤ y) (h : pullMap z = ⟨1 / 2, 1 / 2 + y⟩) :
    z = ⟨1 / 2, 1 / 2 + y / 2⟩ :=
  pullMap_injective (h.trans (by rw [pullMap_leg (by positivity), mul_div_cancel₀ _ two_ne_zero]))

/-- The frontier of the square without its centre. -/
theorem mem_frontier_punctured {z : ℂ} (hz : z ∈ unitSquare \ openUnitSquare ∨ z = squareCentre) :
    z ∈ frontier (unitSquare \ {squareCentre}) := by
  have hc : squareCentre ∈ closure (openUnitSquare ∩ {squareCentre}ᶜ) :=
    isOpen_openUnitSquare.inter_closure
      ⟨squareCentre_mem, (dense_compl_singleton squareCentre).closure_eq ▸ trivial⟩
  refine ⟨?_, fun h => ?_⟩
  · rcases hz with hz | rfl
    · exact subset_closure ⟨hz.1, fun h => hz.2 (mem_singleton_iff.1 h ▸ squareCentre_mem)⟩
    · exact closure_mono (inter_subset_inter_left _ openUnitSquare_subset) hc
  · rcases hz with hz | rfl
    · exact hz.2 (interior_unitSquare ▸ interior_mono sdiff_subset h)
    · exact (interior_subset h).2 rfl

/-- The radius straight up and the roof over the centre are the legs of a star. -/
theorem roof_cases {z : ℂ} (hz : z ∈ unitSquare)
    (h : (z.re = 1 / 2 ∧ 1 / 2 ≤ z.im) ∨ z.im = 3 / 4 - |z.re - 1 / 2|) :
    ∃ x ∈ [squareCentre, ⟨1, 1 / 4⟩, ⟨1 / 2, 1⟩, ⟨0, 1 / 4⟩], z ∈ segment ℝ ⟨1 / 2, 3 / 4⟩ x := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hz
  have key : ∀ (x : ℂ) (t : ℝ), t ∈ Icc (0 : ℝ) 1 → z.re = (1 - t) * (1 / 2) + t * x.re →
      z.im = (1 - t) * (3 / 4) + t * x.im → z ∈ segment ℝ ⟨1 / 2, 3 / 4⟩ x := fun x t ht h h' =>
    mem_segment_iff_exists.2 ⟨t, ht, Complex.ext (by simp [h]) (by simp [h'])⟩
  rcases h with ⟨h, h'⟩ | h
  · rcases le_total z.im (3 / 4) with h5 | h5
    · exact ⟨squareCentre, by simp, key _ (3 - 4 * z.im) ⟨by linarith, by linarith⟩
        (by rw [h]; simp only; ring) (by simp only; ring)⟩
    · exact ⟨⟨1 / 2, 1⟩, by simp, key _ (4 * z.im - 3) ⟨by linarith, by linarith⟩
        (by rw [h]; simp only; ring) (by simp only; ring)⟩
  · rcases le_total 0 (z.re - 1 / 2) with h5 | h5
    · rw [abs_of_nonneg h5] at h
      exact ⟨⟨1, 1 / 4⟩, by simp, key _ (2 * z.re - 1) ⟨by linarith, by linarith⟩
        (by simp only; ring) (by rw [h]; simp only; ring)⟩
    · rw [abs_of_nonpos h5] at h
      exact ⟨⟨0, 1 / 4⟩, by simp, key _ (1 - 2 * z.re) ⟨by linarith, by linarith⟩
        (by simp only; ring) (by rw [h]; simp only; ring)⟩

variable {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {U : Set S} {h : ℂ → S}

/-- A disc moved into a smaller part by a positive cone map. -/
theorem isEmbeddedDisc_comp_cone (hd : IsEmbeddedDisc σ U h) {F : ℂ → ℂ} (hF : IsPositiveConeMap F)
    {ε : ℝ} (hε : 0 < ε) {m c : ℂ} {R : ℂ → ℂ} (hR : ∀ z, R z = m + ε • F (z - c))
    (h₁ : MapsTo R unitSquare unitSquare) (h₂ : MapsTo R openUnitSquare openUnitSquare) :
    IsEmbeddedDisc σ U (h ∘ R) := by
  obtain rfl : R = fun z => m + ε • F (z - c) := funext hR
  exact isEmbeddedDisc_comp hd (continuous_const.add
    ((hF.continuous.comp (continuous_id.sub continuous_const)).const_smul ε))
    (fun w w' e => sub_left_injective (hF.injective
      (smul_right_injective ℂ hε.ne' (add_right_injective m e)))) h₁ h₂
    (isSignedAffineSelectionAt_coneMap hF hε m c)

/-- **The disc with the notch.** -/
theorem isEmbeddedDisc_notch (hd : IsEmbeddedDisc σ U h) : IsEmbeddedDisc σ U (h ∘ notchMap) := by
  refine isEmbeddedDisc_comp_cone hd (isPositiveConeMap_foldMap (a := 1) (b := 1) (c := 0)
    (d := -(5 / 8)) (K := 4) one_pos one_pos (by norm_num)) one_pos (m := ⟨1 / 2, 0⟩)
    (c := ⟨1 / 2, 0⟩) (fun z => ?_) mapsTo_notchMap fun z hz => ⟨hz.1, lt_min hz.2.1 ?_,
      (min_le_left _ _).trans_lt hz.2.2⟩
  · apply Complex.ext
    · simp [notchMap, foldMap]
    · simp only [notchMap, foldMap, one_smul, Complex.add_im, Complex.sub_im, Complex.sub_re]
      rcases le_total (z.im - 4 * |z.re - 1 / 2|) 0 with h0 | h0
      · rw [min_eq_left (by linarith), max_eq_right (by linarith)]
        ring
      · rw [min_eq_right (by linarith), max_eq_left (by linarith)]
        ring
  · have := hz.2.1
    positivity

/-- **The disc round the centre**, small enough. -/
theorem isEmbeddedDisc_pull (hd : IsEmbeddedDisc σ U h) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) (1 / 4)) :
    IsEmbeddedDisc σ U (shrunkDisc h r ∘ pullMap) := by
  have hin : ∀ z ∈ unitSquare, (AffineMap.homothety squareCentre r ∘ pullMap) z ∈ openUnitSquare :=
    fun z hz => by
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := pullMap_mem hz
    rw [comp_apply, homothety_squareCentre]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp <;> nlinarith [hr.1, hr.2]
  exact isEmbeddedDisc_comp_cone hd (isPositiveConeMap_foldMap (a := 1 / 2) (b := 1 / 2)
    (c := 5 / 4) (d := 3 / 2) (K := -(1 / 2)) (by norm_num) (by norm_num) (by norm_num)) hr.1
    (fun z => by rw [homothety_squareCentre, pullMap_eq, add_sub_cancel_left])
    (fun z hz => openUnitSquare_subset (hin z hz)) fun z hz => hin z (openUnitSquare_subset hz)

end BordismPresentation.StringNets
