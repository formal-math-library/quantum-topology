/-
The straightened picture of the mate.
-/
import Canon.Lemmas.DefectTQFT.Gray.Bend.Levels
import Canon.Lemmas.DefectTQFT.Gray.Bend.ZigzagLevels
import Canon.Lemmas.DefectTQFT.Gray.Bend.ZigzagMark
import Canon.Lemmas.DefectTQFT.Gray.Bend.Zigzag
import Canon.Lemmas.DefectTQFT.Gray.Engine.KeepsSlab
import Canon.Lemmas.DefectTQFT.Gray.Slide.MatePicture
import Canon.Lemmas.DefectTQFT.Gray.Slide.TurnPlane

/-!
# The straightened picture of the mate

A prism over a map of the plane of the last two coordinates carries the dagger of `Y` below a
middle height and the dagger of `X` above it, outside a small box around that height, to the
picture of the mate outside its hole.  It is the half turn from the small box onto the hole and
keeps the box `[-3, 6] × [0, 5]` of the two coordinates face by face.

## Main results

* `DefectTQFT.zigzag_middle_ne`: a piece of a level does not turn at its middle.
* `DefectTQFT.exists_straightened_mate`.
-/

noncomputable section

open Set

namespace DefectTQFT

universe u

/-- The middle of a piece of a level on which the last coordinate is affine and not constant lies
at no crossing of two legs. -/
theorem zigzag_middle_ne {w r : ℝ} (hw : 0 ≤ w) (hr : r ∈ Ioo (0 : ℝ) 1) {γ : ℝ → ℝ × ℝ}
    (hγ : Continuous γ) {z z' : ℝ} (hzz : z < z')
    (height : ∀ s ∈ Icc z z', zigzagHeight w (γ s).1 (γ s).2 = r)
    (haff : ∀ t ∈ Icc (0 : ℝ) 1, (γ ((1 - t) * z + t * z')).2 =
      (1 - t) * (γ z).2 + t * (γ z').2)
    (hne : (γ z).2 ≠ (γ z').2) :
    (γ ((z + z') / 2)).1 ≠ 1 ∧ (γ ((z + z') / 2)).1 ≠ 2 := by
  set m := (z + z') / 2 with hm
  -- near the middle the last coordinate takes values on both sides of that at the middle
  have side : ∀ {U : Set ℝ}, IsOpen U → (γ m).1 ∈ U →
      (∃ s ∈ Icc z z', (γ s).1 ∈ U ∧ (γ s).2 < (γ m).2) ∧
        ∃ s ∈ Icc z z', (γ s).1 ∈ U ∧ (γ m).2 < (γ s).2 := by
    intro U hU hx
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (hU.preimage (continuous_fst.comp hγ)) m hx
    set e := min (ε / 2) ((z' - z) / 4) with he
    have he0 : 0 < e := lt_min (half_pos hε) (by linarith)
    have he1 : e ≤ (z' - z) / 4 := min_le_right _ _
    have he2 : e < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
    have hpos : 0 < z' - z := sub_pos.2 hzz
    have val : ∀ s ∈ Icc z z',
        (γ s).2 = (γ z).2 + (s - z) / (z' - z) * ((γ z').2 - (γ z).2) := fun s hs => by
      have h := haff ((s - z) / (z' - z))
        ⟨div_nonneg (sub_nonneg.2 hs.1) hpos.le, (div_le_one hpos).2 (by linarith [hs.2])⟩
      rw [show (1 - (s - z) / (z' - z)) * z + (s - z) / (z' - z) * z' = s by field_simp; ring] at h
      exact h.trans (by ring)
    have h₁ : m - e ∈ Icc z z' := ⟨by linarith, by linarith⟩
    have h₂ : m + e ∈ Icc z z' := ⟨by linarith, by linarith⟩
    have m₁ : (γ (m - e)).1 ∈ U := hball (by simpa [Real.dist_eq, abs_of_pos he0] using he2)
    have m₂ : (γ (m + e)).1 ∈ U := hball (by simpa [Real.dist_eq, abs_of_pos he0] using he2)
    have d₂ : (γ (m + e)).2 - (γ m).2 = e / (z' - z) * ((γ z').2 - (γ z).2) := by
      rw [val _ h₂, val m ⟨by linarith, by linarith⟩]; ring
    have d₁ : (γ (m - e)).2 - (γ m).2 = -(e / (z' - z) * ((γ z').2 - (γ z).2)) := by
      rw [val _ h₁, val m ⟨by linarith, by linarith⟩]; ring
    have hq : 0 < e / (z' - z) := div_pos he0 hpos
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨⟨_, h₁, m₁, by nlinarith⟩, _, h₂, m₂, by nlinarith⟩
    · exact ⟨⟨_, h₂, m₂, by nlinarith⟩, _, h₁, m₁, by nlinarith⟩
  have hm' := height m ⟨by linarith, by linarith⟩
  obtain ⟨h0, h1⟩ := hr
  constructor <;> intro e
  · have hc := eq_of_zigzagHeight_one hw ⟨h0, h1⟩ (e ▸ hm')
    obtain ⟨⟨s, hs, hU, hlt⟩, -⟩ := side isOpen_Iio
      (show (γ m).1 ∈ Iio 2 by rw [e]; norm_num)
    exact (zigzagHeight_lt hw h1 h0 hU (hlt.trans_eq hc)).ne (height s hs)
  · have hc := eq_of_zigzagHeight_two hw ⟨h0, h1⟩ (e ▸ hm')
    obtain ⟨-, s, hs, hU, hlt⟩ := side isOpen_Ioi
      (show (γ m).1 ∈ Ioi 1 by rw [e]; norm_num)
    exact (lt_zigzagHeight hw h1 h0 hU (hc.symm.trans_lt hlt)).ne' (height s hs)

/-- Clamping to an interval that holds the middle does not change the clamp to the margins. -/
theorem marginClamp_clamp {m a b : ℝ} (ha : a ≤ m) (hb : 1 - m ≤ b) (hab : a ≤ b) (x : ℝ) :
    marginClamp m (max a (min b x)) = marginClamp m x := by
  simp only [marginClamp]; grind

/-- Only the marks at the images matter. -/
theorem KeepsMarks.congr_right {L : Fin 4 → Type u} {T : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ)}
    {X : Set (Fin 3 → ℝ)} {μ μ' ν : (Fin 3 → ℝ) → Mark L} (hT : KeepsMarks T X μ μ')
    (h : ∀ v ∈ X, ν (T v) = μ' (T v)) : KeepsMarks T X μ ν where
  isPiecewiseAffine := hT.isPiecewiseAffine
  isPiecewiseAffine_symm := hT.isPiecewiseAffine_symm
  stratum_eq v hv := by rw [h v hv, hT.stratum_eq v hv]
  pos := by
    intro σ k q hq h0
    rcases k with _ | k
    · simp [markVolume] at h0
    have he : (fun _ : Fin (k + 1) => ((k : ℝ) + 1)⁻¹) ∈ stdSimplex ℝ (Fin (k + 1)) :=
      ⟨fun _ => by positivity, by simp; field_simp⟩
    have e : markVolume ν (fun _ => []) (k + 1) (fun a => T (q a)) =
        markVolume μ' (fun _ => []) (k + 1) fun a => T (q a) := by
      simp only [markVolume]
      rw [← (hq _ he).2.2, h _ (hq _ he).1]
    exact e.symm ▸ hT.pos σ (k + 1) q hq h0

variable {D : DefectData.{u} 3} {A : AdjacencyReading D} {a b : A.data.D3}
  {f g : SurfaceWord A.data a b}

/-- A smaller margin is a margin as well. -/
theorem StepSequence.HasMargin.mono
    {G : ∀ {c d : A.data.D3}, SurfaceWord A.data c d → SurfaceWord A.data c d → Type u}
    {glyph : Glyph A G} {X : StepSequence G f g} {η δ : ℝ} (hX : X.HasMargin glyph η)
    (hδ : δ ≤ η) (hη : η ≤ 1 / 2) : X.HasMargin glyph δ := fun x y => by
  rw [hX x y, hX (marginClamp δ x)]
  congr 1 <;> simp only [marginClamp] <;> grind

/-- The dagger of a diagram has its margins. -/
theorem FoldedSequence.hasMargin_dagger {X : FoldedSequence f g} {η : ℝ}
    (hX : StepSequence.HasMargin FoldedLabel.glyph η X) (hη : η ≤ 1 / 2) :
    StepSequence.HasMargin FoldedLabel.glyph η (FoldedSequence.dagger X) := fun x y => by
  rw [FoldedSequence.drawing_dagger_flip, FoldedSequence.drawing_dagger_flip,
    hX x (1 - y), hX (marginClamp η x)]
  congr 2 <;> simp only [marginClamp] <;> grind

variable {X Y : FoldedSequence f g} {η : ℝ}

/-- A map of the plane that mirrors the turn of a zigzag: it carries upright lines to the levels
of the mate, turns a small rectangle over at the middle of the hole and passes on either side of
it on one side of the mate. -/
theorem exists_mate_turn {d : ℝ} (hd₀ : 0 < d) (hd₁ : d < 1 / 4) :
    ∃ (P : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)) (c : ℝ), 0 < c ∧ c + d * 3 / 32 < 5 ∧
      IsPiecewiseAffine P ∧ IsPiecewiseAffine P.symm ∧
      (∀ p : ℝ × ℝ, p.1 ≤ -3 ∨ 6 ≤ p.1 → P p = p) ∧ (∀ v, P (v, 0) = (v, 0)) ∧
      (∀ p : ℝ × ℝ, (P p).2 ∈ Icc (0 : ℝ) 5 ↔ p.2 ∈ Icc (0 : ℝ) 5) ∧
      (∀ v, (P (v, 5)).2 = 5) ∧
      (∀ v, ∀ z ∈ Icc (0 : ℝ) 5,
        max d (min (1 - d) (zigzagHeight 3 (3 - (P (v, z)).1) (max 0 (min 5 (P (v, z)).2)))) =
          max d (min (1 - d) (1 - v))) ∧
      (∀ v ∈ Icc (2 * d) (1 - 2 * d), ∀ z ∈ Icc c (c + d * 3 / 32),
        P (v, z) = (2 - v, 4 - 32 / d * (z - c))) ∧
      (∀ v ∈ Ioo (2 * d) (1 - 2 * d), ∀ z ∈ Icc (0 : ℝ) 5, z ≠ c + 3 * d / 64 →
        (2 ≤ (P (v, z)).1 ∨ 1 ≤ (P (v, z)).1 ∧ (P (v, z)).2 ≤ 5 / 2 ↔ c + 3 * d / 64 < z)) ∧
      ∀ v, 1 - v ∈ Ioo d (1 - d) → ∀ z z' : ℝ, z < z' → (∀ t ∈ Icc z z', t ∈ Icc (0 : ℝ) 5) →
        (∀ t ∈ Icc (0 : ℝ) 1, (P (v, (1 - t) * z + t * z')).2 =
          (1 - t) * (P (v, z)).2 + t * (P (v, z')).2) →
        (P (v, z)).2 ≠ (P (v, z')).2 ∧
          ((P (v, z)).2 < (P (v, z')).2 ↔ (P (v, (z + z') / 2)).1 ∉ Icc (1 : ℝ) 2) := by
  obtain ⟨Q, c, hQ, hQ', hc, hce, hfar, hend, hlev, hbox, hdir⟩ :=
    exists_zigzag_turn hd₀ hd₁ (w := 3) (by norm_num)
  simp only [show (2 : ℝ) + 3 = 5 by norm_num] at hce hend hlev hdir
  -- both sides mirrored in the middle coordinate
  let M : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) :=
    { toFun := fun p => (3 - p.1, p.2)
      invFun := fun p => (3 - p.1, p.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hM : IsPiecewiseAffine fun p : ℝ × ℝ => ((3 : ℝ) - p.1, p.2) :=
    ((IsPiecewiseAffine.const 3).sub IsPiecewiseAffine.fst).prodMk IsPiecewiseAffine.snd
  obtain ⟨P, hP, hPA, hPA'⟩ : ∃ P : (ℝ × ℝ) ≃ₜ (ℝ × ℝ),
      (∀ v z, P (v, z) = (3 - (Q (3 - v, z)).1, (Q (3 - v, z)).2)) ∧ IsPiecewiseAffine P ∧
        IsPiecewiseAffine P.symm :=
    ⟨(M.trans Q).trans M, fun _ _ => rfl, hM.comp (hQ.comp hM), hM.comp (hQ'.comp hM)⟩
  have hPfix : ∀ p : ℝ × ℝ, p.1 ≤ -3 ∨ 6 ≤ p.1 → P p = p := fun ⟨v, z⟩ h => by
    rw [hP, hfar (3 - v, z) (by rcases h with h | h <;> [right; left] <;> linarith)]
    simp
  have hP₀ : ∀ v, P (v, 0) = (v, 0) := fun v => by rw [hP, (hend (3 - v)).1]; simp
  have hstrip : ∀ p : ℝ × ℝ, (P p).2 ∈ Icc (0 : ℝ) 5 ↔ p.2 ∈ Icc (0 : ℝ) 5 := fun ⟨v, z⟩ => by
    rw [hP]; exact (hlev (3 - v, z)).1
  -- the levels of the straight picture
  have hlev' : ∀ v, ∀ z ∈ Icc (0 : ℝ) 5,
      max d (min (1 - d) (zigzagHeight 3 (3 - (P (v, z)).1) (max 0 (min 5 (P (v, z)).2)))) =
        max d (min (1 - d) (1 - v)) := fun v z hz => by
    obtain ⟨h₀, h₁⟩ := (hlev (3 - v, z)).1.2 hz
    rw [hP]
    simp only
    rw [min_eq_right h₁, max_eq_right h₀, sub_sub_cancel, (hlev (3 - v, z)).2 hz]
    congr 2
    ring
  -- where the straight picture shows which diagram
  set s := c + 3 * d / 64 with hs
  have key : ∀ v ∈ Ioo (2 * d) (1 - 2 * d), ∀ z ∈ Icc (0 : ℝ) 5, z ≠ s →
      (2 ≤ (P (v, z)).1 ∨ 1 ≤ (P (v, z)).1 ∧ (P (v, z)).2 ≤ 5 / 2 ↔ s < z) := by
    intro v hv z hz hzs
    set φ : ℝ → ℝ := fun t =>
      max ((P (v, t)).1 - 2) (min ((P (v, t)).1 - 1) (5 / 2 - (P (v, t)).2)) with hφ
    have hφc : Continuous φ := by
      have hc := P.continuous.comp (by fun_prop : Continuous fun t : ℝ => (v, t))
      exact (hc.fst.sub continuous_const).max
        ((hc.fst.sub continuous_const).min (continuous_const.sub hc.snd))
    have hiff : 2 ≤ (P (v, z)).1 ∨ 1 ≤ (P (v, z)).1 ∧ (P (v, z)).2 ≤ 5 / 2 ↔ 0 ≤ φ z := by
      simp only [hφ, le_max_iff, le_min_iff, sub_nonneg]
    have zero : ∀ t ∈ Icc (0 : ℝ) 5, φ t = 0 → t = s := fun t ht h0 => by
      have h := hlev' v t ht
      obtain ⟨hz₀, hz₅⟩ := (hstrip (v, t)).2 ht
      rw [min_eq_right hz₅, max_eq_right hz₀] at h
      have hr : zigzagHeight 3 (3 - (P (v, t)).1) (P (v, t)).2 = 1 - v := by
        generalize zigzagHeight 3 (3 - (P (v, t)).1) (P (v, t)).2 = r at h ⊢
        obtain ⟨h0, h1⟩ := hv
        clear * - h h0 h1 hd₀ hd₁
        grind
      have hr' : 1 - v ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hv.2], by linarith [hv.1]⟩
      have e : (P (v, t)).2 = 5 / 2 ∧ (P (v, t)).1 = 2 - v := by
        obtain ⟨y, hy⟩ : ∃ y, (P (v, t)).1 = y := ⟨_, rfl⟩
        obtain ⟨w, hw⟩ : ∃ w, (P (v, t)).2 = w := ⟨_, rfl⟩
        simp only [hφ, hy, hw] at h0
        rw [hy, hw] at hr ⊢
        rcases eq_or_ne y 2 with rfl | h2
        · have := eq_of_zigzagHeight_one (w := 3) (by norm_num) hr' (by norm_num at hr ⊢; exact hr)
          exfalso; obtain ⟨r0, r1⟩ := hr'
          clear * - this h0 r0 r1 hv hd₀
          grind
        rcases eq_or_ne y 1 with rfl | h1
        · have := eq_of_zigzagHeight_two (w := 3) (by norm_num) hr' (by norm_num at hr ⊢; exact hr)
          exfalso; obtain ⟨r0, r1⟩ := hr'
          clear * - this h0 r0 r1 hv hd₀
          grind
        have hw' : w = 5 / 2 := by clear * - h0 h1 h2; grind
        refine ⟨hw', ?_⟩
        rw [hw', zigzagHeight_middle _ ⟨by norm_num, by norm_num⟩] at hr
        obtain ⟨r0, r1⟩ := hr'
        clear * - hr h0 hw' h1 h2 r0 r1
        grind
      have es : P (v, s) = (2 - v, 5 / 2) := by
        rw [hP, hbox (3 - v) ⟨by linarith [hv.2], by linarith [hv.1]⟩ s
          ⟨by linarith, by linarith⟩]
        refine Prod.ext (by ring) ?_
        simp only [hs]; field_simp; ring
      have := P.injective ((Prod.ext e.2 e.1).trans es.symm : P (v, t) = P (v, s))
      exact congrArg Prod.snd this
    have bottom : φ 0 < 0 := by
      simp only [hφ, hP₀]
      exact max_lt (by linarith [hv.2]) ((min_le_left _ _).trans_lt (by linarith [hv.2]))
    have top : 0 < φ 5 := by
      have e : P (v, 5) = (v + 2, 5) := by
        rw [hP, (hend (3 - v)).2.2 ⟨by linarith [hv.2], by linarith [hv.1]⟩]
        refine Prod.ext ?_ rfl; ring
      simp only [hφ, e]
      exact lt_max_of_lt_left (by linarith [hv.1])
    rw [hiff]
    constructor <;> intro h
    · refine (lt_or_gt_of_ne hzs).resolve_left fun hlt => ?_
      obtain ⟨t, ht, ht0⟩ := intermediate_value_Icc hz.1 hφc.continuousOn ⟨bottom.le, h⟩
      linarith [ht.2, zero t ⟨ht.1, ht.2.trans hz.2⟩ ht0]
    · refine not_lt.1 fun hneg => ?_
      obtain ⟨t, ht, ht0⟩ := intermediate_value_Icc hz.2 hφc.continuousOn ⟨hneg.le, top.le⟩
      linarith [ht.1, zero t ⟨hz.1.trans ht.1, ht.2⟩ ht0]
  refine ⟨P, c, hc, hce, hPA, hPA', hPfix, hP₀, hstrip,
    fun v => by rw [hP]; exact (hend (3 - v)).2.1, hlev', fun v hv z hz => ?_, key,
    fun v hv z z' hzz hR haff => ?_⟩
  · rw [hP, hbox (3 - v) ⟨by linarith [hv.2], by linarith [hv.1]⟩ z hz]
    exact Prod.ext (by ring) (by ring)
  · have hz := hR z (left_mem_Icc.2 hzz.le)
    have hz' := hR z' (right_mem_Icc.2 hzz.le)
    have e : ∀ t, (1 - v) + 2 - 0 * t = 3 - v := fun t => by ring
    have haff' : ∀ t ∈ Icc (0 : ℝ) 1, (Q (3 - v, (1 - t) * z + t * z')).2 =
        (1 - t) * (Q (3 - v, z)).2 + t * (Q (3 - v, z')).2 := fun t ht => by
      simpa only [hP] using haff t ht
    have dir := zigzag_direction (w := 3) (σ := 0) (P := Q) hd₀ (by norm_num)
      (fun p hp => by
        rw [zero_mul, add_zero]; exact (hlev p).2 (by norm_num at hp ⊢; exact hp))
      (fun p p' hp hp' r hr h h' hlt => by
        rw [zero_mul, add_zero] at h h'
        have k : p = (r + 2, p.2) := Prod.ext (by simp only; linarith) rfl
        have k' : p' = (r + 2, p'.2) := Prod.ext (by simp only; linarith) rfl
        rw [k, k'] at hlt ⊢
        exact hdir r hr _ (by norm_num at hp; exact hp) _ (by norm_num at hp'; exact hp') hlt)
      (y := 1 - v) hv hz.1 hzz (by norm_num; exact hz'.2) (by simpa only [e] using haff')
    simp only [e] at dir
    obtain ⟨hne, hiff⟩ := dir
    have height : ∀ t ∈ Icc z z', zigzagHeight 3 (Q (3 - v, t)).1 (Q (3 - v, t)).2 = 1 - v :=
      fun t ht => by
        have h := (hlev (3 - v, t)).2 (hR t ht)
        simp only [show (3 : ℝ) - v - 2 = 1 - v by ring] at h
        obtain ⟨h0, h1⟩ := hv
        grind
    obtain ⟨n₁, n₂⟩ := zigzag_middle_ne (w := 3) (r := 1 - v) (by norm_num)
      ⟨hd₀.trans hv.1, hv.2.trans (by linarith)⟩ (γ := fun t => Q (3 - v, t))
      (Q.continuous.comp (by fun_prop)) hzz height haff' hne
    refine ⟨by simpa only [hP] using hne, ?_⟩
    simp only [hP, hiff, mem_Icc]
    refine not_congr ⟨fun h => ⟨by linarith [h.2], by linarith [h.1]⟩, fun h => ?_⟩
    exact ⟨lt_of_le_of_ne (by linarith [h.2]) n₁.symm, lt_of_le_of_ne (by linarith [h.1]) n₂⟩

/-- The dagger of `Y` below a height and that of `X` above it, outside a box around that height,
are carried to the picture of the mate outside its hole by the prism over a map of the plane that
keeps the box of the mate face by face and turns the small box over onto the hole. -/
theorem exists_straightened_mate (hη₀ : 0 < η) (hη : η ≤ 1 / 8)
    (hX : StepSequence.HasMargin FoldedLabel.glyph (2 * η) X)
    (hY : StepSequence.HasMargin FoldedLabel.glyph (2 * η) Y)
    {S : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ)} (hS : ∀ q, S q = ![q 0, slotCoord η (q 1), 2 + q 2]) :
    ∃ (P : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)) (B : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ)) (s : ℝ),
      IsPiecewiseAffine P ∧ IsPiecewiseAffine P.symm ∧
      (∀ p : ℝ × ℝ, p.1 ≤ -3 ∨ 6 ≤ p.1 → P p = p) ∧ (∀ v, P (v, 0) = (v, 0)) ∧
      (∀ p : ℝ × ℝ, (P p).2 ∈ Icc (0 : ℝ) 5 ↔ p.2 ∈ Icc (0 : ℝ) 5) ∧
      (∀ v, (P (v, 5)).2 = 5) ∧
      IsAxisBox B ∧ (∀ i, ![-1, -3, 0] i < B 0 i ∧ B 1 i < ![2, 6, 5] i) ∧
      (∀ t : Fin 3 → ℝ, (∀ i, t i ∈ Icc (0 : ℝ) 1) → planePrism P (B t) = S (turnOver t)) ∧
      (∀ r, heightSwitch s (productMark FoldedLabel.glyph (FoldedSequence.dagger Y))
          (productMark FoldedLabel.glyph (FoldedSequence.dagger X)) (boxClamp (B 0) (B 1) r) =
        heightSwitch s (productMark FoldedLabel.glyph (FoldedSequence.dagger Y))
          (productMark FoldedLabel.glyph (FoldedSequence.dagger X)) r) ∧
      (∀ t, heightSwitch s (productMark FoldedLabel.glyph (FoldedSequence.dagger Y))
          (productMark FoldedLabel.glyph (FoldedSequence.dagger X)) (B t) =
        heightSwitch (1 / 2) (productMark FoldedLabel.glyph (FoldedSequence.dagger Y))
          (productMark FoldedLabel.glyph (FoldedSequence.dagger X)) t) ∧
      ∀ W : Set (Fin 3 → ℝ),
        (∀ r ∈ W, r 2 ∈ Icc (0 : ℝ) 5 ∧ ∃ i, r i ∉ Ioo (B 0 i) (B 1 i)) →
        IsVolume W
          (markLabel (heightSwitch s (productMark FoldedLabel.glyph (FoldedSequence.dagger Y))
            (productMark FoldedLabel.glyph (FoldedSequence.dagger X))))
          (markVolume (heightSwitch s (productMark FoldedLabel.glyph (FoldedSequence.dagger Y))
            (productMark FoldedLabel.glyph (FoldedSequence.dagger X))) fun _ => []) →
        IsVolume (planePrism P '' W) (markLabel (mateMark X Y))
          (markVolume (mateMark X Y) fun _ => []) →
        KeepsMarks (planePrism P) W
          (heightSwitch s (productMark FoldedLabel.glyph (FoldedSequence.dagger Y))
            (productMark FoldedLabel.glyph (FoldedSequence.dagger X)))
          (mateMark X Y) := by
  obtain ⟨d, hd₀, hd₁, hd₂, hd₃⟩ : ∃ d : ℝ, 0 < d ∧ d < 1 / 4 ∧ 2 * d ≤ η ^ 2 ∧ d ≤ 2 * η :=
    ⟨η ^ 2 / 4, by positivity, by nlinarith, by nlinarith, by nlinarith⟩
  have hη2 : η ^ 2 ≤ η / 8 := by nlinarith
  obtain ⟨P, c, hc, hce, hPA, hPA', hPfix, hP₀, hstrip, htop, hlev', hbox, key, hdir⟩ :=
    exists_mate_turn hd₀ hd₁
  -- the small box
  obtain ⟨p₁, m₁, s₁⟩ := gapSqueeze_homeo hη₀ 1
  obtain ⟨p₂, m₂, s₂⟩ := gapSqueeze_homeo hη₀ 2
  have hsm : StrictMono (slotCoord η) := fun u t h => m₂ (m₁ (by linarith))
  have hmid : ∀ t, η ≤ t → t ≤ 1 - η → slotCoord η t = 1 + t := fun t h₀ h₁ => by
    rw [slotCoord, (gapSqueeze_spec hη₀ (by linarith) 1 (2 + t)).2.1 (by linarith),
      (gapSqueeze_spec hη₀ (by linarith) 2 (2 + t - 1)).1 (by linarith)]
    ring
  have hlow : ∀ t, t ≤ η → slotCoord η t ≤ 1 + η := fun t h =>
    (hsm.monotone h).trans_eq (hmid η le_rfl (by linarith))
  have hhigh : ∀ t, 1 - η ≤ t → 2 - η ≤ slotCoord η t := fun t h =>
    le_of_eq_of_le (by rw [hmid (1 - η) (by linarith) le_rfl]; ring) (hsm.monotone h)
  have hslot₀ : slotCoord η 0 = 1 + η ^ 2 := by
    have e : gapSqueeze η 1 (2 + 0) = 1 + η ^ 2 := by
      rw [gapSqueeze, min_eq_right (by nlinarith), max_eq_right (by nlinarith)]; ring
    rw [slotCoord, e, (gapSqueeze_spec hη₀ (by linarith) 2 _).1 (by nlinarith)]
  have hslot₁ : slotCoord η 1 = 2 - η + η ^ 2 := by
    have e : gapSqueeze η 1 (2 + 1) = 2 := by
      rw [gapSqueeze, min_eq_right (by nlinarith), max_eq_left (by nlinarith)]; ring
    rw [slotCoord, e, gapSqueeze, min_eq_right (by nlinarith), max_eq_right (by nlinarith)]; ring
  have hsp : IsPiecewiseAffine (slotCoord η) :=
    (p₂.comp p₁).comp ((IsPiecewiseAffine.const 2).add IsPiecewiseAffine.id)
  have hd32 : (0 : ℝ) < d / 32 := by linarith
  have mv : StrictMono fun t => 2 - slotCoord η (1 - t) := fun u t h =>
    sub_lt_sub_left (hsm (sub_lt_sub_left h 1)) 2
  have mz : StrictMono fun t => c + d / 32 + d / 32 * t :=
    (strictMono_id.const_mul hd32).const_add (c + d / 32)
  have sv : Function.Surjective fun t => 2 - slotCoord η (1 - t) := fun u => by
    obtain ⟨t, ht⟩ : 2 - u ∈ range (slotCoord η) :=
      ((s₂.comp s₁).comp fun v => ⟨v - 2, by ring⟩) (2 - u)
    exact ⟨1 - t, by simp only [sub_sub_cancel, ht]⟩
  have sz : Function.Surjective fun t => c + d / 32 + d / 32 * t := fun u =>
    ⟨(u - (c + d / 32)) / (d / 32),
      show c + d / 32 + d / 32 * ((u - (c + d / 32)) / (d / 32)) = u by field_simp; ring⟩
  obtain ⟨B, hB₁, hB₂, hB⟩ := exists_axisMap
    (g := ![id, fun t => 2 - slotCoord η (1 - t), fun t => c + d / 32 + d / 32 * t])
    (fun i => by
      fin_cases i
      exacts [IsPiecewiseAffine.id, (IsPiecewiseAffine.const 2).sub
          (hsp.comp ((IsPiecewiseAffine.const 1).sub IsPiecewiseAffine.id)),
        (IsPiecewiseAffine.const _).add (IsPiecewiseAffine.id.const_mul _)])
    (fun i => by fin_cases i; exacts [strictMono_id, mv, mz])
    fun i => by fin_cases i; exacts [Function.surjective_id, sv, sz]
  have hB' : ∀ t, B t = ![t 0, 2 - slotCoord η (1 - t 1), c + d / 32 + d / 32 * t 2] :=
    fun t => funext fun i => by fin_cases i <;> simp [hB]
  have hB0 : B 0 = ![0, η - η ^ 2, c + d / 32] := by
    funext i; fin_cases i <;> simp [hB', hslot₁]; ring
  have hB1 : B 1 = ![1, 1 - η ^ 2, c + d / 32 + d / 32] := by
    funext i; fin_cases i <;> simp [hB', hslot₀]; ring
  set s := c + 3 * d / 64 with hs
  refine ⟨P, B, s, hPA, hPA', hPfix, hP₀, hstrip, htop, ⟨hB₁, hB₂, _, fun i => ?_, hB⟩, fun i => ?_,
    fun t ht => ?_, fun r => ?_, fun t => ?_, fun W hW hvol hvol' => ?_⟩
  · fin_cases i
    exacts [strictMono_id, mv, mz]
  · rw [hB0, hB1]
    fin_cases i <;> simp <;> constructor <;> nlinarith
  · have hv : 2 - slotCoord η (1 - t 1) ∈ Icc (2 * d) (1 - 2 * d) := by
      have h₀ := hsm.monotone (sub_nonneg.2 (ht 1).2 : (0 : ℝ) ≤ 1 - t 1)
      have h₁ := hsm.monotone (sub_le_self 1 (ht 1).1 : 1 - t 1 ≤ 1)
      rw [hslot₀] at h₀
      rw [hslot₁] at h₁
      exact ⟨by nlinarith, by nlinarith⟩
    have hz : c + d / 32 + d / 32 * t 2 ∈ Icc c (c + d * 3 / 32) :=
      ⟨by nlinarith [(ht 2).1], by nlinarith [(ht 2).2]⟩
    funext i
    have e := hbox (2 - slotCoord η (1 - t 1)) hv _ hz
    rw [hS, hB']
    show ![t 0, (P (_, _)).1, (P (_, _)).2] i = _
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val, e, turnOver_apply]
    fin_cases i <;> simp
    rw [show 32 / d * (c + d / 32 + d / 32 * t 2 - c) = 1 + t 2 by field_simp; ring]
    ring
  · have hc' : ∀ {Z : FoldedSequence g f},
        StepSequence.HasMargin FoldedLabel.glyph (2 * η) Z →
        productMark FoldedLabel.glyph Z (boxClamp (B 0) (B 1) r) =
          productMark FoldedLabel.glyph Z r := fun hZ => by
      refine productMark_congr hZ ?_ ?_ <;>
        refine marginClamp_clamp ?_ ?_ ?_ _ <;> simp [hB0, hB1] <;> nlinarith
    have hz : boxClamp (B 0) (B 1) r 2 ≤ s ↔ r 2 ≤ s := by
      simp only [boxClamp, hB0, hB1, hs, Matrix.cons_val]
      clear * - hd₀
      grind
    simp only [heightSwitch, hz, hc' (FoldedSequence.hasMargin_dagger hY (by linarith)),
      hc' (FoldedSequence.hasMargin_dagger hX (by linarith))]
  · have hc' : ∀ {Z : FoldedSequence g f},
        StepSequence.HasMargin FoldedLabel.glyph (2 * η) Z →
        productMark FoldedLabel.glyph Z (B t) = productMark FoldedLabel.glyph Z t := fun hZ => by
      refine productMark_congr hZ (by simp [hB']) ?_
      have e : B t 1 = 2 - slotCoord η (1 - t 1) := by simp [hB']
      rw [e]
      rcases le_or_gt (t 1) η with h | h
      · have := hhigh (1 - t 1) (by linarith)
        simp only [marginClamp]
        clear * - this h hη₀ hη
        grind
      rcases le_or_gt (1 - η) (t 1) with h' | h'
      · have := hlow (1 - t 1) (by linarith)
        simp only [marginClamp]
        clear * - this h' hη₀ hη
        grind
      · rw [hmid (1 - t 1) (by linarith) (by linarith)]; ring_nf
    have hz : B t 2 ≤ s ↔ t 2 ≤ 1 / 2 := by
      simp only [hB', hs, Matrix.cons_val]
      constructor <;> intro h <;> nlinarith
    simp only [heightSwitch, hz, hc' (FoldedSequence.hasMargin_dagger hY (by linarith)),
      hc' (FoldedSequence.hasMargin_dagger hX (by linarith))]
  -- the prism keeps the marks
  set up' : Set (ℝ × ℝ) := {p | p.1 ∈ Icc (1 : ℝ) 2}
  have levels : ∀ {Z : FoldedSequence f g}, StepSequence.HasMargin FoldedLabel.glyph (2 * η) Z →
      KeepsMarks (planePrism P) {q | (q 1, q 2) ∈ {p : ℝ × ℝ | p.2 ∈ Icc (0 : ℝ) 5}}
        (productMark FoldedLabel.glyph (FoldedSequence.dagger Z))
        (levelMark (Z.drawing FoldedLabel.glyph)
          (fun p => zigzagHeight 3 (3 - p.1) (max 0 (min 5 p.2))) up') := fun {Z} hZ => by
    have hZd := hZ.mono hd₃ (by linarith)
    obtain ⟨hfin, hedge⟩ := drawing_strip_lines hZd hd₀.le (by linarith)
    refine (keepsMarks_levels (drawing_margin_plain hZd hd₀.le (by linarith)).1 hfin hedge
      (by linarith) (φ := fun y => 1 - y) (by fun_prop)
      (fun u _ t _ h => by simp only at h; linarith)
      hPA hPA' (M := 6) (fun p hp => hPfix p (.inr hp)) (fun p hp => hlev' p.1 p.2 hp)
      (up := ∅) (fun v hv z z' hzz hR haff => ?_)).congr_left fun q _ =>
        congrFun productMark_dagger_eq_levelMark q
    simpa [up'] using hdir v hv z z' hzz hR haff
  -- the picture of the mate shows the same diagram, or both show the same mark
  have agree : ∀ r ∈ W, ∀ Z : FoldedSequence f g,
      (r 2 ≤ s ∧ Z = Y) ∨ (s ≤ r 2 ∧ Z = X) →
      mateMark X Y (planePrism P r) = levelMark (Z.drawing FoldedLabel.glyph)
        (fun p => zigzagHeight 3 (3 - p.1) (max 0 (min 5 p.2))) up' (planePrism P r) := by
    intro r hr Z hside
    obtain ⟨hr2, j, hj⟩ := hW r hr
    by_cases htriv : r 0 ∈ Ioo (0 : ℝ) 1 ∧ r 1 ∈ Ioo (η - η ^ 2) (1 - η ^ 2)
    · have hne : r 2 ≠ s := fun e => by
        refine hj ?_
        rw [hB0, hB1]
        fin_cases j
        exacts [by simpa using htriv.1, by simpa using htriv.2,
          by simp [e, hs]; constructor <;> linarith]
      have k := key (r 1) ⟨by linarith [htriv.2.1], by linarith [htriv.2.2]⟩ (r 2) hr2 hne
      have e : (if 2 ≤ planePrism P r 1 ∨ 1 ≤ planePrism P r 1 ∧ planePrism P r 2 ≤ 5 / 2
          then X else Y) = Z := by
        rcases hside with ⟨hle, rfl⟩ | ⟨hle, rfl⟩
        · exact if_neg fun h => (k.1 h).not_ge hle
        · exact if_pos (k.2 (lt_of_le_of_ne hle (Ne.symm hne)))
      simp only [mateMark, e]
      rfl
    · have hh : r 0 ≤ 2 * η ∨ 1 - 2 * η ≤ r 0 ∨
          zigzagHeight 3 (3 - (P (r 1, r 2)).1) (max 0 (min 5 (P (r 1, r 2)).2)) ≤ 2 * η ∨
          1 - 2 * η ≤ zigzagHeight 3 (3 - (P (r 1, r 2)).1) (max 0 (min 5 (P (r 1, r 2)).2)) := by
        have h := hlev' (r 1) (r 2) hr2
        generalize zigzagHeight 3 (3 - (P (r 1, r 2)).1) (max 0 (min 5 (P (r 1, r 2)).2)) = w at h ⊢
        clear * - h htriv hη₀ hη hd₀ hd₁ hd₂ hη2
        grind
      have hplain : productMark FoldedLabel.glyph X
          ![r 0, zigzagHeight 3 (3 - (P (r 1, r 2)).1) (max 0 (min 5 (P (r 1, r 2)).2)), 0] =
          productMark FoldedLabel.glyph Y
            ![r 0, zigzagHeight 3 (3 - (P (r 1, r 2)).1) (max 0 (min 5 (P (r 1, r 2)).2)), 0] :=
        productMark_eq_of_margin (by linarith) (by linarith) hX hY hh
      have hZ : Z = X ∨ Z = Y := by rcases hside with ⟨-, h⟩ | ⟨-, h⟩ <;> simp [h]
      simp only [productMark, Matrix.cons_val_zero, Matrix.cons_val_one] at hplain
      simp only [mateMark, levelMark]
      rw [show planePrism P r 0 = r 0 from rfl, show planePrism P r 1 = (P (r 1, r 2)).1 from rfl,
        show planePrism P r 2 = (P (r 1, r 2)).2 from rfl]
      rcases hZ with rfl | rfl <;> split_ifs <;> first | rfl | rw [hplain]
  have h2 : IsPiecewiseAffine fun q : Fin 3 → ℝ => q 2 := IsPiecewiseAffine.id.apply 2
  refine KeepsMarks.of_cover (isPiecewiseAffine_planePrism (hPA))
    (isPiecewiseAffine_planePrism (hPA')) (κ := Fin 2)
    (g := ![fun q => max 0 (q 2 - s), fun q => max 0 (s - q 2)]) (fun i => ?_) (fun q _ => ?_)
    (fun i => ?_) hvol hvol'
  · fin_cases i
    exacts [(IsPiecewiseAffine.const 0).max (h2.sub (IsPiecewiseAffine.const s)),
      (IsPiecewiseAffine.const 0).max ((IsPiecewiseAffine.const s).sub h2)]
  · rcases le_total (q 2) s with h | h
    exacts [⟨0, by simp [h]⟩, ⟨1, by simp [h]⟩]
  refine ⟨planePrism P, ?_, fun _ _ _ => rfl⟩
  fin_cases i
  · refine (((levels hY).mono fun q hq => (hW q hq.1).1).congr_left fun q hq => ?_).congr_right
      fun q hq => agree q hq.1 Y (.inl ⟨?_, rfl⟩)
    · exact heightSwitch_of_le (by simpa using hq.2)
    · simpa using hq.2
  · refine (((levels hX).mono fun q hq => (hW q hq.1).1).congr_left fun q hq => ?_).congr_right
      fun q hq => agree q hq.1 X (.inr ⟨?_, rfl⟩)
    · have hle : s ≤ q 2 := by simpa using hq.2
      rcases hle.lt_or_eq with h | h
      · exact heightSwitch_of_lt h
      · rw [heightSwitch_of_le h.ge]
        obtain ⟨-, j, hj⟩ := hW q hq.1
        refine productMark_eq_of_margin (by linarith) (by linarith)
          (FoldedSequence.hasMargin_dagger hY (by linarith))
          (FoldedSequence.hasMargin_dagger hX (by linarith)) ?_
        rw [hB0, hB1] at hj
        fin_cases j <;> simp at hj ⊢
        · grind
        · grind
        · exact absurd (hj (by linarith)) (by linarith)
    · simpa using hq.2

end DefectTQFT

end
