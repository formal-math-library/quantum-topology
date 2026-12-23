/-
The plane cleared around the square of a field.
-/
import Canon.Lemmas.DefectTQFT.FRS.NormalForm.Bulk.LineMap
import Canon.Lemmas.DefectTQFT.FRS.NormalForm.Bulk.Shear
import Canon.Lemmas.DefectTQFT.FRS.NormalForm.Bulk.Frame
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Clearing around the square of the field

Two graphs over the verticals leave the square `[0, 4] × [1, 2]` through its bases.  An isotopy of
the plane with support near `[0, 4] × [0, 2]` makes both of them the line through the middle and
then spreads a small neighbourhood of the square over the image of the large rectangle of a frame
under a product of maps which are the identity on `[0, 4]` and on `[0, 2]`.

## Main definitions

* `DefectTQFT.FRS.fieldStar`: the square with the two graphs.

## Main results

* `DefectTQFT.FRS.exists_clearPlane`: the isotopy and the product map.
-/

open Set Metric Clasper
open scoped Manifold ContDiff Topology

noncomputable section

namespace DefectTQFT.FRS

/-- The square of the field with a graph below and one above. -/
def fieldStar (G₁ G₂ : ℝ → ℝ) : Set (ℝ × ℝ) :=
  fieldRect ∪ {q | q.2 ≤ 1 ∧ q.1 = G₁ q.2} ∪ {q | 2 ≤ q.2 ∧ q.1 = G₂ q.2}

/-- A rectangle has a neighbourhood which is a rectangle inside a given open set. -/
theorem exists_rect_subset {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) (h : Icc a b ×ˢ Icc c d ⊆ U) :
    ∃ e > (0 : ℝ), Icc (a - e) (b + e) ×ˢ Icc (c - e) (d + e) ⊆ U := by
  obtain ⟨e, he, hsub⟩ := (isCompact_Icc.prod isCompact_Icc).exists_cthickening_subset_open hU h
  have key : ∀ {l u x : ℝ}, l ≤ u → x ∈ Icc (l - e) (u + e) → ∃ p ∈ Icc l u, dist x p ≤ e :=
    fun {l u x} hlu hx => by
      rcases le_or_gt x l with h1 | h1
      · exact ⟨l, ⟨le_rfl, hlu⟩, abs_le.2 ⟨by linarith [hx.1], by linarith⟩⟩
      rcases le_or_gt u x with h2 | h2
      · exact ⟨u, ⟨hlu, le_rfl⟩, abs_le.2 ⟨by linarith, by linarith [hx.2]⟩⟩
      · exact ⟨x, ⟨h1.le, h2.le⟩, by simp [he.le]⟩
  refine ⟨e, he, fun q hq => hsub ?_⟩
  obtain ⟨p₁, hp₁, hd₁⟩ := key hab hq.1
  obtain ⟨p₂, hp₂, hd₂⟩ := key hcd hq.2
  refine mem_cthickening_of_dist_le q (p₁, p₂) e _ ⟨hp₁, hp₂⟩ ?_
  rw [Prod.dist_eq]
  exact max_le hd₁ hd₂

/-- A bump vanishes off its outer interval. -/
private theorem bump_eq_zero {c : ℝ} (φ : ContDiffBump c) {x : ℝ}
    (hx : x ∉ Icc (c - φ.rOut) (c + φ.rOut)) : φ x = 0 :=
  φ.zero_of_le_dist (not_lt.1 fun h => hx (by
    rw [Real.dist_eq, abs_lt] at h
    constructor <;> linarith [h.1, h.2]))

/-- A bump is one on its inner interval. -/
private theorem bump_eq_one {c : ℝ} (φ : ContDiffBump c) {x : ℝ}
    (hx : x ∈ Icc (c - φ.rIn) (c + φ.rIn)) : φ x = 1 :=
  φ.one_of_mem_closedBall (by
    rw [mem_closedBall, Real.dist_eq, abs_le]
    constructor <;> linarith [hx.1, hx.2])

/-- A displacement of the line cut down by a bump in another variable stays monotone. -/
private theorem neg_one_lt_mul_bump {c a : ℝ} (φ : ContDiffBump c) {x : ℝ} (ha : -1 < a) :
    -1 < a * φ x := by
  rcases le_or_gt 0 a with h | h
  · linarith [mul_nonneg h (φ.nonneg (x := x))]
  · nlinarith [φ.le_one (x := x), φ.nonneg (x := x)]

/-- **Straightening a graph**: an isotopy along the horizontals of a thin band makes the graph the
vertical at a given place, near the middle of the band. -/
theorem exists_straighten {a b x₁ y₀ ζ : ℝ} {G : ℝ → ℝ} (hG : ContDiff ℝ ∞ G)
    (h₀ : G y₀ ∈ Ioo a b) (h₁ : x₁ ∈ Ioo a b) (hζ : 0 < ζ) :
    ∃ ψ : SupportedIsotopy 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ),
      ψ.support ⊆ Ioo a b ×ˢ Ioo (y₀ - ζ) (y₀ + ζ) ∧ (∀ q, (ψ.toFun 1 q).2 = q.2) ∧
      (∀ y, StrictMono fun x => (ψ.toFun 1 (x, y)).1) ∧
      ∃ η > (0 : ℝ), ∀ y, |y - y₀| ≤ η → (ψ.toFun 1 (G y, y)).1 = x₁ := by
  obtain ⟨r, hr, hra, hrb⟩ : ∃ r > (0 : ℝ), a < G y₀ - r ∧ G y₀ + r < b :=
    ⟨min (G y₀ - a) (b - G y₀) / 2, half_pos (lt_min (by linarith [h₀.1]) (by linarith [h₀.2])),
      by linarith [min_le_left (G y₀ - a) (b - G y₀), h₀.1],
      by linarith [min_le_right (G y₀ - a) (b - G y₀), h₀.2]⟩
  let φ : ContDiffBump (G y₀) := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  have hφd : Continuous (deriv φ) :=
    ContDiff.continuous_deriv (n := ∞) φ.contDiff (by simp)
  obtain ⟨M, hM⟩ :=
    (φ.hasCompactSupport.deriv.isCompact_range hφd).isBounded.subset_closedBall (0 : ℝ)
  have hM' : ∀ x, |deriv φ x| ≤ M := fun x => by
    simpa [mem_closedBall_zero_iff] using hM (mem_range_self x)
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM' 0)
  obtain ⟨η₀, hη₀, hη₀G⟩ := Metric.continuousAt_iff.1 (hG.continuous.continuousAt (x := y₀))
    (min (r / 2) (1 / (M + 1))) (lt_min (half_pos hr) (by positivity))
  obtain ⟨η, hη, hη0, hηζ⟩ : ∃ η > (0 : ℝ), 2 * η < η₀ ∧ 2 * η < ζ :=
    ⟨min η₀ ζ / 4, div_pos (lt_min hη₀ hζ) four_pos,
      by linarith [min_le_left η₀ ζ], by linarith [min_le_right η₀ ζ]⟩
  let χ : ContDiffBump y₀ := ⟨η, 2 * η, hη, by linarith⟩
  have hχG : ∀ y, χ y ≠ 0 → |G y₀ - G y| < min (r / 2) (1 / (M + 1)) := fun y hy => by
    have h : y ∈ Icc (y₀ - 2 * η) (y₀ + 2 * η) := by_contra fun h => hy (bump_eq_zero χ h)
    rw [abs_sub_comm, ← Real.dist_eq]
    refine hη₀G ?_
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [h.1, h.2]
  obtain ⟨m, hm, hmd, -, ⟨S, hS, hSsub, hmout⟩, hmx⟩ := exists_movePointLine h₀ h₁
  obtain ⟨ψ₁, hs₁, h₁', hm₁⟩ := exists_shearX
    (g := fun q : ℝ × ℝ => (G y₀ - G q.2) * φ q.1 * χ q.2)
    (((contDiff_const.sub (hG.comp contDiff_snd)).mul (φ.contDiff.comp contDiff_fst)).mul
      (χ.contDiff.comp contDiff_snd))
    ((isCompact_Icc (a := G y₀ - r) (b := G y₀ + r)).prod
      (isCompact_Icc (a := y₀ - 2 * η) (b := y₀ + 2 * η)))
    (fun q hq => by
      rcases not_and_or.1 hq with h | h
      · simp [bump_eq_zero φ h]
      · simp [bump_eq_zero χ h])
    fun x y => by
      simp only [deriv_mul_const_field, deriv_const_mul_field]
      rcases eq_or_ne (χ y) 0 with h | h
      · simp [h]
      refine neg_one_lt_mul_bump χ ?_
      have h2 : |G y₀ - G y| * |deriv φ x| ≤ 1 / (M + 1) * M :=
        mul_le_mul ((hχG y h).le.trans (min_le_right _ _)) (hM' x) (abs_nonneg _) (by positivity)
      have h3 : 1 / (M + 1) * M < 1 := by
        rw [div_mul_eq_mul_div, one_mul, div_lt_one (by positivity)]
        linarith
      linarith [neg_abs_le ((G y₀ - G y) * deriv φ x), abs_mul (G y₀ - G y) (deriv φ x)]
  obtain ⟨ψ₂, hs₂, h₂', hm₂⟩ := exists_shearX (g := fun q : ℝ × ℝ => m q.1 * χ q.2)
    ((hm.comp contDiff_fst).mul (χ.contDiff.comp contDiff_snd))
    (hS.prod (isCompact_Icc (a := y₀ - 2 * η) (b := y₀ + 2 * η)))
    (fun q hq => by
      rcases not_and_or.1 hq with h | h
      · simp [hmout _ h]
      · simp [bump_eq_zero χ h])
    fun x y => by
      simp only [deriv_mul_const_field]
      exact neg_one_lt_mul_bump χ (hmd x)
  refine ⟨ψ₁.trans ψ₂, ?_, fun q => by simp [h₁', h₂'], fun y x x' hx => ?_, η, hη,
    fun y hy => ?_⟩
  · rw [SupportedIsotopy.trans_support, hs₁, hs₂]
    rintro q (⟨hx, hy⟩ | ⟨hx, hy⟩)
    · exact ⟨⟨hra.trans_le hx.1, hx.2.trans_lt hrb⟩, by linarith [hy.1], by linarith [hy.2]⟩
    · exact ⟨hSsub hx, by linarith [hy.1], by linarith [hy.2]⟩
  · simp only [SupportedIsotopy.trans_toFun, h₁', h₂']
    exact hm₂ 1 y (hm₁ 1 y hx)
  · obtain ⟨hy1, hy2⟩ := abs_le.1 hy
    have hχ1 : χ y = 1 := bump_eq_one χ (show y ∈ Icc (y₀ - η) (y₀ + η) from
      ⟨by linarith, by linarith⟩)
    have hG1 := abs_lt.1 ((hχG y (by simp [hχ1])).trans_le (min_le_left _ _))
    have hφ1 : φ (G y) = 1 := bump_eq_one φ (show G y ∈ Icc (G y₀ - r / 2) (G y₀ + r / 2) from
      ⟨by linarith [hG1.2], by linarith [hG1.1]⟩)
    simp [h₁', h₂', hχ1, hφ1, hmx]

/-- **A squeeze of the plane**: fixed near the square of the field, it brings a larger rectangle
close to the square and keeps the line through the middle. -/
theorem exists_squeezePlane {δ e : ℝ} (he : 0 < e) (heδ : e ≤ δ) :
    ∃ ψ : SupportedIsotopy 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ),
      ψ.support ⊆ Icc (-(2 * δ)) (4 + 2 * δ) ×ˢ Icc (-(2 * δ)) (2 + 2 * δ) ∧
      (∀ t, ∀ q ∈ Icc (-(e / 4)) (4 + e / 4) ×ˢ Icc (1 - e / 4) (2 + e / 4), ψ.toFun t q = q) ∧
      ∀ q ∈ Icc (-δ) (4 + δ) ×ˢ Icc (-δ) (2 + δ),
        ψ.toFun 1 q ∈ Icc (-e) (4 + e) ×ˢ Icc (1 - e) (2 + e) ∧
          ((ψ.toFun 1 q).1 = 2 ↔ q.1 = 2) := by
  have hδ : 0 < δ := he.trans_le heδ
  obtain ⟨g₁, hg₁, hd₁, hm₁, hfix₁, hout₁, hin₁⟩ := exists_squeezeLine
    (a' := -(2 * δ)) (a := -δ) (l := -(e / 4)) (u := 4 + e / 4) (b := 4 + δ)
    (b' := 4 + 2 * δ) (δ := e / 2) (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith)
  obtain ⟨g₂, hg₂, hd₂, -, hfix₂, hout₂, hin₂⟩ := exists_squeezeLine
    (a' := -(2 * δ)) (a := -δ) (l := 1 - e / 4) (u := 2 + e / 4) (b := 2 + δ)
    (b' := 2 + 2 * δ) (δ := e / 2) (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith)
  let ω₁ : ContDiffBump (2 : ℝ) := ⟨2 + δ, 2 + 2 * δ, by linarith, by linarith⟩
  let ω₂ : ContDiffBump (3 / 2 : ℝ) := ⟨1 / 2 + e, 1 / 2 + 2 * e, by linarith, by linarith⟩
  have hω₁ : ω₁.rIn = 2 + δ ∧ ω₁.rOut = 2 + 2 * δ := ⟨rfl, rfl⟩
  have hω₂ : ω₂.rIn = 1 / 2 + e ∧ ω₂.rOut = 1 / 2 + 2 * e := ⟨rfl, rfl⟩
  obtain ⟨A, hsA, hA, -⟩ := exists_shearY (g := fun q : ℝ × ℝ => g₂ q.2 * ω₁ q.1)
    ((hg₂.comp contDiff_snd).mul (ω₁.contDiff.comp contDiff_fst))
    ((isCompact_Icc (a := -(2 * δ)) (b := 4 + 2 * δ)).prod
      (isCompact_Icc (a := -(2 * δ)) (b := 2 + 2 * δ)))
    (fun q hq => by
      rcases not_and_or.1 hq with h | h
      · simp [bump_eq_zero ω₁ (x := q.1) fun h' =>
          h ⟨by linarith [h'.1, hω₁.2], by linarith [h'.2, hω₁.2]⟩]
      · simp [hout₂ _ fun h' => h (Ioo_subset_Icc_self h')])
    fun x y => by
      simp only [deriv_mul_const_field]
      exact neg_one_lt_mul_bump ω₁ (hd₂ y)
  obtain ⟨B, hsB, hB, -⟩ := exists_shearX (g := fun q : ℝ × ℝ => g₁ q.1 * ω₂ q.2)
    ((hg₁.comp contDiff_fst).mul (ω₂.contDiff.comp contDiff_snd))
    ((isCompact_Icc (a := -(2 * δ)) (b := 4 + 2 * δ)).prod
      (isCompact_Icc (a := -(2 * δ)) (b := 2 + 2 * δ)))
    (fun q hq => by
      rcases not_and_or.1 hq with h | h
      · simp [hout₁ _ fun h' => h (Ioo_subset_Icc_self h')]
      · simp [bump_eq_zero ω₂ (x := q.2) fun h' =>
          h ⟨by linarith [h'.1, hω₂.2], by linarith [h'.2, hω₂.2]⟩])
    fun x y => by
      simp only [deriv_mul_const_field]
      exact neg_one_lt_mul_bump ω₂ (hd₁ x)
  refine ⟨A.trans B, ?_, fun t q hq => ?_, fun q hq => ?_⟩
  · rw [SupportedIsotopy.trans_support, hsA, hsB, union_self]
  · simp [hA, hB, hfix₁ _ hq.1, hfix₂ _ hq.2]
  · have h1 : ω₁ q.1 = 1 := bump_eq_one ω₁
      ⟨by linarith [hq.1.1, hω₁.1], by linarith [hq.1.2, hω₁.1]⟩
    have hy := hin₂ _ hq.2
    have h2 : ω₂ (q.2 + g₂ q.2) = 1 := bump_eq_one ω₂
      ⟨by linarith [hy.1, hω₂.1], by linarith [hy.2, hω₂.1]⟩
    have e1 : (A.trans B).toFun 1 q = (q.1 + g₁ q.1, q.2 + g₂ q.2) := by simp [hA, hB, h1, h2]
    rw [e1]
    have hx := hin₁ _ hq.1
    refine ⟨⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, by linarith [hy.1], by linarith [hy.2]⟩, ?_⟩
    have h3 : (2 : ℝ) + g₁ 2 = 2 := by rw [hfix₁ 2 ⟨by linarith, by linarith⟩, add_zero]
    exact ⟨fun h => hm₁.injective (h.trans h3.symm), fun h => by simpa [h] using h3⟩

/-- An increasing map of the line which is the identity around `[0, u]` and squeezes a large
interval into a small neighbourhood of it. -/
theorem exists_frameAxis {a b u δ : ℝ} (ha : a < 0) (hu : 0 ≤ u) (hb : u < b) (hδ : 0 < δ)
    (hδa : a ≤ -δ) (hδb : u + δ ≤ b) :
    ∃ c : ℝ → ℝ, ContDiff ℝ ∞ c ∧ (∀ x, 0 < deriv c x) ∧ StrictMono c ∧
      (∀ x ∈ Icc 0 u, c x = x ∧ deriv c x = 1) ∧ MapsTo c (Icc a b) (Icc (-δ) (u + δ)) := by
  obtain ⟨g, hg, hd, hm, hf, -, hi⟩ := exists_squeezeLine (a' := a - 1) (a := a) (l := -(δ / 2))
    (u := u + δ / 2) (b := b) (b' := b + 1) (δ := δ / 2) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith)
  refine ⟨fun x => x + g x, contDiff_id.add hg, fun x => ?_, hm, fun x hx => ?_, fun x hx => ?_⟩
  · rw [(((hasDerivAt_id' x).fun_add ((hg.differentiable (by simp) x).hasDerivAt))).deriv]
    linarith [hd x]
  · have hx' : x ∈ Ioo (-(δ / 2)) (u + δ / 2) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    refine ⟨by simp [hf x (Ioo_subset_Icc_self hx')], ?_⟩
    have hev : (fun x => x + g x) =ᶠ[𝓝 x] id := by
      filter_upwards [isOpen_Ioo.mem_nhds hx'] with z hz
      simp [hf z (Ioo_subset_Icc_self hz)]
    rw [hev.deriv_eq, deriv_id]
  · have h := hi x hx
    exact ⟨by linarith [h.1], by linarith [h.2]⟩

/-- **The plane cleared around the square of the field.** -/
theorem exists_clearPlane {O U : Set (ℝ × ℝ)} (hO : IsOpen O)
    (hsub : Icc (0 : ℝ) 4 ×ˢ Icc (0 : ℝ) 2 ⊆ O) (hU : IsOpen U) (hUsub : fieldRect ⊆ U)
    {G₁ G₂ : ℝ → ℝ} (hG₁ : ContDiff ℝ ∞ G₁) (hG₂ : ContDiff ℝ ∞ G₂) (h₁ : G₁ 1 ∈ Ioo 1 3)
    (h₂ : G₂ 2 ∈ Ioo 0 4) :
    ∃ (ψ : SupportedIsotopy 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) (c₁ c₂ : ℝ → ℝ), ψ.support ⊆ O ∧
      ContDiff ℝ ∞ c₁ ∧ ContDiff ℝ ∞ c₂ ∧ (∀ x, 0 < deriv c₁ x) ∧ (∀ x, 0 < deriv c₂ x) ∧
      (∀ x ∈ Icc (0 : ℝ) 4, c₁ x = x ∧ deriv c₁ x = 1) ∧
      (∀ y ∈ Icc (0 : ℝ) 2, c₂ y = y ∧ deriv c₂ y = 1) ∧
      (∀ above, ∀ᶠ q in 𝓝 ((columnSlot above, 1) : ℝ × ℝ), ∀ t, ψ.toFun t q = q) ∧
      (∀ q ∈ fieldRect, (ψ.toFun 1 q).2 = q.2) ∧
      (∀ y ∈ Icc (1 : ℝ) 2, (ψ.toFun 1 (0, y)).1 = 0 ∧ (ψ.toFun 1 (4, y)).1 = 4 ∧
        StrictMonoOn (fun x => (ψ.toFun 1 (x, y)).1) (Icc 0 4)) ∧
      ∀ q ∈ frameRect, (c₁ q.1, c₂ q.2) ∈ O ∧ ψ.invFun 1 (c₁ q.1, c₂ q.2) ∈ U ∧
        (ψ.invFun 1 (c₁ q.1, c₂ q.2) ∈ fieldStar G₁ G₂ ↔ q ∈ fieldRect ∨ q.1 = 2) := by
  obtain ⟨S₁, hS₁, hy₁, hm₁, η₁, hη₁, hst₁⟩ := exists_straighten (a := 1) (b := 3) (x₁ := 2)
    (y₀ := 1) (ζ := 1 / 2) hG₁ h₁ (by norm_num) (by norm_num)
  obtain ⟨e₀, he₀, hO'⟩ := exists_rect_subset (by norm_num) (by norm_num) hO hsub
  obtain ⟨ζ, hζ, hζ₁, hζ₂⟩ : ∃ ζ > (0 : ℝ), ζ ≤ 1 / 2 ∧ ζ ≤ e₀ :=
    ⟨min (1 / 2) e₀, lt_min (by norm_num) he₀, min_le_left _ _, min_le_right _ _⟩
  obtain ⟨S₂, hS₂, hy₂, hm₂, η₂, hη₂, hst₂⟩ := exists_straighten (a := 0) (b := 4) (x₁ := 2)
    (y₀ := 2) (ζ := ζ) hG₂ h₂ (by norm_num) hζ
  obtain ⟨e₁, he₁, hU'⟩ := exists_rect_subset (by norm_num) (by norm_num) hU hUsub
  obtain ⟨δ, hδ, hδ₀, hδ₁⟩ : ∃ δ > (0 : ℝ), 2 * δ ≤ e₀ ∧ δ ≤ 1 / 4 :=
    ⟨min (e₀ / 2) (1 / 4), lt_min (half_pos he₀) (by norm_num),
      by linarith [min_le_left (e₀ / 2) (1 / 4)], min_le_right _ _⟩
  obtain ⟨e, he, heδ, he₁', heη₁, heη₂⟩ :
      ∃ e > (0 : ℝ), e ≤ δ ∧ e ≤ e₁ ∧ e ≤ η₁ ∧ e ≤ η₂ :=
    ⟨min (min δ e₁) (min η₁ η₂), lt_min (lt_min hδ he₁) (lt_min hη₁ hη₂),
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  obtain ⟨C, hCs, hCfix, hC⟩ := exists_squeezePlane he heδ
  obtain ⟨c₁, hc₁, hd₁, hcm₁, hid₁, hin₁⟩ := exists_frameAxis (a := -10) (b := 12) (u := 4)
    (δ := δ)
    (by norm_num) (by norm_num) (by norm_num) hδ (by linarith) (by linarith)
  obtain ⟨c₂, hc₂, hd₂, hcm₂, hid₂, hin₂⟩ := exists_frameAxis (a := -12) (b := 10) (u := 2)
    (δ := δ)
    (by norm_num) (by norm_num) (by norm_num) hδ (by linarith) (by linarith)
  set S := S₁.trans S₂ with hS
  have hSsupp : S.support ⊆ Ioo 0 4 ×ˢ Ioo (1 / 2) (5 / 2) := by
    rintro q (h | h)
    · obtain ⟨⟨a, b⟩, c, d⟩ := hS₁ h
      exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    · obtain ⟨⟨a, b⟩, c, d⟩ := hS₂ h
      exact ⟨⟨a, b⟩, by linarith, by linarith⟩
  have hSy : ∀ q, (S.toFun 1 q).2 = q.2 := fun q => (hy₂ _).trans (hy₁ q)
  have hSm : ∀ y, StrictMono fun x => (S.toFun 1 (x, y)).1 := fun y x x' hx => by
    have e : ∀ x, S₁.toFun 1 (x, y) = ((S₁.toFun 1 (x, y)).1, y) := fun x => Prod.ext rfl (hy₁ _)
    simp only [hS, SupportedIsotopy.trans_toFun]
    rw [e x, e x']
    exact hm₂ y (hm₁ y hx)
  have hSout : ∀ q : ℝ × ℝ, q.1 ∉ Ioo (0 : ℝ) 4 → S.toFun 1 q = q := fun q hq =>
    S.fixed 1 q fun h => hq (hSsupp h).1
  have hSin : ∀ q : ℝ × ℝ, (S.toFun 1 q).1 ∈ Icc (0 : ℝ) 4 ↔ q.1 ∈ Icc (0 : ℝ) 4 := fun q => by
    by_cases h : q ∈ S.support
    · exact iff_of_true (Ioo_subset_Icc_self (hSsupp (S.mapsTo_support 1 h)).1)
        (Ioo_subset_Icc_self (hSsupp h).1)
    · rw [S.fixed 1 q h]
  have hCinv : ∀ t, ∀ q ∈ Icc (-(e / 4)) (4 + e / 4) ×ˢ Icc (1 - e / 4) (2 + e / 4),
      C.invFun t q = q := fun t q hq => by
    conv_lhs => rw [← hCfix t q hq]
    exact C.left_inv t q
  have hrect : fieldRect ⊆ Icc (-(e / 4)) (4 + e / 4) ×ˢ Icc (1 - e / 4) (2 + e / 4) :=
    fun q hq => ⟨⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩, by linarith [hq.2.1],
      by linarith [hq.2.2]⟩
  have hψrect : ∀ q ∈ fieldRect, (S.trans C.symm).toFun 1 q = S.toFun 1 q := fun q hq =>
    hCinv 1 _ (hrect ⟨(hSin q).2 hq.1, by rw [hSy]; exact hq.2⟩)
  refine ⟨S.trans C.symm, c₁, c₂, ?_, hc₁, hc₂, hd₁, hd₂, hid₁, hid₂, fun above => ?_,
    fun q hq => by rw [hψrect q hq]; exact hSy q, fun y hy => ?_, fun q hq => ?_⟩
  · rintro q (h | h) <;> refine hO' ?_
    · rcases h with h | h
      · obtain ⟨⟨a, b⟩, c, d⟩ := hS₁ h
        exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
      · obtain ⟨⟨a, b⟩, c, d⟩ := hS₂ h
        exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    · obtain ⟨⟨a, b⟩, c, d⟩ := hCs h
      exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  · have hslot : 1 ≤ columnSlot above ∧ columnSlot above ≤ 3 ∧
        (columnSlot above ≤ 1 ∨ 3 ≤ columnSlot above) := by
      cases above <;> norm_num [columnSlot]
    have hnot₁ : ((columnSlot above, 1) : ℝ × ℝ) ∉ S₁.support := fun h => by
      rcases hslot.2.2 with e' | e' <;> linarith [(hS₁ h).1.1, (hS₁ h).1.2]
    have hnot₂ : ((columnSlot above, 1) : ℝ × ℝ) ∉ S₂.support := fun h => by
      linarith [(hS₂ h).2.1]
    filter_upwards [S₁.isCompact_support.isClosed.isOpen_compl.mem_nhds hnot₁,
      S₂.isCompact_support.isClosed.isOpen_compl.mem_nhds hnot₂,
      (isOpen_Ioo.prod isOpen_Ioo).mem_nhds (show ((columnSlot above, 1) : ℝ × ℝ) ∈
        Ioo (-(e / 4)) (4 + e / 4) ×ˢ Ioo (1 - e / 4) (2 + e / 4) from
          ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩)] with q h1 h2 h3
    intro t
    show C.invFun t (S₂.toFun t (S₁.toFun t q)) = q
    rw [S₁.fixed t q h1, S₂.fixed t q h2,
      hCinv t q ⟨Ioo_subset_Icc_self h3.1, Ioo_subset_Icc_self h3.2⟩]
  · have hmem : ∀ x ∈ Icc (0 : ℝ) 4, ((x, y) : ℝ × ℝ) ∈ fieldRect := fun x hx => ⟨hx, hy⟩
    refine ⟨?_, ?_, fun x hx x' hx' hlt => ?_⟩
    · rw [hψrect _ (hmem 0 ⟨le_rfl, by norm_num⟩), hSout _ (by simp)]
    · rw [hψrect _ (hmem 4 ⟨by norm_num, le_rfl⟩), hSout _ (by simp)]
    · simp only [hψrect _ (hmem x hx), hψrect _ (hmem x' hx')]
      exact hSm y hlt
  · have hp : ((c₁ q.1, c₂ q.2) : ℝ × ℝ) ∈ Icc (-δ) (4 + δ) ×ˢ Icc (-δ) (2 + δ) :=
      ⟨hin₁ hq.1, hin₂ hq.2⟩
    set p : ℝ × ℝ := (c₁ q.1, c₂ q.2) with hpdef
    set z := C.toFun 1 p with hzdef
    obtain ⟨hz, hz2⟩ := hC p hp
    set w := S.invFun 1 z with hwdef
    have hwz : S.toFun 1 w = z := S.right_inv 1 z
    have hwy : w.2 = z.2 := by rw [← hwz, hSy]
    refine ⟨hO' ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, by linarith [hp.2.1],
      by linarith [hp.2.2]⟩, ?_, ?_⟩
    · refine hU' (show w ∈ _ from ⟨?_, by linarith [hz.2.1], by linarith [hz.2.2]⟩)
      by_cases h : w.1 ∈ Icc (0 : ℝ) 4
      · exact ⟨by linarith [h.1], by linarith [h.2]⟩
      · rw [← hSout w fun h' => h (Ioo_subset_Icc_self h'), hwz]
        exact ⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩
    have hx2 : z.1 = 2 ↔ q.1 = 2 := by
      have e' : c₁ 2 = 2 := (hid₁ 2 ⟨by norm_num, by norm_num⟩).1
      exact hz2.trans ⟨fun h => hcm₁.injective (h.trans e'.symm), fun h => by rwa [hpdef, h]⟩
    have hzq : z ∈ fieldRect ↔ q ∈ fieldRect := by
      have key : ∀ v ∈ fieldRect, ((c₁ v.1, c₂ v.2) : ℝ × ℝ) = v := fun v hv => Prod.ext
        (hid₁ _ hv.1).1 (hid₂ _ ⟨by linarith [hv.2.1], hv.2.2⟩).1
      refine ⟨fun h => ?_, fun h => ?_⟩
      · have hpz : p = z := by
          conv_lhs => rw [← C.left_inv 1 p]
          exact hCinv 1 z (hrect h)
        have h' := hpz.trans (key z h).symm
        rwa [Prod.ext (hcm₁.injective (congrArg Prod.fst h'))
          (hcm₂.injective (congrArg Prod.snd h'))]
      · rwa [hzdef, hpdef, key q h, hCfix 1 q (hrect h)]
    rw [← hzq, ← hx2]
    show w ∈ fieldStar G₁ G₂ ↔ _
    have e2 : (S.toFun 1 (w.1, z.2)).1 = z.1 := by rw [← hwy, Prod.mk.eta, hwz]
    have hlow : z.2 ≤ 1 → (w.1 = G₁ z.2 ↔ z.1 = 2) := fun h => by
      have e1 : (S.toFun 1 (G₁ z.2, z.2)).1 = 2 := by
        show (S₂.toFun 1 (S₁.toFun 1 _)).1 = 2
        rw [S₂.fixed 1 _ fun h' => by
          have h'' := (hS₂ h').2.1
          rw [hy₁] at h''
          linarith]
        exact hst₁ _ (abs_le.2 ⟨by linarith [hz.2.1], by linarith⟩)
      exact ⟨fun h1 => by rw [← e2, h1, e1], fun h1 => (hSm z.2).injective (by simp [e1, e2, h1])⟩
    have hhigh : 2 ≤ z.2 → (w.1 = G₂ z.2 ↔ z.1 = 2) := fun h => by
      have e1 : (S.toFun 1 (G₂ z.2, z.2)).1 = 2 := by
        show (S₂.toFun 1 (S₁.toFun 1 _)).1 = 2
        rw [S₁.fixed 1 _ fun h' => by
          have h'' : z.2 < 1 + 1 / 2 := (hS₁ h').2.2
          linarith]
        exact hst₂ _ (abs_le.2 ⟨by linarith, by linarith [hz.2.2]⟩)
      exact ⟨fun h1 => by rw [← e2, h1, e1], fun h1 => (hSm z.2).injective (by simp [e1, e2, h1])⟩
    have hwx : w.1 ∈ Icc (0 : ℝ) 4 ↔ z.1 ∈ Icc (0 : ℝ) 4 := by rw [← hSin w, hwz]
    simp only [fieldStar, fieldRect, mem_union, mem_prod, mem_ofPred_eq, hwy, hwx]
    constructor
    · rintro ((h | ⟨h, h'⟩) | ⟨h, h'⟩)
      exacts [Or.inl h, Or.inr ((hlow h).1 h'), Or.inr ((hhigh h).1 h')]
    · rintro (h | h)
      · exact Or.inl (Or.inl h)
      rcases le_or_gt z.2 1 with h' | h'
      · exact Or.inl (Or.inr ⟨h', (hlow h').2 h⟩)
      rcases le_or_gt 2 z.2 with h'' | h''
      · exact Or.inr ⟨h'', (hhigh h'').2 h⟩
      · exact Or.inl (Or.inl ⟨⟨by linarith, by linarith⟩, h'.le, h''.le⟩)

end DefectTQFT.FRS

end
