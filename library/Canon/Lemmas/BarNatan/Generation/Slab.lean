/-
The part of a cobordism between two heights as a morphism.
-/
import Canon.Lemmas.BarNatan.DiskCob3.CrossingFunction
import Canon.Lemmas.BarNatan.Generation.ZeroSurface

/-!
# Slabs of a cobordism

Let a cobordism be the zero set of a function.  Its part between two regular levels, stretched to
the height of the cylinder, is a cobordism between the smoothings at these levels, and these parts
are composed as they should.

## Main definitions

* `BarNatan.DiskCob3.IsDefining.slab hF ha hb hab`: the morphism from the level `b` to the level
  `a`.

## Main results

* `BarNatan.DiskCob3.IsDefining.slab_comp_slab`: the composite of two parts.
* `BarNatan.DiskCob3.IsDefining.homMk_eq_slab`: the whole cobordism.
-/

open Set Metric Topology Filter CategoryTheory
open scoped ContDiff

noncomputable section

namespace BarNatan.DiskCob3

open CylinderCobordism (solidCylinder)
open EmbeddedCob3 (mem_solidCylinder stack)
open Real (smoothTransition deriv_smoothTransition_pos)

variable {B : Set ℂ} {r ε : ℝ} {F : ℂ × ℝ → ℝ} {η η' : ℝ → ℝ} {a b c : ℝ}

/-- The heights `η` rise, and they stand still at regular levels only. -/
structure IsRising (F : ℂ × ℝ → ℝ) (η : ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ η
  deriv_nonneg : ∀ t, 0 ≤ deriv η t
  regular : ∀ t, 0 < deriv η t ∨ IsRegularLevel F (η t)

/-- A function with regular zeros, read at rising heights, has regular zeros. -/
theorem IsRising.fderiv_ne_zero (hF : ContDiff ℝ ∞ F) (hreg : ∀ p, F p = 0 → fderiv ℝ F p ≠ 0)
    (hη : IsRising F η) {p : ℂ × ℝ} (hp : F (p.1, η p.2) = 0) :
    fderiv ℝ (fun q : ℂ × ℝ => F (q.1, η q.2)) p ≠ 0 := by
  have hd : Differentiable ℝ F := hF.differentiable (by simp)
  have hη' : HasFDerivAt (fun q : ℂ × ℝ => η q.2)
      (deriv η p.2 • ContinuousLinearMap.snd ℝ ℂ ℝ) p :=
    ((hη.contDiff.differentiable (by simp) p.2).hasDerivAt).comp_hasFDerivAt p hasFDerivAt_snd
  have h := (hd (p.1, η p.2)).hasFDerivAt.comp p (hasFDerivAt_fst.prodMk hη')
  have h' : ∀ v s, fderiv ℝ (fun q : ℂ × ℝ => F (q.1, η q.2)) p (v, s) =
      fderiv ℝ F (p.1, η p.2) (v, deriv η p.2 * s) := fun v s => by
    rw [show (fun q : ℂ × ℝ => F (q.1, η q.2)) = F ∘ fun q : ℂ × ℝ => (q.1, η q.2) from rfl,
      h.fderiv]
    rfl
  intro h0
  rcases hη.regular p.2 with hpos | hl
  · refine hreg _ hp (ContinuousLinearMap.ext fun ⟨v, s⟩ => ?_)
    have := h' v (s / deriv η p.2)
    rw [h0, mul_div_cancel₀ _ hpos.ne'] at this
    exact this.symm
  · refine hl p.1 hp (ContinuousLinearMap.ext fun v => ?_)
    have h2 := h' v 0
    rw [h0, mul_zero] at h2
    rw [fderiv_level (hd _)]
    exact h2.symm

/-- A defining function, read at rising heights, is a defining function. -/
theorem IsDefining.comp_rising (hF : IsDefining B r ε F) (hη : IsRising F η) {δ : ℝ} (hδ : 0 < δ)
    (htop : ∀ z t, 1 - δ ≤ t → (F (z, η t) = 0 ↔ F (z, η 1) = 0))
    (hbottom : ∀ z t, t ≤ δ → (F (z, η t) = 0 ↔ F (z, η 0) = 0)) :
    IsDefining B r δ fun p => F (p.1, η p.2) where
  finite := hF.finite
  subset_sphere := hF.subset_sphere
  lt_one := hF.lt_one
  pos := hδ
  contDiff := hF.contDiff.comp (contDiff_fst.prodMk (hη.contDiff.comp contDiff_snd))
  regular _ hp := hη.fderiv_ne_zero hF.contDiff hF.regular hp
  wall z t hz := hF.wall z (η t) hz
  top := htop
  bottom := hbottom

/-- Two ways to rise between the same ends give isotopic surfaces, if at each moment one of them
rises or both are at the same height. -/
theorem IsDefining.isotopic_of_rising (hF : IsDefining B r ε F) (hη : IsRising F η)
    (hη' : IsRising F η') (h : ∀ t, 0 < deriv η t ∨ 0 < deriv η' t ∨ η t = η' t) {δ : ℝ}
    (hδ : 0 < δ) (hends : ∀ s ∈ Icc (0 : ℝ) 1, ∀ z t, t < δ ∨ 1 - δ < t →
      (F (z, (1 - s) * η t + s * η' t) = 0 ↔ F (z, η t) = 0)) :
    Isotopic (zeroSurface fun p => F (p.1, η p.2)) (zeroSurface fun p => F (p.1, η' p.2)) := by
  have hs : ∀ s ∈ Icc (0 : ℝ) 1, IsRising F fun t => (1 - s) * η t + s * η' t := by
    intro s hs
    have hd : ∀ t, deriv (fun t => (1 - s) * η t + s * η' t) t =
        (1 - s) * deriv η t + s * deriv η' t := fun t =>
      (((hη.contDiff.differentiable (by simp) t).hasDerivAt.const_mul (1 - s)).add
        ((hη'.contDiff.differentiable (by simp) t).hasDerivAt.const_mul s)).deriv
    have h0 : 0 ≤ 1 - s := sub_nonneg.2 hs.2
    refine ⟨(contDiff_const.mul hη.contDiff).add (contDiff_const.mul hη'.contDiff), fun t => ?_,
      fun t => ?_⟩
    · rw [hd]
      exact add_nonneg (mul_nonneg h0 (hη.deriv_nonneg t)) (mul_nonneg hs.1 (hη'.deriv_nonneg t))
    · rw [hd]
      rcases hs.1.eq_or_lt with rfl | hs0
      · simpa using hη.regular t
      rcases hs.2.eq_or_lt with rfl | hs1
      · simpa using hη'.regular t
      have h1 : 0 < 1 - s := sub_pos.2 hs1
      rcases h t with ht | ht | ht
      · exact Or.inl (add_pos_of_pos_of_nonneg (mul_pos h1 ht)
          (mul_nonneg hs.1 (hη'.deriv_nonneg t)))
      · exact Or.inl (add_pos_of_nonneg_of_pos (mul_nonneg h0 (hη.deriv_nonneg t))
          (mul_pos hs0 ht))
      · rcases hη.regular t with ht' | ht'
        · exact Or.inl (add_pos_of_pos_of_nonneg (mul_pos h1 ht')
            (mul_nonneg hs.1 (hη'.deriv_nonneg t)))
        · refine Or.inr ?_
          have : (1 - s) * η t + s * η' t = η t := by rw [← ht]; ring
          simpa only [this] using ht'
  have := isotopic_zeroSurface (F := fun s p => F (p.1, (1 - s) * η p.2 + s * η' p.2))
    (K := closedBall 0 r ×ˢ Icc δ (1 - δ)) ?_ ((isCompact_closedBall _ _).prod isCompact_Icc) ?_ ?_
    fun s h p hp => (hs s h).fderiv_ne_zero hF.contDiff hF.regular hp
  · simpa using this
  · have h2 : ContDiff ℝ ∞ fun p : ℝ × (ℂ × ℝ) => p.2.2 := contDiff_snd.comp contDiff_snd
    exact hF.contDiff.comp ((contDiff_fst.comp contDiff_snd).prodMk
      (((contDiff_const.sub contDiff_fst).mul (hη.contDiff.comp h2)).add
        (contDiff_fst.mul (hη'.contDiff.comp h2))))
  · rintro ⟨z, t⟩ ⟨hz, ht⟩
    exact mem_openCylinder.2 ⟨(mem_closedBall_zero_iff.1 hz).trans_lt hF.lt_one,
      hδ.trans_le ht.1, by linarith [ht.2]⟩
  · rintro s h ⟨z, t⟩ hp
    by_cases hz : r < ‖z‖
    · exact (hF.wall z _ hz).trans (hF.wall z _ hz).symm
    · have ht : t < δ ∨ 1 - δ < t := by
        by_contra! ht
        exact hp ⟨mem_closedBall_zero_iff.2 (not_lt.1 hz), ht⟩
      simpa using hends s h z t ht

/-! ### The ramp -/

theorem hasDerivAt_transition (k m a b t : ℝ) :
    HasDerivAt (fun t => a + smoothTransition (k * t - m) * (b - a))
      (deriv smoothTransition (k * t - m) * k * (b - a)) t := by
  have h4 : HasDerivAt smoothTransition (deriv smoothTransition (k * t - m)) (k * t - m) :=
    ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt
  refine (((h4.comp t (((hasDerivAt_id t).const_mul k).sub_const m)).mul_const
    (b - a)).const_add a).congr_deriv ?_
  ring

/-- The rise from `a` to `b` in the middle half of the unit interval. -/
def slope (a b t : ℝ) : ℝ := a + smoothTransition (2 * t - 1 / 2) * (b - a)

theorem deriv_slope (a b t : ℝ) :
    deriv (slope a b) t = deriv smoothTransition (2 * t - 1 / 2) * 2 * (b - a) :=
  (hasDerivAt_transition 2 (1 / 2) a b t).deriv

theorem deriv_ramp (a b t : ℝ) :
    deriv (ramp a b) t = deriv smoothTransition (3 * t - 1) * 3 * (b - a) :=
  (hasDerivAt_transition 3 1 a b t).deriv

theorem slope_of_le (ht : c ≤ 1 / 4) : slope a b c = a := by
  rw [slope, Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul, add_zero]

theorem slope_of_ge (ht : 3 / 4 ≤ c) : slope a b c = b := by
  rw [slope, Real.smoothTransition.one_of_one_le (by linarith), one_mul, add_sub_cancel]

theorem deriv_smoothTransition_nonneg (t : ℝ) : 0 ≤ deriv smoothTransition t :=
  Real.smoothTransition.monotone.deriv_nonneg

theorem deriv_ramp_nonneg (hab : a ≤ b) (t : ℝ) : 0 ≤ deriv (ramp a b) t := by
  rw [deriv_ramp]
  exact mul_nonneg (mul_nonneg (deriv_smoothTransition_nonneg _) (by norm_num)) (sub_nonneg.2 hab)

theorem deriv_ramp_pos (hab : a < b) {t : ℝ} (h : 1 / 3 < t) (h' : t < 2 / 3) :
    0 < deriv (ramp a b) t := by
  rw [deriv_ramp]
  exact mul_pos (mul_pos (deriv_smoothTransition_pos (by linarith) (by linarith)) (by norm_num))
    (sub_pos.2 hab)

theorem deriv_slope_pos (hab : a < b) {t : ℝ} (h : 1 / 4 < t) (h' : t < 3 / 4) :
    0 < deriv (slope a b) t := by
  rw [deriv_slope]
  exact mul_pos (mul_pos (deriv_smoothTransition_pos (by linarith) (by linarith)) (by norm_num))
    (sub_pos.2 hab)

theorem isRising_ramp (ha : IsRegularLevel F a) (hb : IsRegularLevel F b) (hab : a < b) :
    IsRising F (ramp a b) where
  contDiff := contDiff_ramp a b
  deriv_nonneg := deriv_ramp_nonneg hab.le
  regular t := by
    rcases le_or_gt t (1 / 3) with h | h
    · exact Or.inr (by rwa [ramp_of_le h])
    rcases lt_or_ge t (2 / 3) with h' | h'
    · exact Or.inl (deriv_ramp_pos hab h h')
    · exact Or.inr (by rwa [ramp_of_ge h'])

theorem isRising_slope (ha : IsRegularLevel F a) (hb : IsRegularLevel F b) (hab : a < b) :
    IsRising F (slope a b) where
  contDiff := contDiff_const.add ((Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const)).mul contDiff_const)
  deriv_nonneg t := by
    rw [deriv_slope]
    exact mul_nonneg (mul_nonneg (deriv_smoothTransition_nonneg _) (by norm_num))
      (sub_nonneg.2 hab.le)
  regular t := by
    rcases le_or_gt t (1 / 4) with h | h
    · exact Or.inr (by rwa [slope_of_le h])
    rcases lt_or_ge t (3 / 4) with h' | h'
    · exact Or.inl (deriv_slope_pos hab h h')
    · exact Or.inr (by rwa [slope_of_ge h'])

namespace IsDefining

theorem isDefining_ramp (hF : IsDefining B r ε F) (ha : IsRegularLevel F a)
    (hb : IsRegularLevel F b) (hab : a < b) :
    IsDefining B r (1 / 3) fun p => F (p.1, ramp a b p.2) :=
  hF.comp_rising (isRising_ramp ha hb hab) (by norm_num)
    (fun z t ht => by rw [ramp_of_ge (by linarith), ramp_of_ge (by norm_num)])
    fun z t ht => by rw [ramp_of_le ht, ramp_of_le (by norm_num)]

theorem isCobordism_slab (hF : IsDefining B r ε F) (ha : IsRegularLevel F a)
    (hb : IsRegularLevel F b) (hab : a < b) : IsCobordism (hF.level hb) (hF.level ha)
      (zeroSurface fun p => F (p.1, ramp a b p.2)) :=
  (hF.isDefining_ramp ha hb hab).isCobordism
    (fun z hz => by
      rw [ramp_of_ge (by norm_num)]
      exact (and_iff_right hz).symm)
    fun z hz => by
      rw [ramp_of_le (by norm_num)]
      exact (and_iff_right hz).symm

/-- The part of the surface between the regular levels `a` and `b`. -/
def slab (hF : IsDefining B r ε F) (ha : IsRegularLevel F a) (hb : IsRegularLevel F b)
    (hab : a < b) : hF.level hb ⟶ hF.level ha :=
  homMk _ (hF.isCobordism_slab ha hb hab)

/-- The parts of the surface between three levels are composed to the part between the outer two. -/
theorem slab_comp_slab (hF : IsDefining B r ε F) (ha : IsRegularLevel F a) (hb : IsRegularLevel F b)
    (hc : IsRegularLevel F c) (hab : a < b) (hbc : b < c) :
    hF.slab hb hc hbc ≫ hF.slab ha hb hab = hF.slab ha hc (hab.trans hbc) := by
  let η : ℝ → ℝ := fun t => ramp a b (2 * t) + ramp b c (2 * t - 1) - b
  have h1 : ∀ t, t ≤ 1 / 2 → η t = ramp a b (2 * t) := fun t ht => by
    simp only [η]
    rw [ramp_of_le (by linarith : 2 * t - 1 ≤ 1 / 3)]
    ring
  have h2 : ∀ t, 1 / 2 ≤ t → η t = ramp b c (2 * t - 1) := fun t ht => by
    simp only [η]
    rw [ramp_of_ge (by linarith : 2 / 3 ≤ 2 * t)]
    ring
  have hd : ∀ t, deriv η t = 2 * deriv (ramp a b) (2 * t) + 2 * deriv (ramp b c) (2 * t - 1) := by
    intro t
    have d1 : HasDerivAt (ramp a b) (deriv (ramp a b) (2 * t)) (2 * t) :=
      ((contDiff_ramp a b).differentiable (by simp) _).hasDerivAt
    have d2 : HasDerivAt (ramp b c) (deriv (ramp b c) (2 * t - 1)) (2 * t - 1) :=
      ((contDiff_ramp b c).differentiable (by simp) _).hasDerivAt
    have d3 : HasDerivAt (fun t : ℝ => 2 * t) 2 t := by simpa using (hasDerivAt_id t).const_mul 2
    refine (((d1.comp t d3).add (d2.comp t (d3.sub_const 1))).sub_const b).deriv.trans ?_
    ring
  have hη : IsRising F η := by
    refine ⟨(((contDiff_ramp a b).comp (contDiff_const.mul contDiff_id)).add
      ((contDiff_ramp b c).comp ((contDiff_const.mul contDiff_id).sub contDiff_const))).sub
      contDiff_const, fun t => ?_, fun t => ?_⟩
    · rw [hd]
      linarith [deriv_ramp_nonneg hab.le (2 * t), deriv_ramp_nonneg hbc.le (2 * t - 1)]
    · rw [hd]
      rcases le_total t (1 / 2) with ht | ht
      · rw [h1 t ht]
        refine ((isRising_ramp ha hb hab).regular (2 * t)).imp (fun h => ?_) id
        linarith [deriv_ramp_nonneg hbc.le (2 * t - 1)]
      · rw [h2 t ht]
        refine ((isRising_ramp hb hc hbc).regular (2 * t - 1)).imp (fun h => ?_) id
        linarith [deriv_ramp_nonneg hab.le (2 * t)]
  have hpos : ∀ t, 1 / 6 < t → t < 1 / 3 → 0 < deriv η t := fun t h h' => by
    rw [hd]
    linarith [deriv_ramp_pos hab (t := 2 * t) (by linarith) (by linarith),
      deriv_ramp_nonneg hbc.le (2 * t - 1)]
  have hpos' : ∀ t, 2 / 3 < t → t < 5 / 6 → 0 < deriv η t := fun t h h' => by
    rw [hd]
    linarith [deriv_ramp_pos hbc (t := 2 * t - 1) (by linarith) (by linarith),
      deriv_ramp_nonneg hab.le (2 * t)]
  have hac := hab.trans hbc
  have hη0 : ∀ t, t ≤ 1 / 6 → η t = a := fun t ht => by
    rw [h1 t (by linarith), ramp_of_le (by linarith)]
  have hη1 : ∀ t, 5 / 6 ≤ t → η t = c := fun t ht => by
    rw [h2 t (by linarith), ramp_of_ge (by linarith)]
  have i1 := hF.isotopic_of_rising hη (isRising_slope ha hc hac) (fun t => by
      rcases le_or_gt t (1 / 6) with h | h
      · exact Or.inr (Or.inr (by rw [hη0 t h, slope_of_le (by linarith)]))
      rcases lt_or_ge t (1 / 3) with h' | h'
      · exact Or.inl (hpos t h h')
      rcases le_or_gt t (2 / 3) with h'' | h''
      · exact Or.inr (Or.inl (deriv_slope_pos hac (by linarith) (by linarith)))
      rcases lt_or_ge t (5 / 6) with h3 | h3
      · exact Or.inl (hpos' t h'' h3)
      · exact Or.inr (Or.inr (by rw [hη1 t h3, slope_of_ge (by linarith)])))
    (δ := 1 / 6) (by norm_num) fun s _ z t ht => by
      rcases ht with ht | ht
      · rw [hη0 t ht.le, slope_of_le (by linarith)]
        ring_nf
      · rw [hη1 t (by linarith), slope_of_ge (by linarith)]
        ring_nf
  have i2 := hF.isotopic_of_rising (isRising_slope ha hc hac) (isRising_ramp ha hc hac) (fun t => by
      rcases le_or_gt t (1 / 4) with h | h
      · exact Or.inr (Or.inr (by rw [slope_of_le h, ramp_of_le (by linarith)]))
      rcases lt_or_ge t (3 / 4) with h' | h'
      · exact Or.inl (deriv_slope_pos hac h h')
      · exact Or.inr (Or.inr (by rw [slope_of_ge h', ramp_of_ge (by linarith)])))
    (δ := 1 / 4) (by norm_num) fun s _ z t ht => by
      rcases ht with ht | ht
      · rw [slope_of_le ht.le, ramp_of_le (by linarith)]
        ring_nf
      · rw [slope_of_ge (by linarith), ramp_of_ge (by linarith)]
        ring_nf
  rw [slab, slab, slab, homMk_comp_homMk, homMk_eq_homMk]
  convert i1.trans i2 using 1
  ext ⟨z, t⟩
  rw [EmbeddedCob3.mem_stack]
  simp only [zeroSurface, mem_ofPred_eq, mem_solidCylinder]
  rcases le_total t (1 / 2) with ht | ht
  · rw [h1 t ht]
    constructor
    · rintro (⟨⟨h, h', h''⟩, h0⟩ | ⟨⟨h, h', h''⟩, h0⟩)
      · exact ⟨⟨h, by linarith, by linarith⟩, h0⟩
      · obtain rfl : t = 1 / 2 := by linarith
        refine ⟨⟨h, by norm_num, by norm_num⟩, ?_⟩
        rw [ramp_of_le (by norm_num)] at h0
        rwa [ramp_of_ge (by norm_num)]
    · rintro ⟨⟨h, h', h''⟩, h0⟩
      exact Or.inl ⟨⟨h, by linarith, by linarith⟩, h0⟩
  · rw [h2 t ht]
    constructor
    · rintro (⟨⟨h, h', h''⟩, h0⟩ | ⟨⟨h, h', h''⟩, h0⟩)
      · obtain rfl : t = 1 / 2 := by linarith
        refine ⟨⟨h, by norm_num, by norm_num⟩, ?_⟩
        rw [ramp_of_ge (by norm_num)] at h0
        rwa [ramp_of_le (by norm_num)]
      · exact ⟨⟨h, by linarith, by linarith⟩, h0⟩
    · rintro ⟨⟨h, h', h''⟩, h0⟩
      exact Or.inr ⟨⟨h, by linarith, by linarith⟩, h0⟩

/-- A zero above and below which there are zeros is a regular zero of its level. -/
theorem fderiv_level_ne_zero (hF : IsDefining B r ε F) {z : ℂ} {t : ℝ}
    (ht : ∀ᶠ s in 𝓝 t, F (z, s) = 0) : fderiv ℝ (fun w => F (w, t)) z ≠ 0 := by
  intro h0
  have hd : HasFDerivAt F (fderiv ℝ F (z, t)) (z, t) :=
    (hF.contDiff.differentiable (by simp) _).hasFDerivAt
  refine hF.regular _ ht.self_of_nhds (ContinuousLinearMap.ext fun ⟨v, s⟩ => ?_)
  have h2 := (hd.comp t (hasFDerivAt_prodMk_right (𝕜 := ℝ) z t)).fderiv
  have h3 : fderiv ℝ (F ∘ fun s => (z, s)) t = 0 :=
    (EventuallyEq.fderiv_eq (f := fun _ : ℝ => (0 : ℝ)) ht).trans (by simp)
  rw [fderiv_level hd.differentiableAt] at h0
  have e1 : fderiv ℝ F (z, t) (v, 0) = 0 := DFunLike.congr_fun h0 v
  have e2 : fderiv ℝ F (z, t) (0, s) = 0 :=
    (DFunLike.congr_fun h2 s).symm.trans (DFunLike.congr_fun h3 s)
  have : ((v, s) : ℂ × ℝ) = (v, 0) + (0, s) := by simp
  rw [this, map_add, e1, e2, add_zero]
  rfl

/-- Near the bottom all levels are regular. -/
theorem isRegularLevel_of_lt (hF : IsDefining B r ε F) {t : ℝ} (ht : t < ε) : IsRegularLevel F t :=
  fun z hz => hF.fderiv_level_ne_zero <| by
    filter_upwards [Iio_mem_nhds ht] with s hs
    exact (hF.bottom z s (le_of_lt hs)).2 ((hF.bottom z t ht.le).1 hz)

/-- Near the top all levels are regular. -/
theorem isRegularLevel_of_gt (hF : IsDefining B r ε F) {t : ℝ} (ht : 1 - ε < t) :
    IsRegularLevel F t :=
  fun z hz => hF.fderiv_level_ne_zero <| by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact (hF.top z s (le_of_lt hs)).2 ((hF.top z t ht.le).1 hz)

theorem isRegularLevel_zero (hF : IsDefining B r ε F) : IsRegularLevel F 0 :=
  hF.isRegularLevel_of_lt hF.pos

theorem isRegularLevel_one (hF : IsDefining B r ε F) : IsRegularLevel F 1 :=
  hF.isRegularLevel_of_gt (sub_lt_self 1 hF.pos)

theorem isCobordism_self (hF : IsDefining B r ε F) :
    IsCobordism (hF.level hF.isRegularLevel_one) (hF.level hF.isRegularLevel_zero)
      (zeroSurface F) :=
  hF.isCobordism (fun _ hz => (and_iff_right hz).symm) fun _ hz => (and_iff_right hz).symm

/-- The whole surface is its part between the levels `0` and `1`. -/
theorem homMk_eq_slab (hF : IsDefining B r ε F) : homMk (zeroSurface F) hF.isCobordism_self =
    hF.slab hF.isRegularLevel_zero hF.isRegularLevel_one zero_lt_one := by
  have hd : ∀ t, deriv (fun t : ℝ => t) t = 1 := fun t => deriv_id t
  refine homMk_eq_homMk.2 (hF.isotopic_of_rising (η := fun t => t) ⟨contDiff_id, fun t => ?_,
    fun t => ?_⟩ (isRising_ramp hF.isRegularLevel_zero hF.isRegularLevel_one one_pos) (fun t => ?_)
    (δ := min ε (1 / 3)) (lt_min hF.pos (by norm_num)) fun s hs z t ht => ?_)
  · rw [hd]
    exact zero_le_one
  · rw [hd]
    exact Or.inl one_pos
  · rw [hd]
    exact Or.inl one_pos
  have h1 := min_le_left ε (1 / 3)
  have h2 := min_le_right ε (1 / 3)
  rcases ht with ht | ht
  · rw [ramp_of_le (by linarith), hF.bottom z t (by linarith), hF.bottom z _ ?_]
    rcases le_total t 0 with h | h <;> nlinarith [hs.1, hs.2, hF.pos]
  · rw [ramp_of_ge (by linarith), hF.top z t (by linarith), hF.top z _ ?_]
    rcases le_total t 1 with h | h <;> nlinarith [hs.1, hs.2, hF.pos]

end IsDefining

end BarNatan.DiskCob3
