/-
Planar networks with nondegenerate horizontal points at distinct heights.
-/
import Canon.Lemmas.DefectTQFT.FRS.Slicing.Sketch
import Canon.Lemmas.RibbonGraph.Cutoff
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# General position of the heights

A small shear `t ↦ t + a * y`, cut off near the rectangles and the edges, makes the horizontal
points of a planar network nondegenerate, by Sard's lemma in one variable. Then there are finitely
many, and small shifts near them make their heights distinct.

## Main definitions

* `RibbonGraphB.PlanarCurves.horizontals`: the horizontal points.
* `RibbonGraphB.PlanarCurves.IsMorse`: they are nondegenerate.
* `RibbonGraphB.PlanarCurves.IsVerticalMove`: a drawing moved up and down.

## Main results

* `DefectTQFT.FrobeniusNetwork.exists_isMorse`: nondegenerate points at distinct heights.
-/

universe v u

open CategoryTheory MonoidalCategory Set RibbonGraphB Filter MeasureTheory
open scoped ContDiff Topology

noncomputable section

namespace RibbonGraphB.PlanarCurves

variable {G : RibbonGraphB}

/-- The height along a curve. -/
def height (P : PlanarCurves G) (r : Fin G.ribbons) (s : ℝ) : ℝ :=
  (P.curve r s).2

/-- The parameters of the horizontal points. -/
def horizontals (P : PlanarCurves G) : Set (Fin G.ribbons × ℝ) :=
  {x | x.2 ∈ Icc 0 1 ∧ deriv (P.height x.1) x.2 = 0}

/-- All horizontal points are nondegenerate. -/
def IsMorse (P : PlanarCurves G) : Prop :=
  ∀ x ∈ P.horizontals, deriv (deriv (P.height x.1)) x.2 ≠ 0

/-- The squares of a drawing together. -/
def squares (P : PlanarCurves G) : Set (ℝ × ℝ) :=
  ⋃ c, P.square c '' unitSquare

/-- The drawing `P'` is `P` moved up and down: the places across are kept and curves that rise
keep rising. -/
structure IsVerticalMove (P P' : PlanarCurves G) : Prop where
  fst : ∀ r s, (P'.curve r s).1 = (P.curve r s).1
  across : P'.across = P.across
  rises : ∀ r, (∀ s ∈ Icc (0 : ℝ) 1, 0 < deriv (P.height r) s) →
    ∀ s ∈ Icc (0 : ℝ) 1, 0 < deriv (P'.height r) s
  /-- Nothing outside the open square moves. -/
  fixed : ∀ r s, P.curve r s ∉ openSquare → P'.curve r s = P.curve r s

/-- Vertical moves compose. -/
theorem IsVerticalMove.trans {P P' P'' : PlanarCurves G} (h : IsVerticalMove P P')
    (h' : IsVerticalMove P' P'') : IsVerticalMove P P'' :=
  ⟨fun r s => (h'.fst r s).trans (h.fst r s), h'.across.trans h.across,
    fun r hr => h'.rises r (h.rises r hr), fun r s hs => by
      rw [h'.fixed r s (by rwa [h.fixed r s hs]), h.fixed r s hs]⟩

/-- A vertical push that keeps rising curves rising is a vertical move. -/
theorem isVerticalMove_push (P : PlanarCurves G) (γ : ℝ × ℝ → ℝ)
    (h0 : ∀ p ∉ openSquare, γ p = 0)
    (h : ∀ r, (∀ s ∈ Icc (0 : ℝ) 1, 0 < deriv (P.height r) s) →
      ∀ s ∈ Icc (0 : ℝ) 1, 0 < deriv ((P.push fun p => (0, γ p)).height r) s) :
    IsVerticalMove P (P.push fun p => (0, γ p)) :=
  ⟨fun _ _ => add_zero _, rfl, h, fun r s hs => by
    show P.curve r s + ((0 : ℝ), γ (P.curve r s)) = _
    rw [h0 _ hs]
    exact add_zero _⟩

variable {C : Type*} [Category C] [MonoidalCategory C] [RightRigidCategory C]
  {col : G.Colouring C} {A B : Boundary C} {P : PlanarCurves G}

/-- The height along a curve is smooth. -/
theorem IsGood.contDiff_height (h : P.IsGood col A B) (r : Fin G.ribbons) :
    ContDiff ℝ ∞ (P.height r) :=
  (h.contDiff r).snd

/-- The derivative of the height is the height of the velocity. -/
theorem IsGood.deriv_height (h : P.IsGood col A B) (r : Fin G.ribbons) (s : ℝ) :
    deriv (P.height r) s = (deriv (P.curve r) s).2 :=
  ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s
    ((h.contDiff r).differentiable (by simp) s).hasDerivAt).deriv

/-- The ends are not horizontal. -/
theorem IsGood.deriv_height_level_ne (h : P.IsGood col A B) (r : Fin G.ribbons) (e : Bool) :
    deriv (P.height r) (level e) ≠ 0 := by
  have he : level e ∈ Icc (0 : ℝ) 1 := by cases e <;> simp [level]
  rw [h.deriv_height]
  intro h0
  by_cases hf : G.IsFree (r, e)
  · obtain ⟨top, a, -, -, -, hpt, hev⟩ := h.free (r, e) hf
    refine h.regular r _ he (Prod.ext ?_ h0)
    exact (uniqueDiffOn_Icc zero_lt_one _ he).eq_deriv _
      (hasFDerivAt_fst.comp_hasDerivAt _
        ((h.contDiff r).differentiable (by simp) _).hasDerivAt).hasDerivWithinAt
      ((hasDerivWithinAt_const (level e) (Icc (0 : ℝ) 1) a.1.2).congr_of_eventuallyEq hev
        (congrArg Prod.fst hpt))
  · obtain ⟨c, top, hl⟩ : ∃ c top, (r, e) ∈ G.legs c top := by
      by_contra hne
      exact hf ⟨h.annular r, fun c top hl => hne ⟨c, top, hl⟩⟩
    obtain ⟨xs, -, -, h3⟩ := h.attached c top
    obtain ⟨i, hi⟩ := List.mem_iff_get.1 hl
    have h4 := List.forall₂_iff_get.1 h3
    have h5 := (h4.2 i.1 i.2 (h4.1 ▸ i.2)).2
    simp only [Fin.eta, hi, h0, mul_zero, lt_self_iff_false] at h5

/-- The horizontal points lie in the open square off the squares. -/
theorem IsGood.curve_mem_of_horizontal (h : P.IsGood col A B) {x : Fin G.ribbons × ℝ}
    (hx : x ∈ P.horizontals) : P.curve x.1 x.2 ∈ openSquare \ P.squares := by
  have hne : ∀ e, x.2 ≠ level e := fun e he => h.deriv_height_level_ne x.1 e (he ▸ hx.2)
  refine ⟨h.mem x.1 x.2 hx.1 fun e _ => hne e, fun hc => ?_⟩
  obtain ⟨c, q, hq, e⟩ := mem_iUnion.1 hc
  obtain ⟨e', -, -, he, -⟩ := h.avoids x.1 c x.2 hx.1 q hq e.symm
  exact hne e' he

/-- The squares form a closed set. -/
theorem IsGood.isClosed_squares (h : P.IsGood col A B) : IsClosed P.squares :=
  isClosed_iUnion_of_finite fun c => ((isCompact_Icc.prod isCompact_Icc).image
    ((h.contDiff_across c).continuous.prodMk (by fun_prop))).isClosed

/-- The horizontal points form a compact set. -/
theorem IsGood.isCompact_horizontals (h : P.IsGood col A B) : IsCompact P.horizontals := by
  have e : P.horizontals = ⋃ r, (fun s => (r, s)) ''
      (Icc 0 1 ∩ deriv (P.height r) ⁻¹' {0}) := by
    ext ⟨r, s⟩
    simp [horizontals]
  rw [e]
  exact isCompact_iUnion fun r => ((isCompact_Icc.inter_right (isClosed_singleton.preimage
    ((h.contDiff_height r).continuous_deriv (by simp)))).image (by fun_prop))

/-- Nondegenerate horizontal points are finitely many. -/
theorem IsGood.finite_horizontals (h : P.IsGood col A B) (hm : P.IsMorse) :
    P.horizontals.Finite := by
  refine h.isCompact_horizontals.finite ?_
  refine isDiscrete_iff_forall_mem_exists_isOpen.2 fun x hx => ?_
  have hd : HasDerivAt (deriv (P.height x.1)) (deriv (deriv (P.height x.1)) x.2) x.2 :=
    ((contDiff_infty_iff_deriv.1 (h.contDiff_height x.1)).2.differentiable (by simp)
      x.2).hasDerivAt
  obtain ⟨U, hU, hUo, hxU⟩ := eventually_nhds_iff.1
    (eventually_nhdsWithin_iff.1 (hd.eventually_ne (hm x hx) (c := 0)))
  refine ⟨{x.1} ×ˢ U, (isOpen_discrete _).prod hUo, ?_⟩
  ext y
  simp only [mem_inter_iff, mem_prod, mem_singleton_iff]
  constructor
  · rintro ⟨⟨e, hy⟩, hy'⟩
    refine Prod.ext e (by_contra fun hne => hU y.2 hy hne ?_)
    rw [← e]
    exact hy'.2
  · rintro rfl
    exact ⟨⟨rfl, hxU⟩, hx⟩

/-- A small multiple of a vertical displacement that vanishes on the squares is a push. -/
theorem IsGood.eventually_isPush (h : P.IsGood col A B) {γ : ℝ × ℝ → ℝ}
    (hγ : ContDiff ℝ ∞ γ) (ht : tsupport γ ⊆ openSquare \ P.squares) :
    ∀ᶠ a in 𝓝 (0 : ℝ), P.IsPush fun p => (0, a * γ p) := by
  have hc : HasCompactSupport γ :=
    (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset (isClosed_tsupport _)
      (ht.trans (sdiff_subset.trans (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)))
  obtain ⟨K, hK⟩ := (hc.fderiv_apply ℝ ((0 : ℝ), (1 : ℝ))).exists_bound_of_continuous
    ((hγ.continuous_fderiv (by simp)).clm_apply continuous_const)
  have hK' : ∀ᶠ a in 𝓝 (0 : ℝ), |a| * K < 1 :=
    ((continuous_abs.mul continuous_const).continuousAt.eventually_lt continuousAt_const
      (by simp))
  filter_upwards [hK'] with a ha
  have hts : tsupport (fun p => ((0 : ℝ), a * γ p)) ⊆ tsupport γ := by
    refine closure_mono fun p hp hγp => hp ?_
    simp [hγp]
  refine IsPush.of_eq_zero (contDiff_const.prodMk (contDiff_const.mul hγ))
    (hts.trans (ht.trans sdiff_subset))
    (vertical_push (contDiff_const.mul hγ) hc.mul_left fun p => ?_) (fun c q hq => ?_)
    h.high_pos
  · rw [fderiv_const_mul (hγ.differentiable (by simp) p)]
    have h1 : |a * fderiv ℝ γ p (0, 1)| ≤ |a| * K := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hK p) (abs_nonneg a)
    have h2 := neg_abs_le (a * fderiv ℝ γ p (0, 1))
    show 0 < 1 + a * fderiv ℝ γ p (0, 1)
    linarith
  · have : γ (P.square c q) = 0 := image_eq_zero_of_notMem_tsupport fun hm =>
      (ht hm).2 (mem_iUnion.2 ⟨c, mem_image_of_mem _ hq⟩)
    simp [this]

/-- The height along a pushed curve. -/
theorem height_push (P : PlanarCurves G) (γ : ℝ × ℝ → ℝ) (r : Fin G.ribbons) :
    (P.push fun p => (0, γ p)).height r = fun s => P.height r s + γ (P.curve r s) := rfl

/-- A small vertical displacement creates no horizontal point on a compact set without one. -/
theorem IsGood.eventually_deriv_ne (h : P.IsGood col A B) {γ : ℝ × ℝ → ℝ}
    (hγ : ContDiff ℝ ∞ γ) (r : Fin G.ribbons) {K : Set ℝ} (hK : IsCompact K)
    (hne : ∀ s ∈ K, deriv (P.height r) s ≠ 0) :
    ∀ᶠ a in 𝓝 (0 : ℝ), ∀ s ∈ K,
      deriv ((P.push fun p => (0, a * γ p)).height r) s ≠ 0 := by
  have hk : ContDiff ℝ ∞ fun s => γ (P.curve r s) := hγ.comp (h.contDiff r)
  have hd : ∀ a s, deriv ((P.push fun p => (0, a * γ p)).height r) s =
      deriv (P.height r) s + a * deriv (fun s => γ (P.curve r s)) s := fun a s => by
    rw [height_push]
    exact (((h.contDiff_height r).differentiable (by simp) s).hasDerivAt.add
      ((hk.differentiable (by simp) s).hasDerivAt.const_mul a)).deriv
  simp only [hd]
  have hc1 := (h.contDiff_height r).continuous_deriv (n := ∞) (by simp)
  have hc2 := hk.continuous_deriv (n := ∞) (by simp)
  have hcont : Continuous fun z : ℝ × ℝ =>
      deriv (P.height r) z.2 + z.1 * deriv (fun s => γ (P.curve r s)) z.2 := by fun_prop
  refine hK.eventually_forall_of_forall_eventually fun s hs => ?_
  have := hcont.continuousAt.eventually_ne (x := ((0 : ℝ), s)) (y := 0)
    (by simpa using hne s hs)
  exact this

/-- A small vertical displacement keeps a rising curve rising. -/
theorem IsGood.eventually_rises (h : P.IsGood col A B) {γ : ℝ × ℝ → ℝ}
    (hγ : ContDiff ℝ ∞ γ) (h0 : ∀ p ∉ openSquare, γ p = 0) :
    ∀ᶠ a in 𝓝 (0 : ℝ), IsVerticalMove P (P.push fun p => (0, a * γ p)) := by
  have hev : ∀ᶠ a in 𝓝 (0 : ℝ), ∀ r, (∀ s ∈ Icc (0 : ℝ) 1, 0 < deriv (P.height r) s) →
      ∀ s ∈ Icc (0 : ℝ) 1, 0 < deriv ((P.push fun p => (0, a * γ p)).height r) s := by
    refine eventually_all.2 fun r => eventually_imp_distrib_left.2 fun hr => ?_
    have hk : ContDiff ℝ ∞ fun s => γ (P.curve r s) := hγ.comp (h.contDiff r)
    have hd : ∀ a s, deriv ((P.push fun p => (0, a * γ p)).height r) s =
        deriv (P.height r) s + a * deriv (fun s => γ (P.curve r s)) s := fun a s => by
      rw [height_push]
      exact (((h.contDiff_height r).differentiable (by simp) s).hasDerivAt.add
        ((hk.differentiable (by simp) s).hasDerivAt.const_mul a)).deriv
    simp only [hd]
    have hc1 := (h.contDiff_height r).continuous_deriv (n := ∞) (by simp)
    have hc2 := hk.continuous_deriv (n := ∞) (by simp)
    have hcont : Continuous fun z : ℝ × ℝ =>
        deriv (P.height r) z.2 + z.1 * deriv (fun s => γ (P.curve r s)) z.2 := by fun_prop
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun s hs => ?_
    exact hcont.continuousAt.eventually (lt_mem_nhds
      (show 0 < deriv (P.height r) ((0 : ℝ), s).2 +
        ((0 : ℝ), s).1 * deriv (fun s => γ (P.curve r s)) ((0 : ℝ), s).2 by simpa using hr s hs))
  exact hev.mono fun a ha => isVerticalMove_push P _ (fun p hp => by rw [h0 p hp, mul_zero]) ha

end RibbonGraphB.PlanarCurves

/-- The critical values of a function of one variable form a null set. -/
theorem Real.volume_image_deriv_eq_zero {q : ℝ → ℝ} {s : Set ℝ}
    (h : ∀ x ∈ s, HasDerivAt q 0 x) : volume (q '' s) = 0 :=
  addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume (f' := fun _ => (0 : ℝ →L[ℝ] ℝ))
    (fun x hx => by simpa using (h x hx).hasFDerivAt.hasFDerivWithinAt)
    fun _ _ => by simp

namespace DefectTQFT.FrobeniusNetwork

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  {X Y : Boundary C} {hθ : TensorCat.IsRibbon θ} {hX : X.IsCentred} {hY : Y.IsCentred}
  {D : Diagram X Y} {P : PlanarCurves D.graph}

/-- **A shear makes the horizontal points nondegenerate.** -/
theorem IsRedrawing.exists_isMorse_shear (h : IsRedrawing hθ hX hY D P) :
    ∃ P', IsRedrawing hθ hX hY D P' ∧ P.IsVerticalMove P' ∧ P'.IsMorse := by
  classical
  have hG := h.isGood
  set M := (fun x : Fin D.graph.ribbons × ℝ => P.curve x.1 x.2) '' P.horizontals
  have hM : IsCompact M := hG.isCompact_horizontals.image
    (continuous_prod_of_discrete_left.2 fun r => (hG.contDiff r).continuous)
  set U := openSquare \ P.squares
  have hU : IsOpen U := (isOpen_Ioo.prod isOpen_Ioo).sdiff hG.isClosed_squares
  obtain ⟨χ, hχ, -, h1, h0⟩ := _root_.exists_contDiff_cutoff hM hU.isClosed_compl
    (disjoint_compl_right_iff_subset.2 (by
      rintro _ ⟨x, hx, rfl⟩
      exact hG.curve_mem_of_horizontal hx))
  obtain ⟨V, hVo, hMV, hV⟩ := eventually_nhdsSet_iff_exists.1 h1
  obtain ⟨W, hWo, hUW, hW⟩ := eventually_nhdsSet_iff_exists.1 h0
  set γ : ℝ × ℝ → ℝ := fun p => p.1 * χ p
  have hγ : ContDiff ℝ ∞ γ := contDiff_fst.mul hχ
  have htγ : tsupport γ ⊆ U := by
    intro p hp
    by_contra hpU
    have hmem : W ∈ 𝓝 p := hWo.mem_nhds (hUW hpU)
    exact (mem_closure_iff_nhds.1 hp W hmem).elim fun q hq => hq.2 (by simp [γ, hW q hq.1])
  set q : Fin D.graph.ribbons → ℝ → ℝ :=
    fun r s => -deriv (P.height r) s / (deriv (fun s => (P.curve r s).1) s)
  set bad : Set ℝ := ⋃ r, q r '' {s | HasDerivAt (q r) 0 s}
  have hbad : volume bad = 0 := measure_iUnion_null fun r =>
    Real.volume_image_deriv_eq_zero fun s hs => hs
  have hends : ∀ᶠ a in 𝓝 (0 : ℝ), ∀ r, ∀ s ∈ Icc (0 : ℝ) 1 ∩ P.curve r ⁻¹' Vᶜ,
      deriv ((P.push fun p => (0, a * γ p)).height r) s ≠ 0 := by
    refine eventually_all.2 fun r => hG.eventually_deriv_ne hγ r
      (isCompact_Icc.inter_right (hVo.isClosed_compl.preimage (hG.contDiff r).continuous))
      fun s hs h' => hs.2 (hMV ⟨(r, s), ⟨hs.1, h'⟩, rfl⟩)
  obtain ⟨δ, hδ, hall⟩ := Metric.eventually_nhds_iff.1
    (hends.and ((hG.eventually_isPush hγ htγ).and (hG.eventually_rises hγ fun p hp =>
      image_eq_zero_of_notMem_tsupport fun hm => hp (htγ hm).1)))
  obtain ⟨a, ha, hab⟩ : ∃ a ∈ Ioo (-δ) δ, a ∉ bad := by
    by_contra hne
    push Not at hne
    have h2 := measure_mono (μ := volume) (show Ioo (-δ) δ ⊆ bad from hne)
    rw [hbad, Real.volume_Ioo, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at h2
    linarith
  obtain ⟨hends', hpush, hmove⟩ := hall (y := a) (by
    rw [Real.dist_eq, sub_zero]
    exact abs_lt.2 ⟨ha.1, ha.2⟩)
  refine ⟨_, h.push hpush, hmove, fun ⟨r, s⟩ ⟨hs, hs0⟩ hs2 => ?_⟩
  have hsV : P.curve r s ∈ V := by
    by_contra hsV
    exact hends' r s ⟨hs, hsV⟩ hs0
  set y : ℝ → ℝ := fun s => (P.curve r s).1
  have hy : ContDiff ℝ ∞ y := (hG.contDiff r).fst
  have hev : ∀ᶠ u in 𝓝 s, (P.push fun p => (0, a * γ p)).height r u =
      P.height r u + a * y u := by
    filter_upwards [((hG.contDiff r).continuous.continuousAt).eventually (hVo.mem_nhds hsV)]
      with u hu
    simp only [PlanarCurves.height_push, γ, hV _ hu, mul_one, y]
  have hh' : Differentiable ℝ (deriv (P.height r)) :=
    (contDiff_infty_iff_deriv.1 (hG.contDiff_height r)).2.differentiable (by simp)
  have hy' : Differentiable ℝ (deriv y) :=
    (contDiff_infty_iff_deriv.1 hy).2.differentiable (by simp)
  have hd1 : deriv ((P.push fun p => (0, a * γ p)).height r) =ᶠ[𝓝 s]
      fun u => deriv (P.height r) u + a * deriv y u := by
    refine (EventuallyEq.deriv hev).trans (Eventually.of_forall fun u => ?_)
    exact (((hG.contDiff_height r).differentiable (by simp) u).hasDerivAt.add
      ((hy.differentiable (by simp) u).hasDerivAt.const_mul a)).deriv
  rw [hd1.eq_of_nhds] at hs0
  rw [hd1.deriv_eq, show deriv (fun u => deriv (P.height r) u + a * deriv y u) s =
      deriv (deriv (P.height r)) s + a * deriv (deriv y) s from
    ((hh' s).hasDerivAt.add ((hy' s).hasDerivAt.const_mul a)).deriv] at hs2
  have hy0 : deriv y s ≠ 0 := fun h0' => by
    refine hG.regular r s hs (Prod.ext ?_ ?_)
    · exact ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s
        ((hG.contDiff r).differentiable (by simp) s).hasDerivAt).deriv.symm.trans h0'
    · rw [← hG.deriv_height]
      simpa [h0'] using hs0
  refine hab (mem_iUnion.2 ⟨r, s, ?_, ?_⟩)
  · have hq := ((hh' s).hasDerivAt.neg.div (hy' s).hasDerivAt hy0)
    refine hq.congr_deriv (div_eq_zero_iff.2 (Or.inl ?_))
    simp only [Pi.neg_apply]
    linear_combination (-deriv y s) * hs2 + (deriv (deriv y) s) * hs0
  · show -deriv (P.height r) s / deriv y s = a
    rw [div_eq_iff hy0]
    linarith

/-- **Nondegenerate horizontal points at distinct heights.** -/
theorem exists_isMorse (h : IsRedrawing hθ hX hY D P) :
    ∃ P', IsRedrawing hθ hX hY D P' ∧ P.IsVerticalMove P' ∧ P'.IsMorse ∧
      InjOn (fun x => P'.height x.1 x.2) P'.horizontals := by
  classical
  obtain ⟨Q, hQ, hPQ, hm⟩ := h.exists_isMorse_shear
  have hG := hQ.isGood
  have hfin := hG.finite_horizontals hm
  have := hfin.fintype
  set p : Q.horizontals → ℝ × ℝ := fun i => Q.curve i.1.1 i.1.2
  have hp : Function.Injective p := fun i j hij => by
    obtain ⟨h1, h2⟩ := hG.injective _ _ _ i.2.1 _ j.2.1 hij
    exact Subtype.ext (Prod.ext h1 h2)
  set U := openSquare \ Q.squares
  have hU : IsOpen U := (isOpen_Ioo.prod isOpen_Ioo).sdiff hG.isClosed_squares
  obtain ⟨χ, hχ, -, h1, h0, h01, -⟩ := _root_.exists_contDiff_cutoffs (K := fun i => {p i})
    (fun i => isCompact_singleton) hU.isClosed_compl
    (fun i j hij => disjoint_singleton.2 fun e => hij (hp e))
    fun i => disjoint_singleton_left.2 fun hn => hn (hG.curve_mem_of_horizontal i.2)
  set n : Q.horizontals → ℝ := fun i => (Fintype.equivFin Q.horizontals i : ℕ)
  have hn : Function.Injective n := fun i j hij =>
    (Fintype.equivFin _).injective (Fin.ext (Nat.cast_injective hij))
  set γ : ℝ × ℝ → ℝ := fun x => ∑ i, n i * χ i x
  have hγ : ContDiff ℝ ∞ γ := ContDiff.sum fun i _ => contDiff_const.mul (hχ i)
  have htγ : tsupport γ ⊆ U := by
    intro x hx
    by_contra hxU
    have hz : ∀ᶠ y in 𝓝 x, γ y = 0 := by
      filter_upwards [eventually_all.2 fun i =>
        (h0 i).filter_mono (nhds_le_nhdsSet hxU)] with y hy
      simp [γ, hy]
    exact (mem_closure_iff_nhds.1 hx _ hz).elim fun y hy => hy.2 hy.1
  have hat : ∀ i, ∀ᶠ x in 𝓝 (p i), γ x = n i := by
    intro i
    have h1' : ∀ᶠ x in 𝓝 (p i), χ i x = 1 := by simpa [nhdsSet_singleton] using h1 i
    have h0' : ∀ j, j ≠ i → ∀ᶠ x in 𝓝 (p i), χ j x = 0 := fun j hj => by
      simpa [nhdsSet_singleton] using h01 j i hj
    filter_upwards [h1', eventually_all.2 fun j => eventually_imp_distrib_left.2 (h0' j)]
      with x hx1 hx0
    show ∑ j, n j * χ j x = n i
    rw [Finset.sum_eq_single i (fun j _ hj => by rw [hx0 j hj, mul_zero]) (by simp), hx1, mul_one]
  choose O hO hOo hmem using fun i => eventually_nhds_iff.1 (hat i)
  have hne : ∀ᶠ a in 𝓝 (0 : ℝ), ∀ r, ∀ s ∈ Icc (0 : ℝ) 1 ∩ Q.curve r ⁻¹' (⋃ i, O i)ᶜ,
      deriv ((Q.push fun x => (0, a * γ x)).height r) s ≠ 0 := by
    refine eventually_all.2 fun r => hG.eventually_deriv_ne hγ r (isCompact_Icc.inter_right
      ((isOpen_iUnion hOo).isClosed_compl.preimage (hG.contDiff r).continuous)) fun s hs h' => ?_
    exact hs.2 (mem_iUnion.2 ⟨⟨(r, s), hs.1, h'⟩, hmem _⟩)
  have hdist : ∀ᶠ a in 𝓝[≠] (0 : ℝ), ∀ i j : Q.horizontals, i ≠ j →
      Q.height i.1.1 i.1.2 + a * n i ≠ Q.height j.1.1 j.1.2 + a * n j := by
    refine eventually_all.2 fun i => eventually_all.2 fun j =>
      eventually_imp_distrib_left.2 fun hij => ?_
    set v := Q.height j.1.1 j.1.2 - Q.height i.1.1 i.1.2 with hv
    have hnij : n i - n j ≠ 0 := sub_ne_zero.2 fun e => hij (hn e)
    rcases eq_or_ne v 0 with h0v | h0v
    · refine eventually_nhdsWithin_of_forall fun a ha e => ha ?_
      exact (mul_eq_zero.1 (show a * (n i - n j) = 0 by linear_combination e + h0v)).resolve_right
        hnij
    · have : ∀ᶠ a in 𝓝 (0 : ℝ), a * (n i - n j) ≠ v :=
        (continuous_id.mul continuous_const).continuousAt.eventually_ne (by simpa using h0v.symm)
      filter_upwards [this.filter_mono nhdsWithin_le_nhds] with a ha e
      exact ha (by linear_combination e)
  obtain ⟨a, ⟨hpush, hmove⟩, hne', hdist'⟩ :=
    ((((hG.eventually_isPush hγ htγ).and (hG.eventually_rises hγ fun p hp =>
      image_eq_zero_of_notMem_tsupport fun hm => hp (htγ hm).1)).filter_mono
      nhdsWithin_le_nhds).and
      ((hne.filter_mono nhdsWithin_le_nhds).and hdist)).exists
  -- a horizontal point of the pushed drawing is one of the drawing, shifted near itself
  have key : ∀ x ∈ (Q.push fun x => (0, a * γ x)).horizontals, ∃ i : Q.horizontals, i.1 = x ∧
      (Q.push fun x => (0, a * γ x)).height x.1 =ᶠ[𝓝 x.2]
        fun u => Q.height x.1 u + a * n i := by
    rintro ⟨r, s⟩ ⟨hs, hs0⟩
    obtain ⟨i, hi⟩ : ∃ i, Q.curve r s ∈ O i := by
      by_contra hnot
      exact hne' r s ⟨hs, fun hm' => hnot (mem_iUnion.1 hm')⟩ hs0
    have hev : (Q.push fun x => (0, a * γ x)).height r =ᶠ[𝓝 s]
        fun u => Q.height r u + a * n i := by
      filter_upwards [(hG.contDiff r).continuous.continuousAt.eventually
        ((hOo i).mem_nhds hi)] with u hu
      simp only [PlanarCurves.height_push, hO i _ hu]
    have hmem' : (r, s) ∈ Q.horizontals := by
      refine ⟨hs, ?_⟩
      rw [hev.deriv_eq, deriv_add_const] at hs0
      exact hs0
    refine ⟨⟨(r, s), hmem'⟩, rfl, ?_⟩
    have he : n i = n ⟨(r, s), hmem'⟩ :=
      (hO i _ hi).symm.trans (hO _ _ (hmem ⟨(r, s), hmem'⟩))
    rw [← he]
    exact hev
  refine ⟨_, hQ.push hpush, hPQ.trans hmove, fun x hx => ?_, fun x hx y hy hxy => ?_⟩
  · obtain ⟨i, rfl, hev⟩ := key x hx
    rw [hev.deriv.deriv_eq, show deriv (fun u => Q.height i.1.1 u + a * n i) =
      deriv (Q.height i.1.1) from funext fun u => deriv_add_const _]
    exact hm _ i.2
  · obtain ⟨i, rfl, hi⟩ := key x hx
    obtain ⟨j, rfl, hj⟩ := key y hy
    by_contra hij
    refine hdist' i j (fun e => hij (by rw [e])) ?_
    exact hi.eq_of_nhds.symm.trans (hxy.trans hj.eq_of_nhds)

end DefectTQFT.FrobeniusNetwork

end
