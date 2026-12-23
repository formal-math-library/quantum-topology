/-
Tubes around framed tangles with standard, vertical and flat ends.
-/
import Canon.Lemmas.FiniteTypeFoundations.Monoidal.PlacedTangle
import Canon.Lemmas.FiniteTypeFoundations.Topology.Filling.Shrink
import Canon.Lemmas.FiniteTypeFoundations.Topology.Presentation.StandardArcs
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Invariance.Geometry.Existence
import Canon.Lemmas.Knot.FramedTwist
import Canon.Lemmas.Tangle.FramedEnds
import Canon.Lemmas.Tangle.FramedStraighten
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Tubes around framed tangles

A framed tangle with standard end points, vertical and framed by `(0, -1, 0)` near them, has
disjoint tubes with the standard end discs.

## Main results

* `FiniteTypeFoundations.exists_radius_injective`: thin tubes around embedded cores are disjoint.
* `FiniteTypeFoundations.HasStandardEnds.exists_areTubesOf`: the tubes exist.
-/

open Set Metric Topology Filter
open scoped ContDiff InnerProductSpace
open Real (smoothTransition)

noncomputable section

namespace FiniteTypeFoundations

/-! ### Thin tubes around embedded cores -/

/-- **Thin tubes around embedded cores are disjoint.**  Immersive tubes whose cores are embedded,
some of them closed with period one, are injective on small enough radii. -/
theorem exists_radius_injective {ι : Type*} [Finite ι] {Φ : ι → ℝ × ℂ → Space}
    (hΦ : ∀ u, ContDiff ℝ ∞ (Φ u)) {P : ι → Prop}
    (hper : ∀ u, P u → ∀ t w, Φ u (t + 1, w) = Φ u (t, w))
    (hd : ∀ u, ∀ t ∈ Icc (0 : ℝ) 1, Function.Bijective (fderiv ℝ (Φ u) (t, 0)))
    (hcore : ∀ u u', ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1, Φ u (t, 0) = Φ u' (t', 0) →
      u = u' ∧ (t = t' ∨ P u ∧ (t = t' + 1 ∨ t' = t + 1))) :
    ∃ r > 0, ∀ u u', ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1, ∀ w w' : ℂ,
      ‖w‖ ≤ r → ‖w'‖ ≤ r → Φ u (t, w) = Φ u' (t', w') →
        u = u' ∧ w = w' ∧ (t = t' ∨ P u ∧ (t = t' + 1 ∨ t' = t + 1)) := by
  let R : ι → ι → (ℝ × ℂ) × (ℝ × ℂ) → Prop := fun u u' p => Φ u p.1 = Φ u' p.2 →
    u = u' ∧ p.1.2 = p.2.2 ∧
      (p.1.1 = p.2.1 ∨ P u ∧ (p.1.1 = p.2.1 + 1 ∨ p.2.1 = p.1.1 + 1))
  have hloc : ∀ u, ∀ t ∈ Icc (0 : ℝ) 1, ∀ᶠ p in 𝓝 ((t, (0 : ℂ)), (t, (0 : ℂ))),
      Φ u p.1 = Φ u p.2 → p.1 = p.2 := fun u t ht => by
    have hs : HasStrictFDerivAt (Φ u) (fderiv ℝ (Φ u) (t, 0)) (t, 0) :=
      (hΦ u).contDiffAt.hasStrictFDerivAt (by simp)
    let e : (ℝ × ℂ) ≃L[ℝ] Space :=
      ContinuousLinearEquiv.ofBijective (fderiv ℝ (Φ u) (t, 0))
        (LinearMap.ker_eq_bot.2 (hd u t ht).1) (LinearMap.range_eq_top.2 (hd u t ht).2)
    have he : HasStrictFDerivAt (Φ u) (e : (ℝ × ℂ) →L[ℝ] Space) (t, 0) := hs
    have hmem := (he.toOpenPartialHomeomorph (Φ u)).open_source.mem_nhds
      he.mem_toOpenPartialHomeomorph_source
    filter_upwards [prod_mem_nhds hmem hmem] with p hp h
    exact (he.toOpenPartialHomeomorph (Φ u)).injOn hp.1 hp.2 h
  have hnear : ∀ u u', ∀ p ∈ (Icc (0 : ℝ) 1 ×ˢ ({0} : Set ℂ)) ×ˢ
      (Icc (0 : ℝ) 1 ×ˢ ({0} : Set ℂ)), ∀ᶠ q in 𝓝 p, R u u' q := by
    rintro u u' ⟨⟨t, z⟩, ⟨t', z'⟩⟩ ⟨⟨ht, hz⟩, ht', hz'⟩
    obtain rfl : z = 0 := hz
    obtain rfl : z' = 0 := hz'
    by_cases h : Φ u (t, 0) = Φ u' (t', 0)
    · obtain ⟨rfl, h' | ⟨hP, h' | h'⟩⟩ := hcore u u' t ht t' ht' h
      · subst h'
        filter_upwards [hloc u t ht] with p hp hq
        exact ⟨rfl, congrArg Prod.snd (hp hq), Or.inl (congrArg Prod.fst (hp hq))⟩
      · have hc : Tendsto (fun p : (ℝ × ℂ) × (ℝ × ℂ) => (p.1, (p.2.1 + 1, p.2.2)))
            (𝓝 ((t, 0), (t', 0))) (𝓝 ((t, 0), (t, 0))) := by
          refine (Continuous.tendsto (by fun_prop) _).trans_eq ?_
          simp [h']
        filter_upwards [hc.eventually (hloc u t ht)] with p hp hq
        obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 (hp (hq.trans (hper u hP _ _).symm))
        exact ⟨rfl, e₂, Or.inr ⟨hP, Or.inl e₁⟩⟩
      · have hc : Tendsto (fun p : (ℝ × ℂ) × (ℝ × ℂ) => ((p.1.1 + 1, p.1.2), p.2))
            (𝓝 ((t, 0), (t', 0))) (𝓝 ((t', 0), (t', 0))) := by
          refine (Continuous.tendsto (by fun_prop) _).trans_eq ?_
          simp [h']
        filter_upwards [hc.eventually (hloc u t' ht')] with p hp hq
        obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 (hp ((hper u hP _ _).trans hq))
        exact ⟨rfl, e₂, Or.inr ⟨hP, Or.inr e₁.symm⟩⟩
    · have hc : Continuous fun p : (ℝ × ℂ) × (ℝ × ℂ) => (Φ u p.1, Φ u' p.2) :=
        ((hΦ u).continuous.comp continuous_fst).prodMk ((hΦ u').continuous.comp continuous_snd)
      filter_upwards [hc.continuousAt.eventually (isClosed_diagonal.isOpen_compl.mem_nhds h)]
        with p hp hq
      exact absurd hq hp
  have key : ∀ u u', ∃ r > 0, ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1, ∀ w w' : ℂ,
      ‖w‖ ≤ r → ‖w'‖ ≤ r → R u u' ((t, w), (t', w')) := fun u u' => by
    have hA : IsCompact (Icc (0 : ℝ) 1 ×ˢ ({0} : Set ℂ)) := isCompact_Icc.prod isCompact_singleton
    obtain ⟨U, hU, hsU, hUR⟩ :=
      mem_nhdsSet_iff_exists.1 (eventually_nhdsSet_iff_forall.2 (hnear u u'))
    obtain ⟨A, B, hAo, hBo, hsA, hsB, hAB⟩ := generalized_tube_lemma hA hA hU hsU
    obtain ⟨A₁, A₂, -, hA₂, hI, h0, hA₁₂⟩ :=
      generalized_tube_lemma isCompact_Icc isCompact_singleton hAo hsA
    obtain ⟨B₁, B₂, -, hB₂, hI', h0', hB₁₂⟩ :=
      generalized_tube_lemma isCompact_Icc isCompact_singleton hBo hsB
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (hA₂.inter hB₂) 0 ⟨h0 rfl, h0' rfl⟩
    refine ⟨r / 2, half_pos hr, fun t ht t' ht' w w' hw hw' => hUR (hAB ⟨hA₁₂ ⟨hI ht, ?_⟩,
      hB₁₂ ⟨hI' ht', ?_⟩⟩)⟩
    · exact (hball (mem_ball_zero_iff.2 (by linarith))).1
    · exact (hball (mem_ball_zero_iff.2 (by linarith))).2
  choose r hr hrR using key
  cases isEmpty_or_nonempty ι
  · exact ⟨1, one_pos, fun u => isEmptyElim u⟩
  obtain ⟨p₀, hp₀⟩ := Finite.exists_min fun p : ι × ι => r p.1 p.2
  exact ⟨r p₀.1 p₀.2, hr _ _, fun u u' t ht t' ht' w w' hw hw' h =>
    hrR u u' t ht t' ht' w w' (hw.trans (hp₀ (u, u'))) (hw'.trans (hp₀ (u, u'))) h⟩

/-! ### Linear tubes -/

/-- The tube along the curve `c` with the linear discs spanned by `A` and `B`. -/
def linearTube (c A B : ℝ → Space) (p : ℝ × ℂ) : Space :=
  c p.1 + p.2.re • A p.1 + p.2.im • B p.1

theorem contDiff_linearTube {c A B : ℝ → Space} (hc : ContDiff ℝ ∞ c) (hA : ContDiff ℝ ∞ A)
    (hB : ContDiff ℝ ∞ B) : ContDiff ℝ ∞ (linearTube c A B) :=
  ((hc.comp contDiff_fst).add
    ((Complex.reCLM.contDiff.comp contDiff_snd).smul (hA.comp contDiff_fst))).add
    ((Complex.imCLM.contDiff.comp contDiff_snd).smul (hB.comp contDiff_fst))

theorem fderiv_linearTube {c A B : ℝ → Space} {t : ℝ} (hc : DifferentiableAt ℝ c t)
    (hA : DifferentiableAt ℝ A t) (hB : DifferentiableAt ℝ B t) (v : ℝ × ℂ) :
    fderiv ℝ (linearTube c A B) (t, 0) v = v.1 • deriv c t + v.2.re • A t + v.2.im • B t := by
  have h : ∀ {φ : ℝ → Space}, DifferentiableAt ℝ φ t →
      HasFDerivAt (fun p : ℝ × ℂ => φ p.1)
        ((ContinuousLinearMap.fst ℝ ℝ ℂ).smulRight (deriv φ t)) (t, 0) := fun {φ} hφ => by
    have := hφ.hasDerivAt.hasFDerivAt.comp (f := fun p : ℝ × ℂ => p.1) (t, (0 : ℂ))
      hasFDerivAt_fst
    refine this.congr_fderiv ?_
    ext v <;> simp
  have hre : HasFDerivAt (fun p : ℝ × ℂ => p.2.re)
      (Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)) (t, 0) :=
    Complex.reCLM.hasFDerivAt.comp (t, (0 : ℂ)) hasFDerivAt_snd
  have him : HasFDerivAt (fun p : ℝ × ℂ => p.2.im)
      (Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)) (t, 0) :=
    Complex.imCLM.hasFDerivAt.comp (t, (0 : ℂ)) hasFDerivAt_snd
  have := (((h hc).add (hre.smul (h hA))).add (him.smul (h hB))).fderiv
  rw [show linearTube c A B = (fun p : ℝ × ℂ => c p.1 + p.2.re • A p.1 + p.2.im • B p.1) from rfl]
  erw [this]
  simp

/-- Linear tubes whose discs span a plane across the curve are immersed along it. -/
theorem bijective_fderiv_linearTube {c A B : ℝ → Space} {t : ℝ} (hc : DifferentiableAt ℝ c t)
    (hA : DifferentiableAt ℝ A t) (hB : DifferentiableAt ℝ B t)
    (hpos : 0 < ⟪Knot.cross (deriv c t) (A t), B t⟫_ℝ) :
    Function.Bijective (fderiv ℝ (linearTube c A B) (t, 0)) := by
  have hinj : Function.Injective (fderiv ℝ (linearTube c A B) (t, 0)) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    rw [fderiv_linearTube hc hA hB] at hv
    set n := Knot.cross (deriv c t) (A t)
    have him : v.2.im = 0 := by
      have := congrArg (fun x => ⟪n, x⟫_ℝ) hv
      simp only [inner_add_right, inner_smul_right, inner_zero_right, n, Knot.inner_cross_left,
        Knot.inner_cross_right, mul_zero, zero_add] at this
      exact (mul_eq_zero.1 this).resolve_right hpos.ne'
    rw [him, zero_smul, add_zero] at hv
    have hne : ¬ ∃ s : ℝ, A t = s • deriv c t := by
      rintro ⟨s, hs⟩
      have : n = 0 := by
        rw [show n = Knot.cross (deriv c t) (A t) from rfl, hs]
        ext i
        fin_cases i <;> simp [Knot.cross] <;> ring
      exact hpos.ne' (by rw [this, inner_zero_left])
    have hre : v.2.re = 0 := by
      by_contra h
      refine hne ⟨-v.1 / v.2.re, ?_⟩
      rw [div_eq_inv_mul, mul_smul, neg_smul, ← eq_neg_of_add_eq_zero_right hv, smul_smul,
        inv_mul_cancel₀ h, one_smul]
    rw [hre, zero_smul, add_zero, smul_eq_zero] at hv
    have hv1 : v.1 = 0 := hv.resolve_right fun h => by
      have : n = 0 := by
        rw [show n = Knot.cross (deriv c t) (A t) from rfl, h]
        ext i
        fin_cases i <;> simp [Knot.cross]
      rw [this, inner_zero_left] at hpos
      exact hpos.false
    exact Prod.ext hv1 (Complex.ext hre him)
  refine ⟨hinj, ?_⟩
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (fderiv ℝ (linearTube c A B) (t, 0)).toLinearMap)
    (by simp [Complex.finrank_real_complex])).1 hinj

/-! ### The discs across a framed curve -/

/-- Vectors with vanishing cross product are proportional. -/
theorem exists_eq_smul_of_cross_eq_zero {x y : Space} (hx : x ≠ 0) (h : Knot.cross x y = 0) :
    ∃ s : ℝ, y = s • x := by
  have hxx : ⟪x, x⟫_ℝ ≠ 0 := inner_self_eq_zero.not.2 hx
  have hq := Knot.inner_cross_cross x y
  rw [h, inner_zero_left] at hq
  refine ⟨⟪x, y⟫_ℝ / ⟪x, x⟫_ℝ, sub_eq_zero.1 (inner_self_eq_zero (𝕜 := ℝ).1 ?_)⟩
  simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real]
  rw [real_inner_comm x y]
  field_simp
  linarith

/-- A nonnegative smooth function vanishing exactly on `[0, 1]`. -/
def outsideUnit (t : ℝ) : ℝ :=
  expNegInvGlue (-t) + expNegInvGlue (t - 1)

/-- The unit vector across the curve `c` and the field `A`, over `[0, 1]`, made smooth outside. -/
def acrossField (c A : ℝ → Space) (t : ℝ) : Space :=
  (√(⟪Knot.cross (deriv c t) (A t), Knot.cross (deriv c t) (A t)⟫_ℝ + outsideUnit t))⁻¹ •
    Knot.cross (deriv c t) (A t)

theorem outsideUnit_nonneg (t : ℝ) : 0 ≤ outsideUnit t :=
  add_nonneg (expNegInvGlue.nonneg _) (expNegInvGlue.nonneg _)

theorem outsideUnit_of_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : outsideUnit t = 0 := by
  rw [outsideUnit, expNegInvGlue.zero_of_nonpos (by linarith [ht.1]),
    expNegInvGlue.zero_of_nonpos (by linarith [ht.2]), add_zero]

theorem acrossField_radicand_pos {c A : ℝ → Space}
    (h : ∀ t ∈ Icc (0 : ℝ) 1, Knot.cross (deriv c t) (A t) ≠ 0) (t : ℝ) :
    0 < ⟪Knot.cross (deriv c t) (A t), Knot.cross (deriv c t) (A t)⟫_ℝ + outsideUnit t := by
  by_cases ht : t ∈ Icc (0 : ℝ) 1
  · rw [outsideUnit_of_mem ht, add_zero]
    exact real_inner_self_pos.2 (h t ht)
  · refine add_pos_of_nonneg_of_pos real_inner_self_nonneg ?_
    rw [mem_Icc, not_and_or, not_le, not_le] at ht
    rcases ht with ht | ht
    · exact add_pos_of_pos_of_nonneg (expNegInvGlue.pos_of_pos (by linarith))
        (expNegInvGlue.nonneg _)
    · exact add_pos_of_nonneg_of_pos (expNegInvGlue.nonneg _)
        (expNegInvGlue.pos_of_pos (by linarith))

theorem contDiff_acrossField {c A : ℝ → Space} (hc : ContDiff ℝ ∞ c) (hA : ContDiff ℝ ∞ A)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, Knot.cross (deriv c t) (A t) ≠ 0) :
    ContDiff ℝ ∞ (acrossField c A) := by
  have hn := Knot.contDiff_cross (contDiff_infty_iff_deriv.1 hc).2 hA
  have hψ : ContDiff ℝ ∞ outsideUnit :=
    (expNegInvGlue.contDiff.comp contDiff_neg).add
      (expNegInvGlue.contDiff.comp (contDiff_id.sub contDiff_const))
  exact ((((hn.inner ℝ hn).add hψ).sqrt fun t => (acrossField_radicand_pos h t).ne').inv
    fun t => (Real.sqrt_pos.2 (acrossField_radicand_pos h t)).ne').smul hn

theorem inner_acrossField_pos {c A : ℝ → Space} {t : ℝ}
    (h : ∀ s ∈ Icc (0 : ℝ) 1, Knot.cross (deriv c s) (A s) ≠ 0) (ht : t ∈ Icc (0 : ℝ) 1) {e : ℝ}
    (he : 0 < e) : 0 < ⟪Knot.cross (deriv c t) (A t), e • acrossField c A t⟫_ℝ := by
  rw [acrossField, inner_smul_right, inner_smul_right]
  exact mul_pos he (mul_pos (inv_pos.2 (Real.sqrt_pos.2 (acrossField_radicand_pos h t)))
    (real_inner_self_pos.2 (h t ht)))

/-! ### Tubes around a framed tangle -/

variable {g f k : ℕ}

theorem boxToCube_injective (T : TangleB (g + f) k) : Function.Injective (boxToCube T) :=
  fun p q h => boxLinear_injective T (by simpa [boxToCube_eq] using h)

/-- Points of the open box go into the open cube. -/
theorem boxToCube_mem_openCube (T : TangleB (g + f) k) {q : ℝ × ℝ × ℝ}
    (hq : q ∈ TangleB.openBox T.width T.height) : boxToCube T q ∈ openCube := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hq
  have hw := T.width_pos
  have hh := T.height_pos
  refine ⟨?_, abs_lt.2 ⟨h3, h4⟩, ?_⟩
  · show |2 * q.1 / T.width - 1| < 1
    have := (div_lt_iff₀ hw).2 (show 2 * q.1 < 2 * T.width by linarith)
    have : 0 < 2 * q.1 / T.width := by positivity
    exact abs_lt.2 ⟨by linarith, by linarith⟩
  · show |2 * q.2.2 / T.height - 1| < 1
    have := (div_lt_iff₀ hh).2 (show 2 * q.2.2 < 2 * T.height by linarith)
    have : 0 < 2 * q.2.2 / T.height := by positivity
    exact abs_lt.2 ⟨by linarith, by linarith⟩

/-- A framing vector which is not tangent has a nonzero cross product with the velocity. -/
theorem cross_boxToCube_ne_zero (T : TangleB (g + f) k) {γ : ℝ → ℝ × ℝ × ℝ}
    (hγ : ContDiff ℝ ∞ γ) {v : ℝ × ℝ × ℝ} {t : ℝ} (hne : deriv γ t ≠ 0)
    (hv : ∀ c : ℝ, v ≠ c • deriv γ t) :
    Knot.cross (deriv (fun s => boxToCube T (γ s)) t) ((1 / 12 : ℝ) • boxLinear T v) ≠ 0 := by
  rw [deriv_boxToCube_comp T hγ]
  intro h
  obtain ⟨s, hs⟩ := exists_eq_smul_of_cross_eq_zero
    (fun e => hne (boxLinear_injective T (e.trans (map_zero _).symm))) h
  refine hv (12 * s) (boxLinear_injective T ?_)
  rw [map_smul, mul_smul, ← hs, smul_smul]
  norm_num

/-- How far below its face a point near an end of a component is. -/
def endDepth (a : ArcIndex g f) (q : Space) : ℝ :=
  1 - faceHeight (ArcIndex.isTop a) * q 2

theorem eq_flatEnd_add_endDepth (a : ArcIndex g f) (e : Bool) {q : Space}
    (h0 : q 0 = ArcIndex.endX a e) (h1 : q 1 = 0) :
    q = flatEnd a e 0 + endDepth a q • inward a := by
  ext i
  fin_cases i <;> rcases a with j | j <;>
    simp [flatEnd, inward, endDepth, ArcIndex.isTop, faceHeight, h0, h1]

/-- The linear disc at a point over an end is the end disc. -/
theorem flatEnd_disc (a : ArcIndex g f) (e : Bool) (w : ℂ) (v : Space) (n : ℝ)
    (hn : n = if ArcIndex.rightEnd a e then 1 else -1) :
    flatEnd a e 0 + v + w.re • !₂[0, -(1 / 12), 0] +
        w.im • (ArcIndex.footWidth a * n) • !₂[(1 : ℝ), 0, 0] = flatEnd a e w + v := by
  subst hn
  ext i
  fin_cases i <;> rcases h : ArcIndex.rightEnd a e <;> simp [flatEnd, h] <;> ring

variable (S : FramedTangleB (g + f) k)

/-- An arc seen in the cube. -/
def arcCore (a : ArcIndex g f) (t : ℝ) : Space :=
  boxToCube S.toTangleB (S.arc (finSumFinEquiv a) t)

/-- A twelfth of the framing of an arc, seen in the cube. -/
def arcSide (a : ArcIndex g f) (t : ℝ) : Space :=
  (1 / 12 : ℝ) • boxLinear S.toTangleB (S.arcFrame (finSumFinEquiv a) t)

/-- The linear tube of full radius around an arc. -/
def arcLinearTube (a : ArcIndex g f) : ℝ × ℂ → Space :=
  linearTube (arcCore S a) (arcSide S a) fun t =>
    ArcIndex.footWidth a • acrossField (arcCore S a) (arcSide S a) t

/-- A closed component seen in the cube. -/
def circleCore (j : Fin k) (t : ℝ) : Space :=
  boxToCube S.toTangleB (S.circle j t)

/-- A twelfth of the framing of a closed component, seen in the cube. -/
def circleSide (j : Fin k) (t : ℝ) : Space :=
  (1 / 12 : ℝ) • boxLinear S.toTangleB (S.circleFrame j t)

/-- The unit vector across a closed component and its framing. -/
def circleAcross (j : Fin k) (t : ℝ) : Space :=
  (√⟪Knot.cross (deriv (circleCore S j) t) (circleSide S j t),
      Knot.cross (deriv (circleCore S j) t) (circleSide S j t)⟫_ℝ)⁻¹ •
    Knot.cross (deriv (circleCore S j) t) (circleSide S j t)

/-- The linear tube of full radius around a closed component. -/
def circleLinearTube (j : Fin k) : ℝ × ℂ → Space :=
  linearTube (circleCore S j) (circleSide S j) (circleAcross S j)

theorem contDiff_arcCore (a : ArcIndex g f) : ContDiff ℝ ∞ (arcCore S a) :=
  contDiff_boxToCube_comp _ (S.arc_contDiff _)

theorem contDiff_arcSide (a : ArcIndex g f) : ContDiff ℝ ∞ (arcSide S a) :=
  ((boxLinear _).contDiff.comp (S.arcFrame_contDiff _)).const_smul _

theorem cross_arcCore_ne_zero (a : ArcIndex g f) :
    ∀ t ∈ Icc (0 : ℝ) 1, Knot.cross (deriv (arcCore S a) t) (arcSide S a t) ≠ 0 := fun t ht =>
  cross_boxToCube_ne_zero _ (S.arc_contDiff _) (S.arc_deriv_ne_zero _ t ht)
    (S.arcFrame_not_tangent _ t ht)

theorem contDiff_arcLinearTube (a : ArcIndex g f) : ContDiff ℝ ∞ (arcLinearTube S a) :=
  contDiff_linearTube (contDiff_arcCore S a) (contDiff_arcSide S a)
    ((contDiff_acrossField (contDiff_arcCore S a) (contDiff_arcSide S a)
      (cross_arcCore_ne_zero S a)).const_smul _)

theorem contDiff_circleCore (j : Fin k) : ContDiff ℝ ∞ (circleCore S j) :=
  contDiff_boxToCube_comp _ (S.circle_contDiff _)

theorem contDiff_circleSide (j : Fin k) : ContDiff ℝ ∞ (circleSide S j) :=
  ((boxLinear _).contDiff.comp (S.circleFrame_contDiff _)).const_smul _

theorem cross_circleCore_ne_zero (j : Fin k) (t : ℝ) :
    Knot.cross (deriv (circleCore S j) t) (circleSide S j t) ≠ 0 :=
  cross_boxToCube_ne_zero _ (S.circle_contDiff _) (S.circle_deriv_ne_zero _ t)
    (S.circleFrame_not_tangent _ t)

theorem contDiff_circleAcross (j : Fin k) : ContDiff ℝ ∞ (circleAcross S j) := by
  have hn : ContDiff ℝ ∞ fun t => Knot.cross (deriv (circleCore S j) t) (circleSide S j t) :=
    Knot.contDiff_cross (contDiff_infty_iff_deriv.1 (contDiff_circleCore S j)).2
      (contDiff_circleSide S j)
  have hpos : ∀ t, 0 < ⟪Knot.cross (deriv (circleCore S j) t) (circleSide S j t),
      Knot.cross (deriv (circleCore S j) t) (circleSide S j t)⟫_ℝ := fun t =>
    real_inner_self_pos.2 (cross_circleCore_ne_zero S j t)
  exact (((hn.inner ℝ hn).sqrt fun t => (hpos t).ne').inv fun t =>
    (Real.sqrt_pos.2 (hpos t)).ne').smul hn

theorem contDiff_circleLinearTube (j : Fin k) : ContDiff ℝ ∞ (circleLinearTube S j) :=
  contDiff_linearTube (contDiff_circleCore S j) (contDiff_circleSide S j)
    (contDiff_circleAcross S j)

theorem circleLinearTube_add_one (j : Fin k) (t : ℝ) (w : ℂ) :
    circleLinearTube S j (t + 1, w) = circleLinearTube S j (t, w) := by
  have h1 : ∀ s, circleCore S j (s + 1) = circleCore S j s := fun s => by
    simp only [circleCore, S.circle_periodic j s]
  have h2 : circleSide S j (t + 1) = circleSide S j t := by
    simp only [circleSide, S.circleFrame_periodic j t]
  have h3 : deriv (circleCore S j) (t + 1) = deriv (circleCore S j) t := by
    rw [← deriv_comp_add_const (circleCore S j) 1 t]
    exact congrArg (fun f => deriv f t) (funext h1)
  simp [circleLinearTube, linearTube, circleAcross, h1, h2, h3]

theorem arcLinearTube_zero (a : ArcIndex g f) (t : ℝ) :
    arcLinearTube S a (t, 0) = arcCore S a t := by
  simp [arcLinearTube, linearTube]

theorem circleLinearTube_zero (j : Fin k) (t : ℝ) :
    circleLinearTube S j (t, 0) = circleCore S j t := by
  simp [circleLinearTube, linearTube]

/-- The linear tubes, thinned, are tubes along the framed components. -/
theorem isTubeAlong_arcLinearTube (a : ArcIndex g f) :
    IsTubeAlong (fun t => boxToCube S.toTangleB (S.arc (finSumFinEquiv a) t))
      (fun t => boxToCubeLinear S.toTangleB (S.arcFrame (finSumFinEquiv a) t)) (Icc 0 1)
      (arcLinearTube S a) := by
  refine ⟨contDiff_arcLinearTube S a, fun t _ =>
    ⟨arcLinearTube_zero S a t, 1 / 12, 0, by norm_num, ?_⟩⟩
  have h : ∀ {φ : ℝ → Space}, ContDiff ℝ ∞ φ → DifferentiableAt ℝ φ t := fun h =>
    (h.differentiable (by simp)).differentiableAt
  rw [arcLinearTube, fderiv_linearTube (h (contDiff_arcCore S a)) (h (contDiff_arcSide S a))
    (h ((contDiff_acrossField (contDiff_arcCore S a) (contDiff_arcSide S a)
      (cross_arcCore_ne_zero S a)).const_smul _))]
  simp [arcSide, boxLinear_apply]

theorem isTubeAlong_circleLinearTube (j : Fin k) :
    IsTubeAlong (fun t => boxToCube S.toTangleB (S.circle j t))
      (fun t => boxToCubeLinear S.toTangleB (S.circleFrame j t)) univ (circleLinearTube S j) := by
  refine ⟨contDiff_circleLinearTube S j, fun t _ =>
    ⟨circleLinearTube_zero S j t, 1 / 12, 0, by norm_num, ?_⟩⟩
  have h : ∀ {φ : ℝ → Space}, ContDiff ℝ ∞ φ → DifferentiableAt ℝ φ t := fun h =>
    (h.differentiable (by simp)).differentiableAt
  rw [circleLinearTube, fderiv_linearTube (h (contDiff_circleCore S j))
    (h (contDiff_circleSide S j)) (h (contDiff_circleAcross S j))]
  simp [circleSide, boxLinear_apply]

/-- The linear tubes of a framed tangle are injective for small radii. -/
theorem exists_radius_linearTubes :
    ∃ r > 0, ∀ u u' : ArcIndex g f ⊕ Fin k, ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1,
      ∀ w w' : ℂ, ‖w‖ ≤ r → ‖w'‖ ≤ r →
        Sum.elim (arcLinearTube S) (circleLinearTube S) u (t, w) =
          Sum.elim (arcLinearTube S) (circleLinearTube S) u' (t', w') →
        u = u' ∧ w = w' ∧ (t = t' ∨ u.isRight = true ∧ (t = t' + 1 ∨ t' = t + 1)) := by
  have hd : ∀ {φ : ℝ → Space}, ContDiff ℝ ∞ φ → ∀ t, DifferentiableAt ℝ φ t := fun h t =>
    (h.differentiable (by simp)).differentiableAt
  refine exists_radius_injective (P := fun u : ArcIndex g f ⊕ Fin k => u.isRight = true) ?_ ?_ ?_ ?_
  · rintro (a | j)
    exacts [contDiff_arcLinearTube S a, contDiff_circleLinearTube S j]
  · rintro (a | j) hu t w
    · simp at hu
    · exact circleLinearTube_add_one S j t w
  · rintro (a | j) t ht
    · exact bijective_fderiv_linearTube (hd (contDiff_arcCore S a) t) (hd (contDiff_arcSide S a) t)
        (hd ((contDiff_acrossField (contDiff_arcCore S a) (contDiff_arcSide S a)
          (cross_arcCore_ne_zero S a)).const_smul _) t)
        (inner_acrossField_pos (cross_arcCore_ne_zero S a) ht (ArcIndex.footWidth_pos a))
    · refine bijective_fderiv_linearTube (hd (contDiff_circleCore S j) t)
        (hd (contDiff_circleSide S j) t) (hd (contDiff_circleAcross S j) t) ?_
      rw [circleAcross, inner_smul_right]
      exact mul_pos (inv_pos.2 (Real.sqrt_pos.2 (real_inner_self_pos.2
        (cross_circleCore_ne_zero S j t))))
        (real_inner_self_pos.2 (cross_circleCore_ne_zero S j t))
  · rintro (a | j) (a' | j') t ht t' ht' h <;>
      simp only [Sum.elim_inl, Sum.elim_inr, arcLinearTube_zero, circleLinearTube_zero] at h <;>
      have h' := boxToCube_injective _ h
    · obtain ⟨e, e'⟩ := S.arc_injective _ _ t ht t' ht' h'
      exact ⟨congrArg _ (finSumFinEquiv.injective e), Or.inl e'⟩
    · exact absurd h' (S.arc_ne_circle _ _ t ht t')
    · exact absurd h'.symm (S.arc_ne_circle _ _ t' ht' t)
    · have hfr : ∀ j s, S.circle j (Int.fract s) = S.circle j s := fun j s => by
        simpa using (S.circle_periodic j).sub_int_mul_eq (x := s) ⌊s⌋
      obtain ⟨rfl, e⟩ := S.circle_injective j j' _ ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩ _
        ⟨Int.fract_nonneg t', Int.fract_lt_one t'⟩ (by rw [hfr, hfr, h'])
      refine ⟨rfl, ?_⟩
      obtain ⟨m, hm⟩ := Int.fract_eq_fract.1 e
      have hlo : (-1 : ℤ) ≤ m := by exact_mod_cast (show (-1 : ℝ) ≤ m by linarith [ht.1, ht'.2])
      have hhi : m ≤ (1 : ℤ) := by exact_mod_cast (show (m : ℝ) ≤ 1 by linarith [ht.2, ht'.1])
      interval_cases m <;> push_cast at hm
      · exact Or.inr ⟨rfl, Or.inr (by linarith)⟩
      · exact Or.inl (by linarith)
      · exact Or.inr ⟨rfl, Or.inl (by linarith)⟩

variable {S}

/-- A condition holding at the parameters within `δ` of the two ends. -/
def nearEnds (δ t : ℝ) : Prop :=
  t ≤ δ ∨ 1 - δ ≤ t

theorem exists_abs_sub_le_of_nearEnds {δ t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (h : nearEnds δ t) :
    ∃ e : Bool, |t - (if e then 1 else 0)| ≤ δ := by
  rcases h with h | h
  · exact ⟨false, by simp [abs_of_nonneg ht.1, h]⟩
  · exact ⟨true, by simp [abs_le]; constructor <;> linarith [ht.2]⟩

/-- Near an end an arc in normal form is straight: over the end point, framed by `(0, -1, 0)`. -/
theorem HasStandardEnds.eventually_straight (hS : HasStandardEnds S)
    (hv : S.toTangleB.HasVerticalEnds) (hb : S.HasBlackboardEnds) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ a (e : Bool), ∀ t ∈ Icc (0 : ℝ) 1,
      |t - (if e then 1 else 0)| ≤ δ → arcCore S a t 0 = ArcIndex.endX a e ∧
        arcCore S a t 1 = 0 ∧ deriv (arcCore S a) t 0 = 0 ∧ deriv (arcCore S a) t 1 = 0 ∧
        arcSide S a t = !₂[0, -(1 / 12), 0] := by
  rw [eventually_all]
  intro a
  rw [eventually_all]
  intro e
  obtain ⟨ε, hε, hεv⟩ := hv (finSumFinEquiv a)
  obtain ⟨ε', hε', hεb⟩ := hb (finSumFinEquiv a)
  filter_upwards [hv.eventually_arc_eq, Ioo_mem_nhdsGT hε, Ioo_mem_nhdsGT hε']
    with δ hδ h1 h2 t ht hte
  obtain ⟨hx, hy⟩ := hδ (finSumFinEquiv a) (if e then 1 else 0) (by cases e <;> simp) t ht
    (by linarith [h1.1])
  have hmem : ∀ {z : ℝ}, δ ≤ z → t ∈ Icc 0 z ∪ Icc (1 - z) 1 := fun {z} hz' => by
    have := abs_le.1 hte
    cases e <;> simp at this
    · exact Or.inl ⟨ht.1, by linarith⟩
    · exact Or.inr ⟨by linarith, ht.2⟩
  obtain ⟨hvx, hvy⟩ := hεv t (hmem h1.2.le)
  have hX := congrArg (fun q : Space => q 0) (hS a e)
  simp only [(coe_endPoint_zero a e).1] at hX
  refine ⟨?_, hy, ?_, ?_, ?_⟩
  · rw [← hX]
    show 2 * (S.arc (finSumFinEquiv a) t).1 / S.width - 1 =
      2 * (S.arc (finSumFinEquiv a) (if e then 1 else 0)).1 / S.width - 1
    rw [hx]
  · show deriv (fun t => boxToCube S.toTangleB (S.arc (finSumFinEquiv a) t)) t 0 = 0
    rw [deriv_boxToCube_comp _ (S.arc_contDiff _), boxLinear_apply]
    show 2 * (deriv (S.arc (finSumFinEquiv a)) t).1 / S.width = 0
    rw [hvx]; simp
  · show deriv (fun t => boxToCube S.toTangleB (S.arc (finSumFinEquiv a) t)) t 1 = 0
    rw [deriv_boxToCube_comp _ (S.arc_contDiff _), boxLinear_apply]
    exact hvy
  · rw [arcSide, hεb t (hmem h2.2.le), boxLinear_apply]
    ext i
    fin_cases i <;> simp [boxToCubeLinear]

theorem endDepth_arcCore_end (hS : HasStandardEnds S) (a : ArcIndex g f) (e : Bool) :
    endDepth a (arcCore S a (if e then 1 else 0)) = 0 := by
  show endDepth a (boxToCube S.toTangleB (S.endPoint (finSumFinEquiv a, e))) = 0
  rw [hS a e]
  rcases a with j | j <;>
    simp [endDepth, (coe_endPoint_zero _ e).2, ArcIndex.isTop, faceHeight]

theorem endDepth_arcCore_pos (a : ArcIndex g f) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    0 < endDepth a (arcCore S a t) := by
  have h := abs_lt.1
    (boxToCube_mem_openCube _ (S.arc_mem_openBox (finSumFinEquiv a) t ht)).2.2
  rcases a with j | j <;>
    simp only [arcCore, endDepth, ArcIndex.isTop, faceHeight, ↓reduceIte, Bool.false_eq_true] <;>
    linarith [h.1, h.2]

theorem hasDerivAt_endDepth_arcCore (a : ArcIndex g f) (t : ℝ) :
    HasDerivAt (fun s => endDepth a (arcCore S a s))
      (-(faceHeight (ArcIndex.isTop a) * deriv (arcCore S a) t 2)) t := by
  have h2 := ((EuclideanSpace.proj (2 : Fin 3)).hasFDerivAt (x := arcCore S a t)).comp_hasDerivAt t
    ((contDiff_arcCore S a).differentiable (by simp)).differentiableAt.hasDerivAt
  exact (h2.const_mul _).const_sub 1

/-- At the ends the arcs go into the cube and out of it. -/
theorem HasStandardEnds.deriv_arcCore_sign (hS : HasStandardEnds S)
    (hv : S.toTangleB.HasVerticalEnds) (hb : S.HasBlackboardEnds) (a : ArcIndex g f) :
    deriv (arcCore S a) 0 2 * faceHeight (ArcIndex.isTop a) < 0 ∧
      0 < deriv (arcCore S a) 1 2 * faceHeight (ArcIndex.isTop a) := by
  obtain ⟨δ, hδ, hpos⟩ := ((hS.eventually_straight hv hb).and self_mem_nhdsWithin).exists
  replace hpos : (0 : ℝ) ≤ δ := le_of_lt hpos
  have hne : ∀ t ∈ Icc (0 : ℝ) 1, deriv (arcCore S a) t 0 = 0 → deriv (arcCore S a) t 1 = 0 →
      deriv (arcCore S a) t 2 * faceHeight (ArcIndex.isTop a) ≠ 0 := fun t ht h0 h1 => by
    refine mul_ne_zero (fun h2 => cross_arcCore_ne_zero S a t ht ?_) ?_
    · ext i
      fin_cases i <;> simp [Knot.cross, h0, h1, h2]
    · rcases a with j | j <;> simp [ArcIndex.isTop, faceHeight]
  obtain ⟨-, -, a0, a1, -⟩ :=
    hδ a false 0 (left_mem_Icc.2 zero_le_one) (by simpa using hpos)
  obtain ⟨-, -, b0, b1, -⟩ :=
    hδ a true 1 (right_mem_Icc.2 zero_le_one) (by simpa using hpos)
  have e0 : endDepth a (arcCore S a 0) = 0 := by simpa using endDepth_arcCore_end hS a false
  have e1 : endDepth a (arcCore S a 1) = 0 := by simpa using endDepth_arcCore_end hS a true
  constructor
  · refine lt_of_le_of_ne ?_ (hne 0 (left_mem_Icc.2 zero_le_one) a0 a1)
    have h := ge_of_tendsto ((hasDerivAt_endDepth_arcCore (S := S) a 0).tendsto_slope.mono_left
      (nhdsWithin_mono 0 fun x (hx : x ∈ Ioi (0 : ℝ)) => ne_of_gt hx)) (b := (0 : ℝ)) (by
      filter_upwards [Ioo_mem_nhdsGT (one_pos (α := ℝ))] with t ht
      rw [slope_def_field, e0, sub_zero, sub_zero]
      exact div_nonneg (endDepth_arcCore_pos a ht).le ht.1.le)
    linarith
  · refine lt_of_le_of_ne ?_ (hne 1 (right_mem_Icc.2 zero_le_one) b0 b1).symm
    have h := le_of_tendsto ((hasDerivAt_endDepth_arcCore (S := S) a 1).tendsto_slope.mono_left
      (nhdsWithin_mono 1 fun x (hx : x ∈ Iio (1 : ℝ)) => ne_of_lt hx)) (b := (0 : ℝ)) (by
      filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 from one_pos)] with t ht
      rw [slope_def_field, e1, sub_zero]
      exact div_nonpos_of_nonneg_of_nonpos (endDepth_arcCore_pos a ht).le (by linarith [ht.2]))
    linarith

/-- Over a straight end with velocity towards the inside, resp. the outside, the linear tube is
the straight end tube. -/
theorem arcLinearTube_eq_flatEnd (a : ArcIndex g f) (e : Bool) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (h0 : arcCore S a t 0 = ArcIndex.endX a e) (h1 : arcCore S a t 1 = 0)
    (v0 : deriv (arcCore S a) t 0 = 0) (v1 : deriv (arcCore S a) t 1 = 0)
    (hA : arcSide S a t = !₂[0, -(1 / 12), 0])
    (hs : 0 < (if e then (1 : ℝ) else -1) *
      (deriv (arcCore S a) t 2 * faceHeight (ArcIndex.isTop a))) (w : ℂ) :
    arcLinearTube S a (t, w) = flatEnd a e w + endDepth a (arcCore S a t) • inward a := by
  set z := deriv (arcCore S a) t 2 with hz
  have hz0 : z ≠ 0 := fun e0 => by simp [e0] at hs
  have hn : Knot.cross (deriv (arcCore S a) t) (arcSide S a t) =
      (z / 12) • !₂[(1 : ℝ), 0, 0] := by
    rw [hA]
    ext i
    fin_cases i <;> simp [Knot.cross, v0, v1, hz]; ring
  have hB : acrossField (arcCore S a) (arcSide S a) t =
      (if ArcIndex.rightEnd a e then 1 else -1 : ℝ) • !₂[(1 : ℝ), 0, 0] := by
    rw [acrossField, hn, outsideUnit_of_mem ht, add_zero, smul_smul,
      show ⟪(z / 12) • !₂[(1 : ℝ), 0, 0], (z / 12) • !₂[(1 : ℝ), 0, 0]⟫_ℝ = (z / 12) ^ 2 by
        rw [Knot.inner_eq_three]; simp; ring, Real.sqrt_sq_eq_abs]
    congr 1
    rcases a with j | j <;> cases e <;>
      simp [ArcIndex.isTop, faceHeight, ArcIndex.rightEnd] at hs ⊢ <;>
      first
        | (rw [abs_of_pos (by linarith : 0 < z / 12)]; field_simp)
        | (rw [abs_of_neg (by linarith : z / 12 < 0)]; field_simp)
  show arcCore S a t + w.re • arcSide S a t +
    w.im • ArcIndex.footWidth a • acrossField (arcCore S a) (arcSide S a) t = _
  rw [hB, hA, smul_smul (ArcIndex.footWidth a)]
  conv_lhs => rw [eq_flatEnd_add_endDepth a e h0 h1]
  rw [flatEnd_disc a e w _ _ rfl]

/-- The height of a point of a straight leg of a standard arc. -/
theorem abs_standardArc_two (a : ArcIndex g f) {s : ℝ} (w : ℂ) (hs : s ∈ Icc (0 : ℝ) 1) :
    (s ≤ 1 / 6 → |standardArc a (s, w) 2| = 1 - s) ∧
      (5 / 6 ≤ s → |standardArc a (s, w) 2| = s) := by
  constructor <;> intro h
  · rw [standardArc_of_le h]
    rcases a with i | i <;>
      simp [flatEnd, inward, ArcIndex.isTop, faceHeight]
    · rw [abs_of_nonneg (by linarith [hs.2])]; ring
    · rw [abs_of_nonpos (by linarith [hs.2])]; ring
  · rw [standardArc_of_ge h]
    rcases a with i | i <;>
      simp [flatEnd, inward, ArcIndex.isTop, faceHeight]
    · exact hs.1
    · rw [abs_of_nonpos (by linarith [hs.1])]; ring

/-- **Straight zones.**  Near the ends the linear tubes are reparametrised standard arcs. -/
theorem HasStandardEnds.exists_endZone (hS : HasStandardEnds S)
    (hv : S.toTangleB.HasVerticalEnds) (hb : S.HasBlackboardEnds) :
    ∃ (δ₀ : ℝ) (σ : ArcIndex g f → ℝ → ℝ), 0 < δ₀ ∧ δ₀ < 1 / 4 ∧
      (∀ a, σ a 0 = 0 ∧ σ a 1 = 1) ∧
      (∀ a, ∀ t ∈ Icc (0 : ℝ) 1, nearEnds δ₀ t →
        (∀ w, arcLinearTube S a (t, w) = standardArc a (σ a t, w)) ∧
          σ a t ∈ Icc (0 : ℝ) 1 ∧ (t ∈ Ioo (0 : ℝ) 1 → σ a t ∈ Ioo (0 : ℝ) 1)) ∧
      (∀ a, InjOn (σ a) {t | t ∈ Icc (0 : ℝ) 1 ∧ nearEnds δ₀ t}) ∧
      ∀ η > 0, ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ a, ∀ t ∈ Icc (0 : ℝ) 1, nearEnds δ t → ∀ w,
        1 - η < |standardArc a (σ a t, w) 2| := by
  have hc : ∀ a : ArcIndex g f, Continuous fun t => endDepth a (arcCore S a t) := fun a =>
    continuous_iff_continuousAt.2 fun t => (hasDerivAt_endDepth_arcCore a t).continuousAt
  have hz : ∀ a : ArcIndex g f,
      Continuous fun t => deriv (arcCore S a) t 2 * faceHeight (ArcIndex.isTop a) := fun a =>
    ((EuclideanSpace.proj (2 : Fin 3)).continuous.comp
      (contDiff_infty_iff_deriv.1 (contDiff_arcCore S a)).2.continuous).mul continuous_const
  have hsmall : ∀ η > (0 : ℝ), ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ a : ArcIndex g f, ∀ e : Bool, ∀ t,
      |t - (if e then 1 else 0)| ≤ δ → endDepth a (arcCore S a t) < η ∧
        0 < (if e then (1 : ℝ) else -1) *
          (deriv (arcCore S a) t 2 * faceHeight (ArcIndex.isTop a)) := by
    intro η hη
    rw [eventually_all]
    intro a
    rw [eventually_all]
    intro e
    have h1 : ∀ᶠ t in 𝓝 (if e then (1 : ℝ) else 0), endDepth a (arcCore S a t) < η ∧
        0 < (if e then (1 : ℝ) else -1) *
          (deriv (arcCore S a) t 2 * faceHeight (ArcIndex.isTop a)) := by
      refine ((hc a).continuousAt.eventually_lt continuousAt_const ?_).and
        (continuousAt_const.eventually_lt (continuousAt_const.mul (hz a).continuousAt) ?_)
      · rw [endDepth_arcCore_end hS a e]; exact hη
      · have := hS.deriv_arcCore_sign hv hb a
        cases e <;> simp <;> linarith [this.1, this.2]
    obtain ⟨c, hc', hcd⟩ := Metric.eventually_nhds_iff.1 h1
    filter_upwards [Ioo_mem_nhdsGT hc'] with δ h t ht
    exact hcd (show dist t (if e then 1 else 0) < c from ht.trans_lt h.2)
  obtain ⟨δ₀, ⟨⟨hE, hs₀⟩, hδ₀⟩, hδ₀'⟩ :=
    ((((hS.eventually_straight hv hb).and (hsmall (1 / 6) (by norm_num))).and
      self_mem_nhdsWithin).and (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 4 by norm_num))).exists
  replace hδ₀' : δ₀ < 1 / 4 := hδ₀'.2
  replace hδ₀ : 0 < δ₀ := hδ₀
  let d : ArcIndex g f → ℝ → ℝ := fun a t => endDepth a (arcCore S a t)
  let σ : ArcIndex g f → ℝ → ℝ := fun a t => if t ≤ δ₀ then d a t else 1 - d a t
  have hd0 : ∀ a, d a 0 = 0 ∧ d a 1 = 0 := fun a =>
    ⟨by simpa [d] using endDepth_arcCore_end hS a false,
      by simpa [d] using endDepth_arcCore_end hS a true⟩
  have hd : ∀ a, ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ d a t := fun a t ht => by
    rcases ht.1.eq_or_lt with rfl | h
    · exact (hd0 a).1.ge
    rcases ht.2.eq_or_lt with rfl | h'
    · exact (hd0 a).2.ge
    exact (endDepth_arcCore_pos a ⟨h, h'⟩).le
  refine ⟨δ₀, σ, hδ₀, hδ₀', fun a => ⟨?_, ?_⟩, fun a t ht hn => ?_, fun a t ht t' ht' he => ?_,
    fun η hη => ?_⟩
  · simp [σ, hδ₀.le, (hd0 a).1]
  · simp [σ, show ¬ (1 : ℝ) ≤ δ₀ by linarith, (hd0 a).2]
  · obtain ⟨e, he⟩ := exists_abs_sub_le_of_nearEnds ht hn
    obtain ⟨h0, h1, v0, v1, hA⟩ := hE a e t ht he
    obtain ⟨h6, hsg⟩ := hs₀ a e t he
    have hd_ := hd a t ht
    refine ⟨fun w => ?_, ?_, fun h => ?_⟩
    · rw [arcLinearTube_eq_flatEnd a e ht h0 h1 v0 v1 hA hsg]
      cases e
      · have ht' : t ≤ δ₀ := by simpa [abs_of_nonneg ht.1] using he
        rw [show σ a t = d a t from if_pos ht', standardArc_of_le h6.le]
      · have ht' : ¬ t ≤ δ₀ := by
          simp [abs_le] at he
          linarith
        rw [show σ a t = 1 - d a t from if_neg ht', standardArc_of_ge (by linarith)]
        module
    · simp only [σ, d]
      split_ifs <;> constructor <;> linarith
    · have := endDepth_arcCore_pos (S := S) a h
      simp only [σ, d]
      split_ifs <;> constructor <;> linarith
  · obtain ⟨b, hb₁⟩ := exists_abs_sub_le_of_nearEnds ht.1 ht.2
    obtain ⟨b', hb₂⟩ := exists_abs_sub_le_of_nearEnds ht'.1 ht'.2
    have h6 := (hs₀ a b t hb₁).1
    have h6' := (hs₀ a b' t' hb₂).1
    have hd₁ := hd a t ht.1
    have hd₂ := hd a t' ht'.1
    have hb' : b = b' ∧ d a t = d a t' := by
      simp only [σ] at he
      simp only [abs_le] at hb₁ hb₂
      cases b <;> cases b' <;> simp at hb₁ hb₂ ⊢ <;> split_ifs at he <;> simp only [d] at * <;>
        linarith
    obtain ⟨rfl, hdd⟩ := hb'
    obtain ⟨x₁, y₁, -⟩ := hE a b t ht.1 hb₁
    obtain ⟨x₂, y₂, -⟩ := hE a b t' ht'.1 hb₂
    have hγ : arcCore S a t = arcCore S a t' := by
      rw [eq_flatEnd_add_endDepth a b x₁ y₁, eq_flatEnd_add_endDepth a b x₂ y₂]
      show _ + d a t • _ = _ + d a t' • _
      rw [hdd]
    exact (S.arc_injective _ _ t ht.1 t' ht'.1 (boxToCube_injective _ hγ)).2
  · filter_upwards [hsmall η hη, Ioo_mem_nhdsGT hδ₀] with δ h hδ a t ht hn w
    have hn' : nearEnds δ₀ t := hn.imp (fun h => by linarith [hδ.2]) fun h => by linarith [hδ.2]
    obtain ⟨e, he⟩ := exists_abs_sub_le_of_nearEnds ht hn
    obtain ⟨e', he'⟩ := exists_abs_sub_le_of_nearEnds ht hn'
    have hη' : d a t < η := (h a e t he).1
    have h6 : d a t < 1 / 6 := (hs₀ a e' t he').1
    have hd_ := hd a t ht
    simp only [σ]
    split_ifs
    · rw [(abs_standardArc_two a w ⟨hd_, by linarith⟩).1 h6.le]; linarith
    · rw [(abs_standardArc_two a w ⟨by linarith, by linarith⟩).2 (by linarith)]; linarith

/-- **Framed tangles with standard ends have tubes.**  A framed tangle with standard end points
which is vertical and framed by `(0, -1, 0)` near them has tubes with the standard end discs;
near the ends these are the linear tubes. -/
theorem HasStandardEnds.exists_areTubesOf_linear_ends (hS : HasStandardEnds S)
    (hv : S.toTangleB.HasVerticalEnds) (hb : S.HasBlackboardEnds) :
    ∃ K J, AreTubesOf S K J ∧ ∃ δ > 0, ∀ a t, t ≤ δ ∨ 1 - δ ≤ t → ∀ w,
      K a (t, w) = arcLinearTube S a (t, w) := by
  obtain ⟨δ₀, σ, hδ₀, hδ₀', hσend, hzone, hσinj, hnear⟩ := hS.exists_endZone hv hb
  obtain ⟨r₁, hr₁, hinj⟩ := exists_radius_linearTubes S
  let M : Set Space := (⋃ a, arcCore S a '' Icc δ₀ (1 - δ₀)) ∪ ⋃ j, circleCore S j '' Icc 0 1
  have hM : IsCompact M :=
    (isCompact_iUnion fun a => isCompact_Icc.image (contDiff_arcCore S a).continuous).union
      (isCompact_iUnion fun j => isCompact_Icc.image (contDiff_circleCore S j).continuous)
  have hMcube : M ⊆ openCube := by
    rintro q (h | h) <;> obtain ⟨x, t, ht, rfl⟩ := mem_iUnion.1 h
    · exact boxToCube_mem_openCube _
        (S.arc_mem_openBox _ t ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    · exact boxToCube_mem_openCube _ (S.circle_mem_openBox _ t)
  obtain ⟨η, hη, hηM⟩ : ∃ η > 0, ∀ q ∈ M, |q 2| < 1 - η := by
    rcases M.eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, fun q hq => absurd hq (by simp [h])⟩
    · obtain ⟨q, hq, hmax⟩ := hM.exists_isMaxOn h
        (f := fun q : Space => |q 2|) (EuclideanSpace.proj (2 : Fin 3)).continuous.abs.continuousOn
      refine ⟨(1 - |q 2|) / 2, by linarith [(hMcube hq).2.2], fun x hx => ?_⟩
      linarith [isMaxOn_iff.1 hmax x hx, (hMcube hq).2.2]
  let W : Set Space := openCube ∩ {q | |q 2| < 1 - η}
  have hlt : ∀ (i : Fin 3) (b : ℝ), IsOpen {q : Space | |q i| < b} := fun i b =>
    isOpen_lt (EuclideanSpace.proj i).continuous.abs continuous_const
  have hW : IsOpen W := ((hlt 0 1).inter ((hlt 1 1).inter (hlt 2 1))).inter (hlt 2 (1 - η))
  obtain ⟨δ, hδη, hδ0, hδδ₀⟩ := ((hnear η hη).and (Ioo_mem_nhdsGT hδ₀)).exists
  choose r₂ hr₂ hr₂W using fun a => exists_thin_of_core
    (L := fun p : ℝ × ℂ => arcLinearTube S a (δ₀ + p.1 * (1 - 2 * δ₀), p.2))
    ((contDiff_arcLinearTube S a).continuous.comp
      (f := fun p : ℝ × ℂ => (δ₀ + p.1 * (1 - 2 * δ₀), p.2))
      ((continuous_const.add (continuous_fst.mul continuous_const)).prodMk continuous_snd))
    hW.isClosed_compl fun s hs => by
      have hm : arcCore S a (δ₀ + s * (1 - 2 * δ₀)) ∈ M := Or.inl (mem_iUnion.2 ⟨a, _,
        ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩, rfl⟩)
      simp only [mem_compl_iff, not_not, arcLinearTube_zero]
      exact ⟨hMcube hm, hηM _ hm⟩
  choose r₃ hr₃ hr₃W using fun j =>
    exists_thin_of_core (contDiff_circleLinearTube S j).continuous hW.isClosed_compl
      fun s hs => by
      have hm : circleCore S j s ∈ M := Or.inr (mem_iUnion.2 ⟨j, s, hs, rfl⟩)
      simp only [mem_compl_iff, not_not, circleLinearTube_zero]
      exact ⟨hMcube hm, hηM _ hm⟩
  obtain ⟨r, hr, hr1, hrr, hra, hrj⟩ : ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ 2 * r ≤ r₁ ∧
      (∀ a, r ≤ r₂ a) ∧ ∀ j, r ≤ r₃ j := by
    have h : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r ∧ r ≤ 1 ∧ 2 * r ≤ r₁ ∧ (∀ a, r ≤ r₂ a) ∧
        ∀ j, r ≤ r₃ j := by
      filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT (one_pos (α := ℝ)),
        Ioo_mem_nhdsGT (half_pos hr₁),
        eventually_all.2 fun a => (Ioo_mem_nhdsGT (hr₂ a).1 :
          Ioo 0 (r₂ a) ∈ 𝓝[>] (0 : ℝ)),
        eventually_all.2 fun j => (Ioo_mem_nhdsGT (hr₃ j).1 :
          Ioo 0 (r₃ j) ∈ 𝓝[>] (0 : ℝ))] with r h h1 h2 h3 h4
      exact ⟨h, h1.2.le, by linarith [h2.2], fun a => (h3 a).2.le, fun j => (h4 j).2.le⟩
    exact h.exists
  let ρ : ℝ → ℝ := fun t =>
    1 - (1 - r) * (smoothTransition (2 * t / δ - 1) * smoothTransition (2 * (1 - t) / δ - 1))
  have hρc : ContDiff ℝ ∞ ρ :=
    contDiff_const.sub (contDiff_const.mul
      ((smoothTransition.contDiff.comp
          (((contDiff_const.mul contDiff_id).div_const _).sub contDiff_const)).mul
        (smoothTransition.contDiff.comp
          (((contDiff_const.mul (contDiff_const.sub contDiff_id)).div_const _).sub
            contDiff_const))))
  have hρ : ∀ t, 0 < ρ t ∧ ρ t ≤ 1 := fun t => by
    have h0 := mul_nonneg (smoothTransition.nonneg (2 * t / δ - 1))
      (smoothTransition.nonneg (2 * (1 - t) / δ - 1))
    have h1 := mul_le_one₀ (smoothTransition.le_one (2 * t / δ - 1))
      (smoothTransition.nonneg (2 * (1 - t) / δ - 1)) (smoothTransition.le_one _)
    constructor <;> simp only [ρ] <;> nlinarith
  have hρm : ∀ t ∈ Icc δ (1 - δ), ρ t = r := fun t ht => by
    simp only [ρ]
    rw [smoothTransition.one_of_one_le
        (by rw [le_sub_iff_add_le, le_div_iff₀ hδ0]; linarith [ht.1]),
      smoothTransition.one_of_one_le
        (by rw [le_sub_iff_add_le, le_div_iff₀ hδ0]; linarith [ht.2])]
    ring
  let K : ArcIndex g f → ℝ × ℂ → Space := fun a p => arcLinearTube S a (p.1, ρ p.1 • p.2)
  let J : Fin k → ℝ × ℂ → Space := fun j p => circleLinearTube S j (p.1, r • p.2)
  have hsm : ∀ {c : ℝ}, 0 ≤ c → ∀ {w : ℂ}, ‖w‖ ≤ 2 → ‖c • w‖ ≤ 2 * c := fun {c} hc {w} hw => by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc]; nlinarith
  have hsm2 : ∀ t {w : ℂ}, ‖w‖ ≤ 2 → ‖ρ t • w‖ ≤ 2 := fun t w hw =>
    (hsm (hρ t).1.le hw).trans (by linarith [(hρ t).2])
  have hsr : ∀ {w : ℂ}, ‖w‖ ≤ 2 → ‖r • w‖ ≤ r₁ := fun hw => (hsm hr.le hw).trans hrr
  have hmid : ∀ a, ∀ t ∈ Icc δ₀ (1 - δ₀), ∀ w, ‖w‖ ≤ 2 → K a (t, w) ∈ W := by
    intro a t ht w hw
    have hden : 0 < 1 - 2 * δ₀ := by linarith
    have h := hr₂W a ((t - δ₀) / (1 - 2 * δ₀))
      ⟨div_nonneg (by linarith [ht.1]) hden.le, (div_le_one hden).2 (by linarith [ht.2])⟩
      (ρ t • w) ((hsm (hρ t).1.le hw).trans (by
        rw [hρm t ⟨by linarith [ht.1], by linarith [ht.2]⟩]; linarith [hra a]))
    simp only [mem_compl_iff, not_not, div_mul_cancel₀ _ hden.ne', add_sub_cancel] at h
    exact h
  have hfract : ∀ j t w, J j (Int.fract t, w) = J j (t, w) := fun j t w => by
    simpa using (Function.Periodic.sub_int_mul_eq (f := fun s => J j (s, w))
      (fun s => circleLinearTube_add_one S j s _) (x := t) ⌊t⌋)
  have hJW : ∀ j t w, ‖w‖ ≤ 2 → J j (t, w) ∈ W := fun j t w hw => by
    rw [← hfract]
    have h := hr₃W j _ ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩ (r • w)
      ((hsm hr.le hw).trans (by linarith [hrj j]))
    simpa only [mem_compl_iff, not_not] using h
  -- thick points are outside the middle
  have hthick : ∀ a, ∀ t ∈ Icc (0 : ℝ) 1, t < δ ∨ 1 - δ < t → ∀ w : ℂ,
      K a (t, w) ∉ W := fun a t ht h w hm => by
    have h2 := hm.2
    simp only [K, mem_ofPred_eq,
      (hzone a t ht (h.imp (fun h => by linarith) (fun h => by linarith))).1] at h2
    linarith [hδη a t ht (h.imp le_of_lt le_of_lt) (ρ t • w)]
  have hzoneEq : ∀ a a', ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1, nearEnds δ₀ t →
      nearEnds δ₀ t' → ∀ w w' : ℂ, ‖w‖ ≤ 2 → ‖w'‖ ≤ 2 → K a (t, w) = K a' (t', w') →
      a = a' ∧ t = t' ∧ w = w' := by
    intro a a' t ht t' ht' hz₁ hz₂ w w' hw hw' h
    obtain ⟨e₁, hσ₁, -⟩ := hzone a t ht hz₁
    obtain ⟨e₂, hσ₂, -⟩ := hzone a' t' ht' hz₂
    simp only [K, e₁, e₂] at h
    have e := injOn_standardArc (x₁ := (a, σ a t, ρ t • w))
      ⟨⟨by linarith [hσ₁.1], by linarith [hσ₁.2]⟩, hsm2 t hw⟩
      (x₂ := (a', σ a' t', ρ t' • w'))
      ⟨⟨by linarith [hσ₂.1], by linarith [hσ₂.2]⟩, hsm2 t' hw'⟩ h
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, e₁, e₂⟩ := e
    obtain rfl := hσinj a ⟨ht, hz₁⟩ ⟨ht', hz₂⟩ e₁
    exact ⟨rfl, rfl, smul_right_injective ℂ (hρ t).1.ne' e₂⟩
  have hKtube : ∀ a, IsTubeAlong (fun t => boxToCube S.toTangleB (S.arc (finSumFinEquiv a) t))
      (fun t => boxToCubeLinear S.toTangleB (S.arcFrame (finSumFinEquiv a) t)) (Icc 0 1) (K a) :=
    fun a => (isTubeAlong_arcLinearTube S a).thin (σ := ρ) hρc fun t => (hρ t).1
  have hJtube : ∀ j, IsTubeAlong (fun t => boxToCube S.toTangleB (S.circle j t))
      (fun t => boxToCubeLinear S.toTangleB (S.circleFrame j t)) univ (J j) :=
    fun j => (isTubeAlong_circleLinearTube S j).thin (σ := fun _ => r) contDiff_const fun _ => hr
  have hJper : ∀ j t w, J j (t + 1, w) = J j (t, w) := fun j t w =>
    circleLinearTube_add_one S j t (r • w)
  have hρ1 : ∀ t, t ≤ δ / 2 ∨ 1 - δ / 2 ≤ t → ρ t = 1 := by
    rintro t (h | h)
    · simp [ρ, smoothTransition.zero_of_nonpos
        (sub_nonpos.2 ((div_le_one hδ0).2 (by linarith : 2 * t ≤ δ)))]
    · simp [ρ, smoothTransition.zero_of_nonpos
        (sub_nonpos.2 ((div_le_one hδ0).2 (by linarith : 2 * (1 - t) ≤ δ)))]
  refine ⟨K, J, ⟨hKtube, hJtube,
    fun a w hw => ?_, fun a t ht w hw => ?_,
    fun j t w hw => ⟨(hJW j t w hw).1, hJper j t w⟩, ?_, ?_, ?_⟩,
    δ / 2, half_pos hδ0, fun a t ht w => by simp [K, hρ1 t ht]⟩
  · have h0 : ρ 0 = 1 := hρ1 0 (Or.inl (half_pos hδ0).le)
    have h1 : ρ 1 = 1 := hρ1 1 (Or.inr (by linarith))
    simp only [K, h0, h1, one_smul, (hzone a 0 (left_mem_Icc.2 zero_le_one) (Or.inl hδ₀.le)).1,
      (hzone a 1 (right_mem_Icc.2 zero_le_one) (Or.inr (by linarith))).1, hσend a]
    exact ⟨standardArc_zero hw, standardArc_one hw⟩
  · by_cases h : nearEnds δ₀ t
    · obtain ⟨e, -, hio⟩ := hzone a t (Ioo_subset_Icc_self ht) h
      simp only [K, e]
      exact standardArc_mem_openCube (hio ht) (hsm2 t hw)
    · simp only [nearEnds, not_or, not_le] at h
      exact (hmid a t ⟨h.1.le, h.2.le⟩ w hw).1
  · rintro ⟨a, t, w⟩ ⟨ht, hw⟩ ⟨a', t', w'⟩ ⟨ht', hw'⟩ h
    simp only at ht hw ht' hw' h
    suffices H : a = a' ∧ t = t' ∧ w = w' by
      obtain ⟨rfl, rfl, rfl⟩ := H
      rfl
    by_cases h₁ : t ∈ Icc δ (1 - δ)
    · by_cases h₂ : t' ∈ Icc δ (1 - δ)
      · obtain ⟨e, e₂, e₃⟩ := hinj (.inl a) (.inl a') t ht t' ht' (ρ t • w) (ρ t' • w')
          (by rw [hρm t h₁]; exact hsr hw) (by rw [hρm t' h₂]; exact hsr hw') h
        rcases e₃ with rfl | ⟨hP, -⟩
        · exact ⟨Sum.inl_injective e, rfl, smul_right_injective ℂ (hρ t).1.ne' e₂⟩
        · simp at hP
      · simp only [mem_Icc, not_and_or, not_le] at h₂
        have hz₂ : nearEnds δ₀ t' := h₂.imp (fun h => by linarith) (fun h => by linarith)
        by_cases hz₁ : nearEnds δ₀ t
        · exact hzoneEq a a' t ht t' ht' hz₁ hz₂ w w' hw hw' h
        · simp only [nearEnds, not_or, not_le] at hz₁
          exact absurd (h ▸ hmid a t ⟨hz₁.1.le, hz₁.2.le⟩ w hw) (hthick a' t' ht' h₂ w')
    · simp only [mem_Icc, not_and_or, not_le] at h₁
      have hz₁ : nearEnds δ₀ t := h₁.imp (fun h => by linarith) (fun h => by linarith)
      by_cases hz₂ : nearEnds δ₀ t'
      · exact hzoneEq a a' t ht t' ht' hz₁ hz₂ w w' hw hw' h
      · simp only [nearEnds, not_or, not_le] at hz₂
        exact absurd (h ▸ hmid a' t' ⟨hz₂.1.le, hz₂.2.le⟩ w' hw') (hthick a t ht h₁ w)
  · rintro ⟨j, t, w⟩ ⟨ht, hw⟩ ⟨j', t', w'⟩ ⟨ht', hw'⟩ h
    simp only at ht hw ht' hw' h
    obtain ⟨e, e₂, e₃⟩ := hinj (.inr j) (.inr j') t ⟨ht.1, ht.2.le⟩ t' ⟨ht'.1, ht'.2.le⟩
      (r • w) (r • w') (hsr hw) (hsr hw') h
    obtain rfl := Sum.inr_injective e
    obtain rfl := smul_right_injective ℂ hr.ne' e₂
    rcases e₃ with rfl | ⟨-, rfl | rfl⟩
    · rfl
    · linarith [ht.2, ht'.1]
    · linarith [ht'.2, ht.1]
  · intro a j t w t' w' ht hw hw' h
    by_cases h₁ : t ∈ Icc δ (1 - δ)
    · obtain ⟨e, -⟩ := hinj (.inl a) (.inr j) t ht (Int.fract t')
        ⟨Int.fract_nonneg t', (Int.fract_lt_one t').le⟩ (ρ t • w) (r • w')
        (by rw [hρm t h₁]; exact hsr hw) (hsr hw') (h.trans (hfract j t' w').symm)
      simp at e
    · simp only [mem_Icc, not_and_or, not_le] at h₁
      exact hthick a t ht h₁ w (h ▸ hJW j t' w' hw')

/-- Framed tangles with standard ends, in normal form near them, have tubes. -/
theorem HasStandardEnds.exists_areTubesOf (hS : HasStandardEnds S)
    (hv : S.toTangleB.HasVerticalEnds) (hb : S.HasBlackboardEnds) :
    ∃ K J, AreTubesOf S K J :=
  let ⟨K, J, h, _⟩ := hS.exists_areTubesOf_linear_ends hv hb
  ⟨K, J, h⟩

end FiniteTypeFoundations
