/-
Isotopies of generalized framed links do not pass through a puncture.
-/
import Canon.Lemmas.Skein.RogerYang.CrossinglessExamples
import Mathlib.Analysis.Complex.CoveringMap

/-!
# Isotopies do not pass through a puncture

Roger and Yang remark that a strand of a generalized framed link cannot be isotoped through a
puncture.  In a punctured plane we prove it for the isotopies of `Skein.RogerYang.Link.IsotopicB`:
whether a framed link without arcs winds around the puncture is unchanged.  So a ring that has
the puncture inside is not isotopic to a ring that has it outside.

## Main results

* `Checks.RogerYang.hasLog_of_isotopicB`: a link that does not wind around a puncture is isotopic
  only to such links.
* `Checks.RogerYang.isotopicB_rings_iff`: the isotopies between rings with one centre.
-/

open scoped Manifold ContDiff
open Set Topology Skein Skein.RogerYang Skein.RogerYang.Plane

noncomputable section

namespace Checks.RogerYang

/-- The position of a point of the plane as seen from `v`, a complex number. -/
def seenFrom (v x : E2) : ℂ :=
  ⟨x 0 - v 0, x 1 - v 1⟩

/-- The point `v` is seen at `0` only from itself. -/
theorem seenFrom_eq_zero {v x : E2} : seenFrom v x = 0 ↔ x = v := by
  rw [Complex.ext_iff]
  refine ⟨fun ⟨h0, h1⟩ => ?_, fun h => by simp [seenFrom, h]⟩
  ext i
  fin_cases i
  · exact sub_eq_zero.1 h0
  · exact sub_eq_zero.1 h1

/-- The position depends continuously on the point. -/
theorem continuous_seenFrom (v : E2) : Continuous (seenFrom v) := by
  have h : seenFrom v = fun x => ((x 0 - v 0 : ℝ) : ℂ) + ((x 1 - v 1 : ℝ) : ℂ) * Complex.I := by
    funext x
    exact Complex.ext (by simp [seenFrom]) (by simp [seenFrom])
  rw [h]
  fun_prop

/-- The set `S` of the thickened plane does not wind around the line over `v`: the logarithm of
the position seen from `v` has a continuous branch on `S`. -/
def HasLog (v : E2) (S : Set (E2 × ℝ)) : Prop :=
  ∃ f : C(S, ℂ), ∀ p, Complex.exp (f p) = seenFrom v p.1.1

/-- **Winding around a puncture is kept by isotopies.**  If a link has no point over the punctures
and does not wind around the puncture `v`, the same holds for every isotopic link. -/
theorem hasLog_of_isotopicB {V : Set E2} {v : E2} (hv : v ∈ V) {L L' : Link V}
    (h : L.IsotopicB L') (hL : ∀ p ∈ L.1, p.1 ∉ V) (hlog : HasLog v L.1) : HasLog v L'.1 := by
  obtain ⟨n, m, c, a, ⟨hc, -⟩, hP, h0, h1⟩ := h
  obtain ⟨f, hf⟩ := hlog
  have hu0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hu1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  -- there are no arcs
  have hm : IsEmpty (Fin m) := ⟨fun j => by
    have hr : ((0, 0) : ℝ × ℝ) ∈ bandRect := ⟨⟨le_rfl, zero_le_one⟩, by norm_num, by norm_num⟩
    refine hL (a 0 j (0, 0)) ?_ (((hP 0 hu0).2.2.2.2.2.1 j (0, 0) hr).2 (.inl rfl))
    rw [h0]
    exact .inr (mem_iUnion.2 ⟨j, mem_image_of_mem _ hr⟩)⟩
  -- the annuli move off the line over the puncture
  have hne : ∀ (u : unitInterval) (i : Fin n) (s : ℝ) (t : Icc (-1 : ℝ) 1),
      seenFrom v (c u i (s, t)).1 ≠ 0 := fun u i s t e =>
    (hP u u.2).2.1 _ ⟨i, s, t, abs_le.2 t.2, rfl⟩ (seenFrom_eq_zero.1 e ▸ hv)
  have hper : ∀ (u : unitInterval) i s t, c u i (s + 1, t) = c u i (s, t) := fun u =>
    (hP u u.2).1.2.1
  have hcont : Continuous fun p : unitInterval × (Fin n × (ℝ × Icc (-1 : ℝ) 1)) =>
      c p.1 p.2.1 (p.2.2.1, (p.2.2.2 : ℝ)) := by
    have h : Continuous fun x : Fin n × (ℝ × ℝ × ℝ) => c x.2.1 x.1 x.2.2 :=
      continuous_prod_of_discrete_left.2 fun i => (hc i).continuous
    have h' : Continuous fun p : unitInterval × (Fin n × (ℝ × Icc (-1 : ℝ) 1)) =>
      (p.2.1, ((p.1 : ℝ), (p.2.2.1, (p.2.2.2 : ℝ)))) := by fun_prop
    exact h.comp h'
  have hmem : ∀ (i : Fin n) (s : ℝ) (t : Icc (-1 : ℝ) 1), c 0 i (s, t) ∈ L.1 := fun i s t => by
    rw [h0]
    exact .inl ⟨i, s, t, abs_le.2 t.2, rfl⟩
  let H : C(unitInterval × (Fin n × (ℝ × Icc (-1 : ℝ) 1)), {z : ℂ // z ≠ 0}) :=
    ⟨fun p => ⟨seenFrom v (c p.1 p.2.1 (p.2.2.1, p.2.2.2)).1, hne _ _ _ _⟩,
      ((continuous_seenFrom v).comp (continuous_fst.comp hcont)).subtype_mk _⟩
  let F : C(Fin n × (ℝ × Icc (-1 : ℝ) 1), ℂ) :=
    ⟨fun p => f ⟨c 0 p.1 (p.2.1, p.2.2), hmem _ _ _⟩, f.continuous.comp (Continuous.subtype_mk
      (hcont.comp ((continuous_const (y := (0 : unitInterval))).prodMk continuous_id)) _)⟩
  have H0 : ∀ x, H (0, x) = (⟨_, Complex.exp_ne_zero (F x)⟩ : {z : ℂ // z ≠ 0}) := fun x =>
    Subtype.ext (hf ⟨c 0 x.1 (x.2.1, x.2.2), hmem _ _ _⟩).symm
  let G := Complex.isCoveringMap_exp.liftHomotopy H F H0
  have hG : ∀ p, Complex.exp (G p) = H p := fun p =>
    congrArg Subtype.val (congrFun (Complex.isCoveringMap_exp.liftHomotopy_lifts H F H0) p)
  have hG0 : ∀ x, G (0, x) = F x := Complex.isCoveringMap_exp.liftHomotopy_zero H F H0
  -- the branch is periodic along the annuli
  have hGper : ∀ u i s t, G (u, i, s + 1, t) = G (u, i, s, t) := fun u i s t => by
    refine congrFun (Complex.isCoveringMap_exp.eq_of_comp_eq
      (g₁ := fun u => G (u, i, s + 1, t)) (g₂ := fun u => G (u, i, s, t))
      (G.continuous.comp (by fun_prop)) (G.continuous.comp (by fun_prop))
      (funext fun u => Subtype.ext ?_) 0 ?_) u
    · change Complex.exp (G _) = Complex.exp (G _)
      rw [hG, hG]
      change seenFrom v (c u i (s + 1, t)).1 = seenFrom v (c u i (s, t)).1
      rw [hper]
    · exact (hG0 _).trans ((congrArg f (Subtype.ext (hper 0 i s t))).trans (hG0 _).symm)
  have hGint : ∀ i s t (k : ℤ), G (1, i, s + k, t) = G (1, i, s, t) := fun i s t k => by
    have : Function.Periodic (fun s => G (1, i, s, t)) 1 := fun s => hGper 1 i s t
    simpa using this.int_mul k s
  -- the second link is a quotient of finitely many rectangles
  have hmem' : ∀ (i : Fin n) (s : Icc (0 : ℝ) 1) (t : Icc (-1 : ℝ) 1), c 1 i (s, t) ∈ L'.1 :=
    fun i s t => by
      rw [h1]
      exact .inl ⟨i, s, t, abs_le.2 t.2, rfl⟩
  have hk : Continuous fun k : Fin n × (Icc (0 : ℝ) 1 × Icc (-1 : ℝ) 1) =>
      ((1 : unitInterval), (k.1, ((k.2.1 : ℝ), k.2.2))) := by fun_prop
  let Ψ : C(Fin n × (Icc (0 : ℝ) 1 × Icc (-1 : ℝ) 1), L'.1) :=
    ⟨fun k => ⟨c 1 k.1 (k.2.1, k.2.2), hmem' _ _ _⟩, Continuous.subtype_mk (hcont.comp hk) _⟩
  have hΨ : Function.Surjective Ψ := by
    rintro ⟨x, hx⟩
    rw [h1] at hx
    obtain ⟨i, s, t, ht, rfl⟩ | hx := hx
    · refine ⟨⟨i, ⟨Int.fract s, Int.fract_nonneg s, (Int.fract_lt_one s).le⟩, t, abs_le.1 ht⟩,
        Subtype.ext ?_⟩
      have : Function.Periodic (fun s => c 1 i (s, t)) 1 := fun s => hper 1 i s t
      have h2 := this.int_mul ⌊s⌋ (Int.fract s)
      rw [mul_one, Int.fract_add_floor] at h2
      exact h2.symm
    · exact (hm.false (mem_iUnion.1 hx).choose).elim
  have hq : IsQuotientMap Ψ := Ψ.continuous.isClosedMap.isQuotientMap Ψ.continuous hΨ
  let g : C(Fin n × (Icc (0 : ℝ) 1 × Icc (-1 : ℝ) 1), ℂ) :=
    ⟨fun k => G (1, k.1, k.2.1, k.2.2), G.continuous.comp (by fun_prop)⟩
  have hg : Function.FactorsThrough g Ψ := by
    rintro ⟨i, s, t⟩ ⟨i', s', t'⟩ e
    obtain ⟨rfl, ht, k, hk⟩ := (hP 1 hu1).1.2.2.2.1 i i' s t s' t' (abs_le.2 t.2) (abs_le.2 t'.2)
      (congrArg Subtype.val e)
    obtain rfl := Subtype.ext ht
    show G (1, i, s, t) = G (1, i, s', t)
    rw [hk, hGint]
  refine ⟨IsQuotientMap.lift hq g hg, fun p => ?_⟩
  obtain ⟨k, rfl⟩ := hΨ p
  exact (congrArg Complex.exp (DFunLike.congr_fun (hq.lift_comp g hg) k)).trans (hG _)

/-- A link of the plane punctured at `(5, 0)`: the vertical ring of radius `r ≠ 5` around the
origin. -/
theorem isLinkParam_ring {r : ℝ} (h0 : 0 < r) (h5 : r ≠ 5) :
    IsLinkParam ({point 5 0} : Set E2) (fun _ : Fin 1 => ringBand fun _ => r)
      (fun j : Fin 0 => (j.elim0 : ℝ × ℝ → E2 × ℝ)) := by
  refine ⟨isBandFamily_ringBand contDiff_const fun _ => h0, ?_, fun j => j.elim0,
    fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0,
    by simp [arcBandSet]⟩
  rintro _ ⟨_, s, t, _, rfl⟩ h
  obtain ⟨hc, hs⟩ := point_eq_iff.1 (mem_singleton_iff.1 h)
  refine h5 ((sq_eq_sq₀ h0.le (by norm_num)).1 ?_)
  linear_combination (r * Real.cos (2 * Real.pi * s) + 5) * hc +
    r * Real.sin (2 * Real.pi * s) * hs - r ^ 2 * Real.sin_sq_add_cos_sq (2 * Real.pi * s)

/-- The vertical ring of radius `r` around the origin, in the plane punctured at `(5, 0)`. -/
def ring {r : ℝ} (h0 : 0 < r) (h5 : r ≠ 5) : Link ({point 5 0} : Set E2) :=
  ⟨_, 1, 0, _, _, isLinkParam_ring h0 h5, rfl⟩

/-- The ring with the puncture outside does not wind around it. -/
theorem hasLog_ring {r : ℝ} (h0 : 0 < r) (h5 : r < 5) :
    HasLog (point 5 0) (ring h0 h5.ne).1 := by
  have hre : ∀ p : (ring h0 h5.ne).1, -seenFrom (point 5 0) p.1.1 ∈ Complex.slitPlane := by
    rintro ⟨_, ⟨_, s, t, _, rfl⟩ | h⟩
    · refine .inl ?_
      have := mul_le_of_le_one_right h0.le (Real.cos_le_one (2 * Real.pi * s))
      simp [seenFrom, ringBand, point]
      linarith
    · exact (mem_iUnion.1 h).choose.elim0
  refine ⟨⟨fun p => Complex.log (-seenFrom (point 5 0) p.1.1) + Real.pi * Complex.I,
    (Continuous.clog ((continuous_seenFrom _).comp (by fun_prop)).neg hre).add
      continuous_const⟩, fun p => ?_⟩
  change Complex.exp (_ + _) = _
  rw [Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_log (Complex.slitPlane_ne_zero (hre p))]
  ring

/-- The ring with the puncture inside winds around it. -/
theorem not_hasLog_ring {r : ℝ} (h0 : 0 < r) (h5 : 5 < r) :
    ¬ HasLog (point 5 0) (ring h0 h5.ne').1 := by
  rintro ⟨f, hf⟩
  have hmem : ∀ s : ℝ, ringBand (fun _ => r) (s, 0) ∈ (ring h0 h5.ne').1 := fun s =>
    .inl ⟨0, s, 0, by simp, rfl⟩
  have hc : Continuous fun s : ℝ => f ⟨_, hmem s⟩ := f.continuous.comp
    (((contDiff_ringBand contDiff_const).continuous.comp (by fun_prop)).subtype_mk _)
  have hw : ∀ s : ℝ, 1 - (5 / r : ℝ) * Complex.exp ((-(2 * Real.pi * s) : ℝ) * Complex.I) ∈
      Complex.slitPlane := fun s => by
    refine .inl ?_
    rw [Complex.sub_re, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, Complex.one_re]
    have := mul_le_of_le_one_right (by positivity : 0 ≤ 5 / r)
      (Real.cos_le_one (-(2 * Real.pi * s)))
    linarith [(div_lt_one h0).2 h5]
  let g : ℝ → ℂ := fun s => f ⟨_, hmem s⟩ - ((2 * Real.pi * s : ℝ) * Complex.I +
    Complex.log (1 - (5 / r : ℝ) * Complex.exp ((-(2 * Real.pi * s) : ℝ) * Complex.I)))
  have hg : Continuous g := hc.sub ((by fun_prop : Continuous fun s : ℝ =>
    ((2 * Real.pi * s : ℝ) : ℂ) * Complex.I).add (Continuous.clog (by fun_prop) hw))
  have he : ∀ s, Complex.exp (g s) = r := fun s => by
    rw [Complex.exp_sub, Complex.exp_add, Complex.exp_log (Complex.slitPlane_ne_zero (hw s)), hf,
      div_eq_iff (mul_ne_zero (Complex.exp_ne_zero _) (Complex.slitPlane_ne_zero (hw s)))]
    have e1 : Complex.exp ((2 * Real.pi * s : ℝ) * Complex.I) *
        Complex.exp ((-(2 * Real.pi * s) : ℝ) * Complex.I) = 1 := by
      rw [← Complex.exp_add, Complex.ofReal_neg, neg_mul, add_neg_cancel, Complex.exp_zero]
    have e2 : (r : ℂ) * (5 / r : ℝ) = 5 := by
      exact_mod_cast mul_div_cancel₀ (5 : ℝ) h0.ne'
    have e3 : seenFrom (point 5 0) (ringBand (fun _ => r) (s, 0)).1 =
        r * Complex.exp ((2 * Real.pi * s : ℝ) * Complex.I) - 5 :=
      Complex.ext
        (by rw [Complex.sub_re, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]; rfl)
        (by rw [Complex.sub_im, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]; rfl)
    rw [e3]
    linear_combination (Complex.exp ((2 * Real.pi * s : ℝ) * Complex.I) *
      Complex.exp ((-(2 * Real.pi * s) : ℝ) * Complex.I)) * e2 + 5 * e1
  have h := Complex.isCoveringMap_exp.const_of_comp hg
    (fun s s' => Subtype.ext ((he s).trans (he s').symm)) 1 0
  have hγ : f ⟨_, hmem 1⟩ = f ⟨_, hmem 0⟩ := congrArg f (Subtype.ext (by simp [ringBand]))
  have hF : Complex.exp ((-(2 * Real.pi * (1 : ℝ)) : ℝ) * Complex.I) = 1 := by
    simpa using Complex.exp_neg (2 * Real.pi * Complex.I)
  simp only [g, hγ, hF] at h
  simp [Real.pi_ne_zero] at h

/-- Isotopies can be run backwards. -/
theorem isotopicB_reverse {V : Set E2} {L L' : Link V} (h : L.IsotopicB L') : L'.IsotopicB L := by
  obtain ⟨n, m, c, a, ⟨hc, ha⟩, hP, h0, h1⟩ := h
  have hr : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ fun p : ℝ × ℝ × ℝ => (1 - p.1, p.2) :=
    contMDiff_iff_contDiff.2 (by fun_prop)
  exact ⟨n, m, fun u => c (1 - u), fun u => a (1 - u),
    ⟨fun i => (hc i).comp hr, fun j => (ha j).comp hr.contMDiffOn fun p hp => ⟨mem_univ _, hp.2⟩⟩,
    fun u hu => hP _ ⟨sub_nonneg.2 hu.2, sub_le_self 1 hu.1⟩, by simpa using h1, by simpa using h0⟩

/-- **A ring can be widened up to the puncture, not over it.**  Two rings around the origin are
isotopic in the plane punctured at `(5, 0)` exactly when the puncture is inside both of them or
outside both. -/
theorem isotopicB_rings_iff {r r' : ℝ} (h0 : 0 < r) (h5 : r ≠ 5) (h0' : 0 < r') (h5' : r' ≠ 5) :
    (ring h0 h5).IsotopicB (ring h0' h5') ↔ (r < 5 ↔ r' < 5) := by
  have hV : ∀ {r : ℝ} (h0 : 0 < r) (h5 : r ≠ 5), ∀ p ∈ (ring h0 h5).1,
      p.1 ∉ ({point 5 0} : Set E2) := by
    rintro r h0 h5 p (hp | hp)
    · exact (isLinkParam_ring h0 h5).2.1 p hp
    · exact (mem_iUnion.1 hp).choose.elim0
  constructor
  · intro h
    refine ⟨fun hr => ?_, fun hr => ?_⟩
    · by_contra hr'
      exact not_hasLog_ring h0' (lt_of_le_of_ne (not_lt.1 hr') h5'.symm)
        (hasLog_of_isotopicB (mem_singleton (point 5 0)) h (hV h0 h5) (hasLog_ring h0 hr))
    · by_contra hr'
      exact not_hasLog_ring h0 (lt_of_le_of_ne (not_lt.1 hr') h5.symm)
        (hasLog_of_isotopicB (mem_singleton (point 5 0)) (isotopicB_reverse h) (hV h0' h5')
          (hasLog_ring h0' hr))
  · intro h
    refine ⟨1, 0, fun u _ => ringBand fun _ => (1 - u) * r + u * r', fun _ j => j.elim0,
      ⟨fun _ => ?_, fun j => j.elim0⟩, fun u hu => isLinkParam_ring ?_ ?_, ?_, ?_⟩
    · have hR : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => (1 - p.1) * r + p.1 * r' := by fun_prop
      have hθ : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => 2 * Real.pi * p.2.1 := by fun_prop
      exact (contMDiff_iff_contDiff.2 (contDiff_point (hR.mul hθ.cos) (hR.mul hθ.sin))).prodMk
        (contMDiff_iff_contDiff.2 (by fun_prop))
    · exact convex_Ioi (0 : ℝ) h0 h0' (sub_nonneg.2 hu.2) hu.1 (sub_add_cancel 1 u)
    · rcases h5.lt_or_gt with hr | hr
      · exact (convex_Iio (5 : ℝ) hr (h.1 hr) (sub_nonneg.2 hu.2) hu.1 (sub_add_cancel 1 u)).ne
      · have hr' : 5 < r' := lt_of_le_of_ne (not_lt.1 fun e => hr.not_gt (h.2 e)) h5'.symm
        exact (convex_Ioi (5 : ℝ) hr hr' (sub_nonneg.2 hu.2) hu.1 (sub_add_cancel 1 u)).ne'
    · simp [ring]
    · simp [ring]

end Checks.RogerYang
