/-
Tests for the action of the translations of the strip on maps of the disk.
-/
import Canon.FloerAnalysis.Translation
import Canon.HeegaardFloer.Holomorphic.Moduli.Sanity
import Canon.Lemmas.HeegaardFloer.StripMap

/-!
# Tests for `FloerAnalysis.translate`

* The source's form: at the point of the disk with strip coordinates `(s, t)` the translate by
  `τ` takes the value of the map at the point with coordinates `(s, t + τ)`, and the translates
  of a map are exactly its translates in the sense of the unparametrised moduli spaces.
* Values: the translate by `τ` of the inclusion of the disk sends the centre to
  `i tanh (π τ / 2)`; for `τ → +∞` a translate tends to the value at `i` and for `τ → -∞` to the
  value at `-i` at every point of the open disk.
* Properties: an action of the additive group of the real numbers, natural in the space of values
  and preserving the boundary arc at `1`, jointly continuous for the
  uniform topology; it keeps Whitney disks, their classes and the moduli spaces, and the orbit of
  a holomorphic disk is its point of the unparametrised moduli space.
* Examples and non-examples: on the inclusion of the disk the action is free, on a constant map
  it is trivial; the reflection of the disk in the imaginary axis is no translate of the
  inclusion.
-/

namespace FloerAnalysis

namespace TranslationSanity

open Metric Complex Filter Topology Set HeegaardFloer

open scoped Manifold ContDiff Real

variable {X : Type*} [TopologicalSpace X]

/-- The bound on the parameter of the automorphism. -/
theorem abs_neg_tanh_lt_one (τ : ℝ) : |-Real.tanh (π * τ / 2)| < 1 := by
  rw [abs_neg]
  exact Real.abs_tanh_lt_one _

/-- The composite of the parameters of two translations is the parameter of the sum. -/
theorem neg_tanh_add (σ τ : ℝ) :
    (-Real.tanh (π * σ / 2) + -Real.tanh (π * τ / 2)) /
        (1 + -Real.tanh (π * σ / 2) * -Real.tanh (π * τ / 2)) =
      -Real.tanh (π * (σ + τ) / 2) := by
  rw [show π * (σ + τ) / 2 = π * σ / 2 + π * τ / 2 by ring, Real.tanh_eq_sinh_div_cosh,
    Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh, Real.sinh_add, Real.cosh_add]
  have ha := Real.cosh_pos (π * σ / 2)
  have hb := Real.cosh_pos (π * τ / 2)
  field_simp
  ring

/-- The source's form. At the point of strip coordinates `(s, t)` the translate by `τ` takes the
value of the map at the point of coordinates `(s, t + τ)`. -/
theorem translate_stripMap (τ : ℝ) (u : C(closedBall (0 : ℂ) 1, X)) {w : ℂ}
    {z z' : closedBall (0 : ℂ) 1} (h0 : 0 ≤ w.re) (h1 : w.re ≤ 1) (hz : (z : ℂ) = stripMap w)
    (hz' : (z' : ℂ) = stripMap (w + τ * I)) : translate τ u z = u z' := by
  refine congrArg u (Subtype.ext ?_)
  rw [coe_diskTranslation, hz, hz', stripMap_add_mul_I τ h0 h1]

/-- Property. The translate by zero is the map itself. -/
theorem translate_zero (u : C(closedBall (0 : ℂ) 1, X)) : translate 0 u = u := by
  refine ContinuousMap.ext fun z => congrArg u (Subtype.ext ?_)
  simp [diskTranslationFun_zero]

/-- Property. Translating by `σ + τ` is translating by `τ` and then by `σ`. -/
theorem translate_add (σ τ : ℝ) (u : C(closedBall (0 : ℂ) 1, X)) :
    translate (σ + τ) u = translate σ (translate τ u) := by
  refine ContinuousMap.ext fun z => congrArg u (Subtype.ext ?_)
  simp only [coe_diskTranslation]
  rw [diskTranslationFun_comp (abs_neg_tanh_lt_one τ) (abs_neg_tanh_lt_one σ)
    (mem_closedBall_zero_iff.1 z.2), neg_tanh_add, add_comm τ σ]

/-- Property. Translating by `-τ` undoes translating by `τ`. -/
theorem translate_neg_translate (τ : ℝ) (u : C(closedBall (0 : ℂ) 1, X)) :
    translate (-τ) (translate τ u) = u := by
  rw [← translate_add, neg_add_cancel, translate_zero]

/-- The automorphism of the disk depends continuously on the time. -/
theorem continuous_time : Continuous fun τ : ℝ =>
    diskTranslation (-Real.tanh (π * τ / 2)) (abs_neg_tanh_lt_one τ) := by
  have htanh : Continuous Real.tanh := by
    rw [show Real.tanh = fun a => Real.sinh a / Real.cosh a from
      funext Real.tanh_eq_sinh_div_cosh]
    exact Real.continuous_sinh.div Real.continuous_cosh fun a => (Real.cosh_pos a).ne'
  refine ContinuousMap.continuous_of_continuous_uncurry _ (Continuous.subtype_mk ?_ _)
  unfold diskTranslationFun
  exact Continuous.div (by fun_prop) (by fun_prop) fun p =>
    one_add_I_mul_ne_zero (abs_neg_tanh_lt_one p.1) (mem_closedBall_zero_iff.1 p.2.2)

/-- Property. The translations act continuously for the topology of uniform convergence. -/
theorem continuous_translate :
    Continuous fun p : ℝ × C(closedBall (0 : ℂ) 1, X) => translate p.1 p.2 :=
  ContinuousMap.continuous_comp'.comp ((continuous_time.comp continuous_fst).prodMk continuous_snd)

/-- Property. A translate takes the values of the map at the two ends. -/
theorem translate_ends (τ : ℝ) (u : C(closedBall (0 : ℂ) 1, X)) {z : closedBall (0 : ℂ) 1}
    (hz : (z : ℂ) = I ∨ (z : ℂ) = -I) : translate τ u z = u z := by
  refine congrArg u (Subtype.ext ?_)
  rw [coe_diskTranslation]
  rcases hz with h | h <;> rw [h]
  · exact diskTranslationFun_I (abs_neg_tanh_lt_one τ)
  · exact diskTranslationFun_neg_I (abs_neg_tanh_lt_one τ)

/-- Value. As `τ` tends to `+∞`, the translates tend at every point of the open disk to the value
at `i`, the end `t = +∞`. -/
theorem tendsto_translate_atTop (u : C(closedBall (0 : ℂ) 1, X)) {z : closedBall (0 : ℂ) 1}
    (hz : ‖(z : ℂ)‖ < 1) {i : closedBall (0 : ℂ) 1} (hi : (i : ℂ) = I) :
    Tendsto (fun τ => translate τ u z) atTop (𝓝 (u i)) := by
  refine (u.continuous.tendsto i).comp (tendsto_subtype_rng.2 ?_)
  rw [hi]
  refine (tendsto_stripMap_atTop (stripInv z)).congr fun τ => ?_
  rw [coe_diskTranslation,
    stripMap_add_mul_I τ (re_stripInv_pos hz).le (re_stripInv_lt_one hz).le, stripMap_stripInv hz]

/-- Value. As `τ` tends to `-∞`, the translates tend at every point of the open disk to the value
at `-i`, the end `t = -∞`. -/
theorem tendsto_translate_atBot (u : C(closedBall (0 : ℂ) 1, X)) {z : closedBall (0 : ℂ) 1}
    (hz : ‖(z : ℂ)‖ < 1) {i : closedBall (0 : ℂ) 1} (hi : (i : ℂ) = -I) :
    Tendsto (fun τ => translate τ u z) atBot (𝓝 (u i)) := by
  refine (u.continuous.tendsto i).comp (tendsto_subtype_rng.2 ?_)
  rw [hi]
  refine (tendsto_stripMap_atBot (stripInv z)).congr fun τ => ?_
  rw [coe_diskTranslation,
    stripMap_add_mul_I τ (re_stripInv_pos hz).le (re_stripInv_lt_one hz).le, stripMap_stripInv hz]

/-- The source's form. The translates of a map are exactly the maps that are translates of it in
the sense of the unparametrised moduli spaces. -/
theorem isTranslate_iff_exists_translate {u v : C(closedBall (0 : ℂ) 1, X)} :
    IsTranslate u v ↔ ∃ τ : ℝ, v = translate τ u := by
  rw [ModuliSanity.isTranslate_iff]
  constructor
  · rintro ⟨c, hc, rfl⟩
    refine ⟨-(2 / π) * Real.artanh c, ContinuousMap.ext fun z => congrArg u (Subtype.ext ?_)⟩
    have h : π * (-(2 / π) * Real.artanh c) / 2 = -Real.artanh c := by
      field_simp
    simp only [coe_diskTranslation, h, Real.tanh_neg, neg_neg, Real.tanh_artanh (abs_lt.1 hc)]
  · rintro ⟨τ, rfl⟩
    exact ⟨_, abs_neg_tanh_lt_one τ, rfl⟩

/-- Value. The translate by `τ` of the inclusion of the disk sends the centre to
`i tanh (π τ / 2)`. -/
theorem translate_incl_zero (τ : ℝ) {z : closedBall (0 : ℂ) 1} (hz : (z : ℂ) = 0) :
    translate τ ModelDisk.incl z = I * Real.tanh (π * τ / 2) := by
  change diskTranslationFun (-Real.tanh (π * τ / 2)) z = _
  simp [diskTranslationFun, hz]

/-- Property. Composing with a map after translating is translating the composite, so that the
action is natural in the space of values. -/
theorem comp_translate {Y : Type*} [TopologicalSpace Y] (f : C(X, Y)) (τ : ℝ)
    (u : C(closedBall (0 : ℂ) 1, X)) : f.comp (translate τ u) = translate τ (f.comp u) :=
  rfl

/-- Value. The translate of the inclusion of the disk keeps the middle of the boundary arc through
`1` on the right half of the circle, the boundary arc `s = 1`: its real part is
`(1 - tanh² (π τ / 2)) / (1 + tanh² (π τ / 2))`. -/
theorem translate_incl_one_re (τ : ℝ) {z : closedBall (0 : ℂ) 1} (hz : (z : ℂ) = 1) :
    0 < (translate τ ModelDisk.incl z).re := by
  change 0 < (diskTranslationFun (-Real.tanh (π * τ / 2)) z).re
  have h : Real.tanh (π * τ / 2) ^ 2 < 1 := by
    rw [sq_lt_one_iff_abs_lt_one]
    exact Real.abs_tanh_lt_one _
  simp only [diskTranslationFun, hz, Complex.div_re, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.I_re, Complex.ofReal_re,
    Complex.I_im, Complex.ofReal_im, Complex.add_re, Complex.one_im, Complex.sub_im,
    Complex.mul_im, Complex.add_im]
  rw [← add_div]
  exact div_pos (by nlinarith) (by nlinarith)

/-- Example. On the inclusion of the disk the action is free. -/
theorem translate_incl_injective : Function.Injective fun τ => translate τ ModelDisk.incl := by
  intro σ τ h
  have h' := congrArg (fun f : C(closedBall (0 : ℂ) 1, ℂ) =>
    (f ⟨0, mem_closedBall_self zero_le_one⟩).im) h
  simp only [translate_incl_zero _ (rfl : ((⟨0, mem_closedBall_self zero_le_one⟩ :
    closedBall (0 : ℂ) 1) : ℂ) = 0)] at h'
  rw [Complex.I_mul_im, Complex.I_mul_im, Complex.ofReal_re, Complex.ofReal_re] at h'
  have h2 : Real.tanh (π * σ / 2) = Real.tanh (π * τ / 2) := h'
  have h3 := congrArg Real.artanh h2
  rw [Real.artanh_tanh, Real.artanh_tanh] at h3
  have := Real.pi_pos
  field_simp at h3
  exact h3

/-- Non-example. On a constant map the action is trivial. -/
theorem translate_const (τ : ℝ) (x : X) :
    translate τ (ContinuousMap.const _ x) = ContinuousMap.const _ x :=
  rfl

/-- Non-example. The reflection of the disk in the imaginary axis, which keeps `±i`, is no
translate of the inclusion. -/
theorem ne_translate_of_one_to_neg_one {v : C(closedBall (0 : ℂ) 1, ℂ)}
    {z : closedBall (0 : ℂ) 1} (hz : (z : ℂ) = 1) (hv : v z = -1) (τ : ℝ) :
    translate τ ModelDisk.incl ≠ v := by
  intro h
  have h' := congrArg Complex.re (DFunLike.congr_fun h z)
  rw [hv] at h'
  change (diskTranslationFun (-Real.tanh (π * τ / 2)) z).re = _ at h'
  rw [re_diskTranslationFun, hz, one_re, mul_one, neg_re, one_re] at h'
  have hc := abs_lt.1 (abs_neg_tanh_lt_one τ)
  have : 0 ≤ (1 - (-Real.tanh (π * τ / 2)) ^ 2) /
      normSq (1 + I * (-Real.tanh (π * τ / 2) : ℝ) * 1) :=
    div_nonneg (by nlinarith) (normSq_nonneg _)
  linarith

section Moduli

variable {Tα Tβ : Set X} {x y : X}

/-- Property. A translate of a Whitney disk is one with the same ends, in the same class. -/
theorem translate_isWhitneyDisk (τ : ℝ) {u : C(closedBall (0 : ℂ) 1, X)}
    (hu : IsWhitneyDisk Tα Tβ x y u) :
    ∃ h : IsWhitneyDisk Tα Tβ x y (translate τ u),
      (Quot.mk _ ⟨translate τ u, h⟩ : WhitneyClass Tα Tβ x y) = Quot.mk _ ⟨u, hu⟩ :=
  ⟨hu.comp_diskTranslation _, hu.whitneyClass_mk_comp_diskTranslation _⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {Y : Type*} [TopologicalSpace Y] {M : ModelWithCorners ℝ E H} [ChartedSpace H Y]
  [IsManifold M ∞ Y] {J : ℝ → ∀ p : Y, TangentSpace M p →L[ℝ] TangentSpace M p}
  {Sα Sβ : Set Y} {a b : Y} {φ : WhitneyClass Sα Sβ a b}

/-- Property. The translations act on every moduli space, and the orbit of a holomorphic disk is
its point of the unparametrised moduli space. -/
theorem range_translate_mem_unparametrizedModuli {u : C(closedBall (0 : ℂ) 1, Y)}
    (hu : u ∈ moduliSpace M J Sα Sβ a b φ) :
    (∀ τ, translate τ u ∈ moduliSpace M J Sα Sβ a b φ) ∧
      (Set.range fun τ => translate τ u) ∈ unparametrizedModuli M J Sα Sβ a b φ := by
  have horb : (Set.range fun τ => translate τ u) = {v | IsTranslate u v} := by
    ext v
    simp only [Set.mem_range, Set.mem_ofPred_eq, isTranslate_iff_exists_translate]
    exact ⟨fun ⟨τ, h⟩ => ⟨τ, h.symm⟩, fun ⟨τ, h⟩ => ⟨τ, h.symm⟩⟩
  refine ⟨fun τ => ?_, horb ▸ (ModuliSanity.setOf_isTranslate_mem_unparametrizedModuli hu).1⟩
  have h : translate τ u ∈ ⋃₀ unparametrizedModuli M J Sα Sβ a b φ :=
    ⟨_, (ModuliSanity.setOf_isTranslate_mem_unparametrizedModuli hu).1,
      isTranslate_iff_exists_translate.2 ⟨τ, rfl⟩⟩
  rwa [ModuliSanity.sUnion_unparametrizedModuli] at h

/-- Example. The translates of the inclusion of the disk are holomorphic disks in the plane from
`-i` to `i` between the two halves of the unit circle, all different. -/
theorem translate_incl_mem_moduliSpace (τ : ℝ) :
    translate τ ModelDisk.incl ∈ moduliSpace 𝓘(ℝ, ℂ) (ModuliSanity.mulStructure I)
      {z : ℂ | ‖z‖ = 1 ∧ 0 ≤ z.re} {z : ℂ | ‖z‖ = 1 ∧ z.re ≤ 0} (-I) I
      (Quot.mk _ ⟨ModelDisk.incl, isWhitneyDisk_incl⟩) := by
  refine (range_translate_mem_unparametrizedModuli ?_).1 τ
  exact ⟨ModuliSanity.isAlmostComplexPath_mulStructure I_mul_I, isWhitneyDisk_incl, rfl,
    ModuliSanity.isHolomorphicDisk_incl⟩

end Moduli

end TranslationSanity

end FloerAnalysis
