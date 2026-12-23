/-
Hyperbolic structures whose developing maps fold an end.
-/
import Canon.Lemmas.Hyperbolic.CuspTube
import Canon.Lemmas.Links2.DehnSurgery.SquareCusp
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Developing maps that fold an end

The polynomial `v³ - 3 v` has its critical points in the closed unit disc, and maps the complement
of a slightly larger disc onto `ℂ`, though not injectively. So it gives local homeomorphisms from
hyperbolic 3-space that map a neighbourhood of the end of the square cusp onto simple regions
without being injective or a covering map there.

* `ComparisonTheorems.CompleteEnd.foldedCusp`: a hyperbolic structure on the square cusp whose developing
  map sends the points above the height one onto a horoball (`foldedCusp_dev_image`), although the
  meridian has trivial holonomy.
* `ComparisonTheorems.CompleteEnd.foldedTube`: a hyperbolic structure on the square cusp whose developing
  map sends the points above the height one onto a deleted neighbourhood of a geodesic
  (`foldedTube_dev_image`), but is not a covering map (`not_isCoveringMapOn_foldedTube`).
-/

open Complex Hyperbolic Published2.DehnSurgery Set Topology
open scoped MatrixGroups

noncomputable section

namespace ComparisonTheorems.CompleteEnd

/-- Every complex number is the value of the polynomial `v³ - 3 v` at a point outside the disc of
radius `5 / 4`, since the squares of the three roots have the sum `6`. -/
theorem exists_cubic_eq (w : ℂ) : ∃ v : ℂ, 5 / 4 < ‖v‖ ∧ v ^ 3 - 3 * v = w := by
  obtain ⟨v, hv⟩ : ∃ v : ℂ, v ^ 3 - 3 * v = w := by
    have hdeg : (Polynomial.X ^ 3 - 3 * Polynomial.X - Polynomial.C w).degree = 3 := by
      compute_degree!
    obtain ⟨v, hv⟩ := IsAlgClosed.exists_root
      (Polynomial.X ^ 3 - 3 * Polynomial.X - Polynomial.C w) (by rw [hdeg]; decide)
    refine ⟨v, ?_⟩
    have h : v ^ 3 - 3 * v - w = 0 := by
      simpa [Polynomial.IsRoot] using hv
    exact sub_eq_zero.1 h
  obtain ⟨d, hd⟩ : ∃ d : ℂ, d ^ 2 = 12 - 3 * v ^ 2 := IsAlgClosed.exists_pow_nat_eq _ two_pos
  by_contra h
  push Not at h
  have h1 : ‖v‖ ≤ 5 / 4 := le_of_not_gt fun h' => h v h' hv
  have h2 : ‖(d - v) / 2‖ ≤ 5 / 4 := le_of_not_gt fun h' => h _ h' (by
    linear_combination hv + (d - 3 * v) / 8 * hd)
  have h3 : ‖(-d - v) / 2‖ ≤ 5 / 4 := le_of_not_gt fun h' => h _ h' (by
    linear_combination hv + (-d - 3 * v) / 8 * hd)
  have h6 : v ^ 2 + ((d - v) / 2) ^ 2 + ((-d - v) / 2) ^ 2 = 6 := by
    linear_combination hd / 2
  have h7 := (norm_add₃_le (a := v ^ 2) (b := ((d - v) / 2) ^ 2) (c := ((-d - v) / 2) ^ 2))
  rw [h6, norm_pow, norm_pow, norm_pow, show ‖(6 : ℂ)‖ = 6 by simp] at h7
  have hb : ∀ x : ℝ, 0 ≤ x → x ≤ 5 / 4 → x ^ 2 ≤ 25 / 16 := fun x h0 hx => by nlinarith
  linarith [hb _ (norm_nonneg _) h1, hb _ (norm_nonneg _) h2, hb _ (norm_nonneg _) h3]

/-- The map `(z, t) ↦ (log (1 + t / 4) + 2 π i re z, im z)` of the points with `0 < t`. -/
def foldCylinder : OpenPartialHomeomorph (ℂ × ℝ) (ℂ × ℝ) where
  toFun q := ((Real.log (1 + q.2 / 4) : ℂ) + (2 * Real.pi * q.1.re : ℝ) * I, q.1.im)
  invFun q := (((q.1.im / (2 * Real.pi) : ℝ) : ℂ) + (q.2 : ℂ) * I, 4 * (Real.exp q.1.re - 1))
  source := {q | 0 < q.2}
  target := {q | 0 < q.1.re}
  map_source' q (hq : 0 < q.2) := by
    simpa using Real.log_pos (by linarith : 1 < 1 + q.2 / 4)
  map_target' q (hq : 0 < q.1.re) :=
    mul_pos four_pos (sub_pos.2 (Real.one_lt_exp_iff.2 hq))
  left_inv' q (hq : 0 < q.2) := by
    refine Prod.ext (Complex.ext ?_ ?_) ?_
    · simp [mul_div_cancel_left₀ q.1.re (show (2 : ℝ) * Real.pi ≠ 0 by positivity)]
    · simp
    · simp [Real.exp_log (by positivity : 0 < 1 + q.2 / 4), mul_div_cancel₀]
  right_inv' q _ := by
    refine Prod.ext (Complex.ext ?_ ?_) ?_
    · simp
    · simp [-Complex.ofReal_div, mul_div_cancel₀ q.1.im (show (2 : ℝ) * Real.pi ≠ 0 by positivity)]
    · simp [-Complex.ofReal_div]
  open_source := isOpen_lt continuous_const continuous_snd
  open_target := isOpen_lt continuous_const (by fun_prop)
  continuousOn_toFun := by
    have h : ContinuousOn (fun q : ℂ × ℝ => Real.log (1 + q.2 / 4)) {q | 0 < q.2} :=
      ContinuousOn.log (by fun_prop) fun q (hq : 0 < q.2) => by positivity
    exact ((Complex.continuous_ofReal.comp_continuousOn h).add (by fun_prop)).prodMk (by fun_prop)
  continuousOn_invFun := by fun_prop

/-- The map `v ↦ v³ - 3 v` is a local homeomorphism outside the closed unit disc. -/
theorem isLocalHomeomorphOn_cubic :
    IsLocalHomeomorphOn (fun q : ℂ × ℝ => (q.1 ^ 3 - 3 * q.1, q.2)) {q | 1 < ‖q.1‖} := by
  intro q (hq : 1 < ‖q.1‖)
  have hd : HasStrictDerivAt (fun v : ℂ => v ^ 3 - 3 * v) (3 * q.1 ^ 2 - 3) q.1 := by
    simpa using (hasStrictDerivAt_pow 3 q.1).fun_sub ((hasStrictDerivAt_id q.1).const_mul 3)
  have h0 : 3 * q.1 ^ 2 - 3 ≠ 0 := by
    intro h
    have h1 : q.1 ^ 2 = 1 := by linear_combination h / 3
    have h2 := congrArg norm h1
    rw [norm_pow, norm_one] at h2
    nlinarith
  have he := hd.hasStrictFDerivAt_equiv h0
  exact ⟨(he.toOpenPartialHomeomorph _).prod (OpenPartialHomeomorph.refl ℝ),
    ⟨he.mem_toOpenPartialHomeomorph_source, mem_univ _⟩, rfl⟩

/-- The point `(1 + t / 4) exp (2 π i re z)`, outside the closed unit disc. -/
def foldPoint (p : UpperHalfSpace) : ℂ :=
  exp (foldCylinder (UpperHalfSpace.coords p)).1

/-- The absolute value of the point `foldPoint p` is `1 + t / 4`. -/
theorem norm_foldPoint (p : UpperHalfSpace) : ‖foldPoint p‖ = 1 + p.t / 4 := by
  have h : 0 < 1 + p.t / 4 := by linarith [p.t_pos]
  show ‖exp ((Real.log (1 + p.t / 4) : ℂ) + (2 * Real.pi * p.z.re : ℝ) * I)‖ = _
  rw [Complex.norm_exp]
  simp [Real.exp_log h]

/-- The map `p ↦ (im z + i im w, re w)` with `w = v³ - 3 v`, where `v` is the point
`(1 + t / 4) exp (2 π i re z)`. It folds the part of the upper half-space above the height one onto
`ℂ × ℝ`. -/
def fold (p : UpperHalfSpace) : ℂ × ℝ :=
  ((p.z.im : ℂ) + ((foldPoint p ^ 3 - 3 * foldPoint p).im : ℂ) * I,
    (foldPoint p ^ 3 - 3 * foldPoint p).re)

/-- The homeomorphism `(w, y) ↦ (y + i im w, re w)` of `ℂ × ℝ`. -/
def foldCoords : ℂ × ℝ ≃ₜ ℂ × ℝ where
  toFun q := ((q.2 : ℂ) + (q.1.im : ℂ) * I, q.1.re)
  invFun q := ((q.2 : ℂ) + (q.1.im : ℂ) * I, q.1.re)
  left_inv q := Prod.ext (Complex.ext (by simp) (by simp)) (by simp)
  right_inv q := Prod.ext (Complex.ext (by simp) (by simp)) (by simp)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The folding map is a local homeomorphism. -/
theorem isLocalHomeomorph_fold : IsLocalHomeomorph fold := by
  have hc : IsLocalHomeomorph fun p => foldCylinder (UpperHalfSpace.coords p) := by
    rw [isLocalHomeomorph_iff_isLocalHomeomorphOn_univ]
    exact IsLocalHomeomorphOn.comp (g := foldCylinder) (fun q hq => ⟨foldCylinder, hq, rfl⟩)
      (isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.1
        UpperHalfSpace.isOpenEmbedding_coords.isLocalHomeomorph) fun p _ => p.t_pos
  have he := isLocalHomeomorph_prodMap_cexp.comp hc
  have h3 := isLocalHomeomorphOn_cubic.comp
    (isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.1 he) fun p _ =>
      show 1 < ‖foldPoint p‖ by rw [norm_foldPoint]; linarith [p.t_pos]
  exact foldCoords.isLocalHomeomorph.comp (isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.2 h3)

/-- Every point outside the closed unit disc is the point `foldPoint p` of a point `p` with any
given imaginary part. -/
theorem exists_foldPoint_eq {v : ℂ} (hv : 1 < ‖v‖) (y : ℝ) :
    ∃ p : UpperHalfSpace, p.t = 4 * (‖v‖ - 1) ∧ p.z.im = y ∧ foldPoint p = v := by
  refine ⟨UpperHalfSpace.mk ((v.arg / (2 * Real.pi) : ℝ) + (y : ℂ) * I) (4 * (‖v‖ - 1))
    (mul_pos four_pos (sub_pos.2 hv)), rfl, by simp [-Complex.ofReal_div], ?_⟩
  have h1 : (1 : ℝ) + 4 * (‖v‖ - 1) / 4 = ‖v‖ := by ring
  have h2 : 2 * Real.pi * (v.arg / (2 * Real.pi)) = v.arg := mul_div_cancel₀ _ (by positivity)
  have h3 : ((v.arg / (2 * Real.pi) : ℝ) + (y : ℂ) * I).re = v.arg / (2 * Real.pi) := by
    simp [-Complex.ofReal_div]
  show exp ((Real.log (1 + 4 * (‖v‖ - 1) / 4) : ℂ) +
    (2 * Real.pi * ((v.arg / (2 * Real.pi) : ℝ) + (y : ℂ) * I).re : ℝ) * I) = v
  rw [h1, h3, h2, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (by linarith)]
  exact Complex.norm_mul_exp_arg_mul_I v

/-- The points above the height one are mapped onto `ℂ × ℝ`. -/
theorem exists_fold_eq (q : ℂ × ℝ) : ∃ p : UpperHalfSpace, 1 < p.t ∧ fold p = q := by
  obtain ⟨v, hv, hvq⟩ := exists_cubic_eq (q.2 + q.1.im * I)
  obtain ⟨p, hpt, hpy, hp⟩ := exists_foldPoint_eq ((by norm_num : (1 : ℝ) < 5 / 4).trans hv) q.1.re
  refine ⟨p, by linarith, ?_⟩
  rw [fold, hp, hvq, hpy]
  exact Prod.ext (Complex.ext (by simp) (by simp)) (by simp)

/-- The folding map is invariant under `z ↦ z + k` for integers `k`, and commutes with the
translations by `n i`. -/
theorem fold_mk_add (p : UpperHalfSpace) (k n : ℤ) :
    fold (UpperHalfSpace.mk (p.z + (k + n * I)) p.t p.t_pos) = ((fold p).1 + n, (fold p).2) := by
  have h : foldPoint (UpperHalfSpace.mk (p.z + (k + n * I)) p.t p.t_pos) = foldPoint p := by
    show exp ((Real.log (1 + p.t / 4) : ℂ) + (2 * Real.pi * (p.z + (k + n * I)).re : ℝ) * I) =
      exp ((Real.log (1 + p.t / 4) : ℂ) + (2 * Real.pi * p.z.re : ℝ) * I)
    rw [Complex.exp_eq_exp_iff_exists_int]
    exact ⟨k, by simp; ring⟩
  rw [fold, fold, h]
  refine Prod.ext ?_ rfl
  simp
  ring

/-- The imaginary part of the translation vector, as a homomorphism from the group of the square
cusp. -/
def longitudePart : squareCusp.Γ →* Multiplicative ℝ where
  toFun γ := .ofAdd (shiftOf (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace)).im
  map_one' := by
    have h : shiftOf ((1 : squareCusp.Γ) : UpperHalfSpace ≃ᵢ UpperHalfSpace) = 0 := rfl
    rw [h]
    rfl
  map_mul' γ γ' := by
    obtain ⟨c, hc⟩ := Published2.DehnSurgery.exists_apply_eq γ γ.2
    obtain ⟨c', hc'⟩ := Published2.DehnSurgery.exists_apply_eq γ' γ'.2
    have h : shiftOf ((γ * γ' : squareCusp.Γ) : UpperHalfSpace ≃ᵢ UpperHalfSpace) = c + c' := by
      refine shiftOf_eq fun p => ?_
      rw [Subgroup.coe_mul, IsometryEquiv.mul_apply, hc', hc]
      exact UpperHalfSpace.ext (by simp only [UpperHalfSpace.mk_z]; ring) rfl
    rw [h, shiftOf_eq hc, shiftOf_eq hc']
    rfl

/-- The hyperbolic structure on the square cusp developed by the folding map, followed by a local
homeomorphism `q` that turns the translations by real numbers `s` into the Möbius transformations
`h s`. -/
def foldedPair (q : ℂ × ℝ → UpperHalfSpace) (hq : IsLocalHomeomorph q)
    (h : Multiplicative ℝ →* SL(2, ℂ))
    (hh : ∀ (x : ℂ × ℝ) (s : ℝ), q (x.1 + s, x.2) = h (.ofAdd s) • q x) :
    DevelopingPair squareCusp.homeomorph :=
  haveI := squareCusp.t2Space_and_secondCountableTopology.1
  haveI := squareCusp.t2Space_and_secondCountableTopology.2
  DevelopingPair.ofDev squareCusp.homeomorph squareCusp.isQuotientCoveringMap_quotientMk
    inferInstance (q ∘ fold) ((moebius.comp h).comp longitudePart)
    (hq.comp isLocalHomeomorph_fold) fun γ p => by
      obtain ⟨k, n, hγ⟩ := mem_closure_pair_translation.1 γ.2
      have hc : ∀ p, (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) p =
          UpperHalfSpace.mk (p.z + (k + n * I)) p.t p.t_pos := fun p => by
        rw [hγ, translation_apply]
        simp
      show q (fold ((γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) p)) =
        h (.ofAdd (shiftOf (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace)).im) • q (fold p)
      rw [shiftOf_eq hc, hc, fold_mk_add]
      have := hh (fold p) n
      simpa using this

/-- The map `(z, s) ↦ (z, 1 + exp s)` onto the points above the height one. -/
def cuspCoords (q : ℂ × ℝ) : UpperHalfSpace :=
  UpperHalfSpace.mk q.1 (1 + Real.exp q.2) (by positivity)

/-- The map `(z, s) ↦ (exp z, exp (re z + exp s))` onto the deleted neighbourhood of radius
`arsinh 1` of the vertical geodesic. -/
def tubeCoords (q : ℂ × ℝ) : UpperHalfSpace :=
  UpperHalfSpace.mk (exp q.1) (Real.exp (q.1.re + Real.exp q.2)) (Real.exp_pos _)

/-- The map onto the points above the height one is a local homeomorphism. -/
theorem isLocalHomeomorph_cuspCoords : IsLocalHomeomorph cuspCoords := by
  let e : OpenPartialHomeomorph (ℂ × ℝ) (ℂ × ℝ) :=
    { toFun := fun q => (q.1, 1 + Real.exp q.2)
      invFun := fun q => (q.1, Real.log (q.2 - 1))
      source := univ
      target := {q | 1 < q.2}
      map_source' := fun q _ => by simpa using Real.exp_pos q.2
      map_target' := fun _ _ => mem_univ _
      left_inv' := fun q _ => by simp
      right_inv' := fun q (hq : 1 < q.2) => by simp [Real.exp_log (sub_pos.2 hq)]
      open_source := isOpen_univ
      open_target := isOpen_lt continuous_const continuous_snd
      continuousOn_toFun := by fun_prop
      continuousOn_invFun := continuousOn_fst.prodMk (ContinuousOn.log (by fun_prop)
        fun q (hq : 1 < q.2) => (sub_pos.2 hq).ne') }
  have h : IsLocalHomeomorph (UpperHalfSpace.coords ∘ cuspCoords) := fun q =>
    ⟨e, mem_univ q, rfl⟩
  exact h.of_comp UpperHalfSpace.isOpenEmbedding_coords.isLocalHomeomorph
    (UpperHalfSpace.isOpenEmbedding_coords.isInducing.continuous_iff.2 h.continuous)

/-- The map onto the deleted neighbourhood of the vertical geodesic is a local homeomorphism. -/
theorem isLocalHomeomorph_tubeCoords : IsLocalHomeomorph tubeCoords := by
  let e : OpenPartialHomeomorph (ℂ × ℝ) (ℂ × ℝ) :=
    { toFun := fun q => (q.1, Real.exp (q.1.re + Real.exp q.2))
      invFun := fun q => (q.1, Real.log (Real.log q.2 - q.1.re))
      source := univ
      target := {q | Real.exp q.1.re < q.2}
      map_source' := fun q _ => by simpa using Real.exp_pos q.2
      map_target' := fun _ _ => mem_univ _
      left_inv' := fun q _ => by simp
      right_inv' := fun q (hq : Real.exp q.1.re < q.2) => by
        have h1 := (Real.exp_pos _).trans hq
        simp [Real.exp_log (sub_pos.2 ((Real.lt_log_iff_exp_lt h1).2 hq)), Real.exp_log h1]
      open_source := isOpen_univ
      open_target := isOpen_lt (by fun_prop) continuous_snd
      continuousOn_toFun := by fun_prop
      continuousOn_invFun := by
        have h : ∀ q ∈ {q : ℂ × ℝ | Real.exp q.1.re < q.2}, 0 < q.2 ∧ 0 < Real.log q.2 - q.1.re :=
          fun q hq => ⟨(Real.exp_pos _).trans hq,
            sub_pos.2 ((Real.lt_log_iff_exp_lt ((Real.exp_pos _).trans hq)).2 hq)⟩
        exact continuousOn_fst.prodMk (((continuousOn_snd.log fun q hq => (h q hq).1.ne').sub
          (by fun_prop)).log fun q hq => (h q hq).2.ne') }
  have he : IsLocalHomeomorph e := fun q => ⟨e, mem_univ q, rfl⟩
  have h : IsLocalHomeomorph (UpperHalfSpace.coords ∘ tubeCoords) :=
    isLocalHomeomorph_prodMap_cexp.comp he
  exact h.of_comp UpperHalfSpace.isOpenEmbedding_coords.isLocalHomeomorph
    (UpperHalfSpace.isOpenEmbedding_coords.isInducing.continuous_iff.2 h.continuous)

/-- A hyperbolic structure on the square cusp whose developing map folds a neighbourhood of the end
onto a horoball. -/
def foldedCusp : DevelopingPair squareCusp.homeomorph :=
  foldedPair cuspCoords isLocalHomeomorph_cuspCoords
    { toFun := fun s => affineMatrix 0 (s.toAdd : ℂ)
      map_one' := affineMatrix_zero_zero
      map_mul' := fun s s' => by
        rw [affineMatrix_mul]
        simp [add_comm] } fun q s => by
    refine UpperHalfSpace.ext ?_ ?_
    · show q.1 + s = (affineMatrix 0 (s : ℂ) • cuspCoords q).z
      rw [affineMatrix_smul_z, exp_zero, one_mul]
      rfl
    · show _ = (affineMatrix 0 (s : ℂ) • cuspCoords q).t
      rw [affineMatrix_smul_t, zero_re, Real.exp_zero, one_mul]
      rfl

/-- A hyperbolic structure on the square cusp whose developing map folds a neighbourhood of the end
onto a deleted neighbourhood of a geodesic. -/
def foldedTube : DevelopingPair squareCusp.homeomorph :=
  foldedPair tubeCoords isLocalHomeomorph_tubeCoords
    { toFun := fun s => affineMatrix (s.toAdd : ℂ) 0
      map_one' := affineMatrix_zero_zero
      map_mul' := fun s s' => by
        rw [affineMatrix_mul]
        simp } fun q s => by
    refine UpperHalfSpace.ext ?_ ?_
    · show exp (q.1 + s) = (affineMatrix (s : ℂ) 0 • tubeCoords q).z
      rw [affineMatrix_smul_z, add_zero, exp_add, mul_comm]
      rfl
    · show Real.exp ((q.1 + s).re + Real.exp q.2) = (affineMatrix (s : ℂ) 0 • tubeCoords q).t
      rw [affineMatrix_smul_t, ofReal_re]
      show _ = Real.exp s * Real.exp (q.1.re + Real.exp q.2)
      rw [← Real.exp_add]
      simp
      ring

/-- The developing map of the folded cusp maps the points above the height one onto a horoball. -/
theorem foldedCusp_dev_image : foldedCusp.dev '' {p | 1 < p.t} = horoball 1 := by
  rw [horoball_one]
  refine Subset.antisymm ?_ fun q hq => ?_
  · rintro _ ⟨p, -, rfl⟩
    exact lt_add_of_pos_right 1 (Real.exp_pos (fold p).2)
  · obtain ⟨p, hp, h⟩ := exists_fold_eq (q.z, Real.log (q.t - 1))
    refine ⟨p, hp, ?_⟩
    show cuspCoords (fold p) = q
    rw [h]
    exact UpperHalfSpace.ext rfl (show 1 + Real.exp (Real.log (q.t - 1)) = q.t by
      rw [Real.exp_log (sub_pos.2 hq), add_sub_cancel])

/-- The holonomy of the meridian of the folded cusp is trivial. -/
theorem foldedCusp_hol_meridian : foldedCusp.hol meridian = 1 := by
  have h : shiftOf (meridian : UpperHalfSpace ≃ᵢ UpperHalfSpace) = 1 :=
    shiftOf_eq (translation_apply 1)
  show moebius (affineMatrix 0 ((shiftOf (meridian : UpperHalfSpace ≃ᵢ UpperHalfSpace)).im : ℂ)) = 1
  rw [h, one_im, ofReal_zero, affineMatrix_zero_zero, map_one]

/-- The developing map of the folded tube maps the points above the height one onto the deleted
neighbourhood of radius `arsinh 1` of the vertical geodesic. -/
theorem foldedTube_dev_image : foldedTube.dev '' {p | 1 < p.t} =
    Metric.thickening (Real.arsinh 1) {p : UpperHalfSpace | p.z = 0} \ {p | p.z = 0} := by
  have hA : {p : UpperHalfSpace | p.z = 0} =
      (fun p => (1 : SL(2, ℂ)) • p) '' {p : UpperHalfSpace | p.z = 0} := by
    simp
  have hmem : ∀ q : UpperHalfSpace, q ∈ Metric.thickening (Real.arsinh 1)
      {p : UpperHalfSpace | p.z = 0} ↔ ‖q.z‖ < q.t := fun q => by
    rw [hA, mem_thickening_smul_setOf_z_eq_zero_iff, inv_one, one_smul, Real.sinh_arsinh, one_mul]
  refine Subset.antisymm ?_ fun q hq => ?_
  · rintro _ ⟨p, -, rfl⟩
    refine ⟨(hmem _).2 ?_, exp_ne_zero (fold p).1⟩
    show ‖exp (fold p).1‖ < Real.exp ((fold p).1.re + Real.exp (fold p).2)
    rw [Complex.norm_exp, Real.exp_lt_exp]
    exact lt_add_of_pos_right _ (Real.exp_pos _)
  · have hz : q.z ≠ 0 := hq.2
    have h0 : 0 < Real.log q.t - Real.log ‖q.z‖ :=
      sub_pos.2 (Real.log_lt_log (norm_pos_iff.2 hz) ((hmem q).1 hq.1))
    obtain ⟨p, hp, h⟩ := exists_fold_eq (log q.z, Real.log (Real.log q.t - Real.log ‖q.z‖))
    refine ⟨p, hp, ?_⟩
    show tubeCoords (fold p) = q
    rw [h]
    refine UpperHalfSpace.ext (exp_log hz) ?_
    show Real.exp ((log q.z).re + Real.exp (Real.log (Real.log q.t - Real.log ‖q.z‖))) = q.t
    rw [log_re, Real.exp_log h0, add_sub_cancel, Real.exp_log q.t_pos]

/-- The holonomy of the meridian of the folded tube is trivial. -/
theorem foldedTube_hol_meridian : foldedTube.hol meridian = 1 := by
  have h : shiftOf (meridian : UpperHalfSpace ≃ᵢ UpperHalfSpace) = 1 :=
    shiftOf_eq (translation_apply 1)
  show moebius (affineMatrix ((shiftOf (meridian : UpperHalfSpace ≃ᵢ UpperHalfSpace)).im : ℂ) 0) = 1
  rw [h, one_im, ofReal_zero, affineMatrix_zero_zero, map_one]

/-- The holonomy of the longitude of the folded tube is the translation by `1` along the vertical
geodesic. -/
theorem foldedTube_hol_longitude : foldedTube.hol longitude = moebius (affineMatrix 1 0) := by
  have h : shiftOf (longitude : UpperHalfSpace ≃ᵢ UpperHalfSpace) = I :=
    shiftOf_eq (translation_apply I)
  show moebius (affineMatrix ((shiftOf (longitude : UpperHalfSpace ≃ᵢ UpperHalfSpace)).im : ℂ) 0) =
    _
  rw [h, I_im, ofReal_one]

/-- A point of the vertical line over `0` at the height `t` is mapped to `(0, u³ - 3 u)`, where
`u = 1 + t / 4`. -/
theorem fold_mk_zero {t : ℝ} (ht : 0 < t) :
    fold (UpperHalfSpace.mk 0 t ht) = (0, (1 + t / 4) ^ 3 - 3 * (1 + t / 4)) := by
  have h0 : 0 < 1 + t / 4 := by positivity
  have h : foldPoint (UpperHalfSpace.mk 0 t ht) = ((1 + t / 4 : ℝ) : ℂ) := by
    show exp ((Real.log (1 + t / 4) : ℂ) + (2 * Real.pi * (0 : ℂ).re : ℝ) * I) = _
    rw [zero_re, mul_zero, ofReal_zero, zero_mul, add_zero, ← ofReal_exp, Real.exp_log h0]
  have h1 : ((1 + t / 4 : ℝ) : ℂ) ^ 3 - 3 * ((1 + t / 4 : ℝ) : ℂ) =
      (((1 + t / 4) ^ 3 - 3 * (1 + t / 4) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [fold, h, h1, ofReal_im, ofReal_re, UpperHalfSpace.mk_z, zero_im, ofReal_zero, zero_mul,
    add_zero]

/-- The developing map of the folded tube takes the value `tubeCoords (0, σ)` at points of
arbitrary height. -/
theorem exists_foldedTube_dev_eq (T σ : ℝ) :
    ∃ p : UpperHalfSpace, T < p.t ∧ foldedTube.dev p = tubeCoords (0, σ) := by
  set R := 1 + |T| with hR
  obtain ⟨k, hk⟩ := exists_nat_gt (R ^ 3 + 3 * R)
  obtain ⟨v, hv, hvw⟩ := exists_cubic_eq (σ + k * (2 * Real.pi * I))
  have hvR : R < ‖v‖ := by
    by_contra hle
    push Not at hle
    have h1 : (k : ℝ) * (2 * Real.pi) ≤ ‖v ^ 3 - 3 * v‖ := by
      rw [hvw]
      refine le_trans (le_of_eq ?_) ((le_abs_self _).trans (Complex.abs_im_le_norm _))
      simp
    have h2 : ‖v ^ 3 - 3 * v‖ ≤ ‖v‖ ^ 3 + 3 * ‖v‖ := by
      refine (norm_sub_le _ _).trans (le_of_eq ?_)
      simp
    have h3 : ‖v‖ ^ 3 ≤ R ^ 3 := pow_le_pow_left₀ (norm_nonneg _) hle 3
    nlinarith [Real.two_le_pi, k.cast_nonneg (α := ℝ)]
  obtain ⟨p, hpt, hpy, hp⟩ := exists_foldPoint_eq ((by norm_num : (1 : ℝ) < 5 / 4).trans hv) 0
  refine ⟨p, ?_, ?_⟩
  · linarith [le_abs_self T, abs_nonneg T]
  · show tubeCoords (fold p) = _
    have h : fold p = (k * (2 * Real.pi * I), σ) := by
      rw [fold, hp, hvw, hpy]
      exact Prod.ext (Complex.ext (by simp) (by simp)) (by simp)
    rw [h]
    refine UpperHalfSpace.ext ?_ ?_
    · show exp (k * (2 * Real.pi * I)) = exp 0
      rw [exp_nat_mul_two_pi_mul_I, exp_zero]
    · show Real.exp ((k * (2 * Real.pi * I) : ℂ).re + _) = Real.exp ((0 : ℂ).re + _)
      simp

/-- The developing map of the folded tube is no covering map on a neighbourhood of the end: the
image of a vertical line, continued beyond the boundary of the upper half-space, has no lift. -/
theorem not_isCoveringMapOn_foldedTube {N : Set UpperHalfSpace} {T : ℝ}
    (hN : {p | T < p.t} ⊆ N) :
    ¬ IsCoveringMapOn (N.domRestrict foldedTube.dev) (foldedTube.dev '' N) := by
  intro h
  have hmem : ∀ σ : ℝ, tubeCoords (0, σ) ∈ foldedTube.dev '' N := fun σ =>
    let ⟨p, hp, hpσ⟩ := exists_foldedTube_dev_eq T σ
    ⟨p, hN hp, hpσ⟩
  have ht : 0 < |T| + 1 := by positivity
  have hdev : ∀ {t : ℝ} (ht : 0 < t), foldedTube.dev (UpperHalfSpace.mk 0 t ht) =
      tubeCoords (0, (1 + t / 4) ^ 3 - 3 * (1 + t / 4)) := fun ht =>
    congrArg tubeCoords (fold_mk_zero ht)
  let c : ℝ → ℝ := fun s => (1 + (|T| + 1) * (1 - s) / 4) ^ 3 - 3 * (1 + (|T| + 1) * (1 - s) / 4)
  let γ : C(unitInterval, foldedTube.dev '' N) :=
    ⟨fun s => ⟨tubeCoords (0, c s), hmem _⟩,
      (isLocalHomeomorph_tubeCoords.continuous.comp (by fun_prop)).subtype_mk _⟩
  have hp : UpperHalfSpace.mk 0 (|T| + 1) ht ∈ N := hN (by
    show T < |T| + 1
    linarith [le_abs_self T])
  obtain ⟨Γ, hΓ, hΓ0⟩ := h.isCoveringMap_restrictPreimage.exists_path_lifts γ
    ⟨⟨UpperHalfSpace.mk 0 (|T| + 1) ht, hp⟩, ⟨_, hp, rfl⟩⟩ (Subtype.ext (by
      show tubeCoords (0, c 0) = foldedTube.dev _
      rw [hdev]
      simp [c]))
  let G : unitInterval → UpperHalfSpace := fun s => (Γ s).1.1
  have hG : Continuous G := continuous_subtype_val.comp (continuous_subtype_val.comp Γ.continuous)
  have hGdev : ∀ s, foldedTube.dev (G s) = tubeCoords (0, c s) := fun s =>
    congrArg Subtype.val (congrFun hΓ s)
  have hpos : ∀ s : Ico (0 : ℝ) 1, 0 < (|T| + 1) * (1 - s) := fun s =>
    mul_pos ht (sub_pos.2 s.2.2)
  have : PreconnectedSpace (Ico (0 : ℝ) 1) :=
    isPreconnected_iff_preconnectedSpace.1 isPreconnected_Ico
  have heq : (fun s : Ico (0 : ℝ) 1 => G ⟨s, s.2.1, s.2.2.le⟩) =
      fun s : Ico (0 : ℝ) 1 => UpperHalfSpace.mk 0 ((|T| + 1) * (1 - s)) (hpos s) :=
    (T2Space.isSeparatedMap foldedTube.dev).eq_of_comp_eq
      (isLocalHomeomorph_tubeCoords.comp isLocalHomeomorph_fold).isLocallyInjective
      (hG.comp (continuous_subtype_val.subtype_mk _)) (Continuous.subtype_mk (by fun_prop) _)
      (funext fun s => (hGdev _).trans (hdev (hpos s)).symm) ⟨0, le_rfl, one_pos⟩ (by
        refine (congrArg (fun e => (e.1.1 : UpperHalfSpace)) hΓ0).trans ?_
        exact UpperHalfSpace.ext rfl (by simp))
  have hu : ∀ n : ℕ, 1 - 1 / ((n : ℝ) + 1) ∈ Ico (0 : ℝ) 1 := fun n =>
    ⟨sub_nonneg.2 ((div_le_one n.cast_add_one_pos).2 (by linarith [n.cast_nonneg (α := ℝ)])),
      sub_lt_self _ Nat.one_div_pos_of_nat⟩
  let u : ℕ → unitInterval := fun n => ⟨1 - 1 / ((n : ℝ) + 1), (hu n).1, (hu n).2.le⟩
  have hu1 : Filter.Tendsto u Filter.atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    rw [sub_zero] at h
    exact tendsto_subtype_rng.2 h
  have ht1 : Filter.Tendsto (fun n => (G (u n)).t) Filter.atTop (𝓝 (G 1).t) :=
    ((continuous_snd.comp (UpperHalfSpace.continuous_coords.comp hG)).tendsto 1).comp hu1
  have ht0 : Filter.Tendsto (fun n => (G (u n)).t) Filter.atTop (𝓝 0) := by
    have h1 : (fun n => (G (u n)).t) = fun n : ℕ => (|T| + 1) * (1 / ((n : ℝ) + 1)) :=
      funext fun n => (congrArg UpperHalfSpace.t (congrFun heq ⟨_, hu n⟩)).trans
        (congrArg ((|T| + 1) * ·) (sub_sub_cancel _ _))
    rw [h1]
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (|T| + 1)
  exact (G 1).t_pos.ne' (tendsto_nhds_unique ht1 ht0)

end ComparisonTheorems.CompleteEnd
