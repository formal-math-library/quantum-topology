/-
Smooth orthonormal frames of hyperbolic 3-space come from smooth maps to `SL(2, ℂ)`.
-/
import Canon.Lemmas.Checks.ChernSimonsMetric.ConeLift
import Canon.Lemmas.Hyperbolic.GaugeVolumeForm
import Canon.Lemmas.Hyperbolic.SpinLift.FrameTransport

/-!
# Orthonormal frames and maps to `SL(2, ℂ)`

## Main results

* `Checks.ChernSimonsMetric.exists_contDiffOn_mapsFrame`
-/

open Filter Topology ComplexConjugate Hyperbolic Hyperbolic.GaugeVolumeForm
open scoped MatrixGroups ContDiff

noncomputable section

namespace Checks.ChernSimonsMetric

open UpperHalfSpace

/-- The horizontal part of the differential at the base point of the Möbius transformation of a
matrix. -/
theorem fderiv_moebius_basePoint_fst (A : SL(2, ℂ)) (v : ℂ × ℝ) :
    (fderiv ℝ (coordinateMap (moebius A)) (coords basePoint) v).1 =
      ((moebius A basePoint).t : ℂ) ^ 2 * imageHoriz (A 1 0) (A 1 1) v.1 v.2 := by
  have hdet : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by
    have := A.det_coe
    rwa [Matrix.det_fin_two] at this
  have hden : denom A basePoint = Complex.normSq (A 1 1) + Complex.normSq (A 1 0) := by
    simp [denom, basePoint_z, basePoint_t]
  have ht : (moebius A basePoint).t = 1 / (Complex.normSq (A 1 1) + Complex.normSq (A 1 0)) := by
    show (A • basePoint).t = _
    rw [smul_t, hden, basePoint_t]
  have hpos : 0 < (moebius A basePoint).t := (moebius A basePoint).t_pos
  set a := A 0 0 with ha
  set b := A 0 1 with hb
  set c := A 1 0 with hc
  set d := A 1 1 with hd
  set N := Complex.normSq d + Complex.normSq c with hN
  have hN0 : N ≠ 0 := fun h => by simp [ht, h] at hpos
  have h1 : HasDerivAt (fun s : ℝ => coordinateMap (moebius A) (coords basePoint + s • v))
      (fderiv ℝ (coordinateMap (moebius A)) (coords basePoint) v) 0 :=
    (differentiableAt_coordinateMap (moebius A) basePoint).hasFDerivAt.hasLineDerivAt v
  have hev : (fun s : ℝ => (coordinateMap (moebius A) (coords basePoint + s • v)).1) =ᶠ[𝓝 0]
      fun s : ℝ => ((a * v.1 * s + b) * (conj c * conj v.1 * s + conj d) +
          a * conj c * (v.2 * s + 1) ^ 2) /
        ((c * v.1 * s + d) * (conj c * conj v.1 * s + conj d) +
          c * conj c * (v.2 * s + 1) ^ 2) := by
    have ht0 : Tendsto (fun s : ℝ => coords basePoint + s • v) (𝓝 0) (𝓝 (coords basePoint)) := by
      have h2 : Continuous fun s : ℝ => coords basePoint + s • v :=
        continuous_const.add (continuous_id.smul continuous_const)
      simpa using h2.tendsto 0
    filter_upwards [(coordinateMap_moebius_eventuallyEq A (y := coords basePoint)
      basePoint.t_pos).comp_tendsto ht0] with s hs
    refine (congrArg Prod.fst hs).trans ?_
    simp only [Function.comp_apply, entryFormula, Complex.ofReal_add, Complex.ofReal_mul,
      Complex.ofReal_pow, ← Complex.mul_conj, ← ha, ← hb, ← hc, ← hd]
    simp [basePoint_z, basePoint_t]
    congr 1 <;> ring
  have hs : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 0 := Complex.ofRealCLM.hasDerivAt
  have hlin : ∀ e f : ℂ, HasDerivAt (fun s : ℝ => e * s + f) e 0 := fun e f => by
    simpa using (hs.const_mul e).add_const f
  have hh := ((hlin v.2 1).pow 2)
  have hfrac := (((hlin (a * v.1) b).mul (hlin (conj c * conj v.1) (conj d))).add
    (hh.const_mul (a * conj c))).div
      (((hlin (c * v.1) d).mul (hlin (conj c * conj v.1) (conj d))).add
        (hh.const_mul (c * conj c))) (by
          simp [Complex.mul_conj]
          exact_mod_cast hN0)
  have h2 := ((ContinuousLinearMap.fst ℝ ℂ ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1)
  have h3 := (h2.congr_of_eventuallyEq hev.symm).unique hfrac
  refine h3.trans ?_
  have hNc : (N : ℂ) = d * conj d + c * conj c := by simp [hN, Complex.mul_conj]
  have hNne : d * conj d + c * conj c ≠ 0 := by rw [← hNc]; exact_mod_cast hN0
  rw [ht, Complex.ofReal_div, hNc]
  simp [imageHoriz]
  field_simp
  congr 1
  linear_combination (conj d ^ 2 * v.1 - conj c ^ 2 * conj v.1 + 2 * conj c * conj d * v.2) * hdet

/-- The vertical part of the differential at the base point of the Möbius transformation of a
matrix. -/
theorem fderiv_moebius_basePoint_snd (A : SL(2, ℂ)) (v : ℂ × ℝ) :
    (fderiv ℝ (coordinateMap (moebius A)) (coords basePoint) v).2 =
      (moebius A basePoint).t ^ 2 * imageVert (A 1 0) (A 1 1) v.1 v.2 := by
  have hden : denom A basePoint = Complex.normSq (A 1 1) + Complex.normSq (A 1 0) := by
    simp [denom, basePoint_z, basePoint_t]
  have ht : (moebius A basePoint).t = 1 / (Complex.normSq (A 1 1) + Complex.normSq (A 1 0)) := by
    show (A • basePoint).t = _
    rw [smul_t, hden, basePoint_t]
  have hpos : 0 < (moebius A basePoint).t := (moebius A basePoint).t_pos
  set c := A 1 0 with hc
  set d := A 1 1 with hd
  have hN0 : Complex.normSq d + Complex.normSq c ≠ 0 := fun h => by simp [ht, h] at hpos
  have h1 : HasDerivAt (fun s : ℝ => (coordinateMap (moebius A) (coords basePoint + s • v)).2)
      (fderiv ℝ (coordinateMap (moebius A)) (coords basePoint) v).2 0 :=
    (ContinuousLinearMap.snd ℝ ℂ ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      ((differentiableAt_coordinateMap (moebius A) basePoint).hasFDerivAt.hasLineDerivAt v)
  have hev : (fun s : ℝ => (coordinateMap (moebius A) (coords basePoint + s • v)).2) =ᶠ[𝓝 0]
      fun s : ℝ => (v.2 * s + 1) /
        (Complex.normSq (c * v.1) * s ^ 2 + 2 * (c * conj d * v.1).re * s + Complex.normSq d +
          Complex.normSq c * (v.2 * s + 1) ^ 2) := by
    have ht0 : Tendsto (fun s : ℝ => coords basePoint + s • v) (𝓝 0) (𝓝 (coords basePoint)) := by
      have h2 : Continuous fun s : ℝ => coords basePoint + s • v :=
        continuous_const.add (continuous_id.smul continuous_const)
      simpa using h2.tendsto 0
    filter_upwards [(coordinateMap_moebius_eventuallyEq A (y := coords basePoint)
      basePoint.t_pos).comp_tendsto ht0] with s hs
    refine (congrArg Prod.snd hs).trans ?_
    simp only [Function.comp_apply, entryFormula, ← hc, ← hd]
    simp [basePoint_z, basePoint_t, Complex.normSq_apply]
    congr 1 <;> ring
  have hlin : ∀ e f : ℝ, HasDerivAt (fun s : ℝ => e * s + f) e 0 := fun e f => by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul e).add_const f
  have hfrac := (hlin v.2 1).div (((((hasDerivAt_pow 2 (0 : ℝ)).const_mul
    (Complex.normSq (c * v.1))).add ((hasDerivAt_id (0 : ℝ)).const_mul
      (2 * (c * conj d * v.1).re))).add_const (Complex.normSq d)).add
        (((hlin v.2 1).pow 2).const_mul (Complex.normSq c))) (by simpa using hN0)
  refine ((h1.congr_of_eventuallyEq hev.symm).unique hfrac).trans ?_
  rw [ht, imageVert]
  simp
  field_simp
  ring

/-- A matrix that carries the base point to `p` from its second row. -/
theorem apply_zero_of_moebius_basePoint {A : SL(2, ℂ)} {p : UpperHalfSpace}
    (h : moebius A basePoint = p) :
    p.t * (Complex.normSq (A 1 0) + Complex.normSq (A 1 1)) = 1 ∧
      A 0 0 = p.z * A 1 0 + p.t * conj (A 1 1) ∧ A 0 1 = p.z * A 1 1 - p.t * conj (A 1 0) := by
  have hdet : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by
    have := A.det_coe
    rwa [Matrix.det_fin_two] at this
  have hden : denom A basePoint = Complex.normSq (A 1 1) + Complex.normSq (A 1 0) := by
    simp [denom, basePoint_z, basePoint_t]
  have ht : 1 / (Complex.normSq (A 1 1) + Complex.normSq (A 1 0)) = p.t := by
    rw [← h]
    show _ = (A • basePoint).t
    rw [smul_t, hden, basePoint_t]
  have hN0 : Complex.normSq (A 1 1) + Complex.normSq (A 1 0) ≠ 0 := fun h0 => by
    have := p.t_pos
    rw [← ht, h0, div_zero] at this
    exact this.false
  have hz : (A 0 1 * conj (A 1 1) + A 0 0 * conj (A 1 0)) * p.t = p.z := by
    have h1 : (A • basePoint).z = p.z := congrArg UpperHalfSpace.z h
    rw [smul_z, hden] at h1
    rw [← h1, ← ht]
    simp [basePoint_z, basePoint_t]
    ring
  have h1 : p.t * (Complex.normSq (A 1 0) + Complex.normSq (A 1 1)) = 1 := by
    rw [← ht]
    field_simp
    ring
  have h2 : (p.t : ℂ) * (A 1 0 * conj (A 1 0) + A 1 1 * conj (A 1 1)) = 1 := by
    rw [Complex.mul_conj, Complex.mul_conj]
    exact_mod_cast h1
  refine ⟨h1, ?_, ?_⟩
  · linear_combination -(A 0 0) * h2 + (A 1 0) * hz + (p.t : ℂ) * conj (A 1 1) * hdet
  · linear_combination -(A 0 1) * h2 + (A 1 1) * hz - (p.t : ℂ) * conj (A 1 0) * hdet

/-- The standard frame at the base point, or its opposite. -/
def baseFrame (ε : ℝ) : Fin 3 → ℂ × ℝ := fun k => ε • verticalTuple 1 k

variable {G : Fin 3 → ℂ × ℝ → ℂ × ℝ} {ε : ℝ}

/-- The second row of a matrix from the frame that it gives. -/
theorem sq_of_mapsFrame (hε : ε ^ 2 = 1) {A : SL(2, ℂ)} {p : UpperHalfSpace}
    (h : MapsFrame A basePoint (baseFrame ε) p fun k => G k (coords p)) :
    A 1 0 ^ 2 = -(ε * conj ((G 0 (coords p)).1 + Complex.I * (G 1 (coords p)).1)) / (2 * p.t ^ 2) ∧
      A 1 1 ^ 2 = ε * conj ((G 0 (coords p)).1 - Complex.I * (G 1 (coords p)).1) / (2 * p.t ^ 2) ∧
      A 1 0 * A 1 1 = ε * conj (G 2 (coords p)).1 / (2 * p.t ^ 2) := by
  have ht : (p.t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 p.t_pos.ne'
  have hε' : (ε : ℂ) ^ 2 = 1 := by exact_mod_cast hε
  have hk : ∀ k, (G k (coords p)).1 = p.t ^ 2 *
      imageHoriz (A 1 0) (A 1 1) (baseFrame ε k).1 (baseFrame ε k).2 := fun k => by
    refine (congrArg Prod.fst (h.2 k)).symm.trans ?_
    rw [fderiv_moebius_basePoint_fst, h.1]
  have h0 := hk 0
  have h1 := hk 1
  have h2 := hk 2
  simp [baseFrame, verticalTuple, imageHoriz] at h0 h1 h2
  have hI := Complex.I_sq
  have ht2 : (2 * (p.t : ℂ) ^ 2) ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero 2 ht)
  refine ⟨?_, ?_, ?_⟩ <;> rw [eq_div_iff ht2]
  · rw [h0, h1]
    simp
    linear_combination (-2 * (p.t : ℂ) ^ 2 * A 1 0 ^ 2) * hε' +
      (p.t : ℂ) ^ 2 * (ε : ℂ) ^ 2 * (A 1 1 ^ 2 + A 1 0 ^ 2) * hI
  · rw [h0, h1]
    simp
    linear_combination (-2 * (p.t : ℂ) ^ 2 * A 1 1 ^ 2) * hε' +
      (p.t : ℂ) ^ 2 * (ε : ℂ) ^ 2 * (A 1 1 ^ 2 + A 1 0 ^ 2) * hI
  · rw [h2]
    simp [map_ofNat]
    linear_combination (-2 * (p.t : ℂ) ^ 2 * A 1 0 * A 1 1) * hε'

/-- The entries of a map at the coordinates of a point. -/
theorem gaugeEntries_coords (g : UpperHalfSpace → SL(2, ℂ)) (p : UpperHalfSpace) (i j : Fin 2) :
    gaugeEntries g (coords p) i j = g p i j := by
  have : (0 : ℝ) < (coords p).2 := p.t_pos
  rw [gaugeEntries, dif_pos this]
  rfl

/-- **Smooth lifts of frames.** A smooth orthonormal frame of hyperbolic 3-space, of one
orientation, is the image of the standard frame under a smooth map to `SL(2, ℂ)`. -/
theorem exists_contDiffOn_mapsFrame (hG : ∀ k, ContDiffOn ℝ ∞ (G k) {x | 0 < x.2})
    (hε : ε ^ 2 = 1)
    (h : ∀ p, ∃ A : SL(2, ℂ), MapsFrame A basePoint (baseFrame ε) p fun k => G k (coords p)) :
    ∃ g : UpperHalfSpace → SL(2, ℂ), ContDiffOn ℝ ∞ (gaugeEntries g) {x | 0 < x.2} ∧
      ∀ p, MapsFrame (g p) basePoint (baseFrame ε) p fun k => G k (coords p) := by
  choose A hA using h
  let u : ℂ × ℝ → ℂ := fun x =>
    -(ε * conj ((G 0 x).1 + Complex.I * (G 1 x).1)) / (2 * x.2 ^ 2)
  let v : ℂ × ℝ → ℂ := fun x => ε * conj ((G 0 x).1 - Complex.I * (G 1 x).1) / (2 * x.2 ^ 2)
  let m : ℂ × ℝ → ℂ := fun x => ε * conj (G 2 x).1 / (2 * x.2 ^ 2)
  have hsq : ∀ p, A p 1 0 ^ 2 = u (coords p) ∧ A p 1 1 ^ 2 = v (coords p) ∧
      A p 1 0 * A p 1 1 = m (coords p) := fun p => sq_of_mapsFrame hε (hA p)
  have hopen : IsOpen {x : ℂ × ℝ | 0 < x.2} := isOpen_lt continuous_const continuous_snd
  have hG1 : ∀ k, ∀ x : ℂ × ℝ, 0 < x.2 → ContDiffAt ℝ ∞ (fun x => (G k x).1) x := fun k x hx =>
    contDiffAt_fst.comp x ((hG k).contDiffAt (hopen.mem_nhds hx))
  have hconj : ∀ {f : ℂ × ℝ → ℂ} {x : ℂ × ℝ}, ContDiffAt ℝ ∞ f x →
      ContDiffAt ℝ ∞ (fun x => conj (f x)) x :=
    fun hf => Complex.conjCLE.contDiff.contDiffAt.comp _ hf
  have hdiv : ∀ {f : ℂ × ℝ → ℂ} {x : ℂ × ℝ}, 0 < x.2 → ContDiffAt ℝ ∞ f x →
      ContDiffAt ℝ ∞ (fun x => f x / (2 * (x.2 : ℂ) ^ 2)) x := fun hx hf => by
    simp only [div_eq_mul_inv]
    refine hf.mul ((contDiffAt_const.mul ((Complex.ofRealCLM.contDiff.contDiffAt.comp _
      contDiffAt_snd).pow 2)).inv ?_)
    exact mul_ne_zero two_ne_zero (pow_ne_zero 2 (Complex.ofReal_ne_zero.2 hx.ne'))
  have hu : ∀ x : ℂ × ℝ, 0 < x.2 → ContDiffAt ℝ ∞ u x := fun x hx => hdiv hx
    (contDiffAt_const.mul (hconj ((hG1 0 x hx).add (contDiffAt_const.mul (hG1 1 x hx))))).neg
  have hv : ∀ x : ℂ × ℝ, 0 < x.2 → ContDiffAt ℝ ∞ v x := fun x hx => hdiv hx
    (contDiffAt_const.mul (hconj ((hG1 0 x hx).sub (contDiffAt_const.mul (hG1 1 x hx)))))
  have hm : ∀ x : ℂ × ℝ, 0 < x.2 → ContDiffAt ℝ ∞ m x := fun x hx => hdiv hx
    (contDiffAt_const.mul (hconj (hG1 2 x hx)))
  have hcont : ∀ {f : ℂ × ℝ → ℂ}, (∀ x : ℂ × ℝ, 0 < x.2 → ContDiffAt ℝ ∞ f x) →
      Continuous fun p : UpperHalfSpace => f (coords p) := fun hf =>
    continuous_iff_continuousAt.2 fun p =>
      ((hf (coords p) p.t_pos).continuousAt).comp continuous_coords.continuousAt
  obtain ⟨c, d, hc, hd, hcd⟩ := exists_continuous_cone_lift (hcont hu) (hcont hv) (hcont hm)
    (fun p => by rw [← (hsq p).1, ← (hsq p).2.1, ← (hsq p).2.2]; ring) (fun p => by
      rw [← (hsq p).1, ← (hsq p).2.1]
      by_contra! h0
      have h1 := (apply_zero_of_moebius_basePoint (hA p).1).1
      rw [pow_eq_zero_iff two_ne_zero, pow_eq_zero_iff two_ne_zero] at h0
      rw [h0.1, h0.2] at h1
      simp at h1)
  have hA' := fun p => apply_zero_of_moebius_basePoint (hA p).1
  have hrow : ∀ p, (c p, d p) = (A p 1 0, A p 1 1) ∨ (c p, d p) = -(A p 1 0, A p 1 1) := fun p =>
    eq_or_eq_neg_of_sq ((hcd p).1.trans (hsq p).1.symm) ((hcd p).2.1.trans (hsq p).2.1.symm)
      ((hcd p).2.2.trans (hsq p).2.2.symm)
  let g : UpperHalfSpace → SL(2, ℂ) := fun p =>
    ⟨!![p.z * c p + p.t * conj (d p), p.z * d p - p.t * conj (c p); c p, d p], by
      have h1 : (p.t : ℂ) * (A p 1 0 * conj (A p 1 0) + A p 1 1 * conj (A p 1 1)) = 1 := by
        rw [Complex.mul_conj, Complex.mul_conj]
        exact_mod_cast (hA' p).1
      rw [Matrix.det_fin_two_of]
      rcases hrow p with h2 | h2
      · obtain ⟨e1, e2⟩ := Prod.ext_iff.1 h2
        simp only at e1 e2
        rw [e1, e2]
        linear_combination h1
      · obtain ⟨e1, e2⟩ := Prod.ext_iff.1 h2
        simp only [Prod.fst_neg, Prod.snd_neg] at e1 e2
        rw [e1, e2, map_neg, map_neg]
        linear_combination h1⟩
  have hgA : ∀ p, g p = A p ∨ g p = -A p := fun p => by
    rcases hrow p with h2 | h2
    · obtain ⟨e1, e2⟩ := Prod.ext_iff.1 h2
      simp only at e1 e2
      refine Or.inl ?_
      ext i j
      fin_cases i <;> fin_cases j <;> simp [g, e1, e2, (hA' p).2.1, (hA' p).2.2]
    · obtain ⟨e1, e2⟩ := Prod.ext_iff.1 h2
      simp only [Prod.fst_neg, Prod.snd_neg] at e1 e2
      refine Or.inr ?_
      ext i j
      fin_cases i <;> fin_cases j <;> simp [g, e1, e2, (hA' p).2.1, (hA' p).2.2] <;> ring
  refine ⟨g, fun x hx => ContDiffAt.contDiffWithinAt ?_, fun p => ?_⟩
  · obtain ⟨p, rfl⟩ : ∃ p, coords p = x := ⟨UpperHalfSpace.mk x.1 x.2 hx, rfl⟩
    have hev : ∀ᶠ x : ℂ × ℝ in 𝓝 (coords p), ∃ q, coords q = x :=
      (hopen.eventually_mem hx).mono fun x hx => ⟨UpperHalfSpace.mk x.1 x.2 hx, rfl⟩
    let C : ℂ × ℝ → ℂ := fun x => gaugeEntries g x 1 0
    let D : ℂ × ℝ → ℂ := fun x => gaugeEntries g x 1 1
    have hC : ∀ q, C (coords q) = c q := fun q => gaugeEntries_coords g q 1 0
    have hD : ∀ q, D (coords q) = d q := fun q => gaugeEntries_coords g q 1 1
    have hCc : ContinuousAt C (coords p) := isOpenEmbedding_coords.continuousAt_iff.1 (by
      rw [show C ∘ coords = c from funext hC]
      exact hc.continuousAt)
    have hDc : ContinuousAt D (coords p) := isOpenEmbedding_coords.continuousAt_iff.1 (by
      rw [show D ∘ coords = d from funext hD]
      exact hd.continuousAt)
    have hCu : ∀ᶠ x in 𝓝 (coords p), C x ^ 2 = u x := hev.mono fun x ⟨q, hq⟩ => by
      rw [← hq, hC, (hcd q).1]
    have hDv : ∀ᶠ x in 𝓝 (coords p), D x ^ 2 = v x := hev.mono fun x ⟨q, hq⟩ => by
      rw [← hq, hD, (hcd q).2.1]
    have hCD : ∀ᶠ x in 𝓝 (coords p), C x * D x = m x := hev.mono fun x ⟨q, hq⟩ => by
      rw [← hq, hC, hD, (hcd q).2.2]
    have hsmooth : ContDiffAt ℝ ∞ C (coords p) ∧ ContDiffAt ℝ ∞ D (coords p) := by
      by_cases h0 : C (coords p) = 0
      · have h1 : D (coords p) ≠ 0 := fun h1 => by
          rw [hC] at h0
          rw [hD] at h1
          have h2 := Matrix.SpecialLinearGroup.det_coe (g p)
          rw [Matrix.det_fin_two] at h2
          simp [g, h0, h1] at h2
        have hDs := contDiffAt_of_sq hDc (hv _ hx) hDv h1
        refine ⟨((hm _ hx).mul (hDs.inv h1)).congr_of_eventuallyEq ?_, hDs⟩
        filter_upwards [hCD, hDc.eventually_ne h1] with x h2 h3
        show C x = m x * (D x)⁻¹
        rw [← h2, mul_assoc, mul_inv_cancel₀ h3, mul_one]
      · have hCs := contDiffAt_of_sq hCc (hu _ hx) hCu h0
        refine ⟨hCs, ((hm _ hx).mul (hCs.inv h0)).congr_of_eventuallyEq ?_⟩
        filter_upwards [hCD, hCc.eventually_ne h0] with x h2 h3
        show D x = m x * (C x)⁻¹
        rw [← h2, mul_right_comm, mul_inv_cancel₀ h3, one_mul]
    have hz : ContDiffAt ℝ ∞ (fun x : ℂ × ℝ => x.1) (coords p) := contDiffAt_fst
    have ht : ContDiffAt ℝ ∞ (fun x : ℂ × ℝ => (x.2 : ℂ)) (coords p) :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp _ contDiffAt_snd
    refine contDiffAt_pi.2 fun i => contDiffAt_pi.2 fun j => ?_
    fin_cases i <;> fin_cases j
    · refine ((hz.mul hsmooth.1).add (ht.mul (hconj hsmooth.2))).congr_of_eventuallyEq ?_
      filter_upwards [hev] with x ⟨q, hq⟩
      show gaugeEntries g x 0 0 = x.1 * C x + x.2 * conj (D x)
      rw [← hq, hC, hD, gaugeEntries_coords]
      rfl
    · refine ((hz.mul hsmooth.2).sub (ht.mul (hconj hsmooth.1))).congr_of_eventuallyEq ?_
      filter_upwards [hev] with x ⟨q, hq⟩
      show gaugeEntries g x 0 1 = x.1 * D x - x.2 * conj (C x)
      rw [← hq, hC, hD, gaugeEntries_coords]
      rfl
    · exact hsmooth.1
    · exact hsmooth.2
  · rcases hgA p with e | e
    · rw [e]
      exact hA p
    · rw [e]
      refine ⟨?_, fun k => ?_⟩
      · rw [moebius_neg]
        exact (hA p).1
      · rw [moebius_neg]
        exact (hA p).2 k

end Checks.ChernSimonsMetric
