/-
The bands of the lenses of two families of the auxiliary quadruple.
-/
import Canon.Lemmas.FloerAnalysis.SURG.Plus.AuxLoops
import Canon.Lemmas.FloerAnalysis.SURG.TriangleTopBands

/-!
# Bands of the lenses of two families

Each of the four waves is the sine of a point of the plane, so the difference of two of them is
the sine of the difference.  In the band that is sheared along the first wave, turned by the
argument and thinned to four times the height the two waves are the core and the graph of
`sin / 4`.

## Main definitions

* `FloerAnalysis.Surgery.auxPhasor`, `auxWaveShift`, `auxWaveHeight`: the sines.
* `FloerAnalysis.Surgery.TriangleFrame.auxBand`: the bands.

## Main results

* `FloerAnalysis.Surgery.TriangleFrame.isBandFamily_auxBand`, `isPositiveAt_auxBand`: the bands.
* `FloerAnalysis.Surgery.TriangleFrame.band_mem_auxBand_lens_iff`: their lenses.
-/

open Set Function Manifold HeegaardFloer Manifold3
open scoped Manifold ContDiff Real

noncomputable section

namespace FloerAnalysis.Surgery

/-- The four waves as points of the plane. -/
def auxPhasor : Fin 4 → ℂ :=
  ![⟨0, 1⟩, 0, ⟨1, 0⟩, ⟨1, √3⟩]

/-- The phase of the difference of the waves `b` and `a`. -/
def auxWaveShift (a b : Fin 4) : ℝ :=
  Complex.arg (auxPhasor b - auxPhasor a)

/-- The height of the difference of the waves `b` and `a`. -/
def auxWaveHeight (ε : ℝ) (a b : Fin 4) : ℝ :=
  ε * ‖auxPhasor b - auxPhasor a‖

/-- A wave in its point of the plane. -/
theorem auxGraphs_eq_phasor (ε : ℝ) (c : Fin 4) (s : ℝ) :
    auxGraphs ε c s = ε * ((auxPhasor c).re * Real.sin s - (auxPhasor c).im * Real.cos s) := by
  fin_cases c <;> simp [auxGraphs, auxPhasor]
  rw [Real.sin_sub, Real.cos_pi_div_three, Real.sin_pi_div_three]
  ring

/-- **The difference of two waves** is a wave. -/
theorem auxGraphs_sub (ε : ℝ) (a b : Fin 4) (s : ℝ) :
    auxGraphs ε b s - auxGraphs ε a s =
      auxWaveHeight ε a b * Real.sin (s - auxWaveShift a b) := by
  set z := auxPhasor b - auxPhasor a with hz
  have h : ‖z‖ * Real.sin (s - z.arg) = z.re * Real.sin s - z.im * Real.cos s := by
    rw [Real.sin_sub]
    conv_rhs => rw [← Complex.norm_mul_cos_arg z, ← Complex.norm_mul_sin_arg z]
    ring
  rw [auxWaveHeight, auxWaveShift, mul_assoc, h, auxGraphs_eq_phasor, auxGraphs_eq_phasor, hz,
    Complex.sub_re, Complex.sub_im]
  ring

/-- The heights are positive and at most twice `ε`. -/
theorem auxWaveHeight_bounds {ε : ℝ} (hε : 0 < ε) {a b : Fin 4} (hab : a < b) :
    0 < auxWaveHeight ε a b ∧ auxWaveHeight ε a b ≤ 2 * ε := by
  have h3 : (1 : ℝ) ≤ √3 := Real.one_le_sqrt.2 (by norm_num)
  have h3' : √3 * √3 = (3 : ℝ) := Real.mul_self_sqrt (by norm_num)
  set z := auxPhasor b - auxPhasor a with hz
  have h : 0 < Complex.normSq z ∧ Complex.normSq z ≤ 4 := by
    rw [hz, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
    fin_cases a <;> fin_cases b <;> simp at hab <;> simp [auxPhasor] <;> (try constructor) <;>
      nlinarith
  have h2 : ‖z‖ ≤ 2 := by
    rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2), ← Complex.normSq_eq_norm_sq]
    linarith [h.2]
  exact ⟨mul_pos hε (norm_pos_iff.2 (Complex.normSq_pos.1 h.1)),
    (mul_le_mul_of_nonneg_left h2 hε.le).trans_eq (mul_comm _ _)⟩

namespace TriangleFrame

open Isotopy

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {t : ℕ} (F : TriangleFrame S t)
  {ε : ℝ} {a b : Fin 4}

/-- The band sheared along the wave `a`, for the families `a` and `b`. -/
def auxBand (ε : ℝ) (a b : Fin 4) (i : Fin t) (p : ℝ × ℝ) : S :=
  F.band i (p.1 + auxWaveShift a b,
    auxGraphs ε a (p.1 + auxWaveShift a b) + 4 * auxWaveHeight ε a b * p.2)

/-- The sheared band stays within half width. -/
theorem abs_auxBand_lt (hε : 0 < ε) (hε20 : ε < 1 / 20) (hab : a < b) {u τ : ℝ} (hτ : |τ| < 1) :
    |auxGraphs ε a u + 4 * auxWaveHeight ε a b * τ| < 1 / 2 := by
  obtain ⟨hK, hK'⟩ := auxWaveHeight_bounds hε hab
  have h0 : |auxGraphs ε a u| ≤ 2 * ε := abs_auxGraphs_le hε a u
  obtain ⟨h₁, h₂⟩ := abs_le.1 h0
  obtain ⟨c, d⟩ := abs_lt.1 hτ
  rw [abs_lt]
  constructor <;> nlinarith

/-- **The sheared bands** avoid the cross and the basepoint. -/
theorem isBandFamily_auxBand (hε : 0 < ε) (hε20 : ε < 1 / 20) (hab : a < b) :
    IsBandFamily (F.torus '' cross F.radius ∪ {F.base}) (F.auxBand ε a b) := by
  obtain ⟨hK, -⟩ := auxWaveHeight_bounds hε hab
  set φ := auxWaveShift a b
  set k := 4 * auxWaveHeight ε a b with hk
  set h := auxGraphs ε a
  have hper : Periodic h (2 * π) := periodic_auxGraphs ε a
  have hh : ContDiff ℝ ∞ h := by
    simp only [h, funext (auxGraphs_eq_phasor ε a)]
    fun_prop
  set A : ℝ × ℝ → ℝ × ℝ := fun p => (p.1 + φ, h (p.1 + φ) + k * p.2) with hA'
  have hA : ContDiff ℝ ∞ A :=
    (contDiff_fst.add contDiff_const).prodMk ((hh.comp (contDiff_fst.add contDiff_const)).add
      (contDiff_const.mul contDiff_snd))
  have hb : ∀ p : ℝ × ℝ, |p.2| < 1 → |(A p).2| < 1 / 2 := fun p hp =>
    abs_auxBand_lt hε hε20 hab hp
  have hb1 : ∀ p : ℝ × ℝ, |p.2| < 1 → |(A p).2| < 1 := fun p hp => (hb p hp).trans (by norm_num)
  refine ⟨fun i => ⟨(F.isBand i).contMDiff.comp hA.contMDiff, fun u τ => ?_, fun p hp => ?_,
    fun p q hp hq e => ?_⟩, fun i l p q hp hq e => F.band_disjoint i l _ _ (hb1 p hp) (hb1 q hq) e,
    fun i p hp => ?_⟩
  · show F.band i (A (u + 2 * π, τ)) = F.band i (A (u, τ))
    simp only [hA']
    rw [add_right_comm, hper, (F.isBand i).periodic]
  · refine IsLocalDiffeomorphAt.comp 𝓘(ℝ, ℂ) S (Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv
      (n := ∞) (by simp) BoundarylessManifold.isInteriorPoint
      (Filter.Eventually.of_forall fun y => hA.contMDiff y) ?_)
      ((F.isBand i).isLocalDiffeomorphAt (A p) (hb1 p hp))
    have hd : HasFDerivAt A ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        (deriv h (p.1 + φ) • ContinuousLinearMap.fst ℝ ℝ ℝ + k • ContinuousLinearMap.snd ℝ ℝ ℝ))
        p := (hasFDerivAt_fst.add_const φ).prodMk
      ((((hh.differentiable (by simp)) (p.1 + φ)).hasDerivAt.comp_hasFDerivAt p
        (hasFDerivAt_fst.add_const φ)).add (hasFDerivAt_snd.const_mul k))
    have hk0 : k ≠ 0 := by positivity
    set L := (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      (deriv h (p.1 + φ) • ContinuousLinearMap.fst ℝ ℝ ℝ + k • ContinuousLinearMap.snd ℝ ℝ ℝ)
    have hL : Bijective L := by
      refine ⟨fun x y e => ?_, fun y => ⟨(y.1, (y.2 - deriv h (p.1 + φ) * y.1) / k), ?_⟩⟩
      · simp [L] at e
        obtain ⟨e1, e2⟩ := e
        rw [e1] at e2
        exact Prod.ext e1 (mul_left_cancel₀ hk0 (add_left_cancel e2))
      · refine Prod.ext (by simp [L]) ?_
        simp [L, mul_div_cancel₀ _ hk0]
    rw [mfderiv_eq_fderiv, hd.fderiv]
    exact hL
  · obtain ⟨e2, m, hm⟩ := (F.isBand i).injective (A p) (A q) (hb1 p hp) (hb1 q hq) e
    simp only [hA'] at e2 hm
    have hpq : p.1 - q.1 = m * (2 * π) := by linarith
    rw [show p.1 + φ = q.1 + φ + m * (2 * π) by linarith,
      hper.int_mul m] at e2
    exact ⟨mul_left_cancel₀ (by positivity : k ≠ 0) (add_left_cancel e2), m, hpq⟩
  · rintro (⟨x, hx, e⟩ | e)
    · exact F.band_ne_torus i _ (hb1 p hp) x hx e.symm
    · exact F.base_outside (Or.inl (mem_iUnion.2 ⟨i, _, hb p hp, e⟩))

/-- They are positive. -/
theorem isPositiveAt_auxBand [RiemannSurface S] (hε : 0 < ε) (hε20 : ε < 1 / 20) (hab : a < b)
    (i : Fin t) : IsPositiveAt (F.auxBand ε a b i) 0 := by
  obtain ⟨hK, -⟩ := auxWaveHeight_bounds hε hab
  set φ := auxWaveShift a b
  have hh : Differentiable ℝ (auxGraphs ε a) := by
    simp only [funext (auxGraphs_eq_phasor ε a)]
    fun_prop
  have hd : HasFDerivAt
      (fun p : ℝ × ℝ => (p.1 + φ, auxGraphs ε a (p.1 + φ) + 4 * auxWaveHeight ε a b * p.2))
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        (deriv (auxGraphs ε a) (0 + φ) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (4 * auxWaveHeight ε a b) • ContinuousLinearMap.snd ℝ ℝ ℝ)) (0, 0) :=
    (hasFDerivAt_fst.add_const φ).prodMk
      (((hh (0 + φ)).hasDerivAt.comp_hasFDerivAt (((0 : ℝ), (0 : ℝ))) (hasFDerivAt_fst.add_const φ)).add
        (hasFDerivAt_snd.const_mul _))
  refine ((F.isBand i).isPositiveAt_comp hd.differentiableAt ?_ ?_).2 (F.isPositiveAt_band i)
  · exact (abs_auxBand_lt hε hε20 hab (τ := 0) (by norm_num)).trans (by norm_num)
  · rw [hd.fderiv]
    simpa using hK

/-- The cores are the first wave and the graphs of `sin / 4` the other one. -/
theorem range_auxBand (ε : ℝ) (a b : Fin 4) (i : Fin t) :
    (range fun u => F.auxBand ε a b i (u, 0)) = (range fun s => F.band i (s, auxGraphs ε a s)) ∧
      (range fun u => F.auxBand ε a b i (u, lensHeight u)) =
        range fun s => F.band i (s, auxGraphs ε b s) := by
  set φ := auxWaveShift a b
  have hsur : Surjective fun u : ℝ => u + φ := fun v => ⟨v - φ, sub_add_cancel v φ⟩
  constructor
  · refine Eq.trans (congrArg range (funext fun u => ?_))
      (hsur.range_comp fun s => F.band i (s, auxGraphs ε a s))
    simp [auxBand, φ]
  · refine Eq.trans (congrArg range (funext fun u => ?_))
      (hsur.range_comp fun s => F.band i (s, auxGraphs ε b s))
    have h := auxGraphs_sub ε a b (u + φ)
    rw [add_sub_cancel_right] at h
    simp only [auxBand, lensHeight, comp_apply]
    congr 2
    linarith

/-- What lies between the two waves is within half width of the sheared band. -/
theorem exists_auxBand_eq (hε : 0 < ε) (hab : a < b) (i : Fin t) {s y : ℝ}
    (hy : y ∈ uIcc (auxGraphs ε a s) (auxGraphs ε b s)) :
    ∃ p : ℝ × ℝ, |p.2| < 1 / 2 ∧ F.auxBand ε a b i p = F.band i (s, y) := by
  obtain ⟨hK, -⟩ := auxWaveHeight_bounds hε hab
  refine ⟨(s - auxWaveShift a b, (y - auxGraphs ε a s) / (4 * auxWaveHeight ε a b)), ?_, ?_⟩
  · have := abs_sub_left_of_mem_uIcc hy
    rw [auxGraphs_sub, abs_mul, abs_of_pos hK] at this
    rw [abs_div, abs_of_pos (by linarith : 0 < 4 * auxWaveHeight ε a b), div_lt_iff₀ (by linarith)]
    nlinarith [Real.abs_sin_le_one (s - auxWaveShift a b)]
  · simp only [auxBand, sub_add_cancel]
    rw [mul_div_cancel₀ _ (by linarith : 4 * auxWaveHeight ε a b ≠ 0), add_sub_cancel]

/-- A point of a sheared band is a point of a band when the turned and thinned band meets that
point moved down by the first wave. -/
theorem auxBand_eq_band_iff (hε : 0 < ε) (hε20 : ε < 1 / 20) (hab : a < b) {l i : Fin t}
    {p : ℝ × ℝ} (hp : |p.2| < 1) {u y : ℝ} (hy : |y| < 1 / 2) :
    F.auxBand ε a b l p = F.band i (u, y) ↔
      F.topBand (auxWaveShift a b) (4 * auxWaveHeight ε a b) l p =
        F.band i (u, y - auxGraphs ε a u) := by
  set φ := auxWaveShift a b
  have h1 : |auxGraphs ε a (p.1 + φ) + 4 * auxWaveHeight ε a b * p.2| < 1 :=
    (abs_auxBand_lt hε hε20 hab hp).trans (by norm_num)
  have h2 : |4 * auxWaveHeight ε a b * p.2| < 1 := by
    obtain ⟨hK, hK'⟩ := auxWaveHeight_bounds hε hab
    rw [abs_mul, abs_of_pos (by linarith : 0 < 4 * auxWaveHeight ε a b)]
    nlinarith [abs_nonneg p.2]
  have h3 : |y| < 1 := hy.trans (by norm_num)
  have h4 : |y - auxGraphs ε a u| < 1 := by
    have := abs_le.1 (show |auxGraphs ε a u| ≤ 2 * ε from abs_auxGraphs_le hε a u)
    have := abs_lt.1 hy
    exact abs_lt.2 ⟨by linarith, by linarith⟩
  have key : ∀ (z z' : ℝ), |z| < 1 → |z'| < 1 → (F.band l (p.1 + φ, z) = F.band i (u, z') ↔
      l = i ∧ z = z' ∧ ∃ m : ℤ, p.1 + φ = u + m * (2 * π)) := by
    intro z z' hz hz'
    constructor
    · intro e
      obtain rfl := F.band_disjoint l i _ _ hz hz' e
      obtain ⟨e2, m, hm⟩ := (F.isBand l).injective (p.1 + φ, z) (u, z') hz hz' e
      exact ⟨rfl, e2, m, by simp only at hm; linarith⟩
    · rintro ⟨rfl, rfl, m, hm⟩
      rw [hm, (F.isBand l).periodic_int]
  simp only [auxBand, topBand]
  rw [key _ _ h1 h3, key _ _ h2 h4]
  refine and_congr_right fun _ => and_congr_left fun ⟨m, hm⟩ => ?_
  rw [hm, (periodic_auxGraphs ε a).int_mul m]
  constructor <;> intro e <;> linarith

/-- **The lenses** are the points strictly between the two waves. -/
theorem band_mem_auxBand_lens_iff (hε : 0 < ε) (hε20 : ε < 1 / 20) (hab : a < b) {i l : Fin t}
    {u y : ℝ} (hy : |y| < 1 / 2) (s : Bool) :
    F.band i (u, y) ∈ bandLenses (F.auxBand ε a b l) s ↔ l = i ∧
      if s then auxGraphs ε a u < y ∧ y < auxGraphs ε b u
      else auxGraphs ε b u < y ∧ y < auxGraphs ε a u := by
  obtain ⟨hK, hK'⟩ := auxWaveHeight_bounds hε hab
  have hy' : |y - auxGraphs ε a u| < 1 := by
    have := abs_le.1 (show |auxGraphs ε a u| ≤ 2 * ε from abs_auxGraphs_le hε a u)
    have := abs_lt.1 hy
    exact abs_lt.2 ⟨by linarith, by linarith⟩
  have hmap : F.band i (u, y) ∈ bandLenses (F.auxBand ε a b l) s ↔ F.band i (u, y - auxGraphs ε a u) ∈
      bandLenses (F.topBand (auxWaveShift a b) (4 * auxWaveHeight ε a b) l) s := by
    cases s
    · refine exists_congr fun q => and_congr_right fun hq => ?_
      have hq' := abs_snd_lt_of_mem_lensModel hq
      exact F.auxBand_eq_band_iff hε hε20 hab (p := (q.1 + π, -q.2))
        (by rw [abs_neg]; linarith) hy
    · exact exists_congr fun q => and_congr_right fun hq =>
        F.auxBand_eq_band_iff hε hε20 hab ((abs_snd_lt_of_mem_lensModel hq).trans (by norm_num)) hy
  rw [hmap, F.band_mem_topBand_lens_iff (by linarith) (by linarith) hy']
  refine and_congr_right fun _ => ?_
  have h := auxGraphs_sub ε a b u
  rw [show 4 * auxWaveHeight ε a b / 4 * Real.sin (u - auxWaveShift a b) =
      auxGraphs ε b u - auxGraphs ε a u by rw [h]; ring]
  cases s <;> simp only [Bool.false_eq_true, if_false, if_true] <;> constructor <;>
    rintro ⟨h1, h2⟩ <;> constructor <;> linarith

end TriangleFrame

end FloerAnalysis.Surgery

end
