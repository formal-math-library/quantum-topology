/-
The change of sections of the triangle by the cyclic symmetry.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Realisation.TriangleField
import Canon.Lemmas.FloerApplications.Signs.Triangle.Rotation.Potential
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Conjugation

/-!
# Good sections under the cyclic symmetry

Pulling back by the automorphism keeps the good unknowns, and with the quotient of the weights
times the conjugate of the derivative the good right-hand sides.  Both maps have order three, and
they carry the normal form of a potential to that of the turned potential, so they carry framings
to framings and keep relative and transported signs.

## Main definitions

* `FarFloer.Signs.rotateSection`, `FarFloer.Signs.rotateTarget`: the two maps.
* `FarFloer.Signs.rotateChange`: the change of sections.

## Main results

* `FarFloer.Signs.rotateSection_mem`, `FarFloer.Signs.rotateTarget_mem`: the good spaces are kept.
* `FarFloer.Signs.triangleModelOperator_rotate`: the normal forms correspond.
* `FarFloer.Signs.rotateChange_intertwines`: the change intertwines them.
-/

open Set Complex FloerAnalysis.Orientation
open HeegaardFloer hiding halfPlanePoint
open FloerAnalysis (cornerCoord cornerDeriv planeMul planeMul_apply)
open FarFloer.ContactIndependence (triangleStrip triangleWeight halfPlanePoint cornerPoint
  cornerDerivative triangleSections triangleTargets triangleForms)
open scoped ContDiff Real Topology ComplexConjugate

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}

/-- The quotient of the weights times the conjugate of the derivative of the automorphism. -/
def rotationFactor (p : ℝ × ℝ) : ℂ :=
  ((triangleWeight p / triangleWeight (cornerCoord p) : ℝ) : ℂ) *
    conj (cornerDeriv 0 (equivRealProdCLM.symm p))

/-- An unknown pulled back by the automorphism. -/
def rotateSection (d : ℕ) : (ℝ × ℝ → Fin d → ℂ) →ₗ[ℝ] (ℝ × ℝ → Fin d → ℂ) where
  toFun ξ := triangleStrip.indicator fun p => ξ (cornerCoord p)
  map_add' ξ η := funext fun p => by by_cases hp : p ∈ triangleStrip <;> simp [hp]
  map_smul' c ξ := funext fun p => by by_cases hp : p ∈ triangleStrip <;> simp [hp]

/-- A right-hand side pulled back by the automorphism, with the factor. -/
def rotateTarget (d : ℕ) : (ℝ × ℝ → Fin d → ℂ) →ₗ[ℝ] (ℝ × ℝ → Fin d → ℂ) where
  toFun f := triangleStrip.indicator fun p => rotationFactor p • f (cornerCoord p)
  map_add' f g := funext fun p => by by_cases hp : p ∈ triangleStrip <;> simp [hp, smul_add]
  map_smul' c f := funext fun p => by
    by_cases hp : p ∈ triangleStrip <;> simp [hp, smul_comm c (rotationFactor p)]

/-- The pulled back unknown on the triangle. -/
theorem rotateSection_apply (ξ : ℝ × ℝ → Fin d → ℂ) {p : ℝ × ℝ} (hp : p ∈ triangleStrip) :
    rotateSection d ξ p = ξ (cornerCoord p) := by
  show (triangleStrip.indicator fun p => ξ (cornerCoord p)) p = _
  exact indicator_of_mem hp _

/-- The pulled back right-hand side on the triangle. -/
theorem rotateTarget_apply (f : ℝ × ℝ → Fin d → ℂ) {p : ℝ × ℝ} (hp : p ∈ triangleStrip) :
    rotateTarget d f p = rotationFactor p • f (cornerCoord p) := by
  show (triangleStrip.indicator fun p => rotationFactor p • f (cornerCoord p)) p = _
  exact indicator_of_mem hp _

/-- Both pull-backs vanish off the triangle. -/
theorem rotate_of_notMem (f : ℝ × ℝ → Fin d → ℂ) {p : ℝ × ℝ} (hp : p ∉ triangleStrip) :
    rotateSection d f p = 0 ∧ rotateTarget d f p = 0 := by
  refine ⟨?_, ?_⟩
  · show (triangleStrip.indicator fun p => f (cornerCoord p)) p = 0
    exact indicator_of_notMem hp _
  · show (triangleStrip.indicator fun p => rotationFactor p • f (cornerCoord p)) p = 0
    exact indicator_of_notMem hp _

/-- The factor is smooth on the triangle. -/
theorem contDiffOn_rotationFactor : ContDiffOn ℝ ∞ rotationFactor triangleStrip := by
  have hw : ContDiffOn ℝ ∞ triangleWeight triangleStrip := fun p hp =>
    (contDiffAt_triangleWeight hp.2).contDiffWithinAt
  exact (ofRealCLM.contDiff.comp_contDiffOn (hw.div
    (hw.comp FloerAnalysis.contDiffOn_cornerCoord mapsTo_cornerCoord)
    fun p hp => (triangleWeight_pos (mapsTo_cornerCoord hp).2).ne')).mul
      (conjCLE.toContinuousLinearMap.contDiff.comp_contDiffOn contDiffOn_cornerDeriv)

/-- Three factors along the orbit multiply to one. -/
theorem rotationFactor_mul_three {p : ℝ × ℝ} (hp : p ∈ triangleStrip) :
    rotationFactor p * rotationFactor (cornerCoord p) *
      rotationFactor (cornerCoord (cornerCoord p)) = 1 := by
  have h₁ := mapsTo_cornerCoord hp
  have h₂ := mapsTo_cornerCoord h₁
  have hk := cornerDeriv_mul_three hp
  have hw : ∀ q ∈ triangleStrip, (triangleWeight q : ℂ) ≠ 0 := fun q hq =>
    ofReal_ne_zero.2 (triangleWeight_pos hq.2).ne'
  have w0 := hw p hp
  have w1 := hw _ h₁
  have w2 := hw _ h₂
  have hk' := congrArg conj hk
  simp only [map_mul, map_one] at hk'
  simp only [rotationFactor, cornerCoord_iterate_three hp]
  push_cast
  field_simp
  linear_combination hk'

/-- Three pull-backs of an unknown are the identity. -/
theorem rotateSection_three {ξ : ℝ × ℝ → Fin d → ℂ} (hξ : ∀ p ∉ triangleStrip, ξ p = 0) :
    rotateSection d (rotateSection d (rotateSection d ξ)) = ξ := by
  funext p
  by_cases hp : p ∈ triangleStrip
  · rw [rotateSection_apply _ hp, rotateSection_apply _ (mapsTo_cornerCoord hp),
      rotateSection_apply _ (mapsTo_cornerCoord (mapsTo_cornerCoord hp)),
      cornerCoord_iterate_three hp]
  · rw [hξ p hp]
    exact (rotate_of_notMem _ hp).1

/-- Three pull-backs of a right-hand side are the identity. -/
theorem rotateTarget_three {f : ℝ × ℝ → Fin d → ℂ} (hf : ∀ p ∉ triangleStrip, f p = 0) :
    rotateTarget d (rotateTarget d (rotateTarget d f)) = f := by
  funext p
  by_cases hp : p ∈ triangleStrip
  · rw [rotateTarget_apply _ hp, rotateTarget_apply _ (mapsTo_cornerCoord hp),
      rotateTarget_apply _ (mapsTo_cornerCoord (mapsTo_cornerCoord hp)),
      cornerCoord_iterate_three hp, ← mul_smul, ← mul_smul, rotationFactor_mul_three hp, one_smul]
  · rw [hf p hp]
    exact (rotate_of_notMem _ hp).2

/-- A number times a function with limit zero. -/
theorem endLimit_csmul {f : ℝ × ℝ → ℂ} {l : ℝ → ℂ} {g : ℝ × ℝ → Fin d → ℂ} {σ : ℤˣ}
    (hf : EndLimit f l σ) (hg : EndLimit g (fun _ => 0) σ) :
    EndLimit (fun p => f p • g p) (fun _ => 0) σ :=
  ((hf.prodMk hg).comp_contDiff (Φ := fun a : ℂ × (Fin d → ℂ) => a.1 • a.2)
    (contDiff_fst.smul contDiff_snd)).congr_limit fun s _ => by simp

/-- The ends of a function read through the automorphism. -/
theorem endLimit_comp_cornerCoord {f : ℝ × ℝ → Fin d → ℂ}
    (hf : ∀ σ : ℤˣ, EndLimit f (fun _ => 0) σ)
    (hc : EndLimit (f ∘ cornerPoint) (fun _ => 0) (-1)) :
    (∀ σ : ℤˣ, EndLimit (fun p => f (cornerCoord p)) (fun _ => 0) σ) ∧
      EndLimit (fun q => f (cornerCoord (cornerPoint q))) (fun _ => 0) (-1) := by
  refine ⟨fun σ => ?_, ?_⟩
  · rcases Int.units_eq_one_or σ with rfl | rfl
    · obtain ⟨e, T, he, hΦ⟩ := exists_cornerCoord_right
      refine (hc.comp_near (η := -1) (σ := 1) he (v := (1, -(Real.log 2 / π)))
        (fun s hs => by constructor <;> simp <;> linarith [hs.1, hs.2]) (T₀ := T)
        (Φ := fun p => -p + ((1 : ℝ), -(Real.log 2 / π)) + e p) fun p hp ht => by
          obtain ⟨-, hs, -, -⟩ := hΦ p hp (by simpa using ht)
          exact ⟨by simp, hs⟩).congr (T₀ := T) fun p hp ht => ?_
      simp only [Function.comp_apply]
      rw [(hΦ p hp (by simpa using ht)).2.2.2]
    · obtain ⟨e, T, he, hΦ⟩ := exists_cornerCoord_left
      exact (hf 1).comp_near (η := -1) (σ := -1) he (v := (1, 0))
        (fun s hs => by constructor <;> simp <;> linarith [hs.1, hs.2]) (T₀ := T)
        (Φ := cornerCoord) fun p hp ht => by
          obtain ⟨hpt, e⟩ := hΦ p hp (by simpa using ht)
          exact ⟨by simpa using e, (mapsTo_cornerCoord hpt).1⟩
  · obtain ⟨e, T, he, hΦ⟩ := exists_cornerCoord_corner
    exact (hf (-1)).comp_near (η := 1) (σ := -1) he (v := (0, Real.log 2 / π))
      (fun s hs => by simpa using hs) (T₀ := T) (Φ := cornerCoord ∘ cornerPoint) fun q hq ht => by
        obtain ⟨hpt, e⟩ := hΦ q hq (by simpa using ht)
        exact ⟨by simpa using e, (mapsTo_cornerCoord hpt).1⟩

/-- The factor has limits at the three ends. -/
theorem exists_endLimit_rotationFactor :
    (∀ σ : ℤˣ, ∃ l : ℝ → ℂ, EndLimit rotationFactor l σ) ∧
      ∃ l : ℝ → ℂ, EndLimit (rotationFactor ∘ cornerPoint) l (-1) := by
  obtain ⟨l, l', hm, hm'⟩ := exists_endLimit_cornerFactor
  refine ⟨fun σ => ?_, ?_⟩
  · rcases Int.units_eq_one_or σ with rfl | rfl
    · obtain ⟨e, T, he, hΦ⟩ := exists_cornerCoord_right
      have hR := hm'.comp_near (η := -1) (σ := 1) he (v := (1, -(Real.log 2 / π)))
        (fun s hs => by constructor <;> simp <;> linarith [hs.1, hs.2]) (T₀ := T)
        (Φ := fun p => -p + ((1 : ℝ), -(Real.log 2 / π)) + e p) fun p hp ht => by
          obtain ⟨-, hs, -, -⟩ := hΦ p hp (by simpa using ht)
          exact ⟨by simp, hs⟩
      have hprod := ((endLimit_triangleWeight 1).1.prodMk
        (endLimit_right_ratio.prodMk hR)).comp_contDiff
        (Φ := fun a : ℝ × ℂ × ℂ => (a.1 : ℂ) * conj (a.2.1 * a.2.2))
        ((ofRealCLM.contDiff.comp contDiff_fst).mul (conjCLE.contDiff.comp
          ((contDiff_fst.comp contDiff_snd).mul (contDiff_snd.comp contDiff_snd))))
      refine ⟨_, hprod.congr (T₀ := T) fun p hp ht => ?_⟩
      obtain ⟨hpt, -, hq, he'⟩ := hΦ p hp (by simpa using ht)
      simp only [rotationFactor, Function.comp_apply, map_mul, map_div₀, conj_ofReal]
      rw [(cornerDeriv_right hpt hq he').2, ← he']
      simp only [map_mul, map_div₀]
      push_cast
      ring
    · obtain ⟨e, T, he, hΦ⟩ := exists_cornerCoord_left
      have hR := (endLimit_triangleWeight 1).2.comp_near (η := -1) (σ := -1) he (v := (1, 0))
        (fun s hs => by constructor <;> simp <;> linarith [hs.1, hs.2]) (T₀ := T)
        (Φ := cornerCoord) fun p hp ht => by
          obtain ⟨hpt, e⟩ := hΦ p hp (by simpa using ht)
          exact ⟨by simpa using e, (mapsTo_cornerCoord hpt).1⟩
      have hprod := ((endLimit_triangleWeight (-1)).1.prodMk
        (endLimit_cornerDeriv_left.prodMk hR)).comp_contDiff
        (Φ := fun a : ℝ × ℂ × ℝ => ((a.1 * a.2.2 : ℝ) : ℂ) * conj a.2.1)
        ((ofRealCLM.contDiff.comp (contDiff_fst.mul (contDiff_snd.comp contDiff_snd))).mul
          (conjCLE.contDiff.comp (contDiff_fst.comp contDiff_snd)))
      exact ⟨_, hprod.congr (T₀ := T) fun p _ _ => by
        simp [rotationFactor, div_eq_mul_inv]⟩
  · obtain ⟨e, T, he, hΦ⟩ := exists_cornerCoord_corner
    have hR := (endLimit_triangleWeight (-1)).2.comp_near (η := 1) (σ := -1) he
      (v := (0, Real.log 2 / π)) (fun s hs => by simpa using hs) (T₀ := T)
      (Φ := cornerCoord ∘ cornerPoint) fun q hq ht => by
        obtain ⟨hpt, e⟩ := hΦ q hq (by simpa using ht)
        exact ⟨by simpa using e, (mapsTo_cornerCoord hpt).1⟩
    have hprod := (hm.prodMk (endLimit_corner_ratio.prodMk hR)).comp_contDiff
      (Φ := fun a : ℂ × ℂ × ℝ => (a.2.2 : ℂ) * conj (a.1 * a.2.1))
      ((ofRealCLM.contDiff.comp (contDiff_snd.comp contDiff_snd)).mul (conjCLE.contDiff.comp
        (contDiff_fst.mul (contDiff_fst.comp contDiff_snd))))
    refine ⟨_, hprod.congr (T₀ := 1) fun q _ ht => ?_⟩
    have hq : q.2 < 0 := by simp at ht; linarith
    simp only [Function.comp_apply, rotationFactor]
    rw [← cornerDeriv_corner hq]
    simp only [map_mul, map_div₀, conj_ofReal]
    have := (map_ne_zero (starRingEnd ℂ)).2 (cornerDerivative_ne_zero hq)
    push_cast
    field_simp

/-- **Pulled back good right-hand sides are good.** -/
theorem rotateTarget_mem {f : ℝ × ℝ → Fin d → ℂ} (hf : f ∈ triangleTargets d) :
    rotateTarget d f ∈ triangleTargets d := by
  obtain ⟨-, hs, he, hc⟩ := mem_triangleTargets_iff.1 hf
  obtain ⟨hk, l, hkc⟩ := exists_endLimit_rotationFactor
  obtain ⟨hfe, hfc⟩ := endLimit_comp_cornerCoord he hc
  refine mem_triangleTargets_iff.2 ⟨fun p hp => (rotate_of_notMem f hp).2, ?_, fun σ => ?_, ?_⟩
  · exact (contDiffOn_rotationFactor.smul
      (hs.comp FloerAnalysis.contDiffOn_cornerCoord mapsTo_cornerCoord)).congr
      fun p hp => rotateTarget_apply f hp
  · obtain ⟨l, hl⟩ := hk σ
    refine (endLimit_csmul hl (hfe σ)).congr (T₀ := 1) fun p hp ht => rotateTarget_apply f ?_
    exact ⟨hp, fun h => by rw [mem_singleton_iff.1 h] at ht; norm_num at ht⟩
  · refine (endLimit_csmul hkc hfc).congr (T₀ := 1) fun q hq ht => rotateTarget_apply f ?_
    exact (cornerPoint_mem hq (by simp at ht; linarith)).1

/-- A pulled back unknown is real on the edges. -/
theorem rotateSection_real {ξ : ℝ × ℝ → Fin d → ℂ}
    (hre : ∀ t : ℝ, ξ (0, t) ∈ realVectors d ∧ ξ (1, t) ∈ realVectors d) {x : ℝ × ℝ}
    (hx : x.1 = 0 ∨ x.1 = 1) : rotateSection d ξ x ∈ realVectors d := by
  intro k
  by_cases hp : x ∈ triangleStrip
  · rw [rotateSection_apply ξ hp]
    rcases FloerAnalysis.re_cornerMap_eq_zero_or_one (c := 0)
      (z := equivRealProdCLM.symm x) (by simpa [equivRealProdCLM_symm_apply] using hx) with h | h
    · rw [show cornerCoord x = (0, (cornerCoord x).2) from Prod.ext h rfl]
      exact (hre _).1 k
    · rw [show cornerCoord x = (1, (cornerCoord x).2) from Prod.ext h rfl]
      exact (hre _).2 k
  · simp [(rotate_of_notMem ξ hp).1]

/-- **Pulled back good unknowns are good.** -/
theorem rotateSection_mem {ξ : ℝ × ℝ → Fin d → ℂ} (hξ : ξ ∈ triangleSections d) :
    rotateSection d ξ ∈ triangleSections d := by
  obtain ⟨hf, hre⟩ := hξ
  obtain ⟨-, hs, he, hc⟩ := mem_triangleTargets_iff.1 hf
  obtain ⟨hfe, hfc⟩ := endLimit_comp_cornerCoord he hc
  refine ⟨mem_triangleTargets_iff.2 ⟨fun p hp => (rotate_of_notMem ξ hp).1, ?_, fun σ => ?_, ?_⟩,
    fun t => ⟨?_, ?_⟩⟩
  · exact (hs.comp FloerAnalysis.contDiffOn_cornerCoord mapsTo_cornerCoord).congr
      fun p hp => rotateSection_apply ξ hp
  · refine (hfe σ).congr (T₀ := 1) fun p hp ht => rotateSection_apply ξ ?_
    exact ⟨hp, fun h => by rw [mem_singleton_iff.1 h] at ht; norm_num at ht⟩
  · refine hfc.congr (T₀ := 1) fun q hq ht => rotateSection_apply ξ ?_
    exact (cornerPoint_mem hq (by simp at ht; linarith)).1
  all_goals
    exact rotateSection_real hre (by simp)

/-- **The normal forms correspond.** -/
theorem triangleModelOperator_rotate (S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
    {ξ : ℝ × ℝ → Fin d → ℂ} (hξ : ξ ∈ triangleSections d) :
    triangleModelOperator (rotatePotential S) (rotateSection d ξ) =
      rotateTarget d (triangleModelOperator S ξ) := by
  funext p
  by_cases hp : p ∈ triangleStrip
  · have hR := mapsTo_cornerCoord hp
    have hev : rotateSection d ξ =ᶠ[𝓝[strip] p] fun x => ξ (cornerCoord x) := by
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (isOpen_compl_singleton.mem_nhds hp.2)] with x hx hx0
      exact rotateSection_apply ξ ⟨hx, hx0⟩
    have hd : HasFDerivWithinAt (fun x => ξ (cornerCoord x))
        ((fderivWithin ℝ ξ strip (cornerCoord p)).comp
          (planeMul (cornerDeriv 0 (equivRealProdCLM.symm p)))) strip p := by
      have hin : ({0}ᶜ : Set (ℝ × ℝ)) ∈ 𝓝[strip] p :=
        nhdsWithin_le_nhds (isOpen_compl_singleton.mem_nhds hp.2)
      exact (hasFDerivWithinAt_inter' hin).1
        (((differentiableWithinAt_strip hξ.1.2.1 hR).hasFDerivWithinAt).comp p
          ((hasFDerivWithinAt_cornerCoord hp).mono inter_subset_left)
          fun x hx => (mapsTo_cornerCoord ⟨hx.1, hx.2⟩).1)
    set k := cornerDeriv 0 (equivRealProdCLM.symm p)
    set D := fderivWithin ℝ ξ strip (cornerCoord p)
    have e : ∀ x y : ℝ, D (x, y) = x • D (1, 0) + y • D (0, 1) := fun x y => by
      rw [← map_smul, ← map_smul, ← map_add]
      congr 1
      simp
    rw [triangleModelOperator, if_pos hp, rotateTarget_apply _ hp, triangleModelOperator,
      if_pos hR, hev.fderivWithin_eq (rotateSection_apply ξ hp),
      hd.fderivWithin (FloerAnalysis.TR.uniqueDiffOn_strip p hp.1), rotateSection_apply ξ hp]
    have hw : (triangleWeight (cornerCoord p) : ℝ) ≠ 0 := (triangleWeight_pos hR.2).ne'
    funext i
    simp only [rotatePotential, rotationFactor, ContinuousLinearMap.comp_apply, scaleBy_mulI_apply,
      planeMul_apply, one_mul, zero_mul, sub_zero, zero_sub, zero_add, add_zero,
      e (-k.im), e k.re, Pi.smul_apply, Pi.add_apply, FloerAnalysis.Gauge.mulI_apply, smul_eq_mul,
      Complex.real_smul]
    push_cast
    have hwC : (triangleWeight (cornerCoord p) : ℂ) ≠ 0 := ofReal_ne_zero.2 hw
    have hk : conj k = (k.re : ℂ) - k.im * I := Complex.ext (by simp) (by simp)
    rw [hk]
    field_simp
    linear_combination ((triangleWeight p : ℂ) * k.im * D (0, 1) i) * I_sq
  · rw [triangleModelOperator, if_neg hp]
    exact (rotate_of_notMem _ hp).2.symm

/-- The change of sections by the automorphism: right-hand sides forwards, unknowns backwards. -/
def rotateChange (d : ℕ) : SectionChange (triangleSectionSubmodule d) (triangleTargetSubmodule d)
    (triangleForms d) (triangleSectionSubmodule d) (triangleTargetSubmodule d)
    (triangleForms d) where
  out := rotateTarget d
  back := rotateSection d ∘ₗ rotateSection d
  bijOn_out := by
    refine ⟨fun f hf => rotateTarget_mem hf, fun f hf g hg e => ?_, fun f hf =>
      ⟨rotateTarget d (rotateTarget d f), rotateTarget_mem (rotateTarget_mem hf),
        rotateTarget_three hf.1⟩⟩
    rw [← rotateTarget_three hf.1, ← rotateTarget_three hg.1, e]
  bijOn_back := by
    refine ⟨fun ξ hξ => rotateSection_mem (rotateSection_mem hξ), fun ξ hξ η hη e => ?_,
      fun ξ hξ => ⟨rotateSection d ξ, rotateSection_mem hξ, rotateSection_three hξ.1.1⟩⟩
    rw [← rotateSection_three hξ.1.1, ← rotateSection_three hη.1.1]
    exact congrArg (rotateSection d) e
  form_mem := by
    rintro q ⟨p, ℓ, hp, rfl⟩
    refine ⟨cornerCoord (cornerCoord p), ℓ, mapsTo_cornerCoord (mapsTo_cornerCoord hp),
      funext fun u => ?_⟩
    simp [rotateSection_apply _ hp, rotateSection_apply _ (mapsTo_cornerCoord hp)]
  exists_form := by
    rintro q' ⟨p, ℓ, hp, rfl⟩
    refine ⟨_, ⟨cornerCoord p, ℓ, mapsTo_cornerCoord hp, rfl⟩, fun u _ => ?_⟩
    simp [rotateSection_apply _ (mapsTo_cornerCoord hp),
      rotateSection_apply _ (mapsTo_cornerCoord (mapsTo_cornerCoord hp)),
      cornerCoord_iterate_three hp]

/-- **The change intertwines the normal forms.** -/
theorem rotateChange_intertwines
    (h : IsTriangleField (fun _ => FloerAnalysis.Gauge.mulI d) S) :
    (rotateChange d).Intertwines (triangleModelOperator S)
      (triangleModelOperator (rotatePotential S)) := by
  refine ⟨isLinearMap_triangleFieldOperator (fun _ => FloerAnalysis.Gauge.mulI d) S,
    fun u hu => triangleFieldOperator_mem_targets h ⟨u, hu⟩, fun u hu => ?_⟩
  refine Eq.trans (congrArg _ ?_)
    (triangleModelOperator_rotate S (rotateSection_mem (rotateSection_mem hu)))
  exact (rotateSection_three hu.1.1).symm

end FarFloer.Signs
