/-
Diffeomorphisms of plane regions which keep the real axis are isotopic to the identity.
-/
import Canon.Lemmas.Analysis.LogCutoff
import Canon.Lemmas.BordismPresentation.Model.PlaneSmale
import Canon.Lemmas.BordismPresentation.Model.PlaneSmale.Shear
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Rigidity of plane regions cut by the real axis

A diffeomorphism of the plane with compact support in an open part `U` of the unit disc is joined
to the identity inside `U` when it carries the real axis into itself, provided `U` is stable under
conjugation, contains a ring at the unit circle, and its upper half is closed under moving
upwards inside the disc.  The unit disc without discs centred on the real axis is such a region.
This is the Alexander method for the arcs of the real axis: the map is first made the identity on
the axis, then near it by motions along the two coordinate directions, and what is left on either
side is undone by Smale's theorem in a chart between two graphs.

## Main definitions

* `BordismPresentation.IsotopicToIdIn U F`: `F` ends an isotopy with compact support in `U`.
* `BordismPresentation.IsAxialRegion U`: the regions above.

## Main results

* `BordismPresentation.isotopicToIdIn_between`: Smale's theorem between two graphs.
* `BordismPresentation.IsAxialRegion.isotopicToIdIn`: the theorem.
-/

open Set Filter Function Metric
open scoped ContDiff Topology Manifold ComplexConjugate

noncomputable section

namespace BordismPresentation

/-- The map `F` of the plane is the end of a smooth isotopy from the identity, with a smooth
family of inverses, which fixes everything outside a compact subset of `U`. -/
def IsotopicToIdIn (U : Set ℂ) (F : ℂ → ℂ) : Prop :=
  ∃ K K' : ℝ × ℂ → ℂ, ContDiff ℝ ∞ K ∧ ContDiff ℝ ∞ K' ∧
    (∀ s z, K' (s, K (s, z)) = z ∧ K (s, K' (s, z)) = z) ∧
    (∀ z, K (0, z) = z) ∧ (∀ z, K (1, z) = F z) ∧
    ∃ C, IsCompact C ∧ C ⊆ U ∧ ∀ s, ∀ z ∉ C, K (s, z) = z

namespace IsotopicToIdIn

variable {U V : Set ℂ} {F G : ℂ → ℂ}

/-- An isotopy inside `U` is one inside every larger set. -/
theorem mono (h : IsotopicToIdIn U F) (hUV : U ⊆ V) : IsotopicToIdIn V F := by
  obtain ⟨K, K', h₁, h₂, h₃, h₄, h₅, C, hC, hCU, h₆⟩ := h
  exact ⟨K, K', h₁, h₂, h₃, h₄, h₅, C, hC, hCU.trans hUV, h₆⟩

/-- The composite of two ends of isotopies is such an end. -/
theorem comp (hG : IsotopicToIdIn U G) (hF : IsotopicToIdIn U F) :
    IsotopicToIdIn U (G ∘ F) := by
  obtain ⟨K, K', h₁, h₂, h₃, h₄, h₅, C, hC, hCU, h₆⟩ := hF
  obtain ⟨L, L', g₁, g₂, g₃, g₄, g₅, D, hD, hDU, g₆⟩ := hG
  refine ⟨fun p => L (p.1, K p), fun p => K' (p.1, L' p), g₁.comp (contDiff_fst.prodMk h₁),
    h₂.comp (contDiff_fst.prodMk g₂), fun s z => ?_, fun z => ?_, fun z => ?_, C ∪ D,
    hC.union hD, union_subset hCU hDU, fun s z hz => ?_⟩
  · simp [(g₃ _ _).1, (g₃ _ _).2, (h₃ _ _).1, (h₃ _ _).2]
  · simp [h₄, g₄]
  · simp [h₅, g₅]
  · rw [mem_union, not_or] at hz
    simp [h₆ s z hz.1, g₆ s z hz.2]

/-- An end of an isotopy has a smooth inverse, which fixes everything outside a compact subset
of `U` and is again such an end. -/
theorem exists_inverse (hF : IsotopicToIdIn U F) :
    ∃ F' : ℂ → ℂ, IsotopicToIdIn U F' ∧ ContDiff ℝ ∞ F ∧ ContDiff ℝ ∞ F' ∧
      LeftInverse F' F ∧ LeftInverse F F' := by
  obtain ⟨K, K', h₁, h₂, h₃, h₄, h₅, C, hC, hCU, h₆⟩ := hF
  refine ⟨fun z => K' (1, z), ⟨K', K, h₂, h₁, fun s z => (h₃ s z).symm, fun z => ?_,
    fun _ => rfl, C, hC, hCU, fun s z hz => ?_⟩, ?_, h₂.comp (contDiff_const.prodMk contDiff_id),
    fun z => ?_, fun z => ?_⟩
  · conv_lhs => rw [← h₄ z]
    exact (h₃ 0 z).1
  · conv_lhs => rw [← h₆ s z hz]
    exact (h₃ s z).1
  · exact (funext h₅ : (fun z => K (1, z)) = F) ▸ h₁.comp (contDiff_const.prodMk contDiff_id)
  · rw [← h₅]; exact (h₃ 1 z).1
  · rw [← h₅]; exact (h₃ 1 z).2

/-- An end of an isotopy fixes everything outside a compact subset of `U`. -/
theorem exists_support (hF : IsotopicToIdIn U F) :
    ∃ C, IsCompact C ∧ C ⊆ U ∧ ∀ z ∉ C, F z = z := by
  obtain ⟨K, K', -, -, -, -, h₅, C, hC, hCU, h₆⟩ := hF
  exact ⟨C, hC, hCU, fun z hz => (h₅ z).symm.trans (h₆ 1 z hz)⟩

/-- Conjugation by complex conjugation reflects the region of an isotopy. -/
theorem reflect (hF : IsotopicToIdIn U F) :
    IsotopicToIdIn (conj '' U) fun z => conj (F (conj z)) := by
  obtain ⟨K, K', h₁, h₂, h₃, h₄, h₅, C, hC, hCU, h₆⟩ := hF
  have hc : ContDiff ℝ ∞ (fun z : ℂ => conj z) := Complex.conjCLE.contDiff
  refine ⟨fun p => conj (K (p.1, conj p.2)), fun p => conj (K' (p.1, conj p.2)),
    hc.comp (h₁.comp (contDiff_fst.prodMk (hc.comp contDiff_snd))),
    hc.comp (h₂.comp (contDiff_fst.prodMk (hc.comp contDiff_snd))), fun s z => ?_, fun z => ?_,
    fun z => ?_, conj '' C, hC.image Complex.continuous_conj, image_mono hCU, fun s z hz => ?_⟩
  · simp [(h₃ _ _).1, (h₃ _ _).2]
  · simp [h₄]
  · simp [h₅]
  · have : conj z ∉ C := fun h => hz ⟨_, h, Complex.conj_conj z⟩
    simp [h₆ s _ this]

end IsotopicToIdIn

/-- A shift `z ↦ z + h z • e` along lines of direction `e` whose derivative along these lines
stays positive is the end of an isotopy inside every set which contains a compact set outside
which `h` vanishes. -/
theorem isotopicToIdIn_shift {U C : Set ℂ} (hC : IsCompact C) (hCU : C ⊆ U) {h : ℂ → ℝ}
    (hh : ContDiff ℝ ∞ h) (hout : ∀ z ∉ C, h z = 0) {e : ℂ}
    (hd : ∀ z, -1 < fderiv ℝ h z e) : IsotopicToIdIn U fun z => z + h z • e := by
  let σ : ℝ → ℝ := Real.smoothTransition
  let φ : ℝ → ℂ → ℂ := fun s z => z + (σ s * h z) • e
  have hσ : ∀ s, 0 ≤ σ s ∧ σ s ≤ 1 := fun s =>
    ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩
  have hu : ContDiff ℝ ∞ fun p : ℝ × ℂ => σ p.1 * h p.2 :=
    (Real.smoothTransition.contDiff.comp contDiff_fst).mul (hh.comp contDiff_snd)
  have hφ : ContDiff ℝ ∞ fun p : ℝ × ℂ => φ p.1 p.2 :=
    contDiff_snd.add (hu.smul contDiff_const)
  obtain ⟨B, hB⟩ := hh.continuous.bounded_above_of_compact_support
    (HasCompactSupport.intro hC hout)
  obtain ⟨ψ, hψ, hl, hr⟩ := PlaneSmale.exists_shearInverse (u := fun s z => σ s * h z) hu (e := e)
    (fun s z => by
      rw [abs_mul, abs_of_nonneg (hσ s).1]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hσ s).2).trans (hB z))
    fun s z => by
      obtain ⟨ha, ha'⟩ := hσ s
      have hd' := hd z
      rw [((hh.differentiable (by simp)).const_mul (σ s) z).lineDeriv_eq_fderiv,
        fderiv_const_mul (hh.differentiable (by simp) z), _root_.smul_apply, smul_eq_mul]
      rcases le_or_gt 0 (fderiv ℝ h z e) with h0 | h0 <;> nlinarith
  refine ⟨fun p => φ p.1 p.2, fun p => ψ p.1 p.2, hφ, hψ, fun s z => ⟨hl s z, hr s z⟩,
    fun z => ?_, fun z => ?_, C, hC, hCU, fun s z hz => ?_⟩
  · simp [φ, σ, Real.smoothTransition.zero]
  · simp [φ, σ, Real.smoothTransition.one]
  · simp [φ, hout z hz]

/-- A logarithmic cut-off on the line: a smooth function `χ` with values in `[0, 1]` which is `1`
near `0` and vanishes from distance `δ` on, with `y χ'(y)` as small as one likes. -/
theorem exists_evenLogCutoff {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    ∃ (χ : ℝ → ℝ) (ρ : ℝ), 0 < ρ ∧ ρ ≤ δ ∧ ContDiff ℝ ∞ χ ∧ (∀ y, 0 ≤ χ y ∧ χ y ≤ 1) ∧
      (∀ y, |y| ≤ ρ → χ y = 1) ∧ (∀ y, δ ≤ |y| → χ y = 0) ∧ ∀ y, |y * deriv χ y| ≤ η := by
  obtain ⟨ε, w, hε, hεδ, hw, hw01, hw1, hw0, hwd⟩ :=
    _root_.exists_logCutoff (η := η / 2) (σ := δ ^ 2) (by positivity) (by positivity)
  refine ⟨fun y => w (y ^ 2), Real.sqrt ε, Real.sqrt_pos.2 hε,
    Real.sqrt_le_iff.2 ⟨hδ.le, hεδ.le⟩, hw.comp (contDiff_id.pow 2), fun y => hw01 _,
    fun y hy => hw1 _ ?_, fun y hy => hw0 _ ?_, fun y => ?_⟩
  · rw [← sq_abs, ← Real.sq_sqrt hε.le]
    exact pow_le_pow_left₀ (abs_nonneg y) hy 2
  · rw [← sq_abs y]
    exact pow_le_pow_left₀ hδ.le hy 2
  · have hd : HasDerivAt (fun y => w (y ^ 2)) (deriv w (y ^ 2) * (2 * y)) y := by
      simpa [Function.comp_def] using
        (hw.differentiable (by simp) (y ^ 2)).hasDerivAt.comp y (hasDerivAt_pow 2 y)
    rw [hd.deriv, show y * (deriv w (y ^ 2) * (2 * y)) = 2 * (y ^ 2 * deriv w (y ^ 2)) by ring,
      abs_le]
    constructor <;> linarith [hwd (y ^ 2) (sq_nonneg y)]

/-- A band about a compact piece of the real axis fits into an open set that contains the piece,
and keeps an open condition which holds on the piece. -/
theorem exists_band {U : Set ℂ} (hU : IsOpen U) {S : Set ℝ} (hS : IsCompact S)
    (hSU : ∀ x ∈ S, (x : ℂ) ∈ U) :
    ∃ δ > 0, ∀ z : ℂ, z.re ∈ S → |z.im| ≤ δ → z ∈ U := by
  obtain ⟨δ, hδ, hδU⟩ := (hS.image Complex.continuous_ofReal).exists_cthickening_subset_open hU
    (image_subset_iff.2 hSU)
  refine ⟨δ, hδ, fun z hz hzi => hδU (mem_cthickening_of_dist_le z (z.re : ℂ) δ _ ⟨_, hz, rfl⟩ ?_)⟩
  rw [dist_eq_norm]
  refine le_trans (le_of_eq ?_) hzi
  conv_lhs => rw [show z - (z.re : ℂ) = (z.im : ℂ) * Complex.I by
    apply Complex.ext <;> simp]
  simp

/-- **First step**: a map which carries the real axis into itself agrees on the axis with the end
of an isotopy inside `U`. -/
theorem exists_isotopy_axis {U C : Set ℂ} (hU : IsOpen U) (hC : IsCompact C) (hCU : C ⊆ U)
    {F F' : ℂ → ℂ} (hF : ContDiff ℝ ∞ F) (hF' : ContDiff ℝ ∞ F') (hl : LeftInverse F' F)
    (hfix : ∀ z ∉ C, F z = z) (hreal : ∀ x : ℝ, (F x).im = 0) :
    ∃ G, IsotopicToIdIn U G ∧ ∀ x : ℝ, G x = F x := by
  let f : ℝ → ℝ := fun x => (F x).re
  have hFf : ∀ x : ℝ, F x = (f x : ℂ) := fun x => Complex.ext rfl (hreal x)
  set S : Set ℝ := Complex.re '' (C ∩ {z | z.im = 0})
  have hS : IsCompact S :=
    (hC.inter_right (isClosed_eq Complex.continuous_im continuous_const)).image
    Complex.continuous_re
  have hSU : ∀ x ∈ S, (x : ℂ) ∈ U := by
    rintro x ⟨z, ⟨hz, hz0⟩, rfl⟩
    exact hCU (by rwa [show (z.re : ℂ) = z from Complex.ext rfl hz0.symm])
  have hfS : ∀ x ∉ S, f x = x := fun x hx => by
    simp only [f]
    rw [hfix _ fun h => hx ⟨_, ⟨h, Complex.ofReal_im x⟩, Complex.ofReal_re x⟩, Complex.ofReal_re]
  have hf : ContDiff ℝ ∞ f :=
    Complex.reCLM.contDiff.comp (hF.comp Complex.ofRealCLM.contDiff)
  have hfd : ∀ x, 0 < deriv f x := by
    obtain ⟨R, hR⟩ := hS.isBounded.subset_closedBall 0
    refine PlaneSmale.deriv_pos_of_leftInverse (hf.differentiable (by simp))
      (g := fun x : ℝ => (F' x).re) ((Complex.reCLM.contDiff.comp
        (hF'.comp Complex.ofRealCLM.contDiff)).differentiable (by simp))
      (fun x => by simp [← hFf, hl x]) (R := R + 1) fun x hx => hfS x fun hxS => ?_
    have := hR hxS
    rw [mem_closedBall, Real.dist_eq, sub_zero] at this
    linarith
  obtain ⟨δ, hδ, hband⟩ := exists_band hU hS hSU
  obtain ⟨χ, ρ, hρ, -, hχ, hχ01, hχ1, hχ0, -⟩ := exists_evenLogCutoff hδ one_pos
  let h : ℂ → ℝ := fun z => χ z.im * (f z.re - z.re)
  have hh : ContDiff ℝ ∞ h := (hχ.comp Complex.imCLM.contDiff).mul
    ((hf.comp Complex.reCLM.contDiff).sub Complex.reCLM.contDiff)
  refine ⟨_, isotopicToIdIn_shift (C := {z | z.re ∈ S ∧ |z.im| ≤ δ}) (e := 1) ?_
    (fun z hz => hband z hz.1 hz.2)
    hh (fun z hz => ?_) (fun z => ?_), fun x => ?_⟩
  · have : {z : ℂ | z.re ∈ S ∧ |z.im| ≤ δ} =
        Complex.equivRealProdCLM.symm '' (S ×ˢ Icc (-δ) δ) := by
      rw [ContinuousLinearEquiv.image_symm_eq_preimage]
      ext z
      simp [abs_le, and_comm]
    rw [this]
    exact (hS.prod isCompact_Icc).image Complex.equivRealProdCLM.symm.continuous
  · rcases not_and_or.1 hz with hz | hz
    · simp [h, hfS _ hz]
    · simp [h, hχ0 _ (not_le.1 hz).le]
  · have h1 : HasDerivAt (fun t : ℝ => h (z + t • (1 : ℂ))) (χ z.im * (deriv f z.re - 1)) 0 := by
      have e : (fun t : ℝ => h (z + t • (1 : ℂ))) =
          fun t => χ z.im * (f (z.re + t) - (z.re + t)) := funext fun t => by simp [h]
      rw [e]
      have h2 : HasDerivAt (fun t : ℝ => z.re + t) 1 0 := (hasDerivAt_id' 0).const_add _
      have h3 : HasDerivAt f (deriv f z.re) (z.re + 0) := by
        rw [add_zero]; exact (hf.differentiable (by simp) z.re).hasDerivAt
      simpa using (((h3.comp 0 h2).sub h2).const_mul (χ z.im))
    have h4 : HasDerivAt (fun t : ℝ => h (z + t • (1 : ℂ))) (fderiv ℝ h z 1) 0 := by
      have h5 : HasDerivAt (fun t : ℝ => z + t • (1 : ℂ)) 1 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (1 : ℂ)).const_add z
      exact (hh.differentiable (by simp) z).hasFDerivAt.comp_hasDerivAt_of_eq 0 h5 (by simp)
    rw [h4.unique h1]
    have := hfd z.re
    have := hχ01 z.im
    rcases le_or_gt 1 (deriv f z.re) with h0 | h0 <;> nlinarith
  · simp [h, hχ1 0 (by simpa using hρ.le), hFf]

/-- A property which holds near every point of the real axis inside a compact set holds on a band
about the axis inside that set. -/
theorem exists_band_forall {C : Set ℂ} (hC : IsCompact C) {P : ℂ → Prop}
    (hP : ∀ x : ℝ, ∀ᶠ z in 𝓝 (x : ℂ), P z) : ∃ δ > 0, ∀ z ∈ C, |z.im| ≤ δ → P z := by
  have hO : IsOpen {z | ∀ᶠ w in 𝓝 z, P w} := isOpen_setOfPred_eventually_nhds
  obtain ⟨δ, hδ, hsub⟩ := exists_band hO
    (S := Complex.re '' C) (hC.image Complex.continuous_re) fun x _ => hP x
  exact ⟨δ, hδ, fun z hz hzi => (hsub z ⟨z, hz, rfl⟩ hzi).self_of_nhds⟩

/-- **Second step**: a map which fixes the real axis pointwise is the identity near the axis
after an isotopy inside `U`. -/
theorem exists_isotopy_nearAxis {U C : Set ℂ} (hC : IsCompact C) (hCU : C ⊆ U)
    {F F' : ℂ → ℂ} (hF : ContDiff ℝ ∞ F) (hF' : ContDiff ℝ ∞ F') (hl : LeftInverse F' F)
    (hfix : ∀ z ∉ C, F z = z) (haxis : ∀ x : ℝ, F x = x) :
    ∃ G, IsotopicToIdIn U G ∧ ∀ x : ℝ, ∀ᶠ z in 𝓝 (x : ℂ), G z = F z := by
  have hDz : ∀ z, HasFDerivAt F (fderiv ℝ F z) z := fun z =>
    (hF.differentiable (by simp) z).hasFDerivAt
  have hD1 : ∀ x : ℝ, fderiv ℝ F x 1 = 1 := fun x => by
    have h1 : HasDerivAt (F ∘ Complex.ofRealCLM) (fderiv ℝ F x (Complex.ofRealCLM 1)) x :=
      (hDz x).comp_hasDerivAt x Complex.ofRealCLM.hasDerivAt
    rw [show (F ∘ Complex.ofRealCLM : ℝ → ℂ) = Complex.ofRealCLM from funext haxis] at h1
    have h2 := h1.unique Complex.ofRealCLM.hasDerivAt
    simpa using h2
  -- the horizontal motion
  let w : ℂ → ℝ := fun z => (F z).re - z.re
  have hw : ContDiff ℝ ∞ w := (Complex.reCLM.contDiff.comp hF).sub Complex.reCLM.contDiff
  have hwd : ∀ z, fderiv ℝ w z 1 = (fderiv ℝ F z 1).re - 1 := fun z => by
    have h : HasFDerivAt w (Complex.reCLM.comp (fderiv ℝ F z) - Complex.reCLM) z :=
      (Complex.reCLM.hasFDerivAt.comp z (hDz z)).sub Complex.reCLM.hasFDerivAt
    rw [h.fderiv]
    simp
  obtain ⟨δ, hδ, hband⟩ := exists_band_forall hC (P := fun z => 1 / 2 < (fderiv ℝ F z 1).re)
    fun x => ((Complex.continuous_re.comp ((hF.continuous_fderiv (by simp)).clm_apply
      continuous_const)).continuousAt).eventually (lt_mem_nhds (by simp [hD1]; norm_num))
  obtain ⟨χ, ρ, hρ, -, hχ, hχ01, hχ1, hχ0, -⟩ := exists_evenLogCutoff hδ one_pos
  have hout : ∀ z ∉ C, χ z.im * w z = 0 := fun z hz => by simp [w, hfix z hz]
  have hwC : ∀ z ∉ C, fderiv ℝ w z = 0 := fun z hz => by
    have : w =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [hC.isClosed.isOpen_compl.mem_nhds hz] with u hu
      simp [w, hfix u hu]
    rw [this.fderiv_eq]; simp
  have hP : IsotopicToIdIn U fun z => z + (χ z.im * w z) • (1 : ℂ) := by
    refine isotopicToIdIn_shift (h := fun z => χ z.im * w z) hC hCU
      ((hχ.comp Complex.imCLM.contDiff).mul hw) hout fun z => ?_
    have hD : HasFDerivAt (fun z : ℂ => χ z.im * w z)
        (χ z.im • fderiv ℝ w z + w z • (deriv χ z.im • Complex.imCLM)) z :=
      ((hχ.differentiable (by simp) z.im).hasDerivAt.comp_hasFDerivAt z
        Complex.imCLM.hasFDerivAt).mul (hw.differentiable (by simp) z).hasFDerivAt
    rw [hD.fderiv]
    simp only [_root_.add_apply, _root_.smul_apply, Complex.imCLM_apply,
      Complex.one_im, smul_eq_mul, mul_zero, add_zero]
    by_cases hz : z ∈ C
    · rcases le_or_gt δ |z.im| with hi | hi
      · simp [hχ0 _ hi]
      · have := hband z hz hi.le
        rw [hwd]
        nlinarith [hχ01 z.im]
    · simp [hwC z hz]
  obtain ⟨P', hP', hPs, hP's, hlP, hrP⟩ := hP.exists_inverse
  set P : ℂ → ℂ := fun z => z + (χ z.im * w z) • (1 : ℂ)
  have hPim : ∀ z, (P z).im = z.im := fun z => by simp [P]
  have hP'im : ∀ z, (P' z).im = z.im := fun z => by
    conv_rhs => rw [← hrP z]
    exact (hPim _).symm
  have hPax : ∀ x : ℝ, P x = x := fun x => by simp [P, w, haxis]
  have hP'ax : ∀ x : ℝ, P' x = x := fun x => by
    conv_lhs => rw [← hPax x]
    exact hlP _
  -- the vertical motion of what is left
  set H : ℂ → ℂ := F ∘ P'
  have hHs : ContDiff ℝ ∞ H := hF.comp hP's
  have hHre : ∀ z : ℂ, |z.im| ≤ ρ → (H z).re = z.re := fun z hz => by
    have hre : (P (P' z)).re = z.re := by rw [hrP]
    simp only [P, hP'im, hχ1 _ hz] at hre
    simp only [H, comp_apply]
    simpa [w] using hre
  obtain ⟨C₁, hC₁, hC₁U, hC₁fix⟩ := hP'.exists_support
  set D := C ∪ C₁
  have hD : IsCompact D := hC.union hC₁
  have hHfix : ∀ z ∉ D, H z = z := fun z hz => by
    rw [mem_union, not_or] at hz
    simp [H, hC₁fix z hz.2, hfix z hz.1]
  have hHinj : ∀ z, Injective (fderiv ℝ H z) := fun z => by
    have hc : (P ∘ F') ∘ H = id := funext fun u => by simp [H, hl _, hrP _]
    have h1 := (((hPs.comp hF').differentiable (by simp) (H z)).hasFDerivAt.comp z
      (hHs.differentiable (by simp) z).hasFDerivAt)
    rw [hc] at h1
    intro a b hab
    have := congrArg (fderiv ℝ (P ∘ F') (H z)) hab
    rwa [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply,
      h1.unique (hasFDerivAt_id z)] at this
  have hHax : ∀ x : ℝ, H x = x := fun x => by simp [H, hP'ax, haxis]
  let v : ℂ → ℝ := fun z => (H z).im - z.im
  have hv : ContDiff ℝ ∞ v := (Complex.imCLM.contDiff.comp hHs).sub Complex.imCLM.contDiff
  have hvd : ∀ z, fderiv ℝ v z Complex.I = (fderiv ℝ H z Complex.I).im - 1 := fun z => by
    have h : HasFDerivAt v (Complex.imCLM.comp (fderiv ℝ H z) - Complex.imCLM) z :=
      (Complex.imCLM.hasFDerivAt.comp z (hHs.differentiable (by simp) z).hasFDerivAt).sub
        Complex.imCLM.hasFDerivAt
    rw [h.fderiv]
    simp
  have hHne : ∀ x : ℝ, (fderiv ℝ H x Complex.I).im ≠ 0 := fun x h0 => by
    -- the real part of the image of `I` vanishes, as `H` keeps the real part near the axis
    have hre : (fun u => (H u).re) =ᶠ[𝓝 (x : ℂ)] fun u => u.re := by
      filter_upwards [(Complex.continuous_im.abs.continuousAt).eventually
        (ge_mem_nhds (show |(x : ℂ).im| < ρ by simpa using hρ))] with u hu using hHre u hu
    have h2 := (Complex.reCLM.hasFDerivAt.comp (x : ℂ)
      (hHs.differentiable (by simp) (x : ℂ)).hasFDerivAt).congr_of_eventuallyEq hre.symm
    have h3 : (fderiv ℝ H x Complex.I).re = 0 := by
      simpa using congrArg (fun L => L Complex.I) (h2.unique Complex.reCLM.hasFDerivAt)
    have h4 : fderiv ℝ H x Complex.I = 0 := Complex.ext h3 h0
    exact Complex.I_ne_zero (hHinj _ (h4.trans (map_zero _).symm))
  have hHpos : ∀ x : ℝ, 0 < (fderiv ℝ H x Complex.I).im := by
    obtain ⟨b, hb⟩ := (hD.image Complex.continuous_re).bddAbove
    have h1 : (fderiv ℝ H ((b + 1 : ℝ) : ℂ) Complex.I).im = 1 := by
      have hnot : ((b + 1 : ℝ) : ℂ) ∉ D := fun h => by
        have := hb ⟨_, h, rfl⟩
        rw [Complex.ofReal_re] at this
        linarith
      have : H =ᶠ[𝓝 ((b + 1 : ℝ) : ℂ)] id := by
        filter_upwards [hD.isClosed.isOpen_compl.mem_nhds hnot] with u hu using hHfix u hu
      rw [this.fderiv_eq, fderiv_id]
      simp
    intro x
    by_contra hle
    have hc : Continuous fun t : ℝ => (fderiv ℝ H t Complex.I).im :=
      Complex.continuous_im.comp (((hHs.continuous_fderiv (by simp)).comp
        Complex.continuous_ofReal).clm_apply continuous_const)
    obtain ⟨y, -, hy⟩ := intermediate_value_uIcc (a := x) (b := b + 1) hc.continuousOn
      (show (0 : ℝ) ∈ uIcc _ _ from mem_uIcc.2 (Or.inl ⟨not_lt.1 hle, by rw [h1]; norm_num⟩))
    exact hHne y hy
  obtain ⟨m, hm, hm1, hmS⟩ : ∃ m > 0, m ≤ 1 ∧
      ∀ x ∈ Complex.re '' D, 2 * m < (fderiv ℝ H (x : ℝ) Complex.I).im := by
    rcases (Complex.re '' D).eq_empty_or_nonempty with he | he
    · exact ⟨1, one_pos, le_rfl, by simp [he]⟩
    · obtain ⟨x₀, hx₀, hmin⟩ := (hD.image Complex.continuous_re).exists_isMinOn he
        (Complex.continuous_im.comp (((hHs.continuous_fderiv (by simp)).comp
          Complex.continuous_ofReal).clm_apply
            (continuous_const (y := Complex.I)))).continuousOn
      refine ⟨min 1 ((fderiv ℝ H x₀ Complex.I).im / 3), lt_min one_pos (by linarith [hHpos x₀]),
        min_le_left _ _, fun x hx => ?_⟩
      have := isMinOn_iff.1 hmin x hx
      simp only [comp_apply] at this
      linarith [min_le_right (1 : ℝ) ((fderiv ℝ H x₀ Complex.I).im / 3), hHpos x₀]
  obtain ⟨δ', hδ', hband'⟩ : ∃ δ > 0, ∀ z : ℂ, z.re ∈ Complex.re '' D → |z.im| ≤ δ →
      z ∈ {z : ℂ | m < (fderiv ℝ H z Complex.I).im} :=
    exists_band (isOpen_lt continuous_const (Complex.continuous_im.comp
      ((hHs.continuous_fderiv (by simp)).clm_apply continuous_const)))
      (hD.image Complex.continuous_re) fun x hx => by
        have := hmS x hx
        change m < (fderiv ℝ H (x : ℂ) Complex.I).im
        linarith
  have hvC : ∀ z ∉ D, v z = 0 ∧ fderiv ℝ v z = 0 := fun z hz => by
    have : v =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [hD.isClosed.isOpen_compl.mem_nhds hz] with u hu
      simp [v, hHfix u hu]
    exact ⟨by simp [v, hHfix z hz], by rw [this.fderiv_eq]; simp⟩
  obtain ⟨Mv, hMv⟩ := hD.exists_bound_of_continuousOn (hv.continuous_fderiv (by simp)).continuousOn
  set M := max Mv 0 + 1
  have hMpos : 0 < M := by positivity
  have hvlip : ∀ z : ℂ, |v z| ≤ M * |z.im| := fun z => by
    have hb : ∀ u, ‖fderiv ℝ v u‖ ≤ M := fun u => by
      by_cases hu : u ∈ D
      · exact (hMv u hu).trans (by linarith [le_max_left Mv 0])
      · rw [(hvC u hu).2, norm_zero]; exact hMpos.le
    have := convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun u _ => hv.differentiable (by simp) u) (fun u _ => hb u) (mem_univ (z.re : ℂ))
        (mem_univ z)
    rw [show z - (z.re : ℂ) = (z.im : ℂ) * Complex.I by apply Complex.ext <;> simp] at this
    simpa [v, hHax] using this
  obtain ⟨χ', ρ', hρ', -, hχ', hχ'01, hχ'1, hχ'0, hχ'd⟩ :=
    exists_evenLogCutoff (lt_min hδ' hρ) (show 0 < m / (2 * M) by positivity)
  have hQ : IsotopicToIdIn U fun z => z + (χ' z.im * v z) • Complex.I := by
    refine isotopicToIdIn_shift (h := fun z => χ' z.im * v z) hD (union_subset hCU hC₁U)
      ((hχ'.comp Complex.imCLM.contDiff).mul hv) (fun z hz => by simp [(hvC z hz).1])
      fun z => ?_
    have hDer : HasFDerivAt (fun z : ℂ => χ' z.im * v z)
        (χ' z.im • fderiv ℝ v z + v z • (deriv χ' z.im • Complex.imCLM)) z :=
      ((hχ'.differentiable (by simp) z.im).hasDerivAt.comp_hasFDerivAt z
        Complex.imCLM.hasFDerivAt).mul (hv.differentiable (by simp) z).hasFDerivAt
    rw [hDer.fderiv]
    simp only [_root_.add_apply, _root_.smul_apply, Complex.imCLM_apply,
      Complex.I_im, smul_eq_mul, mul_one]
    by_cases hz : z ∈ D
    · have h1 : |v z * deriv χ' z.im| ≤ m / 2 := by
        rw [abs_mul]
        calc |v z| * |deriv χ' z.im| ≤ M * |z.im| * |deriv χ' z.im| :=
              mul_le_mul_of_nonneg_right (hvlip z) (abs_nonneg _)
          _ = M * |z.im * deriv χ' z.im| := by rw [abs_mul]; ring
          _ ≤ M * (m / (2 * M)) := mul_le_mul_of_nonneg_left (hχ'd _) hMpos.le
          _ = m / 2 := by field_simp
      rcases le_or_gt (min δ' ρ) |z.im| with hi | hi
      · rw [hχ'0 _ hi]
        linarith [(abs_le.1 h1).1]
      · have h2 : m < (fderiv ℝ H z Complex.I).im :=
          hband' z ⟨z, hz, rfl⟩ (hi.le.trans (min_le_left _ _))
        rw [hvd]
        obtain ⟨a0, a1⟩ := hχ'01 z.im
        have h3 : -1 + m ≤ χ' z.im * ((fderiv ℝ H z Complex.I).im - 1) := by
          rcases le_or_gt 1 (fderiv ℝ H z Complex.I).im with h0 | h0 <;> nlinarith
        linarith [(abs_le.1 h1).1]
    · simp [(hvC z hz).1, (hvC z hz).2]
  refine ⟨_, hQ.comp hP, fun x => ?_⟩
  filter_upwards [(Complex.continuous_im.abs.continuousAt).eventually
    (ge_mem_nhds (show |(x : ℂ).im| < min ρ' ρ by simpa using And.intro hρ' hρ))] with u hu
  simp only [comp_apply]
  have hP1 : |(P u).im| ≤ min ρ' ρ := by rwa [hPim]
  change P u + (χ' (P u).im * v (P u)) • Complex.I = F u
  rw [hχ'1 _ (hP1.trans (min_le_left _ _)), one_mul]
  have hF1 : F u = H (P u) := by simp [H, hlP u]
  apply Complex.ext <;>
    simp [v, hF1, hHre _ (hP1.trans (min_le_right _ _))]

/-- **Smale's theorem between two graphs**: a map with compact support in the region between the
graphs of two smooth functions over an interval is the end of an isotopy in this region. -/
theorem isotopicToIdIn_between {a : ℝ} (ha : 0 < a) {g T : ℝ → ℝ}
    (hg : ContDiffOn ℝ ∞ g (Ioo (-a) a)) (hT : ContDiffOn ℝ ∞ T (Ioo (-a) a))
    (hgT : ∀ x ∈ Ioo (-a) a, g x < T x) {C : Set ℂ} (hC : IsCompact C)
    (hCΩ : C ⊆ {z | z.re ∈ Ioo (-a) a ∧ g z.re < z.im ∧ z.im < T z.re})
    {F F' : ℂ → ℂ} (hF : ContDiff ℝ ∞ F) (hF' : ContDiff ℝ ∞ F') (hl : LeftInverse F' F)
    (hr : LeftInverse F F') (hfix : ∀ z ∉ C, F z = z) :
    IsotopicToIdIn {z | z.re ∈ Ioo (-a) a ∧ g z.re < z.im ∧ z.im < T z.re} F := by
  set Ω := {z : ℂ | z.re ∈ Ioo (-a) a ∧ g z.re < z.im ∧ z.im < T z.re}
  have hΩ : IsOpen Ω := by
    have hI : IsOpen (Complex.re ⁻¹' Ioo (-a) a) := isOpen_Ioo.preimage Complex.continuous_re
    have h1 : ContinuousOn (fun z : ℂ => (z.im - g z.re, T z.re - z.im))
        (Complex.re ⁻¹' Ioo (-a) a) :=
      (Complex.continuous_im.continuousOn.sub (hg.continuousOn.comp
        Complex.continuous_re.continuousOn fun z hz => hz)).prodMk
        ((hT.continuousOn.comp Complex.continuous_re.continuousOn fun z hz => hz).sub
          Complex.continuous_im.continuousOn)
    convert h1.isOpen_inter_preimage hI (isOpen_Ioi.prod isOpen_Ioi :
      IsOpen (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ))) using 1
    ext z
    simp [Ω, and_assoc]
  let X : ℂ → ℝ := fun w => 2 * a / Real.pi * Real.arctan w.re
  let e : ℂ → ℂ := fun w => (X w : ℂ) +
    ((g (X w) + (T (X w) - g (X w)) * (1 / 2 + Real.arctan w.im / Real.pi) : ℝ) : ℂ) * Complex.I
  let τ : ℂ → ℝ := fun z => (z.im - g z.re) / (T z.re - g z.re)
  let e' : ℂ → ℂ := fun z => (Real.tan (Real.pi * z.re / (2 * a)) : ℂ) +
    (Real.tan (Real.pi * (τ z - 1 / 2)) : ℂ) * Complex.I
  have hpi := Real.pi_pos
  have hX : ∀ w, X w ∈ Ioo (-a) a := fun w => by
    have h1 := Real.neg_pi_div_two_lt_arctan w.re
    have h2 := Real.arctan_lt_pi_div_two w.re
    simp only [X, mem_Ioo, div_mul_eq_mul_div, lt_div_iff₀ hpi, div_lt_iff₀ hpi]
    constructor <;> nlinarith
  have ht : ∀ t : ℝ, 0 < 1 / 2 + Real.arctan t / Real.pi ∧
      1 / 2 + Real.arctan t / Real.pi < 1 := fun t => by
    have h1 := Real.neg_pi_div_two_lt_arctan t
    have h2 := Real.arctan_lt_pi_div_two t
    constructor
    · have : -(1 / 2) < Real.arctan t / Real.pi := by rw [lt_div_iff₀ hpi]; linarith
      linarith
    · have : Real.arctan t / Real.pi < 1 / 2 := by rw [div_lt_iff₀ hpi]; linarith
      linarith
  have hee : ∀ w, (e w).re = X w ∧
      (e w).im = g (X w) + (T (X w) - g (X w)) * (1 / 2 + Real.arctan w.im / Real.pi) :=
    fun w => ⟨by simp [e], by simp [e]⟩
  have heΩ : ∀ w, e w ∈ Ω := fun w => by
    simp only [Ω, Set.mem_ofPred_eq, hee]
    have := hgT _ (hX w)
    exact ⟨hX w, by nlinarith [ht w.im], by nlinarith [ht w.im]⟩
  have htau : ∀ z ∈ Ω, τ z ∈ Ioo (0 : ℝ) 1 := fun z ⟨hz, h1, h2⟩ => by
    have := hgT _ hz
    refine ⟨div_pos (by linarith) (by linarith), ?_⟩
    simp only [τ]
    rw [div_lt_one (by linarith)]
    linarith
  have hre : ∀ z ∈ Ω, Real.pi * z.re / (2 * a) ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    fun z ⟨⟨h1, h2⟩, _, _⟩ => by
      constructor
      · rw [lt_div_iff₀ (by linarith)]; nlinarith
      · rw [div_lt_iff₀ (by linarith)]; nlinarith
  have him : ∀ z ∈ Ω, Real.pi * (τ z - 1 / 2) ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    fun z hz => by
      obtain ⟨h1, h2⟩ := htau z hz
      constructor <;> nlinarith
  have he'e : ∀ w, e' (e w) = w := fun w => by
    have := hgT _ (hX w)
    have h1 : Real.pi * X w / (2 * a) = Real.arctan w.re := by simp only [X]; field_simp
    have h2 : Real.pi * (τ (e w) - 1 / 2) = Real.arctan w.im := by
      simp only [τ, hee]
      field_simp [(sub_pos.2 this).ne']
      ring
    simp only [e', h2, (hee w).1, h1, Real.tan_arctan, Complex.re_add_im]
  have hee' : ∀ z ∈ Ω, e (e' z) = z := fun z hz => by
    have h1 : X (e' z) = z.re := by
      simp only [X, e']
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
      rw [Real.arctan_tan (hre z hz).1 (hre z hz).2]
      field_simp
    refine Complex.ext ?_ ?_
    · rw [(hee _).1, h1]
    · rw [(hee _).2, h1]
      simp only [e', Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
        Complex.ofReal_re, Complex.I_im, mul_one, mul_zero, zero_add, add_zero]
      rw [Real.arctan_tan (him z hz).1 (him z hz).2]
      have := hgT _ hz.1
      simp only [τ]
      field_simp [(sub_pos.2 this).ne']
      ring
  have hXs : ContDiff ℝ ∞ X :=
    contDiff_const.mul (Real.contDiff_arctan.comp Complex.reCLM.contDiff)
  have hes : ContDiff ℝ ∞ e := by
    have hgX : ContDiff ℝ ∞ fun w => g (X w) :=
      contDiffOn_univ.1 (hg.comp hXs.contDiffOn fun w _ => hX w)
    have hTX : ContDiff ℝ ∞ fun w => T (X w) :=
      contDiffOn_univ.1 (hT.comp hXs.contDiffOn fun w _ => hX w)
    exact (Complex.ofRealCLM.contDiff.comp hXs).add ((Complex.ofRealCLM.contDiff.comp
      (hgX.add ((hTX.sub hgX).mul (contDiff_const.add ((Real.contDiff_arctan.comp
        Complex.imCLM.contDiff).div_const _))))).mul contDiff_const)
  have hgre : ContDiffOn ℝ ∞ (fun z : ℂ => g z.re) Ω :=
    hg.comp Complex.reCLM.contDiff.contDiffOn fun z hz => hz.1
  have hTre : ContDiffOn ℝ ∞ (fun z : ℂ => T z.re) Ω :=
    hT.comp Complex.reCLM.contDiff.contDiffOn fun z hz => hz.1
  have he's : ContDiffOn ℝ ∞ e' Ω := by
    have htan : ContDiffOn ℝ ∞ Real.tan (Ioo (-(Real.pi / 2)) (Real.pi / 2)) := fun t ht =>
      (Real.contDiffAt_tan.2 (Real.cos_pos_of_mem_Ioo ht).ne').contDiffWithinAt
    have hτ : ContDiffOn ℝ ∞ τ Ω := (Complex.imCLM.contDiff.contDiffOn.sub hgre).div
      (hTre.sub hgre) fun z hz => (sub_pos.2 (hgT _ hz.1)).ne'
    exact (Complex.ofRealCLM.contDiff.comp_contDiffOn (htan.comp
      ((contDiff_const.mul Complex.reCLM.contDiff).div_const _).contDiffOn
        fun z hz => hre z hz)).add
      ((Complex.ofRealCLM.contDiff.comp_contDiffOn (htan.comp
        (contDiffOn_const.mul (hτ.sub
        contDiffOn_const)) fun z hz => him z hz)).mul
        contDiffOn_const)
  have hF'fix : ∀ z ∉ C, F' z = z := fun z hz => by
    conv_lhs => rw [← hfix z hz]
    exact hl z
  have hFΩ : ∀ z ∈ Ω, F z ∈ Ω := fun z hz => by
    by_contra hne
    have hnC : F z ∉ C := fun h => hne (hCΩ h)
    have h1 := hF'fix _ hnC
    rw [hl z] at h1
    exact hne (h1 ▸ hz)
  have hF'Ω : ∀ z ∈ Ω, F' z ∈ Ω := fun z hz => by
    by_contra hne
    have h1 := hfix _ fun h => hne (hCΩ h)
    rw [hr z] at h1
    exact hne (h1 ▸ hz)
  let f : ℂ → ℂ := e' ∘ F ∘ e
  let fi : ℂ → ℂ := e' ∘ F' ∘ e
  have hfs : ContDiff ℝ ∞ f :=
    contDiffOn_univ.1 (he's.comp (hF.comp hes).contDiffOn fun w _ => hFΩ _ (heΩ w))
  have hfis : ContDiff ℝ ∞ fi :=
    contDiffOn_univ.1 (he's.comp (hF'.comp hes).contDiffOn fun w _ => hF'Ω _ (heΩ w))
  have hlf : LeftInverse fi f := fun w => by
    simp only [f, fi, comp_apply, hee' _ (hFΩ _ (heΩ w)), hl (e w), he'e]
  have hC' : IsCompact (e' '' C) := hC.image_of_continuousOn (he's.continuousOn.mono hCΩ)
  have hff : ∀ w ∉ e' '' C, f w = w := fun w hw => by
    have : e w ∉ C := fun h => hw ⟨_, h, he'e w⟩
    simp [f, hfix _ this, he'e]
  obtain ⟨G, Gi, hG, hGi, hlG, hrG, hG0, hG1, L, hL, hGL⟩ :=
    PlaneSmale.exists_isotopy_to_compactlySupported hfs hfis hlf hC' hff
  have hGiL : ∀ t, ∀ w ∉ L, Gi t w = w := fun t w hw => by
    conv_lhs => rw [← hGL t w hw]
    exact hlG t w
  have hmk : ∀ {H : ℝ → ℂ → ℂ}, ContDiff ℝ ∞ (fun p : ℝ × ℂ => H p.1 p.2) →
      (∀ t, ∀ w ∉ L, H t w = w) → ∃ K : ℝ × ℂ → ℂ, ContDiff ℝ ∞ K ∧
        (∀ s z, z ∈ Ω → K (s, z) = e (H s (e' z))) ∧
        (∀ s z, z ∉ Ω → K (s, z) = z) ∧ ∀ s z, z ∉ e '' L → K (s, z) = z := by
    intro H hH hHL
    classical
    let K : ℝ × ℂ → ℂ := fun p => if p.2 ∈ Ω then e (H p.1 (e' p.2)) else p.2
    have hin : ∀ s z, z ∈ Ω → K (s, z) = e (H s (e' z)) := fun s z hz => if_pos hz
    have hout : ∀ s z, z ∉ e '' L → K (s, z) = z := fun s z hz => by
      by_cases hzΩ : z ∈ Ω
      · rw [hin s z hzΩ, hHL s _ fun h => hz ⟨_, h, hee' z hzΩ⟩, hee' z hzΩ]
      · exact if_neg hzΩ
    refine ⟨K, contDiff_iff_contDiffAt.2 fun ⟨s, z⟩ => ?_, hin, fun s z hz => if_neg hz, hout⟩
    by_cases hz : z ∈ e '' L
    · obtain ⟨w, -, rfl⟩ := hz
      have hopen : IsOpen ((univ : Set ℝ) ×ˢ Ω) := isOpen_univ.prod hΩ
      have hon : ContDiffOn ℝ ∞ K ((univ : Set ℝ) ×ˢ Ω) :=
        (hes.comp_contDiffOn (hH.comp_contDiffOn (contDiff_fst.contDiffOn.prodMk
          (he's.comp contDiff_snd.contDiffOn fun p hp => hp.2)))).congr fun p hp => hin p.1 p.2 hp.2
      exact hon.contDiffAt (hopen.mem_nhds ⟨trivial, heΩ w⟩)
    · refine contDiffAt_snd.congr_of_eventuallyEq ?_
      filter_upwards [((isOpen_univ (X := ℝ)).prod (hL.image hes.continuous).isClosed.isOpen_compl)
        |>.mem_nhds ⟨trivial, hz⟩] with p hp using hout p.1 p.2 hp.2
  obtain ⟨K, hK, hKin, hKout, hKL⟩ := hmk hG hGL
  obtain ⟨K', hK', hK'in, hK'out, -⟩ := hmk hGi hGiL
  refine ⟨K, K', hK, hK', fun s z => ?_, fun z => ?_, fun z => ?_, e '' L,
    hL.image hes.continuous, image_subset_iff.2 fun w _ => heΩ w, hKL⟩
  · by_cases hz : z ∈ Ω
    · rw [hKin s z hz, hK'in s z hz, hK'in s _ (heΩ _), hKin s _ (heΩ _), he'e, he'e, hlG, hrG,
        hee' z hz]
      exact ⟨rfl, rfl⟩
    · rw [hKout s z hz, hK'out s z hz, hKout s z hz]
      exact ⟨rfl, rfl⟩
  · by_cases hz : z ∈ Ω
    · rw [hKin 0 z hz, hG0, hee' z hz]
    · exact hKout 0 z hz
  · by_cases hz : z ∈ Ω
    · rw [hKin 1 z hz, hG1]
      simp only [f, comp_apply, hee' z hz, hee' _ (hFΩ z hz)]
    · rw [hKout 1 z hz, hfix z fun h => hz (hCΩ h)]

/-- An open part of the unit disc which contains a ring at the unit circle, is stable under
conjugation, and whose part above the real axis is closed under moving upwards inside the disc. -/
structure IsAxialRegion (U : Set ℂ) : Prop where
  /-- The region is open. -/
  isOpen : IsOpen U
  /-- The region lies in the disc. -/
  subset_ball : U ⊆ ball 0 1
  /-- The region contains a ring at the unit circle. -/
  ring : ∃ ρ < 1, ∀ z : ℂ, ρ < ‖z‖ → ‖z‖ < 1 → z ∈ U
  /-- The region is stable under conjugation. -/
  conj_mem : ∀ z ∈ U, conj z ∈ U
  /-- The upper part is closed under moving upwards inside the disc. -/
  upward : ∀ z ∈ U, ∀ w : ℂ, 0 ≤ z.im → w.re = z.re → z.im ≤ w.im → ‖w‖ < 1 → w ∈ U

/-- The part above the axis of a compactly supported map which is the identity near the axis is
the end of an isotopy inside an axial region. -/
theorem IsAxialRegion.isotopicToIdIn_upper {U C : Set ℂ} (hU : IsAxialRegion U) (hC : IsCompact C)
    (hCU : C ⊆ U) (hpos : ∀ z ∈ C, 0 < z.im) {F F' : ℂ → ℂ} (hF : ContDiff ℝ ∞ F)
    (hF' : ContDiff ℝ ∞ F') (hl : LeftInverse F' F) (hr : LeftInverse F F')
    (hfix : ∀ z ∉ C, F z = z) : IsotopicToIdIn U F := by
  obtain ⟨ρ, hρ1, hring⟩ := hU.ring
  obtain ⟨a₀, ha₀1, hCa₀⟩ := exists_lt_subset_ball hC.isClosed (hCU.trans hU.subset_ball)
  set a := max a₀ (1 / 2)
  have ha0 : 0 < a := by positivity
  have ha1 : a < 1 := max_lt ha₀1 (by norm_num)
  let t : ℝ → Set ℝ := fun x => {y | (|x| ≤ a → 0 < y ∧ (⟨x, y⟩ : ℂ) ∈ U) ∧
    ∀ c ∈ C, c.re = x → y < c.im}
  have hball : ∀ (x y : ℝ), (⟨x, y⟩ : ℂ) ∈ ball (0 : ℂ) 1 ↔ x ^ 2 + y ^ 2 < 1 := fun x y => by
    rw [mem_ball_zero_iff, ← sq_lt_one_iff₀ (norm_nonneg _), Complex.sq_norm, Complex.normSq_mk]
    ring_nf
  have hconv : ∀ x, Convex ℝ (t x) := fun x => convex_iff_ordConnected.2 ⟨fun y hy z hz w hw => by
    refine ⟨fun hx => ⟨(hy.1 hx).1.trans_le hw.1, ?_⟩,
      fun c hc hcx => hw.2.trans_lt (hz.2 c hc hcx)⟩
    refine hU.upward _ (hy.1 hx).2 _ (hy.1 hx).1.le rfl hw.1 ?_
    have h1 := (hball x z).1 (hU.subset_ball (hz.1 hx).2)
    exact mem_ball_zero_iff.1 ((hball x w).2 (by nlinarith [(hy.1 hx).1, hw.1, hw.2]))⟩
  have hmk : Continuous fun p : ℝ × ℝ => (⟨p.1, p.2⟩ : ℂ) :=
    Complex.equivRealProdCLM.symm.continuous
  have hloc : ∀ x : ℝ, ∃ y, ∀ᶠ x' in 𝓝 x, y ∈ t x' := fun x => by
    by_cases hx : a < |x|
    · refine ⟨-1, ?_⟩
      filter_upwards [continuous_abs.continuousAt.eventually (lt_mem_nhds hx)] with x' hx'
      exact ⟨fun h => absurd hx' (not_lt.2 h), fun c hc _ => by linarith [hpos c hc]⟩
    rw [not_lt] at hx
    -- a point of the fibre below the support
    obtain ⟨y, hy, hyU, hyC⟩ : ∃ y : ℝ, 0 < y ∧ (⟨x, y⟩ : ℂ) ∈ U ∧
        ∀ c ∈ C, c.re = x → y < c.im := by
      rcases (C ∩ {c | c.re = x}).eq_empty_or_nonempty with he | he
      · have h2 : 0 < 1 - x ^ 2 := by nlinarith [abs_nonneg x, sq_abs x]
        have h3 : max ρ 0 ^ 2 < 1 := by nlinarith [max_lt hρ1 zero_lt_one, le_max_right ρ 0]
        obtain ⟨y, hy₁, hy₂⟩ :=
          exists_between (Real.sqrt_lt_sqrt (le_max_right (max ρ 0 ^ 2 - x ^ 2) 0)
          (max_lt (by linarith) h2))
        have hy : 0 < y := (Real.sqrt_nonneg _).trans_lt hy₁
        have h4 := (Real.sqrt_lt' hy).1 hy₁
        have h5 := (Real.lt_sqrt hy.le).1 hy₂
        have h6 : ‖(⟨x, y⟩ : ℂ)‖ ^ 2 = x ^ 2 + y ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_mk]; ring
        have h7 := norm_nonneg (⟨x, y⟩ : ℂ)
        refine ⟨y, hy, hring _ ?_ (by nlinarith), fun c hc hcx => ?_⟩
        · nlinarith [le_max_left (max ρ 0 ^ 2 - x ^ 2) 0, le_max_left ρ 0, le_max_right ρ 0]
        · exact (eq_empty_iff_forall_notMem.1 he c ⟨hc, hcx⟩).elim
      · obtain ⟨c, hc, hmin⟩ := (hC.inter_right (isClosed_eq Complex.continuous_re
          continuous_const)).exists_isMinOn he Complex.continuous_im.continuousOn
        have hcU : (⟨x, c.im⟩ : ℂ) ∈ U := by
          rw [show (⟨x, c.im⟩ : ℂ) = c from Complex.ext hc.2.symm rfl]
          exact hCU hc.1
        have hev : ∀ᶠ y in 𝓝 c.im, (⟨x, y⟩ : ℂ) ∈ U ∧ 0 < y :=
          ((hmk.comp (continuous_const.prodMk continuous_id)).continuousAt.eventually
            (hU.isOpen.mem_nhds hcU)).and (lt_mem_nhds (hpos c hc.1))
        obtain ⟨y, ⟨hy1, hy2⟩, hy3⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
          (self_mem_nhdsWithin (s := Iio c.im))).exists
        exact ⟨y, hy2, hy1, fun d hd hdx => hy3.trans_le (isMinOn_iff.1 hmin d ⟨hd, hdx⟩)⟩
    refine ⟨y, ?_⟩
    have h1 : ∀ᶠ x' in 𝓝 x, (⟨x', y⟩ : ℂ) ∈ U :=
      (hmk.comp (continuous_id.prodMk continuous_const)).continuousAt.eventually
        (hU.isOpen.mem_nhds hyU)
    have h2 : ∀ᶠ x' in 𝓝 x, x' ∉ Complex.re '' (C ∩ {c | c.im ≤ y}) :=
      ((hC.inter_right (isClosed_le Complex.continuous_im continuous_const)).image
        Complex.continuous_re).isClosed.isOpen_compl.mem_nhds fun ⟨c, ⟨hc, hcy⟩, hcx⟩ =>
          not_lt.2 hcy (hyC c hc hcx)
    filter_upwards [h1, h2] with x' hx' hx''
    exact ⟨fun _ => ⟨hy, hx'⟩, fun c hc hcx => not_le.1 fun h => hx'' ⟨c, ⟨hc, h⟩, hcx⟩⟩
  obtain ⟨g, hg⟩ :=
    exists_contMDiffMap_forall_mem_convex_of_local_const 𝓘(ℝ, ℝ) (n := (⊤ : ℕ∞)) hconv hloc
  have hgs : ContDiff ℝ ∞ (g : ℝ → ℝ) := contMDiff_iff_contDiff.1 g.contMDiff
  -- the upper graph: a circle inside the disc above the lower one
  let q : ℝ → ℝ := fun x => x ^ 2 + g x ^ 2
  have hqc : Continuous q := (continuous_pow 2).add (hgs.continuous.pow 2)
  have hq : ∀ x ∈ Icc (-a) a, q x < 1 := fun x hx =>
    (hball x (g x)).1 (hU.subset_ball ((hg x).1 (abs_le.2 hx)).2)
  obtain ⟨x₀, hx₀, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.2 (by linarith : -a ≤ a)) hqc.continuousOn
  obtain ⟨b, hb, hb1⟩ := exists_between
    (max_lt (hq x₀ hx₀) (show a ^ 2 < 1 by nlinarith) : max (q x₀) (a ^ 2) < 1)
  have hqb : ∀ x ∈ Icc (-a) a, q x < b := fun x hx =>
    (isMaxOn_iff.1 hmax x hx).trans_lt ((le_max_left _ _).trans_lt hb)
  have hsq : ∀ x ∈ Ioo (-a) a, 0 < b - x ^ 2 := fun x hx => by
    nlinarith [hx.1, hx.2, (le_max_right (q x₀) (a ^ 2)).trans_lt hb]
  have hs : ContDiffOn ℝ ∞ (fun x => Real.sqrt (b - x ^ 2)) (Ioo (-a) a) := fun x hx =>
    ((contDiffAt_const.sub (contDiffAt_id.pow 2)).sqrt (hsq x hx).ne').contDiffWithinAt
  refine (isotopicToIdIn_between ha0 hgs.contDiffOn hs (fun x hx => ?_) hC (fun z hz => ?_)
    hF hF' hl hr hfix).mono fun z hz => ?_
  · have h0 := ((hg x).1 (abs_le.2 (Ioo_subset_Icc_self hx))).1
    refine (Real.lt_sqrt h0.le).2 ?_
    have := hqb x (Ioo_subset_Icc_self hx)
    simp only [q] at this
    linarith
  · have h1 := (mem_ball_zero_iff.1 (hCa₀ hz)).trans_le (le_max_left a₀ (1 / 2))
    have h2 := (Complex.abs_re_le_norm z).trans_lt h1
    refine ⟨abs_lt.1 h2, (hg z.re).2 z hz rfl, (Real.lt_sqrt (hpos z hz).le).2 ?_⟩
    nlinarith [Complex.sq_norm z, Complex.normSq_apply z, norm_nonneg z,
      (le_max_right (q x₀) (a ^ 2)).trans_lt hb]
  · obtain ⟨hx, h1, h2⟩ := hz
    obtain ⟨h0, hgU⟩ := (hg z.re).1 (abs_le.2 (Ioo_subset_Icc_self hx))
    refine hU.upward _ hgU z h0.le rfl h1.le ?_
    have h3 := (Real.lt_sqrt (h0.trans h1).le).1 h2
    nlinarith [Complex.sq_norm z, Complex.normSq_apply z, norm_nonneg z]

/-- **Rigidity of axial regions**: a map with compact support in an axial region which carries
the real axis into itself is the end of an isotopy inside the region. -/
theorem IsAxialRegion.isotopicToIdIn {U C : Set ℂ} (hU : IsAxialRegion U) (hC : IsCompact C)
    (hCU : C ⊆ U) {F F' : ℂ → ℂ} (hF : ContDiff ℝ ∞ F) (hF' : ContDiff ℝ ∞ F')
    (hl : LeftInverse F' F) (hr : LeftInverse F F') (hfix : ∀ z ∉ C, F z = z)
    (hreal : ∀ x : ℝ, (F x).im = 0) : IsotopicToIdIn U F := by
  obtain ⟨G₁, hG₁, hG₁x⟩ := exists_isotopy_axis hU.isOpen hC hCU hF hF' hl hfix hreal
  obtain ⟨G₁', hG₁', hs₁, hs₁', hl₁, hr₁⟩ := hG₁.exists_inverse
  obtain ⟨C₁, hC₁, hC₁U, hfix₁⟩ := hG₁'.exists_support
  have h₁s : ContDiff ℝ ∞ (G₁' ∘ F) := hs₁'.comp hF
  obtain ⟨G₂, hG₂, hG₂x⟩ := exists_isotopy_nearAxis (hC.union hC₁)
    (union_subset hCU hC₁U) h₁s (hF'.comp hs₁) (fun z => by simp [hr₁ _, hl _])
    (fun z hz => by
      rw [mem_union, not_or] at hz
      simp [hfix z hz.1, hfix₁ z hz.2])
    (fun x => by simp [← hG₁x, hl₁ _])
  obtain ⟨G₂', hG₂', hs₂, hs₂', hl₂, hr₂⟩ := hG₂.exists_inverse
  obtain ⟨C₂, hC₂, hC₂U, hfix₂⟩ := hG₂'.exists_support
  set H : ℂ → ℂ := G₂' ∘ (G₁' ∘ F)
  set H' : ℂ → ℂ := F' ∘ G₁ ∘ G₂
  have hlH : LeftInverse H' H := fun z => by simp [H, H', hr₂ _, hr₁ _, hl _]
  have hrH : LeftInverse H H' := fun z => by simp [H, H', hr _, hl₁ _, hl₂ _]
  set D := C ∪ C₁ ∪ C₂
  have hD : IsCompact D := (hC.union hC₁).union hC₂
  have hDU : D ⊆ U := union_subset (union_subset hCU hC₁U) hC₂U
  have hHfix : ∀ z ∉ D, H z = z := fun z hz => by
    simp only [D, mem_union, not_or] at hz
    simp [H, hfix z hz.1.1, hfix₁ z hz.1.2, hfix₂ z hz.2]
  have hHnear : ∀ x : ℝ, ∀ᶠ z in 𝓝 (x : ℂ), H z = z := fun x => by
    filter_upwards [hG₂x x] with z hz
    change G₂' ((G₁' ∘ F) z) = z
    rw [← hz, hl₂]
  obtain ⟨δ, hδ, hband⟩ := exists_band_forall hD hHnear
  have hHband : ∀ z : ℂ, |z.im| ≤ δ → H z = z := fun z hz => by
    by_cases h : z ∈ D
    · exact hband z h hz
    · exact hHfix z h
  suffices hH : IsotopicToIdIn U H by
    have e : F = G₁ ∘ (G₂ ∘ H) := funext fun z => by simp [H, hr₂ _, hr₁ _]
    exact e ▸ hG₁.comp (hG₂.comp hH)
  have hHc : Continuous H := hs₂'.continuous.comp (hs₁'.continuous.comp hF.continuous)
  have hHs : ContDiff ℝ ∞ H := hs₂'.comp h₁s
  have hH's : ContDiff ℝ ∞ H' := hF'.comp (hs₁.comp hs₂)
  -- the map keeps each side of the axis
  have hside : ∀ z : ℂ, 0 < z.im ↔ 0 < (H z).im := by
    obtain ⟨R, hR⟩ := hD.isBounded.subset_closedBall 0
    have hp : ∀ z : ℂ, 0 < z.im → 0 < (H z).im := fun z hz => by
      by_contra hle
      have hcont : Continuous fun t : ℝ => (H (z + t • Complex.I)).im := by fun_prop
      have hfar : (H (z + (|R| + 1 : ℝ) • Complex.I)).im = z.im + (|R| + 1) := by
        rw [hHfix]
        · simp
        · intro h
          have := mem_closedBall_zero_iff.1 (hR h)
          have := (Complex.abs_im_le_norm _).trans this
          simp at this
          linarith [le_abs_self R, (abs_le.1 this).2]
      obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc (by positivity : (0 : ℝ) ≤ |R| + 1)
        hcont.continuousOn (show (0 : ℝ) ∈ Icc _ _ from
          ⟨by simpa using not_lt.1 hle, by rw [hfar]; positivity⟩)
      have h0 : H (z + s • Complex.I) = z + s • Complex.I := by
        have h1 : H (H (z + s • Complex.I)) = H (z + s • Complex.I) :=
          hHband _ (by simp only at hs0; rw [hs0, abs_zero]; exact hδ.le)
        exact hlH.injective h1
      simp only [h0] at hs0
      simp at hs0
      linarith [hs.1]
    have hn : ∀ z : ℂ, z.im < 0 → (H z).im < 0 := fun z hz => by
      by_contra hle
      have hcont : Continuous fun t : ℝ => (H (z - t • Complex.I)).im := by fun_prop
      have hfar : (H (z - (|R| + 1 : ℝ) • Complex.I)).im = z.im - (|R| + 1) := by
        rw [hHfix]
        · simp
        · intro h
          have := mem_closedBall_zero_iff.1 (hR h)
          have := (Complex.abs_im_le_norm _).trans this
          simp at this
          linarith [le_abs_self R, (abs_le.1 this).1]
      obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc' (by positivity : (0 : ℝ) ≤ |R| + 1)
        hcont.continuousOn (show (0 : ℝ) ∈ Icc _ _ from
          ⟨by rw [hfar]; linarith [abs_nonneg R], by simpa using not_lt.1 hle⟩)
      have h0 : H (z - s • Complex.I) = z - s • Complex.I := by
        have h1 : H (H (z - s • Complex.I)) = H (z - s • Complex.I) :=
          hHband _ (by simp only at hs0; rw [hs0, abs_zero]; exact hδ.le)
        exact hlH.injective h1
      simp only [h0] at hs0
      simp at hs0
      linarith [hs.1]
    intro z
    refine ⟨hp z, fun h => not_le.1 fun hle => ?_⟩
    rcases hle.lt_or_eq with hlt | heq
    · exact lt_asymm h (hn z hlt)
    · rw [hHband z (by rw [heq, abs_zero]; exact hδ.le), heq] at h
      exact lt_irrefl _ h
  -- the two sides
  classical
  have hsplit : ∀ {K : ℂ → ℂ}, ContDiff ℝ ∞ K → (∀ z, |z.im| ≤ δ → K z = z) →
      ContDiff ℝ ∞ (fun z : ℂ => if 0 < z.im then K z else z) ∧
        ContDiff ℝ ∞ (fun z : ℂ => if 0 < z.im then z else K z) := fun {K} hK hKb => by
    refine ⟨contDiff_iff_contDiffAt.2 fun z => ?_, contDiff_iff_contDiffAt.2 fun z => ?_⟩
    · rcases lt_or_ge 0 z.im with hz | hz
      · refine hK.contDiffAt.congr_of_eventuallyEq ?_
        filter_upwards [Complex.continuous_im.continuousAt.eventually (lt_mem_nhds hz)] with u hu
        exact if_pos hu
      · refine contDiffAt_id.congr_of_eventuallyEq ?_
        filter_upwards [Complex.continuous_im.continuousAt.eventually
          (gt_mem_nhds (hz.trans_lt hδ))] with u hu
        split_ifs with h
        · exact hKb u (abs_le.2 ⟨by linarith, hu.le⟩)
        · rfl
    · rcases lt_or_ge z.im 0 with hz | hz
      · refine hK.contDiffAt.congr_of_eventuallyEq ?_
        filter_upwards [Complex.continuous_im.continuousAt.eventually (gt_mem_nhds hz)] with u hu
        exact if_neg hu.le.not_gt
      · refine contDiffAt_id.congr_of_eventuallyEq ?_
        filter_upwards [Complex.continuous_im.continuousAt.eventually
          (lt_mem_nhds ((neg_lt_zero.2 hδ).trans_le hz))] with u hu
        split_ifs with h
        · rfl
        · exact hKb u (abs_le.2 ⟨hu.le, (not_lt.1 h).trans hδ.le⟩)
  have hH'band : ∀ z, |z.im| ≤ δ → H' z = z := fun z hz => by
    conv_lhs => rw [← hHband z hz]
    exact hlH z
  have hside' : ∀ z : ℂ, 0 < z.im ↔ 0 < (H' z).im := fun z => by
    conv_lhs => rw [← hrH z]
    exact (hside (H' z)).symm
  let A : ℂ → ℂ := fun z => if 0 < z.im then H z else z
  let B : ℂ → ℂ := fun z => if 0 < z.im then z else H z
  let A' : ℂ → ℂ := fun z => if 0 < z.im then H' z else z
  let B' : ℂ → ℂ := fun z => if 0 < z.im then z else H' z
  have hA : IsotopicToIdIn U A := by
    refine hU.isotopicToIdIn_upper (C := D ∩ {z | δ ≤ z.im})
      (hD.inter_right (isClosed_le continuous_const Complex.continuous_im))
      (inter_subset_left.trans hDU) (fun z hz => hδ.trans_le hz.2) (F' := A') (hsplit hHs hHband).1
      (hsplit hH's hH'band).1 (fun z => ?_) (fun z => ?_) fun z hz => ?_
    · by_cases h : 0 < z.im
      · simp only [A, A', if_pos h, if_pos ((hside z).1 h), hlH z]
      · simp only [A, A', if_neg h]
    · by_cases h : 0 < z.im
      · simp only [A, A', if_pos h, if_pos ((hside' z).1 h), hrH z]
      · simp only [A, A', if_neg h]
    · by_cases h : 0 < z.im
      · simp only [A, if_pos h]
        by_cases hzD : z ∈ D
        · exact hHband z (abs_le.2 ⟨by linarith, (not_le.1 fun hh => hz ⟨hzD, hh⟩).le⟩)
        · exact hHfix z hzD
      · simp only [A, if_neg h]
  have hB : IsotopicToIdIn U B := by
    have hUc : conj '' U = U := by
      refine Subset.antisymm (image_subset_iff.2 hU.conj_mem) fun z hz => ?_
      exact ⟨conj z, hU.conj_mem z hz, Complex.conj_conj z⟩
    let E : Set ℂ := conj '' (D ∩ {z | z.im ≤ -δ})
    have hcs : ContDiff ℝ ∞ (fun z : ℂ => conj z) := Complex.conjCLE.contDiff
    have h := hU.isotopicToIdIn_upper (C := E)
      ((hD.inter_right (isClosed_le Complex.continuous_im continuous_const)).image
        Complex.continuous_conj)
      (hUc ▸ image_mono (inter_subset_left.trans hDU))
      (fun z hz => by
        obtain ⟨u, ⟨-, hu⟩, rfl⟩ := hz
        simp only [Set.mem_ofPred_eq] at hu
        simpa using hu.trans_lt (neg_lt_zero.2 hδ))
      (F := fun z => conj (B (conj z))) (F' := fun z => conj (B' (conj z)))
      (hcs.comp ((hsplit hHs hHband).2.comp hcs)) (hcs.comp ((hsplit hH's hH'band).2.comp hcs))
      (fun z => ?_) (fun z => ?_) fun z hz => ?_
    · have := h.reflect
      rw [hUc] at this
      simpa using this
    · simp only [Complex.conj_conj]
      by_cases h : 0 < (conj z).im
      · simp only [B, B', if_pos h, Complex.conj_conj]
      · simp only [B, B', if_neg h, if_neg (fun hh => h ((hside _).2 hh)), hlH _, Complex.conj_conj]
    · simp only [Complex.conj_conj]
      by_cases h : 0 < (conj z).im
      · simp only [B, B', if_pos h, Complex.conj_conj]
      · simp only [B, B', if_neg h, if_neg (fun hh => h ((hside' _).2 hh)), hrH _,
          Complex.conj_conj]
    · by_cases h : 0 < (conj z).im
      · simp only [B, if_pos h, Complex.conj_conj]
      · simp only [B, if_neg h]
        have : H (conj z) = conj z := by
          by_cases hzD : conj z ∈ D
          · refine hHband _ (abs_le.2 ⟨?_, (not_lt.1 h).trans hδ.le⟩)
            exact (not_le.1 fun hh => hz ⟨conj z, ⟨hzD, hh⟩, Complex.conj_conj z⟩).le
          · exact hHfix _ hzD
        rw [this, Complex.conj_conj]
  have e : H = A ∘ B := funext fun z => by
    by_cases h : 0 < z.im
    · simp only [A, B, comp_apply, if_pos h]
    · simp only [A, B, comp_apply, if_neg h, if_neg fun hh => h ((hside z).2 hh)]
  exact e ▸ hA.comp hB

end BordismPresentation
