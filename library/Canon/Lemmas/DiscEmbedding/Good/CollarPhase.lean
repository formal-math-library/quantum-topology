import Canon.Lemmas.DiscEmbedding.Grope.DualToriStage
import Canon.Lemmas.DiscEmbedding.Grope.Slide.Assembly
import Canon.Lemmas.DiscEmbedding.Plumbing.Thin
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Turning the fibres of framed tori

The fibre of a framed torus may be turned by any smooth periodic phase without changing the torus;
if the phase is `1` at the puncture the tubing keeps its form.  So the collar directions of the
discs leaving the two circles of a torus may be given any winding.  Two phases of one degree differ
by a turn supported as near the circle as wished, which carries one collar to the other.

## Main results

* `DiscEmbedding.IsTube.phase`: a tube with turned fibres is a tube.
* `DiscEmbedding.windingPhase`: phases with given windings, `1` near the lattice.
* `DiscEmbedding.IsTube.exists_diffeomorph_move`: periodic supported moves of a tube.
* `DiscEmbedding.PlumbedDiscs.exists_collarRephase`: a collar is rephased near its rim.
* `DiscEmbedding.PlumbedDiscs.rephase`: plumbed discs with turned fibres.
-/

open Set Metric Function Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace DiscEmbedding

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]

/-- The turn of the fibres by a nonvanishing phase has bijective differential. -/
theorem bijective_fderiv_turn {e : ℂ → ℂ} (he : ContDiff ℝ ∞ e) {p : ℂ × ℂ} (h0 : e p.1 ≠ 0) :
    Bijective (fderiv ℝ (fun p : ℂ × ℂ => (p.1, e p.1 * p.2)) p) := by
  have hd : HasFDerivAt (fun p : ℂ × ℂ => (p.1, e p.1 * p.2)) ((ContinuousLinearMap.fst ℝ ℂ ℂ).prod
      (e p.1 • ContinuousLinearMap.snd ℝ ℂ ℂ +
        p.2 • (fderiv ℝ e p.1).comp (ContinuousLinearMap.fst ℝ ℂ ℂ))) p :=
    hasFDerivAt_fst.prodMk
      (((he.differentiable (by simp) p.1).hasFDerivAt.comp p hasFDerivAt_fst).mul hasFDerivAt_snd)
  rw [hd.fderiv]
  set L := (ContinuousLinearMap.fst ℝ ℂ ℂ).prod (e p.1 • ContinuousLinearMap.snd ℝ ℂ ℂ +
    p.2 • (fderiv ℝ e p.1).comp (ContinuousLinearMap.fst ℝ ℂ ℂ))
  have hL : ∀ a, L a = (a.1, e p.1 * a.2 + p.2 * fderiv ℝ e p.1 a.1) := fun a => rfl
  refine ⟨(injective_iff_map_eq_zero _).2 fun a ha => ?_, fun b => ?_⟩
  · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 ((hL a).symm.trans ha)
    replace h1 : a.1 = 0 := h1
    replace h2 : e p.1 * a.2 + p.2 * fderiv ℝ e p.1 a.1 = 0 := h2
    rw [h1, map_zero, mul_zero, add_zero] at h2
    exact Prod.ext h1 ((mul_eq_zero.1 h2).resolve_left h0)
  · refine ⟨(b.1, (e p.1)⁻¹ * (b.2 - p.2 * fderiv ℝ e p.1 b.1)), ?_⟩
    refine (hL _).trans (Prod.ext rfl ?_)
    dsimp only
    rw [mul_inv_cancel_left₀ h0, sub_add_cancel]

/-- A tube whose fibres are multiplied by a smooth periodic nonvanishing phase is a tube. -/
theorem IsTube.phase {Λ : AddSubgroup ℂ} {R : ℂ × ℂ → M} (h : IsTube J Λ R) {e : ℂ → ℂ}
    (he : ContDiff ℝ ∞ e) (h0 : ∀ z, e z ≠ 0) (hper : ∀ z, ∀ l ∈ Λ, e (z + l) = e z) :
    IsTube J Λ fun p => R (p.1, e p.1 * p.2) := by
  set F : ℂ × ℂ → ℂ × ℂ := fun p => (p.1, e p.1 * p.2)
  have hF : ContDiff ℝ ∞ F := contDiff_fst.prodMk ((he.comp contDiff_fst).mul contDiff_snd)
  refine ⟨h.contMDiff.comp hF.contMDiff, fun p => ?_, fun p => h.mem_interior _, fun p q => ?_⟩
  · show Bijective (mfderiv 𝓘(ℝ, ℂ × ℂ) J (R ∘ F) p)
    rw [mfderiv_comp p ((h.contMDiff (F p)).mdifferentiableAt (by simp))
      (hF.contMDiff.mdifferentiableAt (by simp)), mfderiv_eq_fderiv]
    exact (h.bijective_mfderiv _).comp (bijective_fderiv_turn he (h0 p.1))
  · rw [h.eq_iff]
    constructor <;> rintro ⟨h1, h2⟩
    · have hz : e q.1 = e p.1 := by simpa using hper p.1 _ h2
      exact ⟨mul_left_cancel₀ (h0 p.1) (by simpa [hz] using h1), h2⟩
    · have hz : e q.1 = e p.1 := by simpa using hper p.1 _ h2
      exact ⟨by simp [hz, h1], h2⟩

/-- The angle of one coordinate in turns: it increases by one across each band between a
quarter and three eighths of a period. -/
def bandAngle (t : ℝ) : ℝ := ⌊t⌋ + Real.smoothTransition (8 * Int.fract t - 2)

/-- The angle grows by `n` over `n` periods. -/
theorem bandAngle_add_int (t : ℝ) (n : ℤ) : bandAngle (t + n) = bandAngle t + n := by
  simp only [bandAngle, Int.floor_add_intCast, Int.fract_add_intCast, Int.cast_add]
  ring

/-- The angle is smooth. -/
theorem contDiff_bandAngle : ContDiff ℝ ∞ bandAngle := by
  refine contDiff_iff_contDiffAt.2 fun t => ?_
  rcases lt_or_eq_of_le (Int.floor_le t) with h | h
  · have hsm : ContDiff ℝ ∞ fun s : ℝ =>
        (⌊t⌋ : ℝ) + Real.smoothTransition (8 * (s - ⌊t⌋) - 2) := contDiff_const.add
      (Real.smoothTransition.contDiff.comp
        ((contDiff_const.mul (contDiff_id.sub contDiff_const)).sub contDiff_const))
    refine hsm.contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds h (Int.lt_floor_add_one t)] with s hs
    simp [bandAngle, Int.fract, Int.floor_eq_iff.2 ⟨hs.1.le, hs.2⟩]
  · refine (contDiff_const (c := (⌊t⌋ : ℝ))).contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds (show (t : ℝ) - 1 / 4 < t by linarith)
      (show t < t + 1 / 4 by linarith)] with s hs
    rcases lt_or_ge s t with hst | hst
    · rw [bandAngle, Int.fract, Int.floor_eq_iff.2 (show ((⌊t⌋ - 1 : ℤ) : ℝ) ≤ s ∧
          s < ((⌊t⌋ - 1 : ℤ) : ℝ) + 1 by push_cast; constructor <;> linarith [hs.1]),
        Real.smoothTransition.one_of_one_le (by push_cast; linarith [hs.1])]
      push_cast
      ring
    · rw [bandAngle, Int.fract, Int.floor_eq_iff.2 (show (⌊t⌋ : ℝ) ≤ s ∧ s < (⌊t⌋ : ℝ) + 1 by
          constructor <;> linarith [hs.2]),
        Real.smoothTransition.zero_of_nonpos (by linarith [hs.2]), add_zero]

/-- The phase of one coordinate: `j` times the angle. -/
def bandPhase (j : ℤ) (t : ℝ) : ℂ :=
  Complex.exp ((2 * Real.pi * j * bandAngle t : ℝ) * Complex.I)

/-- Outside the bands the phase is `1`. -/
theorem bandPhase_eq_one (j : ℤ) {t : ℝ} (h : Int.fract t ≤ 1 / 4 ∨ 3 / 8 ≤ Int.fract t) :
    bandPhase j t = 1 := by
  obtain ⟨k, hk⟩ : ∃ k : ℤ, bandAngle t = k := by
    rcases h with h | h
    · exact ⟨⌊t⌋, by rw [bandAngle, Real.smoothTransition.zero_of_nonpos (by linarith), add_zero]⟩
    · exact ⟨⌊t⌋ + 1, by
        rw [bandAngle, Real.smoothTransition.one_of_one_le (by linarith)]
        push_cast
        ring⟩
  rw [bandPhase, hk, show ((2 * Real.pi * j * k : ℝ) : ℂ) * Complex.I =
    ((j * k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring]
  exact Complex.exp_int_mul_two_pi_mul_I _

/-- The phase is periodic. -/
theorem bandPhase_add_int (j : ℤ) (t : ℝ) (n : ℤ) : bandPhase j (t + n) = bandPhase j t := by
  rw [bandPhase, bandPhase, bandAngle_add_int, show ((2 * Real.pi * j * (bandAngle t + n) : ℝ) : ℂ) *
    Complex.I = (2 * Real.pi * j * bandAngle t : ℝ) * Complex.I +
      ((j * n : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring, Complex.exp_add,
    Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- The phase is nonvanishing of norm one. -/
theorem norm_bandPhase (j : ℤ) (t : ℝ) : ‖bandPhase j t‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

/-- The phase is smooth. -/
theorem contDiff_bandPhase (j : ℤ) : ContDiff ℝ ∞ (bandPhase j) :=
  ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_bandAngle)).mul
    contDiff_const).cexp

/-- The phase is `1` near the integers. -/
theorem bandPhase_eq_one_of_abs_le (j : ℤ) {t : ℝ} (h : |t| ≤ 1 / 4) : bandPhase j t = 1 := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  refine bandPhase_eq_one j ?_
  rcases lt_or_ge t 0 with ht | ht
  · right
    rw [Int.fract, Int.floor_eq_iff.2 (show ((-1 : ℤ) : ℝ) ≤ t ∧ t < ((-1 : ℤ) : ℝ) + 1 by
      push_cast; constructor <;> linarith)]
    push_cast
    linarith
  · left
    rw [Int.fract, Int.floor_eq_iff.2 (show ((0 : ℤ) : ℝ) ≤ t ∧ t < ((0 : ℤ) : ℝ) + 1 by
      push_cast; constructor <;> linarith)]
    push_cast
    linarith

/-- The phase is `1` near the middle lines. -/
theorem bandPhase_middle (j : ℤ) {t : ℝ} (h : |t| ≤ 1 / 8) : bandPhase j (1 / 2 + t) = 1 := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  refine bandPhase_eq_one j (Or.inr ?_)
  rw [Int.fract, Int.floor_eq_iff.2 (show ((0 : ℤ) : ℝ) ≤ 1 / 2 + t ∧ 1 / 2 + t < ((0 : ℤ) : ℝ) + 1
    by push_cast; constructor <;> linarith)]
  push_cast
  linarith

/-- The phase winding `j₁` times along horizontal and `j₂` times along vertical lines, in bands
avoiding the lattice lines and the middle lines, where it is `1`. -/
def windingPhase (j₁ j₂ : ℤ) (z : ℂ) : ℂ := bandPhase j₁ z.re * bandPhase j₂ z.im

/-- The winding phase is smooth. -/
theorem contDiff_windingPhase (j₁ j₂ : ℤ) : ContDiff ℝ ∞ (windingPhase j₁ j₂) :=
  ((contDiff_bandPhase j₁).comp Complex.reCLM.contDiff).mul
    ((contDiff_bandPhase j₂).comp Complex.imCLM.contDiff)

/-- The winding phase has norm one. -/
theorem norm_windingPhase (j₁ j₂ : ℤ) (z : ℂ) : ‖windingPhase j₁ j₂ z‖ = 1 := by
  rw [windingPhase, norm_mul, norm_bandPhase, norm_bandPhase, one_mul]

/-- The winding phase is periodic. -/
theorem windingPhase_add (j₁ j₂ : ℤ) (z : ℂ) {l : ℂ} (hl : l ∈ gaussLattice) :
    windingPhase j₁ j₂ (z + l) = windingPhase j₁ j₂ z := by
  obtain ⟨⟨m, hm⟩, n, hn⟩ := mem_gaussLattice.1 hl
  simp only [windingPhase, Complex.add_re, Complex.add_im, hm, hn, bandPhase_add_int]

/-- The winding phase is `1` near the lattice point `0`. -/
theorem windingPhase_eq_one (j₁ j₂ : ℤ) {z : ℂ} (h : ‖z‖ ≤ 1 / 4) : windingPhase j₁ j₂ z = 1 := by
  rw [windingPhase, bandPhase_eq_one_of_abs_le _ ((Complex.abs_re_le_norm z).trans h),
    bandPhase_eq_one_of_abs_le _ ((Complex.abs_im_le_norm z).trans h), one_mul]

/-- The band phase differs from the uniform turn by a periodic angle. -/
theorem exists_bandPhase_eq (j : ℤ) (c : ℝ) :
    ∃ β : ℝ → ℝ, ContDiff ℝ ∞ β ∧ (∀ s, β (s + 1) = β s) ∧ ∀ s, bandPhase j (c + s) =
      Complex.exp (β s * Complex.I) * Complex.exp ((2 * Real.pi * j * s : ℝ) * Complex.I) := by
  refine ⟨fun s => 2 * Real.pi * j * (bandAngle (c + s) - s), contDiff_const.mul
    ((contDiff_bandAngle.comp (contDiff_const.add contDiff_id)).sub contDiff_id), fun s => ?_,
    fun s => ?_⟩
  · dsimp only
    rw [← add_assoc, show c + s + 1 = c + s + ((1 : ℤ) : ℝ) by push_cast; rfl, bandAngle_add_int]
    push_cast
    ring
  · rw [← Complex.exp_add, bandPhase]
    congr 1
    push_cast
    ring

/-- **Moves of a tube.**  A move of `ℂ × ℂ` which commutes with the periods and fixes what the
tube sends off a compact part of its image is carried by the tube to a diffeomorphism. -/
theorem IsTube.exists_diffeomorph_move [T2Space M] [CompleteSpace EM] [IsManifold J ∞ M]
    {Λ : AddSubgroup ℂ} {C : ℂ × ℂ → M} (hC : IsTube J Λ C) {F F' : ℂ × ℂ → ℂ × ℂ}
    (hF : ContDiff ℝ ∞ F) (hF' : ContDiff ℝ ∞ F')
    (hper : ∀ z w, ∀ l ∈ Λ, F (z + l, w) = F (z, w) + (l, 0))
    (hper' : ∀ z w, ∀ l ∈ Λ, F' (z + l, w) = F' (z, w) + (l, 0))
    (hl : LeftInverse F' F) (hr : LeftInverse F F') {K : Set M} (hK : IsCompact K)
    (hKC : K ⊆ range C) (hfix : ∀ p, C p ∉ K → F p = p ∧ F' p = p) :
    ∃ Φ : M ≃ₘ⟮J, J⟯ M, (∀ p, Φ (C p) = C (F p)) ∧ ∀ x ∉ K, Φ x = x := by
  classical
  set push : (ℂ × ℂ → ℂ × ℂ) → M → M := fun G x =>
    if h : ∃ p, C p = x then C (G h.choose) else x with hpush
  have key : ∀ {G : ℂ × ℂ → ℂ × ℂ}, ContDiff ℝ ∞ G →
      (∀ z w, ∀ l ∈ Λ, G (z + l, w) = G (z, w) + (l, 0)) → (∀ p, C p ∉ K → G p = p) →
      (∀ p, push G (C p) = C (G p)) ∧ (∀ x ∉ K, push G x = x) ∧ ContMDiff J J ∞ (push G) := by
    intro G hG hGper hGfix
    have h1 : ∀ p, push G (C p) = C (G p) := fun p => by
      have h : ∃ q, C q = C p := ⟨p, rfl⟩
      simp only [hpush, dif_pos h]
      obtain ⟨e2, e1⟩ := (hC.eq_iff _ _).1 h.choose_spec.symm
      rw [show h.choose = (p.1 + (h.choose.1 - p.1), p.2) from Prod.ext (by simp) e2.symm,
        hGper _ _ _ e1]
      refine ((hC.eq_iff _ _).2 ⟨?_, ?_⟩).symm
      · simp
      · simpa using e1
    have h2 : ∀ x ∉ K, push G x = x := fun x hx => by
      by_cases h : ∃ p, C p = x
      · obtain ⟨p, rfl⟩ := h
        rw [h1, hGfix p hx]
      · exact dif_neg h
    refine ⟨h1, h2, fun x => ?_⟩
    by_cases hx : x ∈ K
    · obtain ⟨p, rfl⟩ := hKC hx
      have hl := hC.isLocalDiffeomorphAt p
      refine ((hC.contMDiff.comp hG.contMDiff).contMDiffAt.comp (C p)
        hl.localInverse_contMDiffAt).congr_of_eventuallyEq ?_
      filter_upwards [hl.localInverse_eventuallyEq_right] with y hy
      have h := h1 (hl.localInverse y)
      rw [show C (hl.localInverse y) = y from hy] at h
      exact h
    · refine contMDiffAt_id.congr_of_eventuallyEq ?_
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hx] with y hy using h2 y hy
  obtain ⟨hF1, hF2, hF3⟩ := key hF hper fun p hp => (hfix p hp).1
  obtain ⟨hF1', hF2', hF3'⟩ := key hF' hper' fun p hp => (hfix p hp).2
  have hinv : ∀ {G G' : ℂ × ℂ → ℂ × ℂ}, LeftInverse G' G → (∀ p, push G (C p) = C (G p)) →
      (∀ p, push G' (C p) = C (G' p)) → LeftInverse (push G') (push G) := by
    intro G G' hGG' h h' x
    by_cases hx : ∃ p, C p = x
    · obtain ⟨p, rfl⟩ := hx
      rw [h, h', hGG' p]
    · rw [show push G x = x from dif_neg hx, show push G' x = x from dif_neg hx]
  exact ⟨⟨⟨push F, push F', hinv hl hF1 hF1', hinv hr hF1' hF1⟩, hF3, hF3'⟩, hF1, hF2⟩

/-- **Rephasing a collar.**  A disc leaving a framed circle in a turned direction leaves it, after
a move supported in a given neighbourhood of the circle which fixes the sheet, in any direction of
the same winding. -/
theorem PlumbedDiscs.exists_collarRephase [T2Space M] [CompleteSpace EM] [IsManifold J ∞ M]
    {ι : Type*} (D : PlumbedDiscs J M ι) {i : ι} {C : ℂ × ℂ → M}
    (hC : IsTube J circlePeriods C) {g : ℝ → ℂ} (hg : ∀ s, ‖g s‖ = 1)
    (hcol : D.HasCollar i fun p => C (p.1, g p.1.re * p.2)) {β : ℂ → ℝ} (hβ : ContDiff ℝ ∞ β)
    (hper : ∀ z (n : ℤ), β (z + n) = β z) {W : Set M} (hW : IsOpen W) (hCW : ∀ s : ℝ, C (s, 0) ∈ W) :
    ∃ (D' : PlumbedDiscs J M ι) (Φ : M ≃ₘ⟮J, J⟯ M) (K : Set M),
      IsCompact K ∧ K ⊆ W ∩ J.interior M ∧ (∀ x ∉ K, Φ x = x) ∧
      (∀ z w, ∃ t ∈ Icc (0 : ℝ) 1,
        Φ (C (z, w)) = C (z, Complex.exp ((t * β z : ℝ) * Complex.I) * w)) ∧
      (∀ j p, D'.toFun j p = Φ (D.toFun j p)) ∧
      D'.radius = D.radius ∧ D'.pairs = D.pairs ∧ D'.sign = D.sign ∧
      D'.HasCollar i fun p => C (p.1, Complex.exp (β p.1 * Complex.I) * g p.1.re * p.2) := by
  obtain ⟨δ, hδW, hδ : 0 < δ⟩ := ((hC.eventually_mem hW hCW).and self_mem_nhdsWithin).exists
  set r : ℂ × ℂ → ℝ := fun p => p.1.im ^ 2 + (p.2.re ^ 2 + p.2.im ^ 2) with hr
  have hr' : ∀ p, r p = p.1.im ^ 2 + ‖p.2‖ ^ 2 := fun p => by
    rw [Complex.sq_norm, Complex.normSq_apply, hr]
    ring
  set χ : ℂ × ℂ → ℝ := fun p => Real.smoothTransition (2 - 4 * r p / δ ^ 2) with hχ
  set F : ℝ → ℂ × ℂ → ℂ × ℂ := fun t p =>
    (p.1, Complex.exp ((t * β p.1 * χ p : ℝ) * Complex.I) * p.2) with hF
  have hFs : ∀ t, ContDiff ℝ ∞ (F t) := fun t => by
    have hre : ContDiff ℝ ∞ fun p : ℂ × ℂ => β p.1 := hβ.comp contDiff_fst
    have hrs : ContDiff ℝ ∞ r :=
      ((Complex.imCLM.contDiff.comp contDiff_fst).pow 2).add
        (((Complex.reCLM.contDiff.comp contDiff_snd).pow 2).add
          ((Complex.imCLM.contDiff.comp contDiff_snd).pow 2))
    have hχs : ContDiff ℝ ∞ χ := Real.smoothTransition.contDiff.comp
      (contDiff_const.sub ((contDiff_const.mul hrs).div_const _))
    exact contDiff_fst.prodMk (((Complex.ofRealCLM.contDiff.comp
      ((contDiff_const.mul hre).mul hχs)).mul contDiff_const).cexp.mul contDiff_snd)
  have hFper : ∀ t z w, ∀ l ∈ circlePeriods, F t (z + l, w) = F t (z, w) + (l, 0) := by
    intro t z w l hl
    obtain ⟨n, rfl⟩ := mem_circlePeriods.1 hl
    simp [hF, hχ, hr, hper]
  have hχF : ∀ t p, χ (F t p) = χ p := fun t p => by
    simp only [hχ, hr', hF, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hFinv : ∀ t, LeftInverse (F (-t)) (F t) := fun t p => by
    refine Prod.ext rfl ?_
    show Complex.exp ((-t * β p.1 * χ (F t p) : ℝ) * Complex.I) *
      (Complex.exp ((t * β p.1 * χ p : ℝ) * Complex.I) * p.2) = p.2
    rw [hχF, ← mul_assoc, ← Complex.exp_add]
    simp
  set K := C '' ((Icc (0 : ℝ) 1 ×ℂ Icc (-(3 * δ / 4)) (3 * δ / 4)) ×ˢ closedBall 0 (3 * δ / 4))
    with hKdef
  have hK : IsCompact K :=
    ((isCompact_Icc.reProdIm isCompact_Icc).prod (isCompact_closedBall _ _)).image
      hC.contMDiff.continuous
  have hKW : K ⊆ W ∩ J.interior M := by
    rintro _ ⟨⟨z, w⟩, ⟨hz', hw⟩, rfl⟩
    rw [mem_closedBall_zero_iff] at hw
    exact ⟨hδW z w ((abs_le.2 ⟨hz'.2.1, hz'.2.2⟩).trans_lt (by linarith)) (hw.trans_lt (by linarith)),
      hC.mem_interior _⟩
  have hfix : ∀ t p, C p ∉ K → F t p = p := fun t ⟨z, w⟩ hp => by
    suffices χ (z, w) = 0 by simp [hF, this]
    refine Real.smoothTransition.zero_of_nonpos ?_
    rw [sub_nonpos, le_div_iff₀ (by positivity)]
    by_contra hlt
    rw [not_le, hr'] at hlt
    refine hp ⟨(z - ⌊z.re⌋, w), ⟨⟨?_, ?_⟩, mem_closedBall_zero_iff.2 ?_⟩, ?_⟩
    · simp [(Int.fract_lt_one z.re).le]
    · simp only [mem_preimage, mem_Icc, Complex.sub_im, Complex.intCast_im, sub_zero]
      constructor <;> nlinarith [sq_nonneg ‖w‖, sq_nonneg (z.im + 3 * δ / 4),
        sq_nonneg (z.im - 3 * δ / 4)]
    · nlinarith [sq_nonneg z.im, norm_nonneg w]
    · exact (hC.eq_iff _ _).2 ⟨rfl, mem_circlePeriods.2 ⟨⌊z.re⌋, by simp⟩⟩
  obtain ⟨Φ, hΦ, hΦK⟩ := hC.exists_diffeomorph_move (hFs 1) (hFs (-1)) (hFper 1) (hFper (-1))
    (hFinv 1) (by simpa using hFinv (-1)) hK (image_subset_range _ _)
    fun p hp => ⟨hfix 1 p hp, hfix (-1) p hp⟩
  have hint : ∀ x ∈ J.interior M, Φ x ∈ J.interior M := fun x =>
    apply_mem_interior Φ.injective (hKW.trans inter_subset_right) hΦK
  refine ⟨{ D with
    toFun := fun j p => Φ (D.toFun j p)
    contMDiffOn := fun j => Φ.contMDiff.comp_contMDiffOn (D.contMDiffOn j)
    bijective_mfderiv := fun j p hp => by
      rw [show (fun p => Φ (D.toFun j p)) = Φ ∘ D.toFun j from rfl, mfderiv_comp p
        (Φ.contMDiff.mdifferentiableAt (by simp)) (((D.contMDiffOn j).contMDiffAt
          ((isOpen_ball.prod isOpen_ball).mem_nhds hp)).mdifferentiableAt (by simp))]
      exact ((Φ.mfderivToContinuousLinearEquiv (by simp) _).bijective).comp
        (D.bijective_mfderiv j p hp)
    mem_interior := fun j p hp => hint _ (D.mem_interior j p hp)
    plumbed := fun z hz a b ha hb => congrArg Φ (D.plumbed z hz a b ha hb)
    eq_imp := fun j k x hx y hy v w hv hw he =>
      D.eq_imp j k x hx y hy v w hv hw (Φ.injective he) },
    Φ, K, hK, hKW, hΦK,
    fun z w => ⟨χ (z, w), ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩,
      by rw [hΦ]; simp [hF, mul_comm]⟩,
    fun _ _ => rfl, rfl, rfl, rfl, ?_⟩
  obtain ⟨η, hη, hcol⟩ := hcol
  refine ⟨min η (δ / 8), lt_min hη (by positivity), fun s ρ v hρ hv => ?_⟩
  rw [lt_min_iff] at hρ hv
  show Φ (D.toFun i _) = _
  rw [hcol s ρ v hρ.1 hv.1, hΦ]
  have h1 : χ (⟨s, v.re⟩, g s * ⟨ρ, v.im⟩) = 1 := by
    refine Real.smoothTransition.one_of_one_le ?_
    have hv1 := Complex.abs_re_le_norm v
    have hv2 := Complex.abs_im_le_norm v
    have h4 : r (⟨s, v.re⟩, g s * ⟨ρ, v.im⟩) = v.re ^ 2 + (ρ ^ 2 + v.im ^ 2) := by
      rw [hr']
      simp only [norm_mul, hg, one_mul, Complex.sq_norm, Complex.normSq_mk]
      ring
    rw [h4, le_sub_comm, div_le_iff₀ (by positivity)]
    nlinarith [abs_lt.1 hρ.2, abs_lt.1 (hv1.trans_lt hv.2), abs_lt.1 (hv2.trans_lt hv.2)]
  simp [hF, h1, mul_assoc]

/-- **Turning the fibres of plumbed discs.**  Fibres turned by phases equal to `1` near the rims
and on the boxes of the double points leave plumbed discs with the same discs and pairs. -/
theorem PlumbedDiscs.rephase {ι : Type*} (D : PlumbedDiscs J M ι) (e : ι → ℂ → ℂ)
    (he : ∀ i, ContDiff ℝ ∞ (e i)) (h1 : ∀ i x, ‖e i x‖ = 1) {r : ℝ} (hr : 0 < r)
    (hrD : r ≤ D.radius)
    (hone : ∀ pq ∈ D.pairs, ∀ a : ℂ, ‖a‖ < r →
      e pq.1.1 (pq.1.2 + a) = 1 ∧ e pq.2.1 (pq.2.2 + a) = 1) :
    ∃ D' : PlumbedDiscs J M ι, D'.radius = r ∧ D'.pairs = D.pairs ∧ D'.sign = D.sign ∧
      (∀ i x v, D'.toFun i (x, v) = D.toFun i (x, e i x * v)) ∧ ∀ i, D'.disc i = D.disc i := by
  set F : ι → ℂ × ℂ → ℂ × ℂ := fun i p => (p.1, e i p.1 * p.2)
  have hF : ∀ i, ContDiff ℝ ∞ (F i) := fun i =>
    contDiff_fst.prodMk (((he i).comp contDiff_fst).mul contDiff_snd)
  have hn : ∀ i x (v : ℂ), ‖v‖ < r → ‖e i x * v‖ < D.radius := fun i x v hv => by
    rw [norm_mul, h1, one_mul]
    exact hv.trans_le hrD
  have hmem : ∀ i, ∀ p ∈ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) r,
      F i p ∈ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) D.radius :=
    fun i p hp => ⟨hp.1, mem_ball_zero_iff.2 (hn i p.1 p.2 (mem_ball_zero_iff.1 hp.2))⟩
  have hflip : ∀ {x c u w : ℂ} {b : Bool}, x = c + sheetFlip b (u * w) → ‖u‖ = 1 → ‖w‖ < r →
      ‖x - c‖ < r := fun h hu hw => by
    rwa [h, add_sub_cancel_left, PlumbedDiscs.norm_sheetFlip, norm_mul, hu, one_mul]
  refine ⟨{
    toFun := fun i p => D.toFun i (F i p)
    radius := r
    pairs := D.pairs
    sign := D.sign
    radius_pos := hr
    contMDiffOn := fun i => (D.contMDiffOn i).comp (hF i).contMDiff.contMDiffOn (hmem i)
    bijective_mfderiv := fun i p hp => by
      rw [show (fun p => D.toFun i (F i p)) = D.toFun i ∘ F i from rfl, mfderiv_comp p
        (((D.contMDiffOn i).contMDiffAt ((isOpen_ball.prod isOpen_ball).mem_nhds
          (hmem i p hp))).mdifferentiableAt (by simp))
        ((hF i).contMDiff.mdifferentiableAt (by simp)), mfderiv_eq_fderiv]
      refine (D.bijective_mfderiv i _ (hmem i p hp)).comp ?_
      exact bijective_fderiv_turn (he i) (norm_pos_iff.1 ((h1 i p.1).symm ▸ one_pos))
    mem_interior := fun i p hp => D.mem_interior i _ (hmem i p hp)
    norm_pairs := fun z hz => by
      constructor <;> linarith [D.norm_pairs z hz]
    separated := fun z hz z' hz' => by
      obtain ⟨a, b, c⟩ := D.separated z hz z' hz'
      exact ⟨fun h h' => by linarith [a h h'], fun h h' => by linarith [b h h'],
        fun h => by linarith [c h]⟩
    plumbed := fun z hz a b ha hb => by
      simp only [F, (hone z hz a ha).1,
        (hone z hz (sheetFlip (D.sign z) b) (by rwa [PlumbedDiscs.norm_sheetFlip])).2, one_mul]
      exact D.plumbed z hz a b (ha.trans_le hrD) (hb.trans_le hrD)
    eq_imp := fun i j x hx y hy v w hv hw he => by
      rcases eq_cases hx hy (hn i x v hv) (hn j y w hw) he with
        ⟨rfl, rfl, h⟩ | ⟨z, hz, ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4⟩⟩
      · exact Or.inl ⟨rfl, rfl, mul_left_cancel₀ (norm_pos_iff.1 ((h1 i x).symm ▸ one_pos)) h⟩
      all_goals refine Or.inr ⟨z, hz, ?_⟩
      · exact Or.inl ⟨a1, a2, hflip a3 (h1 _ _) hw, hflip a4 (h1 _ _) hv⟩
      · exact Or.inr ⟨a1, a2, hflip a4 (h1 _ _) hw, hflip a3 (h1 _ _) hv⟩ },
    rfl, rfl, rfl, fun _ _ _ => rfl, fun i => by simp [disc, F]⟩

end DiscEmbedding
