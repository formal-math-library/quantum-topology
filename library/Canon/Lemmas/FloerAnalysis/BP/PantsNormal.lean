/-
Any boundary circle of a round disc with two holes as the outer circle, by an inversion.
-/
import Canon.Lemmas.FloerAnalysis.BP.PantsCap
import Canon.Manifold3.Handlebody
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Tactic.IntervalCases

/-!
# Choosing the outer circle of a disc with two holes

An inversion about the centre of a hole carries the disc with two round holes to another one,
in which the circle of that hole is the outer circle.

## Main results

* `FloerAnalysis.BP.exists_pants_outer`: the embedded pants read with any of its three boundary
  images as the outer one.
-/

noncomputable section

open Set Function Metric Topology

namespace FloerAnalysis.BP

/-- The squared distance from a real point. -/
theorem normSq_sub_real (w : ℂ) (c : ℝ) :
    ‖w - c‖ ^ 2 = ‖w‖ ^ 2 - 2 * c * w.re + c ^ 2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- The squared distance from a real point after inversion about a real point. -/
theorem normSq_add_inv_sub_real {w : ℂ} (hw : w ≠ 0) (b c : ℝ) :
    ‖(b : ℂ) + w⁻¹ - c‖ ^ 2 * ‖w‖ ^ 2 = 1 + 2 * (b - c) * w.re + (b - c) ^ 2 * ‖w‖ ^ 2 := by
  have h : (b : ℂ) + w⁻¹ - c = (((b - c : ℝ) : ℂ) * w + 1) * w⁻¹ := by
    push_cast
    field_simp
    ring
  rw [h, norm_mul, norm_inv, mul_pow, inv_pow, mul_assoc,
    inv_mul_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.2 hw)), mul_one]
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im]
  ring

/-- Comparisons with a radius after inversion are affine in the squared norm and the real
part. -/
theorem inv_radius_iff {w : ℂ} (hw : w ≠ 0) (b c : ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    (‖(b : ℂ) + w⁻¹ - c‖ = ρ ↔
        1 + 2 * (b - c) * w.re + (b - c) ^ 2 * ‖w‖ ^ 2 = ρ ^ 2 * ‖w‖ ^ 2) ∧
      (‖(b : ℂ) + w⁻¹ - c‖ ≤ ρ ↔
        1 + 2 * (b - c) * w.re + (b - c) ^ 2 * ‖w‖ ^ 2 ≤ ρ ^ 2 * ‖w‖ ^ 2) ∧
      (ρ ≤ ‖(b : ℂ) + w⁻¹ - c‖ ↔
        ρ ^ 2 * ‖w‖ ^ 2 ≤ 1 + 2 * (b - c) * w.re + (b - c) ^ 2 * ‖w‖ ^ 2) := by
  have hN : 0 < ‖w‖ ^ 2 := by positivity
  have h := normSq_add_inv_sub_real hw b c
  refine ⟨?_, ?_, ?_⟩
  · rw [← sq_eq_sq₀ (norm_nonneg _) hρ, ← h]
    exact (mul_left_inj' hN.ne').symm
  · rw [← sq_le_sq₀ (norm_nonneg _) hρ, ← h]
    exact (mul_le_mul_iff_of_pos_right hN).symm
  · rw [← sq_le_sq₀ hρ (norm_nonneg _), ← h]
    exact (mul_le_mul_iff_of_pos_right hN).symm

/-- Comparisons with a radius are affine in the squared norm and the real part. -/
theorem radius_iff (w : ℂ) (c : ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    (‖w - c‖ = ρ ↔ ‖w‖ ^ 2 - 2 * c * w.re + c ^ 2 = ρ ^ 2) ∧
      (‖w - c‖ ≤ ρ ↔ ‖w‖ ^ 2 - 2 * c * w.re + c ^ 2 ≤ ρ ^ 2) ∧
      (ρ ≤ ‖w - c‖ ↔ ρ ^ 2 ≤ ‖w‖ ^ 2 - 2 * c * w.re + c ^ 2) := by
  simp only [← normSq_sub_real, sq_eq_sq₀ (norm_nonneg _) hρ, sq_le_sq₀ (norm_nonneg _) hρ,
    sq_le_sq₀ hρ (norm_nonneg _), and_self]

/-- An inversion about a real point carries a circle centred on the real axis onto one. -/
theorem image_add_inv_sphere {b c c' ρ ρ' : ℝ}
    (h0 : (0 : ℂ) ∉ sphere (c' : ℂ) ρ') (hb : (b : ℂ) ∉ sphere (c : ℂ) ρ)
    (hρ : 0 ≤ ρ) (hρ' : 0 ≤ ρ')
    (h : ∀ N x : ℝ, 1 + 2 * (b - c) * x + (b - c) ^ 2 * N = ρ ^ 2 * N ↔
      N - 2 * c' * x + c' ^ 2 = ρ' ^ 2) :
    (fun w : ℂ => (b : ℂ) + w⁻¹) '' sphere (c' : ℂ) ρ' = sphere (c : ℂ) ρ := by
  have key : ∀ w : ℂ, w ≠ 0 →
      (‖(b : ℂ) + w⁻¹ - c‖ = ρ ↔ ‖w - c'‖ = ρ') := fun w hw =>
    ((inv_radius_iff hw b c hρ).1.trans (h _ _)).trans (radius_iff w c' hρ').1.symm
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    have hw0 : w ≠ 0 := fun e => h0 (e ▸ hw)
    rw [mem_sphere, dist_eq_norm] at hw ⊢
    exact (key w hw0).2 hw
  · intro hz
    have hzb : z - b ≠ 0 := fun e => hb (by rwa [sub_eq_zero.1 e] at hz)
    refine ⟨(z - b)⁻¹, ?_, by simp⟩
    rw [mem_sphere, dist_eq_norm] at hz ⊢
    refine (key _ (inv_ne_zero hzb)).1 ?_
    simpa using hz

variable {S : Type*}

/-- The three boundary images of embedded pants. -/
def boundaryImages (P : ℂ → S) : Set (Set S) :=
  {P '' sphere 0 3, P '' sphere 0 (1 / 4), P '' sphere 1 (1 / 4)}

variable [TopologicalSpace S]

/-- The pants composed with an inversion about `b` are pants in a disc of radius `4`. -/
theorem exists_pants_inverted {U : Set ℂ} {P : ℂ → S} (hU : IsOpen U) (hc : ContinuousOn P U)
    (hi : InjOn P U) (ho : ∀ O ⊆ U, IsOpen O → IsOpen (P '' O)) {b : ℝ} {a : Fin 2 → ℂ}
    {ρ : Fin 2 → ℝ} (hzero : (0 : ℂ) ∉ holedDisc a ρ 4)
    (hQ : ∀ w ∈ holedDisc a ρ 4, (b : ℂ) + w⁻¹ ∈ Manifold3.discWithHoles 2)
    (hQU : Manifold3.discWithHoles 2 ⊆ U) :
    ∃ (U' : Set ℂ) (P' : ℂ → S), IsOpen U' ∧ ContinuousOn P' U' ∧ InjOn P' U' ∧
      (∀ O ⊆ U', IsOpen O → IsOpen (P' '' O)) ∧ holedDisc a ρ 4 ⊆ U' ∧
      (∀ w ∈ holedDisc a ρ 4, P' w ∈ P '' Manifold3.discWithHoles 2) ∧
      ∀ s : Set ℂ, P' '' s = P '' ((fun w : ℂ => (b : ℂ) + w⁻¹) '' s) := by
  have hm : ContinuousOn (fun w : ℂ => (b : ℂ) + w⁻¹) {0}ᶜ :=
    continuousOn_const.add continuousOn_inv₀
  refine ⟨{0}ᶜ ∩ (fun w : ℂ => (b : ℂ) + w⁻¹) ⁻¹' U, fun w => P ((b : ℂ) + w⁻¹),
    hm.isOpen_inter_preimage isOpen_compl_singleton hU,
    hc.comp (hm.mono inter_subset_left) fun w hw => hw.2, fun u hu v hv h => ?_, fun O hO hOo => ?_,
    fun w hw => ⟨fun e => hzero (e ▸ hw), hQU (hQ w hw)⟩,
    fun w hw => mem_image_of_mem P (hQ w hw), fun s => (image_image _ _ _).symm⟩
  · simpa using hi hu.2 hv.2 h
  · rw [show (fun w => P ((b : ℂ) + w⁻¹)) '' O =
      P '' ((fun w : ℂ => (b : ℂ) + w⁻¹) '' O) from (image_image _ _ _).symm]
    refine ho _ (image_subset_iff.2 fun w hw => (hO hw).2) ?_
    have : (fun w : ℂ => (b : ℂ) + w⁻¹) '' O =
        {(b : ℂ)}ᶜ ∩ (fun z : ℂ => (z - b)⁻¹) ⁻¹' O := by
      ext z
      constructor
      · rintro ⟨w, hw, rfl⟩
        exact ⟨by simpa using (hO hw).1, by simpa using hw⟩
      · exact fun hz => ⟨(z - b)⁻¹, hz.2, by simp⟩
    rw [this]
    refine ContinuousOn.isOpen_inter_preimage ?_ isOpen_compl_singleton hOo
    exact (continuousOn_id.sub continuousOn_const).inv₀ fun z hz =>
      sub_ne_zero.2 fun e => hz e

/-- **Any boundary image as the outer one.**  Embedded pants can be read as a disc with two holes,
one of which holds the centre, whose outer circle goes to a chosen one of the boundary images
while the holes go to the two others. -/
theorem exists_pants_outer {U : Set ℂ} {P : ℂ → S} (hU : IsOpen U) (hc : ContinuousOn P U)
    (hi : InjOn P U) (ho : ∀ O ⊆ U, IsOpen O → IsOpen (P '' O))
    (hQU : Manifold3.discWithHoles 2 ⊆ U) {C : Set S} (hC : C ∈ boundaryImages P) :
    ∃ (U' : Set ℂ) (P' : ℂ → S) (R : ℝ) (a : Fin 2 → ℂ) (ρ : Fin 2 → ℝ),
      IsOpen U' ∧ ContinuousOn P' U' ∧ InjOn P' U' ∧ (∀ O ⊆ U', IsOpen O → IsOpen (P' '' O)) ∧
      (∀ k, 0 < ρ k) ∧ (∀ k, ‖a k‖ + ρ k < R) ∧ ρ 0 + ρ 1 < dist (a 0) (a 1) ∧
      (∃ k, ‖a k‖ < ρ k) ∧ holedDisc a ρ R ⊆ U' ∧
      (∀ w ∈ holedDisc a ρ R, P' w ∈ P '' Manifold3.discWithHoles 2) ∧
      P' '' sphere 0 R = C ∧ (∀ k, P' '' sphere (a k) (ρ k) ∈ boundaryImages P) ∧
      ∀ A ∈ boundaryImages P, A = C ∨ ∃ k, A = P' '' sphere (a k) (ρ k) := by
  have hQ : ∀ z : ℂ, ‖z‖ ≤ 3 → 1 / 4 ≤ ‖z‖ → 1 / 4 ≤ ‖z - (1 : ℝ)‖ →
      z ∈ Manifold3.discWithHoles 2 := fun z h3 h0 h1 => by
    refine ⟨by norm_num; exact h3, fun k hk => ?_⟩
    interval_cases k
    · simpa using h0
    · simpa using h1
  have hB : P '' sphere 0 3 ∈ boundaryImages P ∧ P '' sphere 0 (1 / 4) ∈ boundaryImages P ∧
      P '' sphere 1 (1 / 4) ∈ boundaryImages P := by simp [boundaryImages]
  obtain ⟨hB3, hB0, hB1⟩ := hB
  rcases hC with rfl | rfl | rfl
  · refine ⟨U, P, 3, ![0, 1], ![1 / 4, 1 / 4], hU, hc, hi, ho,
      fun k => by fin_cases k <;> norm_num, fun k => by fin_cases k <;> norm_num,
      by simp [dist_eq_norm]; norm_num, ⟨0, by norm_num⟩, fun w hw => hQU ?_,
      fun w hw => mem_image_of_mem P ?_, rfl, fun k => ?_, ?_⟩
    · exact hQ w hw.1 (by simpa using hw.2 0) (by simpa [dist_eq_norm] using hw.2 1)
    · exact hQ w hw.1 (by simpa using hw.2 0) (by simpa [dist_eq_norm] using hw.2 1)
    · fin_cases k
      exacts [hB0, hB1]
    · rintro A (rfl | rfl | rfl)
      exacts [Or.inl rfl, Or.inr ⟨0, rfl⟩, Or.inr ⟨1, rfl⟩]
  · -- inversion about zero
    set a : Fin 2 → ℂ := ![((0 : ℝ) : ℂ), ((16 / 15 : ℝ) : ℂ)]
    set ρ : Fin 2 → ℝ := ![1 / 3, 4 / 15]
    have hzero : (0 : ℂ) ∉ holedDisc a ρ 4 := fun h => by
      have := h.2 0
      simp [a, ρ] at this
      linarith
    obtain ⟨U', P', hU', hc', hi', ho', hsub, hrange, himg⟩ :=
      exists_pants_inverted hU hc hi ho (b := 0) hzero (fun w hw => by
        have hw0 : w ≠ 0 := fun e => hzero (e ▸ hw)
        have h4 := (radius_iff w 0 (by norm_num : (0 : ℝ) ≤ 4)).2.1.1 (by simpa using hw.1)
        have h3 := (radius_iff w 0 (by norm_num : (0 : ℝ) ≤ 1 / 3)).2.2.1
          (by simpa [a, ρ, dist_eq_norm] using hw.2 0)
        have h1 := (radius_iff w (16 / 15) (by norm_num : (0 : ℝ) ≤ 4 / 15)).2.2.1
          (by simpa [a, ρ, dist_eq_norm] using hw.2 1)
        refine hQ _ ?_ ?_ ?_
        · simpa using (inv_radius_iff hw0 0 0 (by norm_num : (0 : ℝ) ≤ 3)).2.1.2 (by linarith)
        · simpa using
            (inv_radius_iff hw0 0 0 (by norm_num : (0 : ℝ) ≤ 1 / 4)).2.2.2 (by linarith)
        · exact (inv_radius_iff hw0 0 1 (by norm_num : (0 : ℝ) ≤ 1 / 4)).2.2.2 (by linarith))
        hQU
    have h3 : P' '' sphere (a 0) (ρ 0) = P '' sphere 0 3 := by
      rw [himg]
      refine congrArg (P '' ·) ?_
      simpa [a, ρ] using image_add_inv_sphere (b := 0) (c := 0) (c' := 0) (ρ := 3)
        (ρ' := 1 / 3) (by simp) (by simp) (by norm_num) (by norm_num)
        (fun N x => by constructor <;> intro h <;> linarith)
    have h0 : P' '' sphere 0 4 = P '' sphere 0 (1 / 4) := by
      rw [himg]
      refine congrArg (P '' ·) ?_
      simpa using image_add_inv_sphere (b := 0) (c := 0) (c' := 0) (ρ := 1 / 4) (ρ' := 4)
        (by simp) (by simp) (by norm_num) (by norm_num)
        (fun N x => by constructor <;> intro h <;> linarith)
    have h1 : P' '' sphere (a 1) (ρ 1) = P '' sphere 1 (1 / 4) := by
      rw [himg]
      refine congrArg (P '' ·) ?_
      simpa [a, ρ] using image_add_inv_sphere (b := 0) (c := 1) (c' := 16 / 15) (ρ := 1 / 4)
        (ρ' := 4 / 15) (by simp) (by simp) (by norm_num) (by norm_num)
        (fun N x => by constructor <;> intro h <;> linarith)
    refine ⟨U', P', 4, a, ρ, hU', hc', hi', ho', fun k => by fin_cases k <;> simp [ρ],
      fun k => by fin_cases k <;> simp [a, ρ] <;> norm_num, by simp [a, ρ, dist_eq_norm]; norm_num,
      ⟨0, by simp [a, ρ]⟩, hsub, hrange, h0, fun k => ?_, ?_⟩
    · fin_cases k
      exacts [h3.symm ▸ hB3, h1.symm ▸ hB1]
    · rintro A (rfl | rfl | rfl)
      exacts [Or.inr ⟨0, h3.symm⟩, Or.inl rfl, Or.inr ⟨1, h1.symm⟩]
  · -- inversion about one
    set a : Fin 2 → ℂ := ![((1 / 8 : ℝ) : ℂ), ((-16 / 15 : ℝ) : ℂ)]
    set ρ : Fin 2 → ℝ := ![3 / 8, 4 / 15]
    have hzero : (0 : ℂ) ∉ holedDisc a ρ 4 := fun h => by
      have := h.2 0
      simp [a, ρ] at this
      norm_num at this
    obtain ⟨U', P', hU', hc', hi', ho', hsub, hrange, himg⟩ :=
      exists_pants_inverted hU hc hi ho (b := 1) hzero (fun w hw => by
        have hw0 : w ≠ 0 := fun e => hzero (e ▸ hw)
        have h4 := (radius_iff w 0 (by norm_num : (0 : ℝ) ≤ 4)).2.1.1 (by simpa using hw.1)
        have h3 := (radius_iff w (1 / 8) (by norm_num : (0 : ℝ) ≤ 3 / 8)).2.2.1
          (by simpa [a, ρ, dist_eq_norm] using hw.2 0)
        have h1 := (radius_iff w (-16 / 15) (by norm_num : (0 : ℝ) ≤ 4 / 15)).2.2.1
          (by simpa [a, ρ, dist_eq_norm] using hw.2 1)
        refine hQ _ ?_ ?_ ?_
        · simpa using (inv_radius_iff hw0 1 0 (by norm_num : (0 : ℝ) ≤ 3)).2.1.2 (by linarith)
        · simpa using
            (inv_radius_iff hw0 1 0 (by norm_num : (0 : ℝ) ≤ 1 / 4)).2.2.2 (by linarith)
        · exact (inv_radius_iff hw0 1 1 (by norm_num : (0 : ℝ) ≤ 1 / 4)).2.2.2 (by linarith))
        hQU
    have h3 : P' '' sphere (a 0) (ρ 0) = P '' sphere 0 3 := by
      rw [himg]
      refine congrArg (P '' ·) ?_
      simpa [a, ρ] using image_add_inv_sphere (b := 1) (c := 0) (c' := 1 / 8) (ρ := 3)
        (ρ' := 3 / 8) (by simp; norm_num) (by simp) (by norm_num) (by norm_num)
        (fun N x => by constructor <;> intro h <;> linarith)
    have h0 : P' '' sphere (a 1) (ρ 1) = P '' sphere 0 (1 / 4) := by
      rw [himg]
      refine congrArg (P '' ·) ?_
      simpa [a, ρ] using image_add_inv_sphere (b := 1) (c := 0) (c' := -16 / 15) (ρ := 1 / 4)
        (ρ' := 4 / 15) (by simp) (by simp) (by norm_num) (by norm_num)
        (fun N x => by constructor <;> intro h <;> linarith)
    have h1 : P' '' sphere 0 4 = P '' sphere 1 (1 / 4) := by
      rw [himg]
      refine congrArg (P '' ·) ?_
      simpa using image_add_inv_sphere (b := 1) (c := 1) (c' := 0) (ρ := 1 / 4) (ρ' := 4)
        (by simp) (by simp) (by norm_num) (by norm_num)
        (fun N x => by constructor <;> intro h <;> linarith)
    refine ⟨U', P', 4, a, ρ, hU', hc', hi', ho', fun k => by fin_cases k <;> simp [ρ],
      fun k => by fin_cases k <;> simp [a, ρ] <;> norm_num, by simp [a, ρ, dist_eq_norm]; norm_num,
      ⟨0, by simp [a, ρ]; norm_num⟩, hsub, hrange, h1, fun k => ?_, ?_⟩
    · fin_cases k
      exacts [h3.symm ▸ hB3, h0.symm ▸ hB0]
    · rintro A (rfl | rfl | rfl)
      exacts [Or.inr ⟨0, h3.symm⟩, Or.inr ⟨1, h0.symm⟩, Or.inl rfl]

end FloerAnalysis.BP
