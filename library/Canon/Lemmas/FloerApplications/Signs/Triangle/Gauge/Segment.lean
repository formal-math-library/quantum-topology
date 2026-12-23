/-
The segment between two operators in close gauges is a continuous path near the first.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Gauge.Interpolate
import Canon.Lemmas.Analysis.Calculus.EndomorphismProduct
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Paths of operators in gauges

For two operators in gauges that are close in the values of the gauges and of the weighted terms
of order zero, the members of the interpolation stay near the first, and the fields and the
potentials vary continuously, uniformly on the triangle.

## Main results

* `FarFloer.Signs.IsGaugedFields.exists_dataBound`: the weighted data of a member are bounded.
* `FarFloer.Signs.IsGaugedFields.segment_near`: the segment stays near its first member.
* `FarFloer.Signs.IsGaugedFields.isTriangleSupContinuous_segmentPotential`: the potentials vary
  continuously.
* `FarFloer.Signs.IsGaugedFields.isSupContinuous_gaugeSegment`: so do the fields and their inverses.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer FloerAnalysis.Orientation
open FarFloer.ContactIndependence (triangleStrip triangleWeight cornerPoint scaleBy)

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {a b c : Fin d → ℝ} {m : ℝ × ℝ → ℂ}
  {Q₀ B₀ Q₁ B₁ : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}

/-- A point of a segment seen from its first end. -/
private theorem segment_sub {V : Type*} [AddCommGroup V] [Module ℝ V] (u : ℝ) (x y : V) :
    (1 - u) • x + u • y - x = u • (y - x) := by
  module

section Ring

variable {A : Type*} [Ring A] [Module ℝ A] (hl : ∀ (r : ℝ) (x y : A), r • x * y = r • (x * y))
  (hr : ∀ (r : ℝ) (x y : A), x * r • y = r • (x * y)) (u ρ : ℝ)
include hr

/-- The weight passes to the right factors of the potential of a segment. -/
private theorem smul_segment_potential (i a₀ a₁ g₀ g₁ l l₀ l₁ d₀ d₁ s x₀ x₁ : A) :
    ρ • (i * ((1 - u) • (a₀ * g₀ + (l - l₀) * d₀) + u • (a₁ * g₁ + (l - l₁) * d₁) +
      s * ((1 - u) • ((l₀ - l) * x₀) + u • ((l₁ - l) * x₁)))) =
    i * ((1 - u) • (a₀ * ρ • g₀ + (l - l₀) * ρ • d₀) + u • (a₁ * ρ • g₁ + (l - l₁) * ρ • d₁) +
      s * ((1 - u) • ((l₀ - l) * ρ • x₀) + u • ((l₁ - l) * ρ • x₁))) := by
  simp only [← hr, smul_add, smul_comm ρ (1 - u), smul_comm ρ u]

include hl

/-- The weighted difference of an interpolated term and the first one. -/
private theorem smul_segment_term_sub {i q₀ q₁ : A} (hq : ((1 - u) • q₀ + u • q₁) * i = 1)
    (b₀ b₁ l l₀ l₁ s : A) :
    ρ • (((1 - u) • (b₀ * q₀) + u • (b₁ * q₁) +
      s * ((1 - u) • ((l₀ - l) * (b₀ * q₀)) + u • ((l₁ - l) * (b₁ * q₁)))) * i - b₀) =
    (u • (ρ • (b₁ - b₀) * q₁) + s * ((1 - u) • ((l₀ - l) * (ρ • b₀ * q₀)) +
      u • ((l₁ - l) * (ρ • b₁ * q₁)))) * i := by
  have e : b₀ = ((1 - u) • (b₀ * q₀) + u • (b₀ * q₁)) * i := by
    rw [← hr, ← hr, ← mul_add, mul_assoc, hq, mul_one]
  refine Eq.trans (congrArg (ρ • ·) ((congrArg _ e).trans (sub_mul _ _ i).symm)) ?_
  rw [← hl]
  refine congrArg (· * i) ?_
  simp only [hl, hr, smul_add, smul_sub, sub_mul, mul_add, mul_sub]
  module

end Ring

/-- Scaling by a number of modulus at most one is bounded by the structure. -/
theorem norm_scaleBy_le {z : ℂ} (hz : ‖z‖ ≤ 1) (A : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) :
    ‖scaleBy z A‖ ≤ 1 + ‖A‖ := by
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [norm_smul, Real.norm_eq_abs]
  · exact mul_le_one₀ ((Complex.abs_re_le_norm z).trans hz) (norm_nonneg _)
      ContinuousLinearMap.norm_id_le
  · exact mul_le_of_le_one_left (norm_nonneg _) ((Complex.abs_im_le_norm z).trans hz)

/-- The structures that close fields carry `i` to are close. -/
theorem norm_gaugedLead_sub_le {P R : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {p : ℝ × ℝ}
    {C δ : ℝ} (hI : ‖FloerAnalysis.Gauge.mulI d‖ ≤ C) (hP : IsUnit (P p)) (hR : IsUnit (R p))
    (hPn : ‖P p‖ ≤ C) (hPi : ‖Ring.inverse (P p)‖ ≤ C) (hRi : ‖Ring.inverse (R p)‖ ≤ C)
    (h : ‖R p - P p‖ ≤ δ) :
    ‖gaugedLead R p - gaugedLead P p‖ ≤ δ * C * C + C * C * (C * δ * C) := by
  have hC : 0 ≤ C := (norm_nonneg _).trans hI
  have hδ : 0 ≤ δ := (norm_nonneg _).trans h
  have e : gaugedLead R p - gaugedLead P p =
      (R p - P p) * FloerAnalysis.Gauge.mulI d * Ring.inverse (R p) +
        P p * FloerAnalysis.Gauge.mulI d *
          (Ring.inverse (P p) * (P p - R p) * Ring.inverse (R p)) := by
    have h2 : Ring.inverse (P p) * (P p - R p) * Ring.inverse (R p) =
        Ring.inverse (R p) - Ring.inverse (P p) := by
      rw [mul_sub, Ring.inverse_mul_cancel _ hP, sub_mul, one_mul, mul_assoc,
        Ring.mul_inverse_cancel _ hR, mul_one]
    rw [h2, gaugedLead, gaugedLead, sub_mul (R p), sub_mul, mul_sub]
    abel
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans
      (mul_le_mul h hI (norm_nonneg _) hδ)) hRi (norm_nonneg _) (by positivity))
  · exact (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans
      (mul_le_mul hPn hI (norm_nonneg _) hC)) ((norm_mul_le _ _).trans
        (mul_le_mul ((norm_mul_le _ _).trans (mul_le_mul hPi
          (by rw [norm_sub_rev]; exact h) (norm_nonneg _) hC)) hRi (norm_nonneg _)
            (by positivity))) (norm_nonneg _) (by positivity))

namespace IsGaugedFields

/-- **The segment stays near its first member**, in the values of the structures and of the
weighted terms, by a multiple of the distance of its ends. -/
theorem segment_near (h₀ : IsGaugedFields a b c Q₀ B₀) (h₁ : IsGaugedFields a b c Q₁ B₁)
    (hm : ∀ p ∈ triangleStrip, ‖m p‖ ≤ 1) {C δ : ℝ} (hC1 : 1 ≤ C)
    (hI : ‖FloerAnalysis.Gauge.mulI d‖ ≤ C) (hδ : δ ≤ 1) (hCδ : C * δ ≤ 1 / 2)
    (hb : ∀ p ∈ triangleStrip, ‖Q₀ p‖ ≤ C ∧ ‖Ring.inverse (Q₀ p)‖ ≤ C ∧
      ‖triangleWeight p • B₀ p‖ ≤ C)
    (hclose : ∀ p ∈ triangleStrip, ‖Q₁ p - Q₀ p‖ ≤ δ ∧
      ‖triangleWeight p • (B₁ p - B₀ p)‖ ≤ δ)
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) {p : ℝ × ℝ} (hp : p ∈ triangleStrip) :
    ‖gaugedLead (gaugeSegment Q₀ Q₁ u) p - gaugedLead Q₀ p‖ ≤ 32 * C ^ 4 * δ ∧
      ‖triangleWeight p • (segmentTerm m Q₀ B₀ Q₁ B₁ u p - B₀ p)‖ ≤ 3000 * C ^ 10 * δ := by
  set Q := gaugeSegment Q₀ Q₁ u with hQdef
  obtain ⟨hn, hi, hB⟩ := hb p hp
  obtain ⟨hQ, hBd⟩ := hclose p hp
  have hC : 0 < C := lt_of_lt_of_le one_pos hC1
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans hQ
  have hu₀ := h₀.isUnit p hp
  have hd : ‖Q p - Q₀ p‖ ≤ δ := by
    rw [show Q p - Q₀ p = u • (Q₁ p - Q₀ p) from segment_sub _ _ _, norm_smul,
      Real.norm_of_nonneg hu.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hu.2).trans hQ
  obtain ⟨hQu, hQi⟩ := isUnit_and_norm_inverse_le (x := Q p) hu₀ hi
    ((mul_le_mul_of_nonneg_left hd hC.le).trans hCδ)
  obtain ⟨-, hQi₁⟩ := isUnit_and_norm_inverse_le (x := Q₁ p) hu₀ hi
    ((mul_le_mul_of_nonneg_left hQ hC.le).trans hCδ)
  have h2C : C ≤ 2 * C := by linarith
  have key : ∀ R : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ), IsUnit (R p) →
      ‖Ring.inverse (R p)‖ ≤ 2 * C → ‖R p - Q₀ p‖ ≤ δ →
      ‖gaugedLead R p - gaugedLead Q₀ p‖ ≤ 32 * C ^ 4 * δ := fun R hR hRi hRd => by
    refine (norm_gaugedLead_sub_le (hI.trans h2C) hu₀ hR (hn.trans h2C) (hi.trans h2C) hRi
      hRd).trans ?_
    nlinarith [mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hC1 (show 2 ≤ 4 by norm_num)) hδ0]
  have hA := key Q hQu hQi hd
  have hA₁ := key Q₁ (h₁.isUnit p hp) hQi₁ hQ
  refine ⟨hA, ?_⟩
  set A := gaugedLead Q p with hAdef
  have hAn : ‖A‖ ≤ 4 * C ^ 3 := by
    refine ((norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans (mul_le_mul
      (show ‖Q p‖ ≤ 2 * C by linarith [norm_le_norm_add_norm_sub' (Q p) (Q₀ p)]) hI
        (norm_nonneg _) (by positivity))) hQi (norm_nonneg _) (by positivity))).trans
      (le_of_eq (by ring))
  -- the difference
  set ρ := triangleWeight p
  set X₀ := ρ • B₀ p * Q₀ p
  set X₁ := ρ • B₁ p * Q₁ p
  have hQ₁n : ‖Q₁ p‖ ≤ 2 * C := by linarith [norm_le_norm_add_norm_sub' (Q₁ p) (Q₀ p)]
  have hX₀ : ‖X₀‖ ≤ C * C :=
    (norm_mul_le _ _).trans (mul_le_mul hB hn (norm_nonneg _) hC.le)
  have hX₁ : ‖X₁‖ ≤ 2 * C * (2 * C) := by
    refine (norm_mul_le _ _).trans (mul_le_mul ?_ hQ₁n (norm_nonneg _) (by positivity))
    rw [show ρ • B₁ p = ρ • (B₁ p - B₀ p) + ρ • B₀ p by module]
    exact (norm_add_le _ _).trans (by linarith)
  have e : ρ • (segmentTerm m Q₀ B₀ Q₁ B₁ u p - B₀ p) =
      (u • (ρ • (B₁ p - B₀ p) * Q₁ p) + scaleBy (m p) A *
        ((1 - u) • ((gaugedLead Q₀ p - A) * X₀) + u • ((gaugedLead Q₁ p - A) * X₁))) *
          Ring.inverse (Q p) :=
    smul_segment_term_sub smul_mul_field mul_smul_field u ρ (Ring.mul_inverse_cancel _ hQu)
      (B₀ p) (B₁ p) A (gaugedLead Q₀ p) (gaugedLead Q₁ p) (scaleBy (m p) A)
  rw [e]
  have hS : ‖scaleBy (m p) A‖ ≤ 5 * C ^ 3 := by
    linarith [norm_scaleBy_le (hm p hp) A, one_le_pow₀ (n := 3) hC1]
  have hD₀ : ‖gaugedLead Q₀ p - A‖ ≤ 32 * C ^ 4 * δ := by rwa [norm_sub_rev]
  have hD₁ : ‖gaugedLead Q₁ p - A‖ ≤ 64 * C ^ 4 * δ :=
    (norm_sub_le_norm_sub_add_norm_sub _ (gaugedLead Q₀ p) _).trans (by linarith)
  have hsm : ∀ {t K : ℝ} {w : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}, 0 ≤ t → t ≤ 1 → ‖w‖ ≤ K →
      ‖t • w‖ ≤ K := fun {t K w} h0 h1 hw => by
    rw [norm_smul, Real.norm_of_nonneg h0]
    exact (mul_le_of_le_one_left (norm_nonneg _) h1).trans hw
  calc _ ≤ (δ * (2 * C) + 5 * C ^ 3 * (32 * C ^ 4 * δ * (C * C) +
        64 * C ^ 4 * δ * (2 * C * (2 * C)))) * (2 * C) := by
        refine (norm_mul_le _ _).trans (mul_le_mul ((norm_add_le _ _).trans (add_le_add
          (hsm hu.1 hu.2 ((norm_mul_le _ _).trans (mul_le_mul hBd hQ₁n (norm_nonneg _) hδ0)))
          ((norm_mul_le _ _).trans (mul_le_mul hS ((norm_add_le _ _).trans (add_le_add
            (hsm (by linarith [hu.2]) (by linarith [hu.1]) ((norm_mul_le _ _).trans
              (mul_le_mul hD₀ hX₀ (norm_nonneg _) (by positivity))))
            (hsm hu.1 hu.2 ((norm_mul_le _ _).trans
              (mul_le_mul hD₁ hX₁ (norm_nonneg _) (by positivity))))))
            (norm_nonneg _) (by positivity))))) hQi (norm_nonneg _) (by positivity))
    _ ≤ 3000 * C ^ 10 * δ := by
      have h9 : C ^ 2 ≤ C ^ 10 := pow_le_pow_right₀ hC1 (by norm_num)
      nlinarith [mul_le_mul_of_nonneg_right h9 hδ0, mul_nonneg (pow_nonneg hC.le 10) hδ0]

/-- The two fields, their inverses and the weighted terms of the potentials are bounded. -/
theorem exists_dataBound (h : IsGaugedFields a b c Q₀ B₀) :
    ∃ C, 1 ≤ C ∧ ∀ p ∈ triangleStrip, ‖Q₀ p‖ ≤ C ∧ ‖Ring.inverse (Q₀ p)‖ ≤ C ∧
      ‖triangleWeight p • B₀ p‖ ≤ C ∧ ‖triangleWeight p • gaugedPotential Q₀ B₀ p‖ ≤ C ∧
      ‖triangleWeight p • fderivWithin ℝ Q₀ strip p (0, 1)‖ ≤ C := by
  obtain ⟨C₁, hC₁1, hC₁⟩ := h.exists_bound
  obtain ⟨C₂, hC₂⟩ := h.isPotential.exists_bound
  obtain ⟨C₃, hC₃⟩ := h.exists_weightedBound
  set C₀ := max C₁ (max C₂ C₃)
  refine ⟨C₀, hC₁1.trans (le_max_left _ _), fun p hp => ⟨(hC₁ p hp).1.trans (le_max_left _ _),
    (hC₁ p hp).2.trans (le_max_left _ _), (hC₃ p hp).1.trans ?_, (hC₂ p hp).trans ?_,
    (hC₃ p hp).2.trans ?_⟩⟩
  exacts [(le_max_right _ _).trans (le_max_right _ _), (le_max_left _ _).trans (le_max_right _ _),
    (le_max_right _ _).trans (le_max_right _ _)]

/-- The fields of a segment and their inverses vary continuously, uniformly on the triangle. -/
theorem isSupContinuous_gaugeSegment (h₀ : IsGaugedFields a b c Q₀ B₀)
    (h₁ : IsGaugedFields a b c Q₁ B₁) {C δ : ℝ}
    (hC : ∀ p ∈ triangleStrip, ‖Q₁ p - Q₀ p‖ ≤ δ ∧ ‖Ring.inverse (Q₀ p)‖ ≤ C)
    (hδ : C * δ ≤ 1 / 2) :
    IsSupContinuous (fun u => extendOne (gaugeSegment Q₀ Q₁ u)) (Icc 0 1) ∧
      IsSupContinuous (fun u => extendOne fun p => Ring.inverse (gaugeSegment Q₀ Q₁ u p))
        (Icc 0 1) := by
  have hu : ∀ u ∈ Icc (0 : ℝ) 1, ∀ p ∈ strip, IsUnit (extendOne (gaugeSegment Q₀ Q₁ u) p) ∧
      ‖Ring.inverse (extendOne (gaugeSegment Q₀ Q₁ u) p)‖ ≤
        max (2 * C) ‖(1 : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))‖ := fun u hu p _ => by
    by_cases hp : p ∈ triangleStrip
    · rw [extendOne_of_mem hp]
      obtain ⟨h', hi⟩ := isUnit_and_norm_inverse_le (x := gaugeSegment Q₀ Q₁ u p)
        (h₀.isUnit p hp) (hC p hp).2 (by
          rw [show gaugeSegment Q₀ Q₁ u p - Q₀ p = u • (Q₁ p - Q₀ p) from segment_sub _ _ _,
            norm_smul, Real.norm_of_nonneg hu.1]
          exact (mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (norm_nonneg _) hu.2).trans
            (hC p hp).1) ((norm_nonneg _).trans (hC p hp).2)).trans hδ)
      exact ⟨h', hi.trans (le_max_left _ _)⟩
    · rw [extendOne_of_notMem hp, Ring.inverse_one]
      exact ⟨isUnit_one, le_max_right _ _⟩
  obtain ⟨K₀, -, hK₀⟩ := h₀.exists_bound
  obtain ⟨K₁, -, hK₁⟩ := h₁.exists_bound
  have hQ : IsSupContinuous (fun u => extendOne (gaugeSegment Q₀ Q₁ u)) (Icc 0 1) := by
    refine (isSupContinuous_segment (c := id) continuousOn_id (S := extendOne Q₀)
      (S' := extendOne Q₁) (C := max (K₁ + K₀) 0) fun p _ => ?_).congr fun u _ p _ => ?_
    · by_cases hp : p ∈ triangleStrip
      · rw [extendOne_of_mem hp, extendOne_of_mem hp]
        exact ((norm_sub_le _ _).trans (add_le_add (hK₁ p hp).1 (hK₀ p hp).1)).trans
          (le_max_left _ _)
      · simp [extendOne_of_notMem hp]
    · by_cases hp : p ∈ triangleStrip
      · simp only [extendOne_of_mem hp]
        rfl
      · simp only [extendOne_of_notMem hp, id]
        module
  refine ⟨hQ, (hQ.inverse (fun u hu' p hp => (hu u hu' p hp).1)
    fun u hu' => ⟨_, fun p hp => (hu u hu' p hp).2⟩).congr fun u _ p _ => ?_⟩
  by_cases hp : p ∈ triangleStrip
  · simp only [extendOne_of_mem hp]
  · simp only [extendOne_of_notMem hp, Ring.inverse_one]

/-- The endomorphisms of the fibre. -/
private abbrev EndV (d : ℕ) := (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)

/-- **The potentials of a segment vary continuously**, uniformly on the triangle after
multiplication by the weight. -/
theorem isTriangleSupContinuous_segmentPotential (h₀ : IsGaugedFields a b c Q₀ B₀)
    (h₁ : IsGaugedFields a b c Q₁ B₁) (hm : ∀ p ∈ triangleStrip, ‖m p‖ ≤ 1) {C δ : ℝ}
    (hC : ∀ p ∈ triangleStrip, ‖Q₁ p - Q₀ p‖ ≤ δ ∧ ‖Ring.inverse (Q₀ p)‖ ≤ C)
    (hδ : C * δ ≤ 1 / 2) :
    IsTriangleSupContinuous (fun u => gaugedPotential (gaugeSegment Q₀ Q₁ u)
      (segmentTerm m Q₀ B₀ Q₁ B₁ u)) (Icc 0 1) := by
  obtain ⟨C₀, hC₀1, hC₀⟩ := h₀.exists_dataBound
  obtain ⟨C₁, hC₁1, hC₁⟩ := h₁.exists_dataBound
  let val : ℝ × ℝ → (Fin 10 → EndV d) × ℂ := fun p =>
    (![Q₀ p, Ring.inverse (Q₀ p), Q₁ p, Ring.inverse (Q₁ p),
      triangleWeight p • gaugedPotential Q₀ B₀ p, triangleWeight p • gaugedPotential Q₁ B₁ p,
      triangleWeight p • fderivWithin ℝ Q₀ strip p (0, 1),
      triangleWeight p • fderivWithin ℝ Q₁ strip p (0, 1),
      triangleWeight p • (B₀ p * Q₀ p), triangleWeight p • (B₁ p * Q₁ p)], m p)
  let lead : EndV d → EndV d → EndV d := fun X Y => X * FloerAnalysis.Gauge.mulI d * Y
  let seg : ℝ → (Fin 10 → EndV d) × ℂ → EndV d := fun u D => (1 - u) • D.1 0 + u • D.1 2
  let Φ : ℝ → (Fin 10 → EndV d) × ℂ → EndV d := fun u D => Ring.inverse (seg u D) *
    ((1 - u) • (D.1 0 * D.1 4 +
        (lead (seg u D) (Ring.inverse (seg u D)) - lead (D.1 0) (D.1 1)) * D.1 6) +
      u • (D.1 2 * D.1 5 +
        (lead (seg u D) (Ring.inverse (seg u D)) - lead (D.1 2) (D.1 3)) * D.1 7) +
      scaleBy D.2 (lead (seg u D) (Ring.inverse (seg u D))) *
        ((1 - u) • ((lead (D.1 0) (D.1 1) - lead (seg u D) (Ring.inverse (seg u D))) * D.1 8) +
          u • ((lead (D.1 2) (D.1 3) - lead (seg u D) (Ring.inverse (seg u D))) * D.1 9)))
  set R := (C₀ + C₁) * (C₀ + C₁) + (C₀ + C₁) + 1
  set S : Set ((Fin 10 → EndV d) × ℂ) := Metric.closedBall 0 R ∩ {D | D.1 0 * D.1 1 = 1 ∧
    D.1 1 * D.1 0 = 1 ∧ ‖D.1 2 - D.1 0‖ ≤ δ ∧ ‖D.1 1‖ ≤ C}
  have hSc : IsCompact S := by
    refine (isCompact_closedBall _ _).inter_right ?_
    have hg : ∀ i, Continuous fun D : (Fin 10 → EndV d) × ℂ => D.1 i := fun i =>
      (continuous_apply i).comp continuous_fst
    exact (isClosed_eq ((hg 0).mul (hg 1)) continuous_const).inter
      ((isClosed_eq ((hg 1).mul (hg 0)) continuous_const).inter
        ((isClosed_le ((hg 2).sub (hg 0)).norm continuous_const).inter
          (isClosed_le (hg 1).norm continuous_const)))
  have hΦ : ContinuousOn (Function.uncurry Φ) (Icc (0 : ℝ) 1 ×ˢ S) := by
    have hg : ∀ i, ContinuousOn (fun a : ℝ × (Fin 10 → EndV d) × ℂ => a.2.1 i)
        (Icc (0 : ℝ) 1 ×ˢ S) :=
      fun i => ((continuous_apply i).comp (continuous_fst.comp continuous_snd)).continuousOn
    have ht : ContinuousOn (fun a : ℝ × (Fin 10 → EndV d) × ℂ => a.1) (Icc (0 : ℝ) 1 ×ˢ S) :=
      continuous_fst.continuousOn
    have ht' : ContinuousOn (fun a : ℝ × (Fin 10 → EndV d) × ℂ => 1 - a.1) (Icc (0 : ℝ) 1 ×ˢ S) :=
      (continuous_const.sub continuous_fst).continuousOn
    have hseg : ContinuousOn (fun a : ℝ × (Fin 10 → EndV d) × ℂ => seg a.1 a.2)
        (Icc (0 : ℝ) 1 ×ˢ S) := (ht'.smul (hg 0)).add (ht.smul (hg 2))
    have hinv : ContinuousOn (fun a : ℝ × (Fin 10 → EndV d) × ℂ => Ring.inverse (seg a.1 a.2))
        (Icc (0 : ℝ) 1 ×ˢ S) := fun a ha => by
      obtain ⟨-, h01, h10, hd, hi⟩ := ha.2
      have hunit : IsUnit (a.2.1 0) := ⟨⟨_, _, h01, h10⟩, rfl⟩
      have einv : Ring.inverse (a.2.1 0) = a.2.1 1 :=
        Ring.inverse_unit (⟨_, _, h01, h10⟩ : (EndV d)ˣ)
      obtain ⟨w, hw⟩ := (isUnit_and_norm_inverse_le (x := seg a.1 a.2) hunit (einv ▸ hi) (by
        rw [show seg a.1 a.2 - a.2.1 0 = a.1 • (a.2.1 2 - a.2.1 0) from segment_sub _ _ _,
          norm_smul, Real.norm_of_nonneg ha.1.1]
        exact (mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (norm_nonneg _) ha.1.2).trans hd)
          ((norm_nonneg _).trans hi)).trans hδ)).1
      exact (NormedRing.inverse_continuousAt w).comp_continuousWithinAt_of_eq (hseg a ha) hw.symm
    have hlead : ContinuousOn
        (fun a : ℝ × (Fin 10 → EndV d) × ℂ => lead (seg a.1 a.2) (Ring.inverse (seg a.1 a.2)))
        (Icc (0 : ℝ) 1 ×ˢ S) := (hseg.mul continuousOn_const).mul hinv
    have hL : ∀ i j, ContinuousOn (fun a : ℝ × (Fin 10 → EndV d) × ℂ => lead (a.2.1 i) (a.2.1 j))
        (Icc (0 : ℝ) 1 ×ˢ S) := fun i j => ((hg i).mul continuousOn_const).mul (hg j)
    have hz : ContinuousOn (fun a : ℝ × (Fin 10 → EndV d) × ℂ =>
        scaleBy a.2.2 (lead (seg a.1 a.2) (Ring.inverse (seg a.1 a.2)))) (Icc (0 : ℝ) 1 ×ˢ S) :=
      (((Complex.continuous_re.comp (continuous_snd.comp continuous_snd)).continuousOn.smul
        continuousOn_const)).add
        ((Complex.continuous_im.comp (continuous_snd.comp continuous_snd)).continuousOn.smul hlead)
    exact hinv.mul ((((ht'.smul (((hg 0).mul (hg 4)).add ((hlead.sub (hL 0 1)).mul (hg 6))))).add
      (ht.smul (((hg 2).mul (hg 5)).add ((hlead.sub (hL 2 3)).mul (hg 7))))).add
        (hz.mul ((ht'.smul (((hL 0 1).sub hlead).mul (hg 8))).add
          (ht.smul (((hL 2 3).sub hlead).mul (hg 9))))))
  have hval : ∀ p ∈ triangleStrip, val p ∈ S := fun p hp => by
    obtain ⟨a₁, a₂, a₃, a₄, a₅⟩ := hC₀ p hp
    obtain ⟨b₁, b₂, b₃, b₄, b₅⟩ := hC₁ p hp
    refine ⟨?_, Ring.mul_inverse_cancel _ (h₀.isUnit p hp),
      Ring.inverse_mul_cancel _ (h₀.isUnit p hp), (hC p hp).1, (hC p hp).2⟩
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
    have hR1 : C₀ + C₁ ≤ R := by nlinarith
    have hR2 : 1 ≤ R := by nlinarith
    have hR3 : C₀ * C₀ ≤ R := by nlinarith
    have hR4 : C₁ * C₁ ≤ R := by nlinarith
    refine max_le ((pi_norm_le_iff_of_nonneg (by linarith)).2 fun i => ?_) ((hm p hp).trans hR2)
    fin_cases i <;> simp only [val, Fin.reduceFinMk, Matrix.cons_val]
    · linarith
    · linarith
    · linarith
    · linarith
    · linarith
    · linarith
    · linarith
    · linarith
    · rw [← smul_mul_field]
      exact ((norm_mul_le _ _).trans (mul_le_mul a₃ a₁ (norm_nonneg _) (by linarith))).trans hR3
    · rw [← smul_mul_field]
      exact ((norm_mul_le _ _).trans (mul_le_mul b₃ b₁ (norm_nonneg _) (by linarith))).trans hR4
  have hdiff : ∀ {H : ℝ × ℝ → EndV d}, ContDiffOn ℝ ∞ H triangleStrip → ∀ p ∈ triangleStrip,
      DifferentiableWithinAt ℝ H strip p := fun hH p hp =>
    (differentiableWithinAt_inter (isOpen_compl_singleton.mem_nhds hp.2)).1
      ((hH p hp).differentiableWithinAt (by simp))
  have heq : ∀ u ∈ Icc (0 : ℝ) 1, ∀ p ∈ triangleStrip, triangleWeight p • gaugedPotential
      (gaugeSegment Q₀ Q₁ u) (segmentTerm m Q₀ B₀ Q₁ B₁ u) p = Φ u (val p) := fun u hu p hp => by
    have hQu : IsUnit (gaugeSegment Q₀ Q₁ u p) := by
      refine (isUnit_and_norm_inverse_le (h₀.isUnit p hp) (hC p hp).2 ?_).1
      rw [show gaugeSegment Q₀ Q₁ u p - Q₀ p = u • (Q₁ p - Q₀ p) from segment_sub _ _ _,
        norm_smul, Real.norm_of_nonneg hu.1]
      exact (mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (norm_nonneg _) hu.2).trans
        (hC p hp).1) ((norm_nonneg _).trans (hC p hp).2)).trans hδ
    exact (congrArg (triangleWeight p • ·) (gaugedPotential_segment hp.1
      (hdiff h₀.contDiffOn p hp) (hdiff h₁.contDiffOn p hp) (h₀.isUnit p hp) (h₁.isUnit p hp)
      ((mul_assoc _ _ _).trans ((congrArg _ (Ring.inverse_mul_cancel _ hQu)).trans
        (mul_one _))))).trans
      (smul_segment_potential mul_smul_field u (triangleWeight p) _ _ _ _ _ _ _ _ _ _ _ _ _)
  intro u₀ hu₀ ε hε
  obtain ⟨w, hw, hw'⟩ := hSc.mem_uniformity_of_prod hΦ hu₀ (Metric.dist_mem_uniformity hε)
  filter_upwards [hw, self_mem_nhdsWithin] with u hu huI p hp
  have hd : dist (Φ u (val p)) (Φ u₀ (val p)) < ε := hw' u hu (val p) (hval p hp)
  rw [dist_eq_norm, ← heq u huI p hp, ← heq u₀ hu₀ p hp] at hd
  rw [smul_sub]
  exact hd.le

end IsGaugedFields

end FarFloer.Signs
