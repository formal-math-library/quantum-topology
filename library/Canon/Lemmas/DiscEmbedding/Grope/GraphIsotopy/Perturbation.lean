/-
Generic perturbations of families of arcs in spaces of dimension above three.
-/
import Canon.Lemmas.DiscEmbedding.GeneralPosition
import Canon.Lemmas.DiscEmbedding.GeneralPositionCutoff
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# Families of arcs in general position

A family `h (t, s)` of curves in a vector space `F` of dimension at least four is pushed by
`ρ t * μ s • (a + s • b)`.  For almost every pair `(a, b)` the pushed curves have no coincidence
involving a pushed point, have nonzero velocity at pushed points, and miss at pushed points any
given countable family of differentiable curves: each failure determines one of the two vectors
from the other and three real numbers.

## Main definitions

* `DiscEmbedding.pushArcs`: the pushed family.

## Main results

* `DiscEmbedding.exists_pushArcs`: small generic pushes.
-/

open Set Filter MeasureTheory Module
open scoped ContDiff Topology

noncomputable section

namespace DiscEmbedding

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The family of curves `h` pushed along `ρ t * μ s • (a + s • b)`. -/
def pushArcs (h : ℝ → ℝ → F) (ρ μ : ℝ → ℝ) (v : F × F) (t s : ℝ) : F :=
  h t s + (ρ t * μ s) • (v.1 + s • v.2)

/-- A push vanishes where one of its two factors does. -/
theorem pushArcs_of_eq_zero {h : ℝ → ℝ → F} {ρ μ : ℝ → ℝ} {v : F × F} {t s : ℝ}
    (hz : ρ t = 0 ∨ μ s = 0) : pushArcs h ρ μ v t s = h t s := by
  rcases hz with hz | hz <;> simp [pushArcs, hz]

/-- The velocity of a pushed curve. -/
theorem hasDerivAt_pushArcs {h : ℝ → ℝ → F} {ρ μ : ℝ → ℝ} (v : F × F) {t s : ℝ}
    (hh : DifferentiableAt ℝ (h t) s) (hμ : DifferentiableAt ℝ μ s) :
    HasDerivAt (pushArcs h ρ μ v t)
      (deriv (h t) s + (ρ t * deriv μ s) • (v.1 + s • v.2) + (ρ t * μ s) • v.2) s := by
  have h2 : HasDerivAt (fun u : ℝ => v.1 + u • v.2) v.2 s := by
    simpa using ((hasDerivAt_id s).smul_const v.2).const_add v.1
  refine (hh.hasDerivAt.add ((hμ.hasDerivAt.const_mul (ρ t)).smul h2)).congr_deriv ?_
  abel

variable [FiniteDimensional ℝ F]

/-- **Small generic pushes.**  In dimension at least four, arbitrarily small pushes of a smooth
family of curves separate the pushed points from every other point of their curves and from
countably many given curves, and make the pushed points regular. -/
theorem exists_pushArcs (hdim : 3 < finrank ℝ F) {h : ℝ → ℝ → F} {ρ μ : ℝ → ℝ}
    (hh : ContDiff ℝ ∞ fun p : ℝ × ℝ => h p.1 p.2) (hρ : ContDiff ℝ ∞ ρ) (hμ : ContDiff ℝ ∞ μ)
    {ι : Type*} [Countable ι] (u : ι → ℝ → F) (O : ι → Set ℝ) (hO : ∀ i, IsOpen (O i))
    (hu : ∀ i, DifferentiableOn ℝ (u i) (O i)) {ε : ℝ} (hε : 0 < ε) :
    ∃ v : F × F, ‖v‖ < ε ∧
      (∀ t s s', ρ t ≠ 0 → μ s ≠ 0 → pushArcs h ρ μ v t s = pushArcs h ρ μ v t s' → s = s') ∧
      (∀ t s, ρ t ≠ 0 → μ s ≠ 0 → deriv (pushArcs h ρ μ v t) s ≠ 0) ∧
      ∀ t s, ρ t ≠ 0 → μ s ≠ 0 → ∀ i, ∀ r ∈ O i, pushArcs h ρ μ v t s ≠ u i r := by
  borelize (F × F)
  set ν : Measure (F × F) := Measure.addHaar
  have hdh : ∀ t, ContDiff ℝ ∞ (h t) := fun t => hh.comp (contDiff_prodMk_right t)
  have hdh' : ContDiff ℝ ∞ fun p : ℝ × ℝ => deriv (h p.1) p.2 := by
    have e : (fun p : ℝ × ℝ => deriv (h p.1) p.2) =
        fun p => fderiv ℝ (fun q : ℝ × ℝ => h q.1 q.2) p (0, 1) := funext fun p => by
      refine ((hh.differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt (f := fun r => (p.1, r))
        p.2 ?_).deriv
      exact (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
    rw [e]
    exact (hh.fderiv_right (by simp)).clm_apply contDiff_const
  have hhd : Differentiable ℝ fun p : ℝ × ℝ => h p.1 p.2 := hh.differentiable (by simp)
  have hh'd : Differentiable ℝ fun p : ℝ × ℝ => deriv (h p.1) p.2 := hdh'.differentiable (by simp)
  have hρd : Differentiable ℝ ρ := hρ.differentiable (by simp)
  have hμd : Differentiable ℝ μ := hμ.differentiable (by simp)
  have hμ'd : Differentiable ℝ (deriv μ) :=
    (contDiff_infty_iff_deriv.1 hμ).2.differentiable (by simp)
  -- the parameters are `((t, s), (s', w))`; two open pieces for coincidences
  set S₁ : Set ((ℝ × ℝ) × ℝ × F) := {p | ρ p.1.1 ≠ 0 ∧ μ p.1.2 - μ p.2.1 ≠ 0}
  set g₁ : (ℝ × ℝ) × ℝ × F → F × F := fun p =>
    (-(μ p.1.2 - μ p.2.1)⁻¹ • ((ρ p.1.1)⁻¹ • (h p.1.1 p.1.2 - h p.1.1 p.2.1) +
      (μ p.1.2 * p.1.2 - μ p.2.1 * p.2.1) • p.2.2), p.2.2)
  set S₂ : Set ((ℝ × ℝ) × ℝ × F) := {p | ρ p.1.1 ≠ 0 ∧ μ p.1.2 * p.1.2 - μ p.2.1 * p.2.1 ≠ 0}
  set g₂ : (ℝ × ℝ) × ℝ × F → F × F := fun p =>
    (p.2.2, -(μ p.1.2 * p.1.2 - μ p.2.1 * p.2.1)⁻¹ •
      ((ρ p.1.1)⁻¹ • (h p.1.1 p.1.2 - h p.1.1 p.2.1) + (μ p.1.2 - μ p.2.1) • p.2.2))
  -- two for velocities
  set S₃ : Set ((ℝ × ℝ) × F) := {p | ρ p.1.1 ≠ 0 ∧ deriv μ p.1.2 ≠ 0}
  set g₃ : (ℝ × ℝ) × F → F × F := fun p =>
    (-(deriv μ p.1.2)⁻¹ • ((ρ p.1.1)⁻¹ • deriv (h p.1.1) p.1.2 +
      (deriv μ p.1.2 * p.1.2 + μ p.1.2) • p.2), p.2)
  set S₄ : Set ((ℝ × ℝ) × F) := {p | ρ p.1.1 ≠ 0 ∧ μ p.1.2 ≠ 0}
  set g₄ : (ℝ × ℝ) × F → F × F := fun p =>
    (p.2, -(deriv μ p.1.2 * p.1.2 + μ p.1.2)⁻¹ •
      ((ρ p.1.1)⁻¹ • deriv (h p.1.1) p.1.2 + deriv μ p.1.2 • p.2))
  -- one for each given curve
  set S₅ : ι → Set ((ℝ × ℝ) × ℝ × F) := fun i =>
    {p | (ρ p.1.1 ≠ 0 ∧ μ p.1.2 ≠ 0) ∧ p.2.1 ∈ O i}
  set g₅ : ι → (ℝ × ℝ) × ℝ × F → F × F := fun i p =>
    ((ρ p.1.1 * μ p.1.2)⁻¹ • (u i p.2.1 - h p.1.1 p.1.2) - p.1.2 • p.2.2, p.2.2)
  have hn₃ : finrank ℝ ((ℝ × ℝ) × ℝ × F) < finrank ℝ (F × F) := by simp; omega
  have hn₂ : finrank ℝ ((ℝ × ℝ) × F) < finrank ℝ (F × F) := by simp; omega
  have cρ : Continuous ρ := hρ.continuous
  have cμ : Continuous μ := hμ.continuous
  have cμ' : Continuous (deriv μ) := hμ'd.continuous
  have n₁ : ν (g₁ '' S₁) = 0 := by
    refine measure_image_eq_zero_of_finrank_lt ν ?_ ?_ hn₃
    · exact (isOpen_ne_fun (by fun_prop) continuous_const).inter
        (isOpen_ne_fun (by fun_prop) continuous_const)
    · intro p hp
      have d : DifferentiableAt ℝ (fun q : (ℝ × ℝ) × ℝ × F => h q.1.1 q.1.2 - h q.1.1 q.2.1) p :=
        ((hhd _).comp p (f := fun q : (ℝ × ℝ) × ℝ × F => (q.1.1, q.1.2)) (by fun_prop)).sub
          ((hhd _).comp p (f := fun q : (ℝ × ℝ) × ℝ × F => (q.1.1, q.2.1)) (by fun_prop))
      exact DifferentiableAt.differentiableWithinAt (by fun_prop (disch := first | exact hp.1 | exact hp.2))
  have n₂ : ν (g₂ '' S₂) = 0 := by
    refine measure_image_eq_zero_of_finrank_lt ν ?_ ?_ hn₃
    · exact (isOpen_ne_fun (by fun_prop) continuous_const).inter
        (isOpen_ne_fun (by fun_prop) continuous_const)
    · intro p hp
      have d : DifferentiableAt ℝ (fun q : (ℝ × ℝ) × ℝ × F => h q.1.1 q.1.2 - h q.1.1 q.2.1) p :=
        ((hhd _).comp p (f := fun q : (ℝ × ℝ) × ℝ × F => (q.1.1, q.1.2)) (by fun_prop)).sub
          ((hhd _).comp p (f := fun q : (ℝ × ℝ) × ℝ × F => (q.1.1, q.2.1)) (by fun_prop))
      exact DifferentiableAt.differentiableWithinAt (by fun_prop (disch := first | exact hp.1 | exact hp.2))
  have n₃ : ν (g₃ '' S₃) = 0 := by
    refine measure_image_eq_zero_of_finrank_lt ν ?_ ?_ hn₂
    · exact (isOpen_ne_fun (by fun_prop) continuous_const).inter
        (isOpen_ne_fun (by fun_prop) continuous_const)
    · intro p hp
      have d : DifferentiableAt ℝ (fun q : (ℝ × ℝ) × F => deriv (h q.1.1) q.1.2) p :=
        (hh'd _).comp p (f := fun q : (ℝ × ℝ) × F => q.1) (by fun_prop)
      exact DifferentiableAt.differentiableWithinAt (by fun_prop (disch := first | exact hp.1 | exact hp.2))
  have n₄ : ν (g₄ '' (S₄ ∩ {p | deriv μ p.1.2 * p.1.2 + μ p.1.2 ≠ 0})) = 0 := by
    refine measure_image_eq_zero_of_finrank_lt ν ?_ ?_ hn₂
    · exact ((isOpen_ne_fun (by fun_prop) continuous_const).inter
        (isOpen_ne_fun (by fun_prop) continuous_const)).inter
          (isOpen_ne_fun (by fun_prop) continuous_const)
    · intro p hp
      have d : DifferentiableAt ℝ (fun q : (ℝ × ℝ) × F => deriv (h q.1.1) q.1.2) p :=
        (hh'd _).comp p (f := fun q : (ℝ × ℝ) × F => q.1) (by fun_prop)
      exact DifferentiableAt.differentiableWithinAt (by fun_prop (disch := first | exact hp.1.1 | exact hp.2))
  have n₅ : ∀ i, ν (g₅ i '' S₅ i) = 0 := fun i => by
    refine measure_image_eq_zero_of_finrank_lt ν ?_ ?_ hn₃
    · exact ((isOpen_ne_fun (by fun_prop) continuous_const).inter
        (isOpen_ne_fun (by fun_prop) continuous_const)).inter ((hO i).preimage (by fun_prop))
    · intro p hp
      have d : DifferentiableAt ℝ (fun q : (ℝ × ℝ) × ℝ × F => u i q.2.1 - h q.1.1 q.1.2) p :=
        (((hu i).differentiableAt ((hO i).mem_nhds hp.2)).comp p
          (f := fun q : (ℝ × ℝ) × ℝ × F => q.2.1) (by fun_prop)).sub
          ((hhd _).comp p (f := fun q : (ℝ × ℝ) × ℝ × F => q.1) (by fun_prop))
      exact DifferentiableAt.differentiableWithinAt
        (by fun_prop (disch := exact mul_ne_zero hp.1.1 hp.1.2))
  set bad : Set (F × F) := g₁ '' S₁ ∪ g₂ '' S₂ ∪ g₃ '' S₃ ∪
    g₄ '' (S₄ ∩ {p | deriv μ p.1.2 * p.1.2 + μ p.1.2 ≠ 0}) ∪ ⋃ i, g₅ i '' S₅ i
  have hbad : ν bad = 0 := measure_union_null
    (measure_union_null (measure_union_null (measure_union_null n₁ n₂) n₃) n₄)
    (measure_iUnion_null n₅)
  obtain ⟨v, hv, hvbad⟩ : ∃ v ∈ Metric.ball (0 : F × F) ε, v ∉ bad := by
    by_contra hc
    push Not at hc
    exact (Metric.isOpen_ball.measure_pos ν (Metric.nonempty_ball.2 hε)).ne'
      (measure_mono_null hc hbad)
  simp only [bad, mem_union, mem_iUnion, not_or, not_exists] at hvbad
  obtain ⟨⟨⟨⟨b₁, b₂⟩, b₃⟩, b₄⟩, b₅⟩ := hvbad
  obtain ⟨a, b⟩ := v
  refine ⟨(a, b), mem_ball_zero_iff.1 hv, fun t s s' ht hs heq => ?_, fun t s ht hs hd => ?_,
    fun t s ht hs i r hr heq => ?_⟩
  · set A := μ s - μ s' with hA
    set B := μ s * s - μ s' * s' with hB
    have key : (ρ t)⁻¹ • (h t s - h t s') + (A • a + B • b) = 0 := by
      have hz := sub_eq_zero.2 heq
      simp only [pushArcs] at hz
      linear_combination (norm := skip) (ρ t)⁻¹ • hz
      simp only [hA, hB, smul_sub, smul_add, smul_smul, smul_zero]
      match_scalars <;> field_simp <;> ring
    by_cases hA0 : A = 0
    · by_cases hB0 : B = 0
      · have : μ s * (s - s') = 0 := by
          rw [hA, sub_eq_zero] at hA0
          rw [hB, ← hA0] at hB0
          linarith
        exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hs)
      · refine absurd ⟨((t, s), s', a), ⟨ht, hB0⟩, Prod.ext rfl ?_⟩ b₂
        show -B⁻¹ • ((ρ t)⁻¹ • (h t s - h t s') + A • a) = b
        rw [show (ρ t)⁻¹ • (h t s - h t s') + A • a = -(B • b) from
          eq_neg_of_add_eq_zero_left (by rw [add_assoc]; exact key)]
        simp [smul_smul, hB0]
    · refine absurd ⟨((t, s), s', b), ⟨ht, hA0⟩, Prod.ext ?_ rfl⟩ b₁
      show -A⁻¹ • ((ρ t)⁻¹ • (h t s - h t s') + B • b) = a
      rw [show (ρ t)⁻¹ • (h t s - h t s') + B • b = -(A • a) from
        eq_neg_of_add_eq_zero_left (by rw [add_assoc, add_comm (B • b)]; exact key)]
      simp [smul_smul, hA0]
  · rw [(hasDerivAt_pushArcs (a, b) ((hdh t).differentiable (by simp) s) (hμd s)).deriv] at hd
    set A := deriv μ s with hA
    set B := deriv μ s * s + μ s with hB
    have key : (ρ t)⁻¹ • deriv (h t) s + (A • a + B • b) = 0 := by
      linear_combination (norm := skip) (ρ t)⁻¹ • hd
      simp only [hA, hB, smul_add, smul_smul, smul_zero]
      match_scalars <;> field_simp <;> ring
    by_cases hA0 : A = 0
    · have hB0 : B ≠ 0 := by rw [hB, ← hA, hA0, zero_mul, zero_add]; exact hs
      refine b₄ ⟨((t, s), a), ⟨⟨ht, hs⟩, hB0⟩, Prod.ext rfl ?_⟩
      show -B⁻¹ • ((ρ t)⁻¹ • deriv (h t) s + A • a) = b
      rw [show (ρ t)⁻¹ • deriv (h t) s + A • a = -(B • b) from
        eq_neg_of_add_eq_zero_left (by rw [add_assoc]; exact key)]
      simp [smul_smul, hB0]
    · refine b₃ ⟨((t, s), b), ⟨ht, hA0⟩, Prod.ext ?_ rfl⟩
      show -A⁻¹ • ((ρ t)⁻¹ • deriv (h t) s + B • b) = a
      rw [show (ρ t)⁻¹ • deriv (h t) s + B • b = -(A • a) from
        eq_neg_of_add_eq_zero_left (by rw [add_assoc, add_comm (B • b)]; exact key)]
      simp [smul_smul, hA0]
  · refine b₅ i ⟨((t, s), r, b), ⟨⟨ht, hs⟩, hr⟩, Prod.ext ?_ rfl⟩
    show (ρ t * μ s)⁻¹ • (u i r - h t s) - s • b = a
    rw [← heq]
    simp only [pushArcs]
    match_scalars <;> field_simp <;> ring

end DiscEmbedding
