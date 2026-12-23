import Canon.Lemmas.StrandChord.KZValues
import Canon.StrandChord.KZAssociator

/-!
# The factor of the Knizhnik–Zamolodchikov equation

The associator `StrandChord.kzAssociator` is got from the equation `dG/dz = (A / z + B / (z - 1)) G`
by putting for `A` and `B` two chords divided by `2 π i`. Some authors write the factor in the
equation, `dG/dz = c (A / z + B / (z - 1)) G` with `c = 1 / (2 π i)`, normalise its solutions by
`z ^ (c A)` and `(1 - z) ^ (c B)`, and put the chords themselves for `A` and `B`. Both ways lead to
the same element.

## Main results

* `Checks.KZFactor.evalChords_one_eq_kzAssociator`
-/

noncomputable section

namespace Checks.KZFactor

open KZ StrandChord.CompletedChordAlgebra
open KZAssociator (letter)

/-- The algebra of formal power series in two noncommuting variables. -/
abbrev Series : Type := GradedCompletion (FreeAlgebra.gradedPart ℂ (Fin 2))

/-- `G` solves `dG/dz = c (A / z + B / (z - 1)) G` on the domain between the singular points, and is
the product of a function analytic at the singular point `i`, with value `1` there, and the power
`z ^ (c A)` for `i = 0` or `(1 - z) ^ (c B)` for `i = 1`. -/
structure IsSolutionAt (c : ℂ) (i : Fin 2) (G : ℂ → Series) : Prop where
  hasDerivAt : ∀ z ∈ lens, ∀ w : FreeMonoid (Fin 2), HasDerivAt (fun t => wordCoeff w (G t))
    (wordCoeff w (c • (z⁻¹ • gen 0 + (z - 1)⁻¹ • gen 1) * G z)) z
  exists_eq : ∃ f : ℂ → Series, IsAnalyticNearZero f ∧ f 0 = 1 ∧ ∀ z ∈ lens,
    G z = f (![z, 1 - z] i) * GradedCompletion.exp (Complex.log (![z, 1 - z] i) • c • gen i)

/-- For the factor one, the solutions at `0` are those of the library. -/
theorem isSolutionAt_one_zero {G : ℂ → Series} : IsSolutionAt 1 0 G ↔ IsSolutionAtZero G :=
  ⟨fun h => by simpa [IsSolutionAtZero, IsSolution] using And.intro h.1 h.2,
    fun h => ⟨by simpa [IsSolution] using h.1, by simpa using h.2⟩⟩

/-- For the factor one, the solutions at `1` are those of the library. -/
theorem isSolutionAt_one_one {G : ℂ → Series} : IsSolutionAt 1 1 G ↔ IsSolutionAtOne G :=
  ⟨fun h => by simpa [IsSolutionAtOne, IsSolution] using And.intro h.1 h.2,
    fun h => ⟨by simpa [IsSolution] using h.1, by simpa using h.2⟩⟩

/-- The series `x(c A, c B)`. -/
def rescale (c : ℂ) : Series →ₐ[ℂ] Series :=
  GradedCompletion.map (FreeAlgebra.lift ℂ fun i => c • FreeAlgebra.ι ℂ i)
    (FreeAlgebra.lift_mem_of_mem_gradedPart fun i => Submodule.smul_mem _ c (letter i).2)

/-- Multiplying the variables by `c` multiplies words of length `d` by `c ^ d`. -/
theorem lift_smul_of_mem {A : Type*} [Ring A] [Algebra ℂ A] (f : Fin 2 → A) (c : ℂ) (d : ℕ) :
    ∀ x ∈ FreeAlgebra.gradedPart ℂ (Fin 2) d,
      FreeAlgebra.lift ℂ (c • f) x = c ^ d • FreeAlgebra.lift ℂ f x := by
  suffices h : FreeAlgebra.gradedPart ℂ (Fin 2) d ≤ LinearMap.eqLocus
      (FreeAlgebra.lift ℂ (c • f)).toLinearMap (c ^ d • (FreeAlgebra.lift ℂ f).toLinearMap) from
    fun x hx => h hx
  induction d with
  | zero => simp [FreeAlgebra.gradedPart, Submodule.one_le]
  | succ d ih =>
    rw [FreeAlgebra.gradedPart, pow_succ, Submodule.mul_le]
    intro a ha b hb
    have h : FreeAlgebra.lift ℂ (c • f) a = c ^ d • FreeAlgebra.lift ℂ f a := ih ha
    have hb' : FreeAlgebra.lift ℂ (c • f) b = c • FreeAlgebra.lift ℂ f b := by
      induction hb using Submodule.span_induction with
      | mem b hb => obtain ⟨i, rfl⟩ := hb; simp
      | zero => simp
      | add b b' _ _ hb hb' => rw [map_add, hb, hb', map_add, smul_add]
      | smul r b _ hb =>
        rw [map_smul (FreeAlgebra.lift ℂ (c • f)), hb, map_smul (FreeAlgebra.lift ℂ f), smul_comm]
    change FreeAlgebra.lift ℂ (c • f) (a * b) = c ^ (d + 1) • FreeAlgebra.lift ℂ f (a * b)
    rw [map_mul, h, hb', map_mul, smul_mul_smul_comm, pow_succ]

/-- Rescaling multiplies the part of degree `d` by `c ^ d`. -/
theorem component_rescale (c : ℂ) (d : ℕ) (x : Series) :
    GradedCompletion.component (FreeAlgebra.gradedPart ℂ (Fin 2)) d (rescale c x) =
      c ^ d • GradedCompletion.component (FreeAlgebra.gradedPart ℂ (Fin 2)) d x := by
  rw [rescale, GradedCompletion.component_map]
  refine (lift_smul_of_mem (FreeAlgebra.ι ℂ) c d _ (GradedCompletion.component_mem d x)).trans ?_
  rw [show FreeAlgebra.lift ℂ (FreeAlgebra.ι ℂ) = AlgHom.id ℂ (FreeAlgebra ℂ (Fin 2)) from
    FreeAlgebra.hom_ext (by rw [FreeAlgebra.ι_comp_lift]; rfl)]
  rfl

/-- Rescaling multiplies the coefficient of a word by the power of `c` to its length. -/
theorem wordCoeff_rescale (c : ℂ) (w : FreeMonoid (Fin 2)) (x : Series) :
    wordCoeff w (rescale c x) = c ^ w.length * wordCoeff w x := by
  rw [wordCoeff, component_rescale, map_smul]
  rfl

/-- Rescaling multiplies each variable by `c`. -/
theorem rescale_gen (c : ℂ) (i : Fin 2) : rescale c (gen i) = c • gen i :=
  GradedCompletion.ext fun n => by
    rw [component_rescale, gen, map_smul, GradedCompletion.component_ofHomogeneous]
    split_ifs with h
    · subst h
      rw [pow_one]
    · simp

/-- Rescaling twice is rescaling by the product. -/
theorem rescale_rescale (c d : ℂ) (x : Series) : rescale c (rescale d x) = rescale (c * d) x :=
  GradedCompletion.ext fun n => by
    rw [component_rescale, component_rescale, component_rescale, smul_smul, mul_pow]

/-- Rescaling by one changes nothing. -/
theorem rescale_one (x : Series) : rescale 1 x = x :=
  GradedCompletion.ext fun n => by rw [component_rescale, one_pow, one_smul]

/-- The value of the rescaled series at the chords is that of the series at `c` times the chords. -/
theorem evalChords_one_rescale (c : ℂ) (x : Series) :
    evalChords ℂ 1 (rescale c x) = evalChords ℂ c x :=
  GradedCompletion.ext fun n => by
    rw [evalChords, evalChords, GradedCompletion.component_map, GradedCompletion.component_map,
      component_rescale, map_smul,
      ← lift_smul_of_mem _ c n _ (GradedCompletion.component_mem n x)]
    simp

/-- Rescaling the variables changes the factor in the equation. -/
theorem IsSolutionAt.rescale {c : ℂ} {i : Fin 2} {G : ℂ → Series} (h : IsSolutionAt c i G) (d : ℂ) :
    IsSolutionAt (c * d) i fun t => rescale d (G t) := by
  refine ⟨fun z hz w => ?_, ?_⟩
  · have h := (h.hasDerivAt z hz w).const_mul (d ^ w.length)
    simp only [← wordCoeff_rescale] at h
    rwa [map_mul, map_smul, map_add, map_smul, map_smul, rescale_gen, rescale_gen, smul_comm z⁻¹,
      smul_comm (z - 1)⁻¹, ← smul_add, smul_smul] at h
  · obtain ⟨f, ⟨r, hr, hf⟩, hf₀, hG⟩ := h.exists_eq
    refine ⟨fun t => KZFactor.rescale d (f t), ⟨r, hr, fun w => ?_⟩, by simp [hf₀],
      fun z hz => ?_⟩
    · simp only [wordCoeff_rescale]
      exact analyticOnNhd_const.mul (hf w)
    · beta_reduce
      rw [hG z hz, map_mul, KZFactor.rescale, GradedCompletion.map_exp, ← KZFactor.rescale,
        map_smul, map_smul, rescale_gen, smul_smul c]

/-- Both normalised solutions exist, whatever the factor. -/
theorem exists_isSolutionAt (c : ℂ) (i : Fin 2) : ∃ G, IsSolutionAt c i G := by
  obtain ⟨G, hG⟩ : ∃ G, IsSolutionAt 1 i G := by
    fin_cases i
    · exact ⟨_, isSolutionAt_one_zero.2 isSolutionAtZero_kzG0⟩
    · exact ⟨_, isSolutionAt_one_one.2 isSolutionAtOne_kzG1⟩
  exact ⟨_, one_mul c ▸ hG.rescale c⟩

/-- **The factor in the equation.** Let `c = 1 / (2 π i)`. The ratio `G₁(z)⁻¹ G₀(z)` of the two
normalised solutions of `dG/dz = c (A / z + B / (z - 1)) G`, with the chords themselves put for `A`
and `B`, is the associator. -/
theorem evalChords_one_eq_kzAssociator {G₀ G₁ : ℂ → Series}
    (h₀ : IsSolutionAt (2 * (Real.pi : ℂ) * Complex.I)⁻¹ 0 G₀)
    (h₁ : IsSolutionAt (2 * (Real.pi : ℂ) * Complex.I)⁻¹ 1 G₁) {z : ℂ} (hz : z ∈ lens) :
    IsUnit (G₁ z) ∧ evalChords ℂ 1 (Ring.inverse (G₁ z) * G₀ z) = StrandChord.kzAssociator := by
  have hc : (2 * (Real.pi : ℂ) * Complex.I)⁻¹ ≠ 0 := inv_ne_zero Complex.two_pi_I_ne_zero
  set c := (2 * (Real.pi : ℂ) * Complex.I)⁻¹
  have e₀ := (isSolutionAt_one_zero.1 (mul_inv_cancel₀ hc ▸ h₀.rescale c⁻¹)).eq_kzG0 hz
  have e₁ := (isSolutionAt_one_one.1 (mul_inv_cancel₀ hc ▸ h₁.rescale c⁻¹)).eq_kzG1 hz
  have e : G₀ z = G₁ z * rescale c phi := by
    have h := congrArg (rescale c) (KZAssociator.kzG0_eq_kzG1_mul_kzPhi (letter 0) (letter 1) hz)
    rwa [← e₀, ← e₁, ← KZAssociator.phi_eq_kzPhi, map_mul, rescale_rescale, rescale_rescale,
      mul_inv_cancel₀ hc, rescale_one, rescale_one] at h
  have hu : IsUnit (G₁ z) := by
    have h := (GradedCompletion.isUnit_of_component_zero_eq_one _
      (KZAssociator.component_zero_kzG1 (letter 0) (letter 1) z)).map (rescale c)
    rwa [← e₁, rescale_rescale, mul_inv_cancel₀ hc, rescale_one] at h
  refine ⟨hu, ?_⟩
  rw [e, Ring.inverse_mul_cancel_left _ _ hu, evalChords_one_rescale]
  rfl

end Checks.KZFactor
