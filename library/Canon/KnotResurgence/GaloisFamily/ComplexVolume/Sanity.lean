/-
Tests of the complex volume of a critical point with its lift.
-/
import Canon.KnotResurgence.GaloisFamily
import Canon.KnotResurgence.GaloisFamily.ComplexVolume
import Canon.Lemmas.KnotResurgence.RegularPairCriticalPoints

/-!
# Tests of the complex volume with its lift

* It is the only exponent of an expansion at the point with real part in `(-2 π², 2 π²]`; the
  translates of the expansion have the same, and all critical values come from it.
* It is a complex volume in the sense of Dimofte and Garoufalidis, who take it modulo `π² / 6`.
* In every family of expansions of the figure-eight knot the two critical points have `c + i Vol`
  and `c - i Vol` with one real `c`, and no multiple of `4 π²` is left between them.
* Conjugate exponents have conjugate complex volumes.
-/

noncomputable section

open Complex NeumannZagierDatum

open scoped Real

namespace FurtherNotions.ComplexVolumeSanity

variable {J : Type*} (F : Resurgence.ExponentialFamily J) (σ : J)

/-- **The lift**: the complex volume is the number that differs from the exponent by a multiple of
`4 π²` and has its real part in `(-2 π², 2 π²]`. -/
theorem eq_complexVolume_iff (V : ℂ) :
    V = complexVolume F σ ↔ (∃ n : ℤ, V = F.action σ + 4 * π ^ 2 * n) ∧
      V.re ∈ Set.Ioc (-(2 * π ^ 2)) (2 * π ^ 2) := by
  have hp : (0 : ℝ) < 4 * π ^ 2 := by positivity
  have h : -(2 * π ^ 2) + 4 * π ^ 2 = 2 * π ^ 2 := by ring
  have key := toIocMod_eq_iff hp (a := -(2 * π ^ 2)) (b := (F.action σ).re) (c := V.re)
  rw [h] at key
  constructor
  · rintro rfl
    have hre : (complexVolume F σ).re = toIocMod hp (-(2 * π ^ 2)) (F.action σ).re := by
      simp [complexVolume]
    obtain ⟨hm, n, hn⟩ := key.1 hre.symm
    refine ⟨⟨-n, Complex.ext ?_ ?_⟩, hm⟩
    · simp only [hn, add_re]
      simp [pow_two]
      ring
    · simp [complexVolume, pow_two]
  · rintro ⟨⟨n, hn⟩, hm⟩
    have hre := key.2 ⟨hm, -n, by rw [hn]; simp [pow_two]; ring⟩
    refine Complex.ext ?_ ?_
    · rw [← hre]
      simp [complexVolume]
    · rw [hn]
      simp [complexVolume, pow_two]

/-- **The translates `q̃^μ Φ_σ` have the same complex volume**: it belongs to the critical point. -/
theorem complexVolume_translate (μ : J → ℤ) :
    complexVolume ⟨fun j => F.action j + 4 * π ^ 2 * μ j, F.series⟩ σ = complexVolume F σ := by
  obtain ⟨⟨n, hn⟩, hm⟩ := (eq_complexVolume_iff F σ _).1 rfl
  refine ((eq_complexVolume_iff _ σ _).2 ⟨⟨n - μ σ, ?_⟩, hm⟩).symm
  rw [hn]
  push_cast
  ring

/-- **The critical values** of the Chern–Simons function at `σ`, one for each integer `μ`, are
`V(σ) / (2 π i) - 2 π i μ`, and the exponents of the translates give the same. -/
theorem range_criticalValue :
    Set.range (fun μ : ℤ => complexVolume F σ / (2 * π * I) - 2 * π * I * μ) =
      Set.range fun μ : ℤ => F.action σ / (2 * π * I) - 2 * π * I * μ := by
  obtain ⟨⟨n, hn⟩, -⟩ := (eq_complexVolume_iff F σ _).1 rfl
  have h : ∀ μ : ℤ, complexVolume F σ / (2 * π * I) - 2 * π * I * μ =
      F.action σ / (2 * π * I) - 2 * π * I * (μ + n : ℤ) := fun μ => by
    have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
    rw [hn]
    push_cast
    field_simp
    linear_combination (4 * (π : ℂ) ^ 2 * n) * I_sq
  refine Set.Subset.antisymm (fun _ ⟨μ, hμ⟩ => ⟨μ + n, (h μ).symm.trans hμ⟩)
    fun _ ⟨μ, hμ⟩ => ⟨μ - n, (h _).trans ?_⟩
  rw [sub_add_cancel]
  exact hμ

/-- **The values at the edges of the range**: exponents with real part `2 π²` and `-2 π²` both have
complex volumes with real part `2 π²`, and an exponent `4 π² + i v` has `i v`. -/
theorem complexVolume_values (v : ℝ) (f : J → PowerSeries ℂ) :
    complexVolume ⟨fun _ => 2 * π ^ 2 + v * I, f⟩ σ = 2 * π ^ 2 + v * I ∧
      complexVolume ⟨fun _ => -(2 * π ^ 2) + v * I, f⟩ σ = 2 * π ^ 2 + v * I ∧
      complexVolume ⟨fun _ => 4 * π ^ 2 + v * I, f⟩ σ = v * I := by
  refine ⟨((eq_complexVolume_iff _ σ _).2 ⟨⟨0, by simp⟩, ?_⟩).symm,
    ((eq_complexVolume_iff _ σ _).2 ⟨⟨1, by push_cast; ring⟩, ?_⟩).symm,
    ((eq_complexVolume_iff _ σ _).2 ⟨⟨-1, by push_cast; ring⟩, ?_⟩).symm⟩
  · simp [pow_two]
  · simp [pow_two]
  · simp [pow_two, mul_self_nonneg]

/-- **Complex conjugation**: where the exponents at two points are conjugate, as at the two complex
points of the cubic field of `5_2`, the complex volumes are. -/
theorem complexVolume_conj {σ' : J} (h : F.action σ' = starRingEnd ℂ (F.action σ)) :
    complexVolume F σ' = starRingEnd ℂ (complexVolume F σ) := by
  obtain ⟨⟨n, hn⟩, hm⟩ := (eq_complexVolume_iff F σ _).1 rfl
  refine ((eq_complexVolume_iff F σ' _).2 ⟨⟨n, ?_⟩, by simpa using hm⟩).symm
  rw [hn, h]
  simp [map_ofNat]

section Datum

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {D : NeumannZagierDatum ι}

/-- **It is a complex volume of Dimofte and Garoufalidis**: at every critical point the lift is one
of the values modulo `π² / 6` that they attach to the shapes. -/
theorem isComplexVolume_complexVolume
    {F : Resurgence.ExponentialFamily D.nondegenerateCriticalPoints} (hF : D.IsSolutionFamily F)
    (p : D.nondegenerateCriticalPoints) :
    (D.atCriticalPoint p.2.1).IsComplexVolume (complexVolume F p) := by
  obtain ⟨-, m, _, _, -, h⟩ := hF
  obtain ⟨Z, Z'', hexp, heq, hV⟩ := (h p).1
  obtain ⟨⟨n, hn⟩, -⟩ := (eq_complexVolume_iff F p _).1 rfl
  refine ⟨m + 24 * n, Z, Z'', hexp, heq, ?_⟩
  rw [hn, hV]
  push_cast
  ring

end Datum

/-- **The figure-eight knot**: in every family of expansions of its datum the critical points
`e^(∓ π i / 3)` have the complex volumes `c ± i Vol`, with the same real `c` in `π² / 6 · ℤ`. -/
theorem complexVolume_figureEight
    {F : Resurgence.ExponentialFamily regularPair.nondegenerateCriticalPoints}
    (hF : regularPair.IsSolutionFamily F) (p q : regularPair.nondegenerateCriticalPoints)
    (hp : (p : Fin 2 → ℂ) = fun _ => starRingEnd ℂ regularShape)
    (hq : (q : Fin 2 → ℂ) = fun _ => regularShape) :
    ∃ k : ℤ, complexVolume F p = k * (π ^ 2 / 6) + I * (Hyperbolic.figureEightVolume 0 : ℂ) ∧
      complexVolume F q = k * (π ^ 2 / 6) - I * (Hyperbolic.figureEightVolume 0 : ℂ) := by
  obtain ⟨-, m, _, _, -, h⟩ := hF
  obtain ⟨p, hp'⟩ := p
  obtain ⟨q, hq'⟩ := q
  obtain rfl : p = _ := hp
  obtain rfl : q = _ := hq
  obtain ⟨μ, hμ⟩ := (RegularPairCriticalPoints.exists_eq_of_isLeadingValue_regularPair m _).2
    (show (regularPair.conjugate (starRingEnd ℂ)).IsLeadingValue m (F.action ⟨_, hp'⟩) from
      (h ⟨_, hp'⟩).1)
  obtain ⟨ν, hν⟩ := (RegularPairCriticalPoints.exists_eq_of_isLeadingValue_regularPair m _).1
    (show regularPair.IsLeadingValue m (F.action ⟨_, hq'⟩) from (h ⟨_, hq'⟩).1)
  obtain ⟨⟨n, hn⟩, hm⟩ := (eq_complexVolume_iff F ⟨_, hp'⟩ _).1 rfl
  have e : complexVolume F ⟨_, hp'⟩ = ((m + 3 + 24 * (μ + n) : ℤ) : ℂ) * (π ^ 2 / 6) +
      I * (Hyperbolic.figureEightVolume 0 : ℂ) := by
    rw [hn, hμ]
    push_cast
    ring
  refine ⟨_, e, ((eq_complexVolume_iff F ⟨_, hq'⟩ _).2 ⟨⟨μ + n - ν, ?_⟩, ?_⟩).symm⟩
  · rw [hν]
    push_cast
    ring
  · rw [e] at hm
    simpa using hm

end FurtherNotions.ComplexVolumeSanity

end
