/-
The symplectic forms of the resolved conifold for which a shifted conormal is Lagrangian.
-/
import Canon.Lemmas.BareCurves.Path.ConormalForms
import Canon.Lemmas.BareCurves.Path.Restriction

/-!
# Symplectic forms for shifted conormals

The sum of the form of the cone and a small multiple of an area form that vanishes near a shifted
conormal is a symplectic form on the resolved conifold.

## Main result

* `BareCurves.exists_forall_exists_isRestriction`: the symplectic forms.
-/

open ConifoldTransition Manifold Set SkeinCount
open ConifoldTransition.ResolvedConifoldTest (coneForm standardForm standardForm_isKahlerForm)
open scoped ContDiff

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {e : X → Coord}
  {F : ℝ × ℂ → EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)}
  {τ : Coord → Coord [⋀^Fin 2]→L[ℝ] ℝ}

/-- **The symplectic forms** of the resolved conifold that are exact near a shifted conormal. -/
theorem exists_forall_exists_isRestriction (he : IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, Coord) ∞ e)
    (hr : range e = resolvedConifold) {J : EndoField E X} (hJ : IsStandard e J)
    (hJ' : IsAlmostComplexStructure J) (hτ : IsCutArea τ F) : ∃ a₀ > (0 : ℝ), ∀ a ∈ Ioc 0 a₀,
      ∃ σ : SymplecticForm 𝓘(ℝ, E) X, IsRestriction e σ fun x => coneForm + a • τ x := by
  have hβ := standardForm_isKahlerForm 1 one_pos
  obtain ⟨a₀, ha₀, H⟩ := exists_forall_energy (E := E) hβ (m := max 2 (1 / 1)) (by positivity)
    (fun x _ u hu => sq_norm_le_standardForm one_pos hu) hτ
  refine ⟨a₀, ha₀, fun a ha => ?_⟩
  obtain ⟨M, -, HM⟩ := H a ha 1 one_pos
  have h1 : blendedForm (standardForm 1) τ 1 (a * 1) = fun x => coneForm + a • τ x :=
    funext fun x => by simp [blendedForm]
  rw [← h1]
  refine exists_isRestriction (fun x hx => contDiffAt_blendedForm hβ hτ 1 (a * 1) hx)
    (fun x hx v hv h0 => ?_) he hr
  obtain ⟨y, rfl⟩ := hr.ge hx
  obtain ⟨v, rfl⟩ := (range_mfderiv_eq he hr y).ge hv
  let D : E →L[ℝ] Coord := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Coord) e y
  have h2 := (HM 1 ⟨zero_le_one, le_rfl⟩ 1 ⟨zero_le_one, le_rfl⟩ (by simp) (e y) hx D (J y)
    (fun v => congrArg (· v) (hJ'.comp_self y))
    (fun v => (range_mfderiv_eq he hr y).le (mem_range_self v)) fun v => hJ y v).2 v
  have h3 : blendedForm (standardForm 1) τ 1 (a * 1) (e y) ![D v, D (J y v)] = 0 :=
    h0 _ ((range_mfderiv_eq he hr y).le (mem_range_self _))
  exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm
    (h2.trans_eq ((congrArg (M * ·) h3).trans (mul_zero M))) (sq_nonneg _)))

end BareCurves
