/-
The exponent of a fibre integral after a substitution in the remaining residual fields.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Gaussian.FibreExponent
import Canon.Lemmas.FieldTheory.BVBFV.UnipotentChange

/-!
# Substitutions in the source of a fibre integral

A linear substitution `U` of the residual fields that remain turns the exponent for the embedding
`Φ` into the one for `Φ ∘ U`, with the same frame of the fibre.

## Main results

* `BVBFV.comap_residualSubst_eq_map`
* `BVBFV.comap_fibreExponent`
-/

noncomputable section

namespace BVBFV

variable {V V₀ V₁ : ℤ → Type} [∀ g, AddCommGroup (V g)] [∀ g, Module ℝ (V g)]
  [∀ g, AddCommGroup (V₀ g)] [∀ g, Module ℝ (V₀ g)] [∀ g, AddCommGroup (V₁ g)]
  [∀ g, Module ℝ (V₁ g)] {B : GradedSpace.{0}}

/-- The image of a point under a substitution in the residual fields. -/
theorem apply_residualSubst (U : ∀ g, V₁ g →ₗ[ℝ] V₀ g)
    (x : ((GradedSpace.ofDegrees V₁).prod B).Point) :
    (residualSubst B U).apply x = [fibrePoint U x] := by
  rcases x with ⟨g | i, v⟩ <;> rfl

/-- A substitution in the residual fields substitutes in every entry. -/
theorem comap_residualSubst_eq_map (U : ∀ g, V₁ g →ₗ[ℝ] V₀ g)
    (f : List ((GradedSpace.ofDegrees V₀).prod B).Point → ℂ)
    (l : List ((GradedSpace.ofDegrees V₁).prod B).Point) :
    comap (residualSubst B U) f l = f (l.map (fibrePoint U)) := by
  induction l generalizing f with
  | nil => simp
  | cons x l ih =>
    rw [comap_cons, apply_residualSubst]
    simp [ih, insertion]

/-- **A substitution in the source of a fibre integral.** -/
theorem comap_fibreExponent {m : ℕ} (S : List ((GradedSpace.ofDegrees V).prod B).Point → ℂ)
    (Φ : ∀ g, V₀ g →ₗ[ℝ] V g) (U : ∀ g, V₁ g →ₗ[ℝ] V₀ g) (e : Fin m → Σ g, V g)
    (q : Matrix (Fin m) (Fin m) ℝ) (ħ : ℝ) :
    comap (residualSubst B U) (fibreExponent S Φ e q ħ) =
      fibreExponent S (fun g => (Φ g).comp (U g)) e q ħ := by
  have hpt : ∀ x : ((GradedSpace.ofDegrees V₁).prod B).Point,
      fibrePoint Φ (fibrePoint U x) = fibrePoint (fun g => (Φ g).comp (U g)) x := by
    rintro ⟨g | i, v⟩ <;> rfl
  have hsrc : ∀ {g : ℤ} (v : V g), comap (residualSubst B U) (sourceFunctional S Φ v) =
      sourceFunctional S (fun g => (Φ g).comp (U g)) v := fun v => funext fun l => by
    rw [comap_residualSubst_eq_map]
    simp only [sourceFunctional, List.map_map, Function.comp_def, hpt]
  have hsum : ∀ {ι : Type} (s : Finset ι)
      (F : ι → List ((GradedSpace.ofDegrees V₀).prod B).Point → ℂ),
      comap (residualSubst B U) (∑ r ∈ s, F r) = ∑ r ∈ s, comap (residualSubst B U) (F r) :=
    fun s F => funext fun l => by
      simp only [comap_residualSubst_eq_map, Finset.sum_apply]
  rw [fibreExponent, comap_add, comap_smul, hsum]
  simp only [hsum, comap_smul, comap_mul, hsrc]
  refine congrArg₂ (· + ·) (funext fun l => ?_) rfl
  rw [comap_residualSubst_eq_map]
  simp only [List.map_map, Function.comp_def, hpt]

end BVBFV
