import Canon.Lemmas.ComplementaryLemmas.FormalGroup.FunctionalEquation
import Canon.Lemmas.ComplementaryLemmas.FormalGroup.LogarithmLaw

/-!
# Integrality of formal group laws with a logarithm satisfying a functional equation

The functional equation lemma (i) and (ii): if `f(X) ≡ X` modulo degree `2` satisfies a functional
equation of type `S` over `A ⊂ K`, then `f⁻¹(f(X) + f(Y))` has its coefficients in `A`, and so has
`f⁻¹(g(Y))` for every `g` satisfying a functional equation of the same type.
-/

noncomputable section

open Finset MvPowerSeries

namespace ComplementaryLemmas.FunctionalEquation

open FormalAModule

variable {A K : Type*} [CommRing A] [CommRing K] [Algebra A K] {D : FunctionalEquationData A K}
variable {m : ℕ} {τ : Type*} {S : ℕ+ → Matrix (Fin m) (Fin m) K}
  {f : Fin m → MvPowerSeries (Fin m) K}

/-- The functional equation lemma (ii): `f⁻¹(g(Y))` has its coefficients in `A` if `f` and `g`
satisfy functional equations of the same type. -/
theorem IsOfType.coeff_compInv_subst_mem (h : IsOfType D S f)
    (hS : ∀ i j k, ∀ a ∈ D.𝔞, S i j k * algebraMap A K a ∈ (algebraMap A K).range)
    (hlin : ∀ j, ModEqDegree 2 (f j) (X j)) {g : Fin m → MvPowerSeries τ K} (hg : IsOfType D S g)
    (j : Fin m) (e : τ →₀ ℕ) : coeff e ((compInv f j).subst g) ∈ (algebraMap A K).range := by
  refine h.coeff_mem_of_subst hS hlin (φ := fun j ↦ (compInv f j).subst g)
    (constantCoeff_compInv_subst hlin hg.constantCoeff_eq_zero) ?_ j e
  rwa [funext (subst_compInv_subst hlin hg.constantCoeff_eq_zero)]

/-- `f(X) + f(Y)` satisfies a functional equation of the same type as `f`. -/
theorem IsOfType.logSum (h : IsOfType D S f)
    (hS : ∀ i j k, ∀ a ∈ D.𝔞, S i j k * algebraMap A K a ∈ (algebraMap A K).range) :
    IsOfType D S (FunctionalEquation.logSum f) := by
  have hX (c : Fin 2) : IsOfType D S fun j ↦ (f j).subst fun k ↦
      (X (c, k) : MvPowerSeries (Fin 2 × Fin m) K) := by
    have := h.subst hS (G := fun k ↦ (X (c, k) : MvPowerSeries (Fin 2 × Fin m) A))
      fun _ ↦ constantCoeff_X _
    simpa only [map_X] using this
  exact (hX 0).add (hX 1)

/-- The functional equation lemma (i): `f⁻¹(f(X) + f(Y))` has its coefficients in `A`. -/
theorem IsOfType.coeff_lawOfLog_mem (h : IsOfType D S f)
    (hS : ∀ i j k, ∀ a ∈ D.𝔞, S i j k * algebraMap A K a ∈ (algebraMap A K).range)
    (hlin : ∀ j, ModEqDegree 2 (f j) (X j)) (i : Fin m) (e : Fin 2 × Fin m →₀ ℕ) :
    coeff e (lawOfLog f i) ∈ (algebraMap A K).range :=
  h.coeff_compInv_subst_mem hS hlin (h.logSum hS) i e

end ComplementaryLemmas.FunctionalEquation
