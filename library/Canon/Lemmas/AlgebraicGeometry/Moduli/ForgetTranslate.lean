/-
The translation vector of an `R`-matrix keeps the unit.
-/
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.Assembly
import Canon.Lemmas.StableMappingClass.Recon.Cotangent.KappaFacts
import Canon.Lemmas.StableMappingClass.Recon.Semisimple.VertexFamily

/-!
# The translation vector of an `R`-matrix keeps the unit

## Main results

* `RMatrix.pullback_forget_of_isTranslation`: in the translate of a semisimple theory by the
  translation vector, a forgotten point carries `R⁻¹(ψ)1`.
-/

open AlgebraicTopology StableMappingClass StableMappingClass.Moduli StableMappingClass.Recon

namespace RMatrix

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- **The translation vector keeps the unit.**  In the translate of the degree-zero part of a
semisimple theory by the translation vector of an `R`-matrix, a forgotten point carries
`R⁻¹(ψ)1`. -/
theorem pullback_forget_of_isTranslation {M : ModuliIntersectionData.{1}} {F : UnitalCohFT M V}
    (hF : F.IsSemisimple) (R : RMatrix F.pairing) {Θ : M.ClassFamily V}
    (hΘ : M.IsTranslation (R.translationCoeff F.unit) (fun g n => ⇑(F.degreeZero.omega g n)) Θ)
    {g n : ℕ} (h : 2 < 2 * g + n) (v : Fin n → V) :
    ComplexCohomology.pullback (M.forget h) (Θ g n v) =
      ∑ k : Fin (3 * g + (n + 1) - 2),
        Θ g (n + 1) (Fin.snoc v (R.invCoeff k F.unit)) * M.psiClass (Fin.last n) ^ (k : ℕ) := by
  have hM := hΘ.1
  have H := intersectionFacts_of_isDeligneMumford hM
  have K := kappaFacts_of_isDeligneMumford hM
    (gluingCalculus_of_isDeligneMumford hM).toPsiGluingFacts (forgetFacts_of_isDeligneMumford hM)
    (gluingBaseChange_of_isDeligneMumford hM)
  have := subsingleton_space_zero_three hM
  obtain ⟨pt⟩ := H.nonempty_zero_three
  obtain ⟨f⟩ := exists_frame ⟨⟨pt⟩, fun a b => Subsingleton.elim a b ▸ Joined.refl a⟩ hF
  have hT {j : ℕ} (hj : j < 2) : R.translationCoeff F.unit j = 0 :=
    translationCoeff_of_lt_two R F.unit hj
  have hval {n : ℕ} (h : 2 < 2 * g + n) (v : Fin n → V) :
      Θ g n v = translationFamily f (R.translationCoeff F.unit) g n v := by
    rw [translationFamily_eq_translationValue]
    exact translation_eq f H K (fun j => hT) hΘ h le_rfl v
  rw [hval h v, pullback_forget_translationFamily f H K rfl (hT Nat.one_lt_two) h v]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hval (by omega)]
  simp only [translationCoeff, sub_sub_cancel]

end RMatrix
