import Canon.RingTheory.FormalGroup.FormalAModule.Universal
import Canon.Lemmas.ComplementaryLemmas.FormalGroup.OneVariable

/-!
# Twisted Lubin–Tate formal group laws are defined over `A`

The twisted Lubin–Tate law `F(X, Y) = f⁻¹(f(X) + f(Y))`, formed over `K`, has its coefficients in
the subring `A`, by the functional equation lemma.
-/

noncomputable section

open MvPowerSeries

namespace ComplementaryLemmas.FunctionalEquation

open FormalGroup (TwistedLubinTate)

variable {A K : Type*} [CommRing A] [CommRing K] [Algebra A K] {D : TwistedLubinTate.Data A K}

/-- `f(X) + f(Y)` has no constant term. -/
theorem constantCoeff_twistedLogSum (F : TwistedLubinTate D) :
    constantCoeff (F.log.subst (X 0 : MvPowerSeries (Fin 2) K) +
      F.log.subst (X 1 : MvPowerSeries (Fin 2) K)) = 0 := by
  rw [map_add, PowerSeries.constantCoeff_subst_eq_zero (constantCoeff_X 0) _ F.constantCoeff_log,
    PowerSeries.constantCoeff_subst_eq_zero (constantCoeff_X 1) _ F.constantCoeff_log, add_zero]

/-- `f(F(X, Y)) = f(X) + f(Y)` for the twisted Lubin–Tate law with logarithm `f`. -/
theorem subst_twistedLaw (F : TwistedLubinTate D) : F.log.subst F.law =
    F.log.subst (X 0 : MvPowerSeries (Fin 2) K) + F.log.subst (X 1 : MvPowerSeries (Fin 2) K) := by
  have hu : IsUnit (PowerSeries.coeff 1 F.log) := by rw [F.coeff_one_log]; exact isUnit_one
  have hs := PowerSeries.HasSubst.of_constantCoeff_zero (constantCoeff_twistedLogSum F)
  rw [TwistedLubinTate.law, ← PowerSeries.subst_comp_subst_apply
    (PowerSeries.HasSubst.substInvOfIsUnit _ hu) hs,
    PowerSeries.subst_substInvOfIsUnit_right _ F.constantCoeff_log hu, PowerSeries.subst_X hs]

/-- A twisted Lubin–Tate law comes from a series over `A`. Here `E` are the functional equation
ingredients that the data `D` amount to. -/
theorem exists_map_eq_twistedLaw (F : TwistedLubinTate D) (E : FunctionalEquationData A K)
    (hσ : E.σ = D.σ) (hq : E.q = D.q) (h𝔞 : E.𝔞 = Ideal.span {D.π}) :
    ∃ G : MvPowerSeries (Fin 2) A, MvPowerSeries.map (algebraMap A K) G = F.law := by
  have hs (a) (ha : a ∈ E.𝔞) :
      ((D.isUnit_π.unit⁻¹ : Kˣ) : K) * algebraMap A K a ∈ (algebraMap A K).range := by
    rw [h𝔞] at ha
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.1 ha
    exact ⟨c, by rw [map_mul, ← mul_assoc, IsUnit.val_inv_mul, one_mul]⟩
  have hf : IsOfType E (singleType ((D.isUnit_π.unit⁻¹ : Kˣ) : K)) fun _ : Unit ↦ F.log :=
    isOfType_singleType F.constantCoeff_log fun n ↦ by
      obtain ⟨a, ha⟩ := F.funEq n
      rw [hσ, hq, ha]
      exact ⟨a, rfl⟩
  have hF0 : constantCoeff F.law = 0 := PowerSeries.constantCoeff_subst_eq_zero
    (constantCoeff_twistedLogSum F) _ (PowerSeries.constantCoeff_substInvOfIsUnit _ _)
  have h := coeff_mem_of_subst_eq_add F.constantCoeff_log F.coeff_one_log hs hf hF0
    (subst_twistedLaw F)
  exact ⟨fun e ↦ (h e).choose, MvPowerSeries.ext fun e ↦ (h e).choose_spec⟩

end ComplementaryLemmas.FunctionalEquation
