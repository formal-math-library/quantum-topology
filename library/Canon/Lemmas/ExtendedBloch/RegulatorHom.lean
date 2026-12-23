/-
The regulator as a homomorphism on the extended pre-Bloch group.
-/
import Canon.Ptolemy.Regulator
import Canon.Lemmas.ExtendedBloch.FiveTerm
import Canon.Lemmas.ExtendedBloch.Cut

/-!
# The regulator on the extended pre-Bloch group

On flattenings with `exp w₀ + exp w₁ = 1` the regulator is continuous with values in `ℂ / 4π²ℤ`
and kills every lifted five-term relation, so it is a homomorphism on the extended pre-Bloch
group. Modulo `π²` it is the extended Rogers dilogarithm.

## Main definitions

* `ExtendedBloch.regulatorHom`: the regulator on the extended pre-Bloch group.
* `ExtendedBloch.modPiSq`: the projection `ℂ / 4π²ℤ → ℂ / π²ℤ`.

## Main results

* `ExtendedBloch.regulatorHom_mk`: its value on a formal combination.
* `ExtendedBloch.existsUnique_regulator`: it is determined by its values at the flattenings
  `[z; p, q]`.
-/

noncomputable section

open scoped Real

namespace ExtendedBloch

/-- The regulator is the continuous value on the curve. -/
theorem regulator_eq_value (w : Cover) : regulator w = RogersSheets.value w.1 :=
  (RogersSheets.value_eq_mk_sheet (show w.1 ∈ RogersSheets.curve from w.2)).symm

/-- The regulator is continuous. -/
theorem continuous_regulator : Continuous regulator := by
  rw [funext regulator_eq_value]
  exact RogersSheets.continuousOn_value.domRestrict

/-- The additive extension of the regulator to formal combinations of flattenings. -/
def regulatorSum : (Cover →₀ ℤ) →+ ℂ ⧸ AddSubgroup.zmultiples (4 * (π : ℂ) ^ 2) :=
  Finsupp.liftAddHom fun w => zmultiplesHom _ (regulator w)

/-- The additive extension kills the lifted five-term relations. -/
theorem fiveTermRelations_le_ker_regulatorSum : fiveTermRelations ≤ regulatorSum.ker := by
  refine (AddSubgroup.closure_le _).2 ?_
  rintro _ ⟨w, ⟨-, h2, h3, h4, k3, k4⟩, rfl⟩
  have h := RogersSheets.fiveSum_eq_zero (a := (w 0).1.1) (b := (w 0).1.2) (c := (w 1).1.1)
    (d := (w 1).1.2) (e := (w 2).1.2) (w 0).2 (w 1).2 (by rw [← h2]; exact (w 2).2)
  rw [RogersSheets.fiveSum, ← h2, show (w 2).1.1 + (w 0).1.2 - (w 1).1.2 = (w 3).1.1 by rw [h3, h2],
    ← k3, ← h4, show (w 3).1.2 + (w 0).1.1 = (w 4).1.2 by rw [k3, k4]] at h
  simp only [Prod.mk.eta, ← regulator_eq_value] at h
  simp only [SetLike.mem_coe, AddMonoidHom.mem_ker, map_sum, map_zsmul, regulatorSum,
    Finsupp.liftAddHom_apply_single, zmultiplesHom_apply, one_smul]
  rw [Fin.sum_univ_five]
  simpa [sub_eq_add_neg] using h

/-- The regulator on the extended pre-Bloch group. -/
def regulatorHom : PreBlochGroup →+ ℂ ⧸ AddSubgroup.zmultiples (4 * (π : ℂ) ^ 2) :=
  QuotientAddGroup.lift fiveTermRelations regulatorSum fiveTermRelations_le_ker_regulatorSum

/-- The regulator of a formal combination of flattenings. -/
theorem regulatorHom_mk (x : Cover →₀ ℤ) :
    regulatorHom (PreBlochGroup.mk x) = x.sum fun w k => k • regulator w := by
  change regulatorSum x = _
  rw [regulatorSum, Finsupp.liftAddHom_apply]
  rfl

/-- **The regulator map.** There is exactly one homomorphism on the extended pre-Bloch group that is
`regulator` on the flattenings. A flattening is `[z; p, q] = (log z + pπi, log (1 - z) + qπi)` for
even `p`, `q`, and the value at it is `Li₂ z + (log z + pπi) (log (1 - z) - qπi) / 2 - π²/6`. -/
theorem existsUnique_regulator :
    ∃! R : PreBlochGroup →+ ℂ ⧸ AddSubgroup.zmultiples (4 * (π : ℂ) ^ 2),
      ∀ w : Cover, R (.symbol w) = regulator w ∧ ∃ p q : ℤ, Even p ∧ Even q ∧
        w.1.1 = Complex.log w.proj + p * π * .I ∧ w.1.2 = Complex.log (1 - w.proj) + q * π * .I ∧
        R (.symbol w) = QuotientAddGroup.mk (Complex.dilog w.proj +
          (Complex.log w.proj + p * π * .I) * (Complex.log (1 - w.proj) - q * π * .I) / 2 -
            (π : ℂ) ^ 2 / 6) := by
  have hR (w : Cover) : regulatorHom (.symbol w) = regulator w :=
    (regulatorHom_mk _).trans <| (Finsupp.sum_single_index (zero_zsmul _)).trans (one_zsmul _)
  refine ⟨regulatorHom, fun w => ⟨hR w, ?_⟩, fun R h => QuotientAddGroup.addMonoidHom_ext _ <|
    Finsupp.addHom_ext' fun w => AddMonoidHom.ext_int <| (h w).1.trans (hR w).symm⟩
  obtain ⟨a, ha⟩ := Complex.exp_eq_exp_iff_exists_int.1
    (show Complex.exp w.1.1 = Complex.exp (Complex.log w.proj) from
      (Complex.exp_log (Complex.exp_ne_zero _)).symm)
  have h1 : Complex.exp w.1.2 = 1 - w.proj := eq_sub_of_add_eq' w.2
  obtain ⟨b, hb⟩ := Complex.exp_eq_exp_iff_exists_int.1
    (show Complex.exp w.1.2 = Complex.exp (Complex.log (1 - w.proj)) by
      rw [Complex.exp_log (h1 ▸ Complex.exp_ne_zero _), h1])
  refine ⟨2 * a, 2 * b, even_two_mul a, even_two_mul b, ?_, ?_, ?_⟩
  · rw [ha]; push_cast; ring
  · rw [hb]; push_cast; ring
  · rw [hR, regulator, ha, hb]
    congr 1
    push_cast
    ring

/-- The projection `ℂ / 4π²ℤ → ℂ / π²ℤ`. -/
def modPiSq : ℂ ⧸ AddSubgroup.zmultiples (4 * (π : ℂ) ^ 2) →+
    ℂ ⧸ AddSubgroup.zmultiples ((π : ℂ) ^ 2) :=
  QuotientAddGroup.map _ _ (AddMonoidHom.id ℂ) <| AddSubgroup.zmultiples_le.2 <|
    AddSubgroup.mem_zmultiples_iff.2 ⟨4, by simp⟩

/-- The projection is continuous. -/
theorem continuous_modPiSq : Continuous modPiSq :=
  (QuotientAddGroup.isOpenQuotientMap_mk.isQuotientMap.continuous_iff).2 continuous_quotient_mk'

/-- Modulo `π²` the regulator is the extended Rogers dilogarithm. -/
theorem modPiSq_regulator (w : Cover) : modPiSq (regulator w) = rogers w :=
  rfl

end ExtendedBloch

end
