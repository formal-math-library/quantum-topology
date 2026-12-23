/-
The two forms of the q-character agree.
-/
import Canon.Lemmas.Published5.QCharacterTrace.TraceCharacter
import Canon.FurtherNotions.TransferMatrixCharacter.Statements

/-!
# The two forms of the q-character agree

The trace over a module of the Cartan part of the universal R-matrix is computed on the ℓ-weight
spaces, in `Canon.Lemmas.Published5.QCharacterTrace`.
-/

open Module QuantumGroup QuantumGroup.QuantumAffine Published5.QCharacterTrace

namespace FurtherNotions.TransferMatrixCharacter

/-- **The q-character by transfer matrices counts ℓ-weights**:
`traceCharacter_eq_sum_lWeightSpace` holds.

Route: that of the source's p. 12, with the steps it leaves out. It cites the form of the
eigenvalues of the `φ^±_i(u)` (`QuantumGroup.QuantumAffine.exists_monomial`, by which
`Checks.QuantumAffine.isInternal_lWeightSpace` splits the module), reads off the eigenvalues of the
`h_{i,n}` (`Published5.QCharacterTrace.lWeightSpace_le_hMode`) and puts them under the trace of
p. 11 (`Published5.QCharacterTrace.partialTrace_eq_finsum`), where the inverse of `B(q^n)` becomes
that of `C(q^n)` (`Published5.QCharacterTrace.exponent_coeff`). That `C(q^n)` is invertible, which
the source uses without proof, is `GarsideBaxter.Transfer.isUnit_det_quantumCartanMatrix`.

Catalogue: qt-thm-w-std-bridge2-1-6-q-character -/
theorem traceCharacter_eq_sum_lWeightSpace_proved {I : Type} [Fintype I] [DecidableEq I]
    (C : CartanDatum I) (q : ℂˣ) (hC : C.IsSimple) (hq : ¬ IsOfFinOrder q) :
    (∀ n : ℕ, 0 < n → IsUnit (quantumCartanMatrix C (q ^ n)) ∧
      IsUnit (symmetrizedQuantumCartanMatrix C (q ^ n))) ∧
    (∃ Y : I × ℂˣ → (PowerSeries (CartanHalf I))ˣ,
      (∀ i a, (Y (i, a) : PowerSeries (CartanHalf I)) = yVariable C q i a) ∧
      ∀ V : TypeOneModule C q, traceCharacter C q V =
        ∑ᶠ m : I × ℂˣ →₀ ℤ, Module.finrank ℂ (lWeightSpace C q V m) •
          ((m.prod fun x e => Y x ^ e : (PowerSeries (CartanHalf I))ˣ) :
            PowerSeries (CartanHalf I))) ∧
    (∃ Φ : QCharacterRing I →+* PowerSeries (CartanHalf I),
      ∀ i a, Φ (AddMonoidAlgebra.single (Finsupp.single (i, a) 1) 1) = yVariable C q i a) ∧
    ∀ Φ : QCharacterRing I →+* PowerSeries (CartanHalf I),
      (∀ i a, Φ (AddMonoidAlgebra.single (Finsupp.single (i, a) 1) 1) = yVariable C q i a) →
        ∀ V : TypeOneModule C q, traceCharacter C q V = Φ (qCharacter C q V) := by
  obtain ⟨hfin, hind, i₀, hi₀⟩ := hC
  have hgcd : Finset.univ.gcd C.d = 1 :=
    Nat.dvd_one.1 (hi₀ ▸ Finset.gcd_dvd (Finset.mem_univ i₀))
  refine ⟨fun n hn => ?_, ⟨fun x => (yMonomial C q).toHomUnits (.ofAdd (Finsupp.single x 1)),
    yMonomial_single C q, fun V => ?_⟩,
    ⟨(AddMonoidAlgebra.lift ℤ _ _ (yMonomial C q)).toRingHom, fun i a => ?_⟩, fun Φ hΦ V => ?_⟩
  · have hu : IsUnit (quantumCartanMatrix C (q ^ n)) := (Matrix.isUnit_iff_isUnit_det _).2
      (GarsideBaxter.Transfer.isUnit_det_quantumCartanMatrix hfin hind hgcd hq hn.ne')
    rw [symmetrizedQuantumCartanMatrix_eq hfin hind hgcd]
    refine ⟨hu, IsUnit.mul ?_ hu⟩
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal, isUnit_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.2 fun i _ => _root_.QuantumAffine.qInt_ne_zero
      (fun h => hq (h.of_pow hn.ne')) (Nat.cast_ne_zero.2 (C.d_pos i).ne')
  · rw [traceCharacter_eq_finsum hfin hind hgcd hq V]
    refine finsum_congr fun m => congrArg _ ?_
    rw [← MonoidHom.coe_toHomUnits]
    refine congrArg _ ?_
    induction m using Finsupp.induction_linear with
    | zero => simp
    | add u u' hu hu' =>
      rw [ofAdd_add, map_mul, hu, hu', Finsupp.prod_add_index' (fun _ => zpow_zero _)
        fun _ => zpow_add _]
    | single x e =>
      rw [Finsupp.prod_single_index (zpow_zero _), ← map_zpow, ← ofAdd_zsmul]
      simp
  · exact ((AddMonoidAlgebra.lift_single ..).trans (one_smul ..)).trans (yMonomial_single C q i a)
  · have hΦ' : (Φ : QCharacterRing I →* _).comp (AddMonoidAlgebra.of ℤ _) = yMonomial C q :=
      Finsupp.mulHom_ext' fun x => MonoidHom.ext_mint
        ((hΦ x.1 x.2).trans (yMonomial_single C q x.1 x.2).symm)
    have hspace : {m | lWeightSpace C q V m ≠ ⊥}.Finite := WellFoundedGT.finite_ne_bot_of_iSupIndep
      (Checks.QuantumAffine.isInternal_lWeightSpace hq V.typeOne hfin).submodule_iSupIndep
    rw [traceCharacter_eq_finsum hfin hind hgcd hq V, qCharacter]
    refine Eq.trans (finsum_congr fun m => ?_) (Φ.toAddMonoidHom.map_finsum
      (hspace.subset fun m hm h0 => hm ?_)).symm
    · change _ = Φ (AddMonoidAlgebra.single m (finrank ℂ (lWeightSpace C q V m) : ℤ))
      rw [← hΦ', ← mul_one (finrank ℂ (lWeightSpace C q V m) : ℤ), ← smul_eq_mul,
        ← AddMonoidAlgebra.smul_single, map_zsmul, natCast_zsmul]
      rfl
    · rw [h0, finrank_bot, Nat.cast_zero, AddMonoidAlgebra.single_zero]

end FurtherNotions.TransferMatrixCharacter
