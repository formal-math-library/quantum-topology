import Canon.FiniteTypeFoundations.Cobordism.TensorClass
import Canon.Lemmas.FiniteTypeFoundations.CobordismClasses
import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.BesideValue
import Canon.Lemmas.FiniteTypeFoundations.Monoidal.JuxtaposedPresents
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Beside.Exists
import Canon.Lemmas.FiniteTypeFoundations.Topology.LagrangianTangle

/-!
# The LMO invariant of a tensor product

Values of the unnormalised LMO invariant of two Lagrangian cobordisms multiply to a value of
their tensor product, and so the normalised invariant takes tensor products to tensor products.

## Main results

* `FiniteTypeFoundations.IsUnnormalizedLMOValue.tensor`: unnormalised values multiply.
* `FiniteTypeFoundations.IsLMOValue.tensor_class`: normalised values multiply.
-/

noncomputable section

namespace FiniteTypeFoundations

variable {g f h k : ℕ}

/-- **Unnormalised values of two Lagrangian cobordisms multiply.** -/
theorem IsUnnormalizedLMOValue.tensor {Φ : StrandChord.CompletedChordAlgebra ℚ (Fin 3)}
    {w v w' v' : NonAssocWord Unit} {M : Cobordism g f} {N : Cobordism h k}
    {x : TsA ℚ g f} {x' : TsA ℚ h k} (hM : M.IsLagrangian) (hN : N.IsLagrangian)
    (hx : IsUnnormalizedLMOValue Φ w v M x.1) (hx' : IsUnnormalizedLMOValue Φ w' v' N x'.1) :
    ∃ P, Quot.mk _ P = CobordismClass.tensor (Quot.mk _ M) (Quot.mk _ N) ∧
      IsUnnormalizedLMOValue Φ (w * w') (v * v') P (TsA.tensor x x').1 := by
  obtain ⟨T, hT, -, c, S, L, A, hS, hL, hA, hAw, hAv, hAz⟩ := hx
  obtain ⟨T', hT', -, c', S', L', B, hS', hL', hB, hBw, hBv, hBz⟩ := hx'
  obtain ⟨P, hP⟩ := Cobordism.exists_isTensor M N
  obtain ⟨R, ι, κ, hJux, hR⟩ := BottomTopTangle.exists_presents_tensor hT hT' hP
  obtain ⟨D, hD⟩ := QTangleDecomposition.exists_isBeside A B
  obtain ⟨S'', hS'', hL'', hD''⟩ := hJux.exists_presents_beside hS.2 hS'.2 hL hL' hA hB hD
  have hcube := hR.isHomologyCube (hP.isLagrangian hM hN)
  refine ⟨P, (CobordismClass.tensor_mk hP).symm, R, hR, hcube,
    c + c', S'', _, D.renamed (sideComponents g f c h k c'), ⟨hcube, hS''⟩, hL'', hD'', ?_, ?_,
    hD.isSurgeryValue hAz hBz⟩
  · change D.top = _
    rw [hD.top, hAw, hBw, map_mul]
  · change D.bottom = _
    rw [hD.bottom, hAv, hBv, map_mul]

/-- **Normalised values of two classes of Lagrangian cobordisms multiply.** -/
theorem IsLMOValue.tensor_class {Φ : StrandChord.CompletedChordAlgebra ℚ (Fin 3)}
    {w v w' v' : NonAssocWord Unit} {a : LagrangianClass g f} {b : LagrangianClass h k}
    {z : TsA ℚ g f} {z' : TsA ℚ h k}
    (hz : IsLMOValue Φ w v a.1 z) (hz' : IsLMOValue Φ w' v' b.1 z') :
    IsLMOValue Φ (w * w') (v * v') (a.tensor b).1 (TsA.tensor z z') := by
  refine hz.tensor hz' (by rw [NonAssocWord.length_mul, hz.1.2.2.1, hz'.1.2.2.1])
    (by rw [NonAssocWord.length_mul, hz.1.2.2.2.1, hz'.1.2.2.2.1]) (a.tensor b).2
    fun M N x x' hMc hNc hx hx' => ?_
  obtain ⟨M₀, hM₀, hM⟩ := a.2
  obtain ⟨N₀, hN₀, hN⟩ := b.2
  have hM' := hM.of_equivalent (Cobordism.equivalent_of_mk_eq (hM₀.trans hMc.symm))
  have hN' := hN.of_equivalent (Cobordism.equivalent_of_mk_eq (hN₀.trans hNc.symm))
  obtain ⟨P, hP, hu⟩ := IsUnnormalizedLMOValue.tensor hM' hN' hx hx'
  exact ⟨P, hP.trans (congrArg₂ CobordismClass.tensor hMc hNc), hu⟩

end FiniteTypeFoundations

end
