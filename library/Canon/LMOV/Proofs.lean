/-
The theorem of Liu and Peng on the conjecture of Labastida, Mariño, Ooguri and Vafa: proof.
-/
import Canon.Lemmas.LMOV.Assembly.Conclusion
import Canon.Lemmas.LMOV.Assembly.ShapeBounds
import Canon.LMOV.Statements

/-!
# The theorem of Liu and Peng: proof

Proof of `LMOV.integrality`; the two consequences are proved in `Proofs/`.
-/

noncomputable section

namespace LMOV

open Homfly
open scoped Manifold

/-- **LMOV integrality for links** (Liu–Peng).

Route: Liu and Peng's proofs of their Theorems on existence and integrality, with another proof of
the pole structure. The theorem of Alexander is `Knot.IntFramedLink.exists_isFramedClosure`, with a
word of self-writhe zero on every component (`LMOV.Cable.exists_isColouredHomfly_colouredValue`).
Lemma 3.3 of Lin and Zheng, the projection of the cabling, is
`QuantumInvariant.braidValue_eq_skeinTrace_aistonMorton`, used in
`LMOV.Cable.isColouredHomfly_colouredValue`: `W` is the trace on the Hecke algebra of the cable at
idempotents of shapes; interpolation in `N` (`LMOV.Assembly.isColouredHomfly_eq`) makes it unique.
Their expansion lemma for power series of generating series is
`LMOV.Cumulant.cumulant_symmetryFactor_mul_coeff_exp` with Möbius inversion
(`LMOV.symmetryFactor_mul_partitionFunction_eq`), and their formula for `P` is
`LMOV.eq_sum_tupleExpansion_mul`. Their lemma on the quotient by the invariants of unknots, with
Schur's lemma, is replaced by the integrality of traces on the Hecke algebra
(`LMOV.Assembly.mem_intDenomRing_of_isShapeValue`). Their symmetry lemma for transposed colours is
replaced by the signs of the moments under `q ↦ -q` and `q ↦ -q⁻¹`
(`LMOV.Assembly.map_partitionFunction_of_neg`, `LMOV.Assembly.map_partitionFunction_of_neg_inv`,
`LMOV.Assembly.map_bps_mul_sq`). Departure for the pole structure: the degree lemma by cut-and-join
equations, the Mariño–Vafa formula on which it rests, the fractional framings with the lemma of
Aiston and Morton, and their propositions on poles are replaced by congruences of skein relations at
every root of unity: the local identities `LMOV.Congruence.exists_localSetting_hasLocal`, the
induction over crossings `LMOV.Configuration.Config.dvd_khat_of_ordinary` and
`LMOV.Configuration.Config.exists_khat_eq_levelOne`, the twisting by torus braids
`LMOV.Assembly.exists_cumulant_eq_pow_mul`, `LMOV.Assembly.exists_cumulant_sub_eq_pow_mul` and
`LMOV.Assembly.exists_sq_mul_cumulant_eq`, which give
`LMOV.Assembly.hasRootBounds_of_isColouredHomfly` and so `LMOV.Assembly.isRegular_bps`. The
multi-cover lemma with the theorems of number theory and of Fermat behind it, and the proposition on
the ring of the functions `T`, are replaced by valuation rings of `ℚ(a, q)` at the primes: the
plethysm with `p_l` is the power `l` modulo `l` (`LMOV.Assembly.C_dvd_plethysm_sub_pow`), so
`G - ψ_l G / l` is integral for the free energy `G` (`LMOV.Assembly.sub_stretchSeries_mem`), hence
so are `f` and `P` (`LMOV.Assembly.freeEnergy_mem_primeRing`, `LMOV.Assembly.bps_mem_primeRing`);
`LMOV.Criterion.exists_intCast_isBPSNumbers` then gives the finite integral expansion. -/
theorem integrality_proved {k : ℕ} (hk : 0 < k)
    (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k) :
    ∃ W f P : (Fin k → YoungDiagram) → AQField,
      IsColouredHomfly L W ∧ IsFreeEnergyFamily W f ∧ IsBPSFamily f P ∧
      (∀ W' f' P', IsColouredHomfly L W' → IsFreeEnergyFamily W' f' → IsBPSFamily f' P' →
        W' = W ∧ f' = f ∧ P' = P) ∧
      ∀ B : Fin k → YoungDiagram, B ≠ (fun _ => ⊥) →
        ∃ N : ℕ × ℤ →₀ ℤ, IsBPSNumbers (P B) (N.mapRange Int.cast Int.cast_zero) := by
  obtain ⟨W, f, P, hW, hf, hP, huniq⟩ := Assembly.exists_families L
  exact ⟨W, f, P, hW, hf, hP, huniq, fun B hB =>
    Assembly.exists_intCast_isBPSNumbers_of_hasRootBounds hk hW
      (Assembly.hasRootBounds_of_isColouredHomfly hk hW) hf hP hB⟩

end LMOV
