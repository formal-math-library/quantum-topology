import Canon.Lemmas.ComplementaryLemmas.Kottwitz.GLTwo

/-!
# The Frobenius and the valuation

The Frobenius of `W(k)[1/p]` does not change the valuation, so the valuation of the determinant is
a function on `B(GL₂)`.
-/

open CategoryTheory
open scoped Isocrystal

noncomputable section

namespace ComplementaryLemmas.Kottwitz

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [PerfectRing k p]

open WittVector

/-- The Frobenius of `W(k)[1/p]` does not change the valuation. -/
theorem valuation_frobenius (z : K(p, k)ˣ) : valuation (WittVector p k) K(p, k)
    (Units.map (FractionRing.frobeniusAlgEquiv p k : K(p, k) →* K(p, k)) z) =
      valuation (WittVector p k) K(p, k) z := by
  have hp := WittVector.irreducible (k := k) p
  obtain ⟨n, u, hz⟩ :=
    IsDiscreteValuationRing.exists_units_eq_smul_zpow_of_irreducible (K := K(p, k)) hp z.ne_zero
  have h (a : WittVector p k) : FractionRing.frobeniusAlgEquiv p k (algebraMap _ K(p, k) a) =
      algebraMap _ K(p, k) (frobeniusEquiv p k a) :=
    IsFractionRing.ringEquivOfRingEquiv_algebraMap _ _
  refine (valuation_eq (u := Units.map (frobeniusEquiv p k : WittVector p k →* _) u) hp ?_).trans
    (valuation_eq hp hz).symm
  refine (congrArg (FractionRing.frobeniusAlgEquiv p k) hz).trans ?_
  rw [Units.smul_def, Algebra.smul_def, map_mul, map_zpow₀, h, h, map_natCast, Units.smul_def,
    Algebra.smul_def]
  rfl

end ComplementaryLemmas.Kottwitz
