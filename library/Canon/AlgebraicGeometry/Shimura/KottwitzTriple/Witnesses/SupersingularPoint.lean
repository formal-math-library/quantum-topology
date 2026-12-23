import Canon.Lemmas.ComplementaryLemmas.Shimura.SupersingularPoint

/-!
# The inner twisting system of a supersingular elliptic curve

A supersingular elliptic curve over the field with four elements whose Frobenius is multiplication
by `-2` has the Kottwitz triple `(-2; -2, δ)` of `GL₂` with `δ = (0, -2; 1, 0)`. The group `I` of
its system is the group of units of the Hamilton quaternions.
-/

noncomputable section

namespace KottwitzTriple.Witnesses

open AlgebraicGroup ComplementaryLemmas.QuaternionGroup

/-- The triple of a supersingular elliptic curve over `𝔽₄` has a system `(I, a, (j_ℓ))` in which `I`
is the group of units of the Hamilton quaternions, the endomorphism algebra of the curve.
Catalogue: nt-con-inner-twisting-system-i-a-j-attached-to-a-kottwitz-triple. -/
theorem exists_supersingular : ∃ S : InnerTwistingSystem (generalLinearFin 2) 2 (Cubic ℚ_[2])
    (conjugation ℚ_[2]) (scalar minusTwo)
    (fun ℓ _ _ => scalar (k := ℚ_[ℓ]) (Units.map (algebraMap ℚ ℚ_[ℓ]) minusTwo)) delta,
    S.I = units ℚ :=
  ⟨supersingularSystem, rfl⟩

end KottwitzTriple.Witnesses
