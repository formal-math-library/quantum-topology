import Canon.AlgebraicGeometry.Perfectoid.ProEtale

noncomputable section

namespace ProEtaleWidening.ProdOverEmptyNat

open CategoryTheory AlgebraicGeometry

universe u

/-- The hypothesis the source places on `S` fails at this instance: the discrete space `ℕ` is not
compact, so not profinite. -/
theorem not_compactSpace_nat : ¬ CompactSpace ℕ := fun _ =>
  have : Finite ℕ := finite_of_compact_of_discrete
  not_finite ℕ

end ProEtaleWidening.ProdOverEmptyNat
