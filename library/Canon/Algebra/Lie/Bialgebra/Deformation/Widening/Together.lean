import Canon.Algebra.Lie.Bialgebra.Deformation.Sanity
import Canon.Algebra.Lie.Bialgebra.Deformation.Widening.ExampleAffineDerivation

/-- The standing conditional row, fed the standard structure's `δ y = x ∧ y`, gives
`D y = 2 ⁅x, y⁆`. -/
example :
    AffineDerivationExample.AffineLie.standard.derivation AffineDerivationExample.AffineLie.y =
      (2 : ℚ) • ⁅AffineDerivationExample.AffineLie.x, AffineDerivationExample.AffineLie.y⁆ :=
  LieBialgebra.derivation_of_cobracket_eq_wedge _ _ _ _
    (AffineDerivationExample.AffineLie.standard_cobracket_apply _ |>.trans (one_smul _ _))
