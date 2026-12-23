import Canon.AlgebraicTopology.Spectrum.Thom.Pin2
import Canon.AlgebraicTopology.Spectrum.Thom.Pin2.Sanity
import Mathlib.AlgebraicTopology.SingularHomology.Basic
import Mathlib.Algebra.Homology.Embedding.ExtendHomotopy

noncomputable section

namespace HT.Witnesses.AlgebraicTopology.Spectrum.Thom.Pin2
open CategoryTheory Quaternion

/-- `Σ^∞_+` with `𝔽₂` coefficients: singular `𝔽₂`-chains, placed in degrees `-n` of `K(𝔽₂)`. -/
def singularF2 : TopCat.{0} ⥤ SanityKF2 :=
  (AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} (ZMod 2))).obj
      (ModuleCat.of (ZMod 2) (ZMod 2)) ⋙
    ComplexShape.embeddingDownNat.extendFunctor _ ⋙ HomotopyCategory.quotient _ _

end HT.Witnesses.AlgebraicTopology.Spectrum.Thom.Pin2
