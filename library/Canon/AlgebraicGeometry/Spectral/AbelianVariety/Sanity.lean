import Canon.AlgebraicTopology.Quasicategory.Basic
import Canon.AlgebraicTopology.Quasicategory.CommMon
import Canon.AlgebraicTopology.Quasicategory.GeometricRealization
import Canon.CategoryTheory.InfinityTwo.Basic
import Canon.InfinityCat.FullyFaithful
import Canon.InfinityCat.UnitTransformation
import Mathlib.AlgebraicTopology.Quasicategory.Basic
import Mathlib.Data.ENat.Defs
import Canon.AlgebraicTopology.Quasicategory.CommMon.Sanity
import Canon.Lemmas.AlgebraicGeometry.SmoothGeometricallyReduced
import Canon.Lemmas.ComplementaryLemmas.Spectral.FunctorOfPoints
import Canon.Lemmas.ComplementaryLemmas.Spectral.SchemesOver
import Canon.Lemmas.ComplementaryLemmas.Spectral.ZeroStacks
import Canon.Lemmas.InfinityCat.ArrowMapLifting
import Canon.NT.Witnesses.AlgebraicGeometry.Hitchin.Stability
import Mathlib.AlgebraicTopology.Quasicategory.Nerve

universe u

open CategoryTheory Limits Opposite MonoidalCategory MonoidalClosed Simplicial SSet
  CommMonSanity

noncomputable section

namespace AlgebraicGeometry.Spectral.AbelianVarietySanity

open ComplementaryLemmas.Spectral

section Schemes

variable (R : CommRingCat.{u})

/-- The projective line over the rational numbers. -/
abbrev projectiveLine : Over (Spec (.of ℚ)) :=
  Over.mk NT.Witnesses.AlgebraicGeometry.Hitchin.Stability.toSpecQ

end Schemes

end AlgebraicGeometry.Spectral.AbelianVarietySanity
