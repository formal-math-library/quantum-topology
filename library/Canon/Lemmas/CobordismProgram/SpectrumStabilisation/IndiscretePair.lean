import Canon.AlgebraicTopology.StableHomotopy.Spectrum

/-!
# The spectrum of two indiscrete points

Every level is two indiscrete points, and the structure maps keep a point away from the ends of
the interval.
-/

open scoped unitInterval

noncomputable section

namespace CobordismProgram.IndiscreteSpectrum

/-- Two indiscrete points. -/
structure TwoPoints where
  /-- The name of the point. -/
  val : Bool

instance : TopologicalSpace TwoPoints := ⊤

/-- The spectrum of two indiscrete points, the structure maps keeping a point away from the ends
of the interval. -/
noncomputable abbrev indiscrete : SequentialSpectrum.{0} where
  space _ := TwoPoints
  base _ := ⟨false⟩
  structMap _ := ⟨fun p => if p.1 = 0 ∨ p.1 = 1 then ⟨false⟩ else p.2, continuous_top⟩
  structMap_zero _ _ := if_pos (Or.inl rfl)
  structMap_one _ _ := if_pos (Or.inr rfl)
  structMap_base _ _ := ite_self _

end CobordismProgram.IndiscreteSpectrum
