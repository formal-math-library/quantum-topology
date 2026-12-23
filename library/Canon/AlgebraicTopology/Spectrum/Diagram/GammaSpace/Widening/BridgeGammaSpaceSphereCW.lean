import Canon.AlgebraicTopology.Spectrum.Diagram.GammaSpace
import Canon.Lemmas.ComplementaryLemmas.WSpace.Represented

open PointedTop

namespace GammaSpaceSphereCW

/-- With the spheres' finite CW structure supplied by its proof, `U_P X` has `n`-th space `X(Sⁿ)`
for every W-space `X` and every `n`, the sphere taken as the object `sphereW n` of `W`. -/
theorem toPrespectrum_level_unconditional (X : WSpace) (n : ℕ) :
    ((WSpace.toPrespectrum ComplementaryLemmas.WSpaceRepresented.sphere_isFiniteCW).obj X).X n =
      (ContinuousFunctorOn.toFunctor X).obj (ComplementaryLemmas.WSpaceRepresented.sphereW n) := rfl

end GammaSpaceSphereCW
