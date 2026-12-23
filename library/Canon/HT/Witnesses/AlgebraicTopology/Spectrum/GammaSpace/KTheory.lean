import Canon.AlgebraicTopology.Spectrum.GammaSpace.KTheory

namespace HT.Witnesses.AlgebraicTopology.Spectrum.GammaSpace.KTheory

/-- Multiplication by `2` on `ℤ`, the homomorphism `f : B → A` of the Picard category. -/
def timesTwo : ℤ →+ ℤ := AddMonoidHom.mulLeft 2

/-- The object `1` of the Picard category `P_f` of `f = (2 ·) : ℤ →+ ℤ` (Schwede, Symmetric
spectra, Exercise E.I.51, opening definition, pdf p. 209). -/
def picardTimesTwoOne : PicardCategory timesTwo := ⟨1⟩

/-- The object `1` of `P_{2·}` is not isomorphic to the unit `0`: `0 + 2b = 1` has no solution
in `ℤ`, so `P_{2·}` has two components. -/
theorem picardTimesTwo_isEmpty_hom :
    IsEmpty ((⟨0⟩ : PicardCategory timesTwo) ⟶ picardTimesTwoOne) :=
  ⟨fun g => by
    obtain ⟨b, hb⟩ := g
    change (0 : ℤ) + 2 * b = 1 at hb
    omega⟩

end HT.Witnesses.AlgebraicTopology.Spectrum.GammaSpace.KTheory

