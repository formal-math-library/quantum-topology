import Canon.Lemmas.StableHomotopy.EquivariantLoop

/-!
# The homotopy category of naive equivariant spectra is preadditive

For a locally compact group `G`, the sets `[X, Y]^{hG} = ho Sh_G (X, Y)` of morphisms of the
homotopy category of naive `G`-spectra are abelian groups for which composition is additive in
both variables.  The instance below records this, so that the abelian group `[X, Y]^{hG}` and
its zero are available.
-/

universe u

open CategoryTheory

namespace GSpectrum

variable {G : Type u} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]

/-- The homotopy category of naive `G`-spectra is preadditive: every `G`-spectrum `Y` is Borel
weakly equivalent to the loop spectrum `Ω(Y ∧ S¹)`, and the sum of two classes of maps into `Y`
is given by the concatenation of loops. -/
noncomputable instance : Preadditive (BorelHomotopyCategory.{u} G) :=
  borelPreadditive

end GSpectrum
