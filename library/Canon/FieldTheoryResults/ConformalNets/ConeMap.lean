/-
Positive maps between vacuum sectors.
-/
import Canon.Analysis.VonNeumannAlgebra.Subfactor.Bimodule

/-!
# Positive maps between vacuum sectors

Standard spaces have a positive cone each, and vacuum sectors are standard spaces. Here we say when
a map between two is completely positive.
-/

open VonNeumannAlgebra
open scoped InnerProductSpace ComplexOrder

noncomputable section

namespace FieldTheoryResults.ConformalNets

/-- The linear map `f` of standard spaces is completely positive from the cone of `S` to that of
`T`: for `v` and `w` in the cones the numbers `⟨z_p J z_q w, f (y_p J y_q v)⟩` have a sum that is
not negative. -/
def IsConeMap {H₁ H₂ : Type} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {M : VonNeumannAlgebra H₁} {N : VonNeumannAlgebra H₂} (S : StandardForm M)
    (T : StandardForm N) (f : S.space →L[ℂ] T.space) : Prop :=
  ∀ {P : Type} [Fintype P] (y : P → M.toStarSubalgebra) (z : P → N.toStarSubalgebra),
    ∀ v ∈ S.cone, ∀ w ∈ T.cone,
      0 ≤ ∑ p, ∑ q, ⟪T.rep (z p) (T.J (T.rep (z q) w)), f (S.rep (y p) (S.J (S.rep (y q) v)))⟫_ℂ

end FieldTheoryResults.ConformalNets
