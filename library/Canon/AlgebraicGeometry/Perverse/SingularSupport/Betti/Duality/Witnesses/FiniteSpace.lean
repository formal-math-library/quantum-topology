import Canon.RT.Witnesses.AlgebraicGeometry.Perverse.SingularSupport.Betti.Duality

open CategoryTheory MonoidalCategory AlgebraicGeometry SingularSupportBettiDualitySanity
  RT.Witnesses.AlgebraicGeometry.Perverse.SingularSupport.Betti.Duality

noncomputable section

namespace ComplementaryLemmas

/-- The canonical self-duality of the sheaves of `ℚ`-vector spaces on a finite set `S` of points:
its counit is `(F₁, F₂) ↦ C·(S, F₁ ⊗^! F₂) = ⨁ i, F₁ i ⊗ F₂ i` and its unit is the constant sheaf
`ℚ` of the diagonal of `S × S`.
Catalogue: rt-con-canonical-self-duality-shv-quasi-compact-scheme-y. -/
def finiteSpaceCochainSelfDuality (S : Type) [Fintype S] [DecidableEq S] :
    (disc S).CochainSelfDuality :=
  datumOfSelfDuality (sumSelfDuality S)

/-- The unit of the canonical self-duality of a finite set of points is `Δ_*(ω)`.
Catalogue: rt-con-canonical-self-duality-shv-quasi-compact-scheme-y. -/
theorem finiteSpaceCochainSelfDuality_unit (S : Type) [Fintype S] [DecidableEq S] :
    (finiteSpaceCochainSelfDuality S).unit.obj =
      (disc S).diagPushforward.obj ((disc S).dualizing.obj (𝟙_ Q)) :=
  rfl

end ComplementaryLemmas
