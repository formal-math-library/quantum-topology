import Canon.AlgebraicTopology.Spectrum.SModule.Duality.RelEval

universe u v

noncomputable section

namespace CoordinateFree

open CategoryTheory Limits

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

variable {𝕃 : Monad (Spectrum.{u, v} (IndexingSet.univ : IndexingSet U))}
  {L : LSmashStructure 𝕃}

namespace LSmashStructure.CommSAlgebra

variable [HasEqualizers 𝕃.Algebra] [HasCoequalizers 𝕃.Algebra] {R : L.CommSAlgebra}
  {hsymm : ∀ X Y, (L.braid X Y).hom ≫ (L.braid Y X).hom = 𝟙 _}

/-- Characterisation (EKMM III.7, p. 69): `ε : D_R M ∧_R M → R` composed with the quotient
`π : D_R M ∧ M → D_R M ∧_R M` is the evaluation `f ∧ m ↦ f(m)` on the plain smash. -/
theorem relSmashπ_dualEvalR {M : R.Mod} (F : R.FunctionMod M (L.selfRModule R.toSAlgebra)) :
    SAlgebra.relSmashπ (R.rightMod hsymm F.toMod) M ≫ R.dualEvalR hsymm F = R.dualEval M :=
  coequalizer.π_desc _ _

/-- Characterisation (EKMM III.7, p. 69): `ε` is the only map `D_R M ∧_R M → R` that restricts
along the quotient to the evaluation `f ∧ m ↦ f(m)`. -/
theorem dualEvalR_unique {M : R.Mod} (F : R.FunctionMod M (L.selfRModule R.toSAlgebra))
    (e : SAlgebra.relSmash (R.rightMod hsymm F.toMod) M ⟶ R.carrier.obj)
    (he : SAlgebra.relSmashπ (R.rightMod hsymm F.toMod) M ≫ e = R.dualEval M) :
    e = R.dualEvalR hsymm F := by
  have : Epi (SAlgebra.relSmashπ (R.rightMod hsymm F.toMod) M) := coequalizer.π_epi
  rw [← cancel_epi (SAlgebra.relSmashπ (R.rightMod hsymm F.toMod) M), he,
    relSmashπ_dualEvalR]

end LSmashStructure.CommSAlgebra

end CoordinateFree
