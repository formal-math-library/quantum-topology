import Canon.AlgebraicTopology.Spectrum.SModule.Duality

universe u v

open CategoryTheory Limits

noncomputable section

namespace CoordinateFree

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

variable {𝕃 : Monad (Spectrum.{u, v} (IndexingSet.univ : IndexingSet U))}
  {L : LSmashStructure 𝕃}

namespace LSmashStructure.CommSAlgebra

variable [HasEqualizers 𝕃.Algebra] [HasCoequalizers 𝕃.Algebra] (R : L.CommSAlgebra)
  (hsymm : ∀ X Y, (L.braid X Y).hom ≫ (L.braid Y X).hom = 𝟙 _)

/-- The *evaluation* `ε : D_R M ∧_R M → R`, `f ∧ m ↦ f(m)`, for `D_R M = F_R(M, R)` an `R`-module
`F`: the pre-quotient evaluation `dualEval` descended along the quotient
`π : D_R M ∧ M → D_R M ∧_R M`, `D_R M` a right `R`-module through `τ`. A map of S-modules; its
`R`-linearity is not claimed.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, §III.7.
See more: Elmendorf, Kriz, Mandell, May, Modern foundations for stable homotopy theory, §7, duality
paragraph after Theorem 7.10; Cohen, Bundles, Manifolds, and Homotopy, Definition 10.28; Cohen,
Bundles, Homotopy, and Manifolds.
Catalogue: ht-def-spanier-whitehead-dual-2. -/
def dualEvalR {M : R.Mod} (F : R.FunctionMod M (L.selfRModule R.toSAlgebra)) :
    SAlgebra.relSmash (R.rightMod hsymm F.toMod) M ⟶ R.carrier.obj :=
  coequalizer.desc (R.dualEval M) (by
    change (L.smash.map ((L.braid (R.functionSModule M (L.selfRModule R.toSAlgebra))
        R.carrier.obj).hom ≫ F.act)).app M.obj.carrier ≫
          R.evalSModule M (L.selfRModule R.toSAlgebra) =
      ((L.assoc (R.functionSModule M (L.selfRModule R.toSAlgebra)) R.carrier.obj
        M.obj.carrier).hom ≫ (L.smash.obj _).map M.obj.act) ≫
          R.evalSModule M (L.selfRModule R.toSAlgebra)
    rw [Functor.map_comp, NatTrans.comp_app, Category.assoc, F.act_eval,
      ← NatTrans.comp_app_assoc, ← Functor.map_comp, hsymm, CategoryTheory.Functor.map_id,
      NatTrans.id_app, Category.id_comp, Category.assoc])

end LSmashStructure.CommSAlgebra

end CoordinateFree
