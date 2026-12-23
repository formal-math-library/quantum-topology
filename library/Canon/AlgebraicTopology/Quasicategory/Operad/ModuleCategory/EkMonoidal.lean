import Canon.AlgebraicTopology.Quasicategory.Algebra.ModuleOperad
import Canon.AlgebraicTopology.Quasicategory.Operad.OperadicColimit
import Canon.AlgebraicTopology.Quasicategory.Operad.LittleCubes.NerveProj
import Canon.AlgebraicTopology.Quasicategory.SymmetricMonoidal.Basic

/-!
# Modules over an algebra in the little cubes operad

For a symmetric monoidal ∞-category `q : C ⟶ N(Fin∗)` with geometric realizations preserved
separately in each variable, and an `E_k`-algebra `A` in it, the modules over `A` form the
`E_k`-monoidal ∞-category `SSet.OperadModuleMonoidalStructure`: the fibre over `A` of the module
operad of the base change of `q` along `E_k^⊗ ⟶ N(Fin∗)`.
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Topology

noncomputable section

namespace Operad.LittleCubesTensor

/-- The ∞-operad `E_k^⊗` of little `k`-cubes: the nerve of the topological category of little
`k`-cubes. -/
abbrev ekNerve (k : ℕ) : SSet.{u} :=
  SSet.uliftFunctor.{u, 0}.obj (topCoherentNerve (LittleCubesTensor k))

/-- The projection `E_k^⊗ ⟶ N(Fin∗)`, forgetting the cubes. -/
def ekNerveProj (k : ℕ) : ekNerve.{u} k ⟶ SSet.finPointedNerve.{u} :=
  SSet.uliftFunctor.{u, 0}.map (topCoherentNerve.map (EnrichedFunctor.ofContinuousMap
      (continuous_eComp k) (fun _ _ _ => continuous_of_discreteTopology)
      (forget k ⋙ LocallyDiscreteTop.of FinPointed) (continuous_forget_map k)) ≫
    LocallyDiscreteTop.toNerve)

end Operad.LittleCubesTensor

namespace SSet

open Operad.LittleCubesTensor

/-- The `E_k`-algebras in `q : C ⟶ N(Fin∗)`: sections over `E_k^⊗` of its base change that
preserve inert morphisms. -/
abbrev ekAlgebraSections {C : SSet.{u}} (k : ℕ) (q : C ⟶ finPointedNerve.{u}) : SSet.{u} :=
  (algSections (ekNerveProj.{u} k) (pullback.snd q (ekNerveProj.{u} k)) : SSet.{u})

/-- The `E_k`-monoidal ∞-category `Mod^{E_k}_A(C)^⊗ ⟶ E_k^⊗` of modules over an `E_k`-algebra `A`
in a symmetric monoidal ∞-category `q` that has geometric realizations, preserved by the tensor
product separately in each variable: the fibre over `A` of the module operad of the base change of
`q` to `E_k^⊗`, with its projection. That this projection is a coCartesian fibration of ∞-operads
under these hypotheses is a theorem of the source, not part of the definition.

See more: lurie-ha p.760 -/
def OperadModuleMonoidalStructure {C : SSet.{u}} (k : ℕ) (q : C ⟶ finPointedNerve.{u})
    (_hq : IsSymmetricMonoidalInfinityCategory q)
    (_hcolim : IsCompatibleWithColimitsOfShape (𝟙 finPointedNerve.{u}) q deltaOpNerve.{u})
    (A : (ekAlgebraSections k q) _⦋0⦌) : Over (ekNerve.{u} k) :=
  Over.mk (Y := modObjectsOver (ekNerveProj.{u} k) (pullback.snd q (ekNerveProj.{u} k)) A)
    (pullback.fst _ _ ≫ (modObjectsOperad _ _).ι ≫ fst _ _ ≫ (modObjects _ _).ι ≫
      fiberwiseSections.proj _ _ (pullback.snd q (ekNerveProj.{u} k)))

end SSet
