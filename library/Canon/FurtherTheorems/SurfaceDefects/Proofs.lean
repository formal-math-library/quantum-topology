/-
The bicategories of domain walls: proofs.
-/
import Canon.Lemmas.DefectTQFT.Walls.ModuleMorita.Biequivalence
import Canon.Lemmas.DefectTQFT.Walls.SemisimpleInclusion
import Canon.Lemmas.FurtherTheorems.DomainWalls.FrobeniusValues
import Canon.Lemmas.FurtherTheorems.DomainWalls.Setting
import Canon.Lemmas.FurtherTheorems.DomainWalls.Squares
import Canon.FurtherTheorems.SurfaceDefects.Statements
import Canon.TensorCat.CentreFunctor.Nondegenerate.Proofs

/-!
# The bicategories of domain walls: proofs

Right modules and the inclusion are equivalences of bicategories, with and without Frobenius
structures and traces, and the two squares that they form commute.  The component of a simple
summand of the unit is a spherical fusion category with the restricted pivotal structure.

## Main results

* `FurtherTheorems.SurfaceDefects.semisimpleAlgebras_equivalences_proved`
* `FurtherTheorems.SurfaceDefects.frobeniusAlgebras_equivalences_proved`
* `FurtherTheorems.SurfaceDefects.algebraSquares_commute_proved`
-/

universe w v u

open CategoryTheory MonoidalCategory Limits Bicategory MonObj ComonObj
open DefectTQFT TensorCat

namespace FurtherTheorems.SurfaceDefects

open DefectTQFT.Walls

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] {E : Type u} [Category.{v} E]
  [Preadditive E] [Linear k E] [MonoidalCategory E] [MonoidalPreadditive E] [MonoidalLinear k E]
  [BraidedCategory E] [RightRigidCategory E] {θ : 𝟭 E ≅ 𝟭 E} (hE : IsModular k θ) {A B : E}
  [FrobeniusObj A] [FrobeniusObj B] [IsCommMonObj A] [IsCommMonObj B]
  (hA : IsPhaseAlgebra k θ hE.1.2.1 A) (hB : IsPhaseAlgebra k θ hE.1.2.1 B)

/-- **Algebras of a component, its module categories, and algebras of all bimodules.**

Route: the source's, whose steps have names in `DefectTQFT.Walls`.  Every finite semisimple module
category is that of the right modules of an algebra, and bimodules are the module functors:
`semisimpleRightModules_isBiequivalence`; every algebra of an indecomposable multifusion category is
Morita equivalent to one of the component: `isBicategoryEquivalence_includedSemisimple`.
Departures: none. -/
theorem semisimpleAlgebras_equivalences_proved :
    letI : PivotalCategoryB E := twistPivotal θ hE.1.2.1
    ∃ _ : IsIdempotentComplete E,
      let M := BimodulesOverPair hA.2.comul_mul hB.2.comul_mul
      IsIndecomposableMultifusion k M ∧
      ∃ (_ : HasCoequalizers M) (_ : ∀ X : M, PreservesColimitsOfSize.{0, 0} (tensorLeft X))
        (_ : ∀ X : M, PreservesColimitsOfSize.{0, 0} (tensorRight X)),
        ∀ {U : M} (R : Retract U (𝟙_ M)) [Simple U],
          let e := R.r ≫ R.i
          let W := (componentSubcategory e e).FullSubcategory
          ∃ (_ : MonoidalPreadditive W) (_ : MonoidalLinear k W)
            (_ : ∀ X : W, PreservesColimitsOfSize.{0, 0} (tensorLeft X))
            (_ : ∀ X : W, PreservesColimitsOfSize.{0, 0} (tensorRight X)),
            (∃ i : Pseudofunctor (SemisimpleAlgebraBicat W)
                (ModuleCategoryBicat.{w, v, max u v} k W),
              IsBicategoryEquivalence i ∧ IsRestriction i (rightModules (C := W) k)) ∧
            ∃ ii : Pseudofunctor (SemisimpleAlgebraBicat W) (SemisimpleAlgebraBicat M),
              IsBicategoryEquivalence ii ∧ IsRestriction ii (includedAlgebras R) := by
  obtain ⟨hi, hind, rM, p, hc, hl, hr, -, hW⟩ := DomainWalls.exists_spherical_component hE hA hB
  refine ⟨hi, hind, hc, hl, hr, fun {U} R hU => ?_⟩
  obtain ⟨hadd, hlin, rW, pW, hlW, hrW, -, hs⟩ := hW R
  have := hind.1
  exact ⟨hadd, hlin, hlW, hrW,
    ⟨semisimpleRightModules k, semisimpleRightModules_isBiequivalence k,
      semisimpleRightModules_comp_forget k⟩,
    ⟨includedSemisimple k R, isBicategoryEquivalence_includedSemisimple k R hind.isIndecomposable,
      includedSemisimple_comp_forget k R⟩⟩

/-- **Frobenius algebras of a component, module categories with trace, and Frobenius algebras of all
bimodules.**

Route: the results that the source's proof uses, with names in `DefectTQFT.Walls`.  Modules over
Frobenius algebras as module categories with a trace: `frobeniusRightModules_isBiequivalence`;
inclusion of the bimodules of a component: `includedAlgebras_mapFunctor_isEquivalence`; algebras of
an indecomposable multifusion category are Morita equivalent to included ones:
`exists_frobenius_included_equivalence`; the component is spherical:
`exists_isRibbonWittTrivialisation`.
Departures: the source says only that the inclusion keeps symmetry and Δ-separability; here the
Frobenius form is also carried from an algebra of all bimodules to the Morita equivalent algebra of
the component, where a module trace makes it Δ-separable. -/
theorem frobeniusAlgebras_equivalences_proved :
    letI : PivotalCategoryB E := twistPivotal θ hE.1.2.1
    ∃ _ : IsIdempotentComplete E,
      let M := BimodulesOverPair hA.2.comul_mul hB.2.comul_mul
      IsMultifusion k M ∧
      ∃ (_ : RightRigidCategory M) (p : PivotalCategoryB M) (_ : HasCoequalizers M)
        (_ : ∀ X : M, PreservesColimitsOfSize.{0, 0} (tensorLeft X))
        (_ : ∀ X : M, PreservesColimitsOfSize.{0, 0} (tensorRight X)),
        IsUnderlyingPivotal p ∧
        ∀ {U : M} (R : Retract U (𝟙_ M)) [Simple U],
          let e := R.r ≫ R.i
          let W := (componentSubcategory e e).FullSubcategory
          ∃ (_ : MonoidalPreadditive W) (_ : MonoidalLinear k W) (_ : RightRigidCategory W)
            (_ : PivotalCategoryB W)
            (_ : ∀ X : W, PreservesColimitsOfSize.{0, 0} (tensorLeft X))
            (_ : ∀ X : W, PreservesColimitsOfSize.{0, 0} (tensorRight X)),
            IsRestrictedPivotal R ∧
            (∃ iii : Pseudofunctor (FrobeniusAlgebraBicat W)
                (TracedModuleCategoryBicat.{w, v, max u v} k W),
              IsBicategoryEquivalence iii ∧ IsRestriction iii (rightModules (C := W) k) ∧
              ∀ F : SymmetricFrobeniusAlgebra W, letI := F.frobenius
                ∃ (h : IsFiniteAbelian k (RightMod F.obj)) (h' : IsSemisimple (RightMod F.obj))
                  (Θ : ModuleTrace k W (RightMod F.obj)),
                  iii.obj F = (⟨⟨(rightModules (C := W) k).obj ⟨.mk F.obj⟩, h, h'⟩, Θ⟩ :
                    TracedModuleCategory k W) ∧
                  ∀ (N : RightMod F.obj) (f : N ⟶ N),
                    Θ.tr N f • 𝟙 (𝟙_ W) = PivotalCategoryB.leftTrace f.1) ∧
            ∃ iv : Pseudofunctor (FrobeniusAlgebraBicat W) (FrobeniusAlgebraBicat M),
              IsBicategoryEquivalence iv ∧ IsRestriction iv (includedAlgebras R) ∧
              ∀ F : SymmetricFrobeniusAlgebra W, letI := F.frobenius
                ∃ (a : FrobeniusObj F.obj.obj) (h : IsDeltaSeparableSymmetric F.obj.obj),
                  iv.obj F = (⟨F.obj.obj, h⟩ : SymmetricFrobeniusAlgebra M) ∧
                  a.mul = μ[F.obj].hom ∧ a.one = R.r ≫ η[F.obj].hom ∧
                  a.comul = Δ[F.obj].hom ∧ a.counit = ε[F.obj].hom ≫ R.i := by
  obtain ⟨hi, hind, rM, p, hc, hl, hr, hp, hW⟩ :=
    DomainWalls.exists_spherical_component hE hA hB
  refine ⟨hi, hind.1, rM, p, hc, hl, hr, hp, fun {U} R hU => ?_⟩
  obtain ⟨hadd, hlin, rW, pW, hlW, hrW, hR, hs⟩ := hW R
  have := hind.1
  exact ⟨hadd, hlin, rW, pW, hlW, hrW, hR, DomainWalls.exists_frobeniusRightModules k,
    DomainWalls.exists_includedFrobenius k hind.isIndecomposable R hR⟩

-- The statement is large; elaborating its proof takes more than the default budget.
set_option maxHeartbeats 400000 in
/-- **The diagram of the bicategories commutes.**

Route: the source checks the squares directly, as here.  The four equivalences:
`DefectTQFT.Walls.semisimpleRightModules_isBiequivalence`,
`DefectTQFT.Walls.isBicategoryEquivalence_includedSemisimple`,
`DefectTQFT.Walls.frobeniusRightModules_isBiequivalence`,
`DefectTQFT.Walls.isBicategoryEquivalence_includedFrobeniusBicat`; two restrictions of one
pseudofunctor agree on the nose: `FurtherTheorems.DomainWalls.comp_eq_comp_of_isRestriction`.
Departures: none. -/
theorem algebraSquares_commute_proved :
    letI : PivotalCategoryB E := twistPivotal θ hE.1.2.1
    ∃ _ : IsIdempotentComplete E,
      let M := BimodulesOverPair hA.2.comul_mul hB.2.comul_mul
      ∃ (_ : RightRigidCategory M) (p : PivotalCategoryB M) (_ : HasCoequalizers M)
        (_ : ∀ X : M, PreservesColimitsOfSize.{0, 0} (tensorLeft X))
        (_ : ∀ X : M, PreservesColimitsOfSize.{0, 0} (tensorRight X)),
        IsUnderlyingPivotal p ∧
        ∀ {U : M} (R : Retract U (𝟙_ M)) [Simple U],
          let e := R.r ≫ R.i
          let W := (componentSubcategory e e).FullSubcategory
          ∃ (_ : MonoidalPreadditive W) (_ : MonoidalLinear k W) (_ : RightRigidCategory W)
            (_ : PivotalCategoryB W)
            (_ : ∀ X : W, PreservesColimitsOfSize.{0, 0} (tensorLeft X))
            (_ : ∀ X : W, PreservesColimitsOfSize.{0, 0} (tensorRight X)),
            IsRestrictedPivotal R ∧
            ∃ (i : Pseudofunctor (SemisimpleAlgebraBicat W)
                (ModuleCategoryBicat.{w, v, max u v} k W))
              (ii : Pseudofunctor (SemisimpleAlgebraBicat W) (SemisimpleAlgebraBicat M))
              (iii : Pseudofunctor (FrobeniusAlgebraBicat W)
                (TracedModuleCategoryBicat.{w, v, max u v} k W))
              (iv : Pseudofunctor (FrobeniusAlgebraBicat W) (FrobeniusAlgebraBicat M))
              (forgetW : Pseudofunctor (FrobeniusAlgebraBicat W) (SemisimpleAlgebraBicat W))
              (forgetM : Pseudofunctor (FrobeniusAlgebraBicat M) (SemisimpleAlgebraBicat M))
              (incl : Pseudofunctor (TracedModuleCategoryBicat.{w, v, max u v} k W)
                (ModuleCategoryBicat.{w, v, max u v} k W)),
              (IsBicategoryEquivalence i ∧ IsRestriction i (rightModules (C := W) k)) ∧
              (IsBicategoryEquivalence ii ∧ IsRestriction ii (includedAlgebras R)) ∧
              (IsBicategoryEquivalence iii ∧ IsRestriction iii (rightModules (C := W) k) ∧
              ∀ F : SymmetricFrobeniusAlgebra W, letI := F.frobenius
                ∃ (h : IsFiniteAbelian k (RightMod F.obj)) (h' : IsSemisimple (RightMod F.obj))
                  (Θ : ModuleTrace k W (RightMod F.obj)),
                  iii.obj F = (⟨⟨(rightModules (C := W) k).obj ⟨.mk F.obj⟩, h, h'⟩, Θ⟩ :
                    TracedModuleCategory k W) ∧
                  ∀ (N : RightMod F.obj) (f : N ⟶ N),
                    Θ.tr N f • 𝟙 (𝟙_ W) = PivotalCategoryB.leftTrace f.1) ∧
              (IsBicategoryEquivalence iv ∧ IsRestriction iv (includedAlgebras R) ∧
              ∀ F : SymmetricFrobeniusAlgebra W, letI := F.frobenius
                ∃ (a : FrobeniusObj F.obj.obj) (h : IsDeltaSeparableSymmetric F.obj.obj),
                  iv.obj F = (⟨F.obj.obj, h⟩ : SymmetricFrobeniusAlgebra M) ∧
                  a.mul = μ[F.obj].hom ∧ a.one = R.r ≫ η[F.obj].hom ∧
                  a.comul = Δ[F.obj].hom ∧ a.counit = ε[F.obj].hom ≫ R.i) ∧
              IsRestriction forgetW (Pseudofunctor.id (AlgebraBicat W)) ∧
              IsRestriction forgetM (Pseudofunctor.id (AlgebraBicat M)) ∧
              IsRestriction incl (Pseudofunctor.id (LinearModuleCat.{w, v, max u v} k W)) ∧
              forgetW.comp i = iii.comp incl ∧ forgetW.comp ii = iv.comp forgetM := by
  obtain ⟨hi, hind, rM, p, hc, hl, hr, hp, hW⟩ :=
    DomainWalls.exists_spherical_component hE hA hB
  refine ⟨hi, rM, p, hc, hl, hr, hp, fun {U} R hU => ?_⟩
  obtain ⟨hadd, hlin, rW, pW, hlW, hrW, hR, hs⟩ := hW R
  have := hind.1
  exact ⟨hadd, hlin, rW, pW, hlW, hrW, hR,
    DomainWalls.exists_squares k hind.isIndecomposable R hR⟩

end FurtherTheorems.SurfaceDefects
