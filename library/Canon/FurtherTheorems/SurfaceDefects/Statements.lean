/-
The bicategories of domain walls between Reshetikhin–Turaev theories: statements.
-/
import Canon.DefectTQFT.AlgebraBicategory
import Canon.DefectTQFT.Bicategory.Equivalence
import Canon.DefectTQFT.Bicategory.Restriction
import Canon.DefectTQFT.ComponentInclusion
import Canon.DefectTQFT.ModuleCategory.Bicategory
import Canon.DefectTQFT.RightModulePseudofunctor
import Canon.TensorCat.ComponentPivotal
import Canon.TensorCat.IndecomposableMultifusion
import Canon.TensorCat.SurfaceDefects.BimodulesOverPairPivotal
import Canon.TensorCat.SurfaceDefects.PhaseAlgebra

/-!
# Bicategories of domain walls

For two haploid commutative Δ-separable symmetric Frobenius algebras `A`, `B` of a modular
category, a component `W` of the multifusion category `M` of `A`–`B`-bimodules gives a diagram of
bicategories: algebras of `W`, algebras of `M` and `W`-module categories, once plain and once with
Frobenius structures and module traces.

* `FurtherTheorems.SurfaceDefects.frobeniusAlgebras_equivalences`: the equivalences between the
  bicategories with Frobenius structures and traces.
* `FurtherTheorems.SurfaceDefects.semisimpleAlgebras_equivalences`: those between the plain ones.
* `FurtherTheorems.SurfaceDefects.algebraSquares_commute`: forgetting the structures makes two
  commutative squares.
-/

universe w v u

open CategoryTheory MonoidalCategory Limits Bicategory MonObj ComonObj
open DefectTQFT TensorCat

namespace FurtherTheorems.SurfaceDefects

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] {E : Type u} [Category.{v} E]
  [Preadditive E] [Linear k E] [MonoidalCategory E] [MonoidalPreadditive E] [MonoidalLinear k E]
  [BraidedCategory E] [RightRigidCategory E] {θ : 𝟭 E ≅ 𝟭 E} (hE : IsModular k θ) {A B : E}
  [FrobeniusObj A] [FrobeniusObj B] [IsCommMonObj A] [IsCommMonObj B]
  (hA : IsPhaseAlgebra k θ hE.1.2.1 A) (hB : IsPhaseAlgebra k θ hE.1.2.1 B)

/-- **Frobenius algebras of a component, module categories with trace, and Frobenius algebras of
all bimodules.**  Let `A`, `B` be haploid commutative Δ-separable symmetric Frobenius algebras of a
modular category and `W` a component of the multifusion category `M` of `A`–`B`-bimodules, both with
the pivotal structure from the modular category.  Two pseudofunctors on the bicategory of the
Δ-separable symmetric Frobenius algebras of `W`, their bimodules and bimodule maps, are equivalences
of bicategories:

* iii) right modules, with values in the `W`-module categories with a module trace, their module
  functors and module transformations; the trace is the left trace of the underlying morphisms;
* iv) inclusion, with values in the bicategory of the Δ-separable symmetric Frobenius algebras of
  `M`: product and coproduct are kept, unit and counit are composed with the projection and the
  inclusion of the unit `U` of `W`.

Convention: `k` is any algebraically closed field of characteristic zero; module categories are in the universes of `W`; zero algebras and zero categories are objects.

Catalogue: qt-thm-w-part-rt-surface-defects-1 -/
theorem frobeniusAlgebras_equivalences :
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
                  a.comul = Δ[F.obj].hom ∧ a.counit = ε[F.obj].hom ≫ R.i :=
  sorry

/-- **Algebras of a component, its module categories, and algebras of all bimodules.**  Let `A`,
`B` be haploid commutative Δ-separable symmetric Frobenius algebras of a modular category.  The
`A`–`B`-bimodules form an indecomposable multifusion category `M`, and for every component `W` of
`M` two pseudofunctors on the algebras of `W` are equivalences of bicategories:

* i) right modules, with values in the finite semisimple `W`-module categories;
* ii) inclusion, with values in the algebras of `M`.

Convention: algebras are the semisimple ones, the objects of the source's `Alg`, since the right modules of another algebra form no semisimple category; `k` is any algebraically closed field of characteristic zero; module categories are in the universes of `W`.

Catalogue: qt-thm-w-part-rt-surface-defects-2 -/
theorem semisimpleAlgebras_equivalences :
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
              IsBicategoryEquivalence ii ∧ IsRestriction ii (includedAlgebras R) :=
  sorry

/-- **The diagram of the bicategories commutes.**  In the setting of
`frobeniusAlgebras_equivalences` and `semisimpleAlgebras_equivalences`, the equivalences i)–iv)
described there form two squares with the pseudofunctors that forget structure: `forgetW` and
`forgetM` send a Frobenius algebra of `W` and of `M` to its algebra, and `incl` sends a module
category with a trace to the module category.  Forgetting and then i) is iii) and then `incl`;
forgetting and then ii) is iv) and then forgetting.

Convention: the equalities of pseudofunctors are strict; all seven are determined by what they restrict (right modules, inclusion, an identity) and the traces and Frobenius structures of their values; `k` is any algebraically closed field of characteristic zero; module categories are in the universes of `W`.

Catalogue: qt-thm-w-part-rt-surface-defects-3 -/
theorem algebraSquares_commute :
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
              forgetW.comp i = iii.comp incl ∧ forgetW.comp ii = iv.comp forgetM :=
  sorry

end FurtherTheorems.SurfaceDefects
