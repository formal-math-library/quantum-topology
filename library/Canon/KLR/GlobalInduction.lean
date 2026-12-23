/-
The global induction and restriction functors of the Khovanov–Lauda–Rouquier algebras.
-/
import Canon.KLR.ParabolicInduction
import Canon.Lemmas.GradedModule.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Biproducts
import Mathlib.CategoryTheory.Pi.Basic

/-!
# The global induction and restriction functors

A module over `R = ⨁_ν R(ν)` is a family of graded modules, one over each Khovanov–Lauda–Rouquier
algebra `R(ν)`, and a module over `R ⊗ R` is a family of graded modules, one over each
`R(ν) ⊗ R(ν')`. The functors `Ind` and `Res` are the sums of the induction and restriction
functors `Ind_{ν,ν'}` and `Res_{ν,ν'}` of the parabolic inclusions `R(ν) ⊗ R(ν') → R(ν + ν')`.

## Main definitions

* `KLRAlgebra.globalInd c Q`: the functor `Ind` from the modules over `R ⊗ R` to the modules
  over `R`.
* `KLRAlgebra.globalRes c Q`: the functor `Res` from the modules over `R` to the modules over
  `R ⊗ R`.
-/

universe u v

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace KLRAlgebra

variable {I : Type u} {k : Type v} [CommRing k] (c : I → I → ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k) [Fact (IsHomogeneous c Q)]

/-- The graded modules over `R(ν)` are the graded modules over `R(μ)` when `ν = μ`. -/
noncomputable def congrModule {ν μ : Multiset I} (h : ν = μ) :
    GradedModuleCatB (grading c Q ν) ⥤ GradedModuleCatB (grading c Q μ) :=
  h ▸ 𝟭 _

/-- A weight `μ` is a sum `ν + ν'` in finitely many ways. -/
instance finite_pairs (μ : Multiset I) : Finite {p : Multiset I × Multiset I // p.1 + p.2 = μ} :=
  ((Multiset.antidiagonal μ).finite_toSet.subset fun _ hp =>
    Multiset.mem_antidiagonal.2 hp).to_subtype

/-- The global restriction functor `Res` from the modules over `R = ⨁_ν R(ν)` to the modules
over `R ⊗ R`, the sum of the restriction functors `Res_{ν,ν'}` of the parabolic inclusions
`R(ν) ⊗ R(ν') → R(ν + ν')`: it sends a family `(M_μ)` of graded modules over the algebras
`R(μ)` to the family whose member at `(ν, ν')` is `Res_{ν,ν'} (M_{ν+ν'})`.

See more: khovanov-lauda-i p.35
See more: khovanov-lauda-i p.35
Convention: wider than the source, whose modules are families of finitely generated graded modules with finitely many members other than zero, over a graph and a field: here all families of graded left modules, any commutative ring `k` and homogeneous `Q`; morphisms are families of degree-preserving maps. -/
noncomputable def globalRes :
    (∀ μ : Multiset I, GradedModuleCatB (grading c Q μ)) ⥤
      ∀ p : Multiset I × Multiset I,
        GradedModuleCatB (Submodule.tensorGrading (grading c Q p.1) (grading c Q p.2)) :=
  Functor.pi' fun p => Pi.eval _ (p.1 + p.2) ⋙ parabolicRes c Q p.1 p.2

/-- The global induction functor `Ind` from the modules over `R ⊗ R` to the modules over
`R = ⨁_ν R(ν)`, the sum of the induction functors `Ind_{ν,ν'}` of the parabolic inclusions
`R(ν) ⊗ R(ν') → R(ν + ν')`: it sends a family `(N_{ν,ν'})` of graded modules over the algebras
`R(ν) ⊗ R(ν')` to the family whose member at `μ` is the direct sum of the modules
`Ind_{ν,ν'} (N_{ν,ν'})` over the pairs with `ν + ν' = μ`.

See more: khovanov-lauda-i p.35
See more: khovanov-lauda-i p.35
Convention: wider than the source, whose modules are families of finitely generated graded modules with finitely many members other than zero, over a graph and a field: here all families of graded left modules, any commutative ring `k` and homogeneous `Q`; morphisms are families of degree-preserving maps. -/
noncomputable def globalInd :
    (∀ p : Multiset I × Multiset I,
        GradedModuleCatB (Submodule.tensorGrading (grading c Q p.1) (grading c Q p.2))) ⥤
      ∀ μ : Multiset I, GradedModuleCatB (grading c Q μ) :=
  Functor.pi' fun μ =>
    { obj := fun N => ⨁ fun q : {p : Multiset I × Multiset I // p.1 + p.2 = μ} =>
        (congrModule c Q q.2).obj ((parabolicInd c Q q.1.1 q.1.2).obj (N q.1))
      map := fun f => biproduct.map fun q =>
        (congrModule c Q q.2).map ((parabolicInd c Q q.1.1 q.1.2).map (f q.1))
      map_id := fun N => by
        refine biproduct.hom_ext' _ _ fun q => ?_
        rw [biproduct.ι_map, Category.comp_id, Pi.id_apply, CategoryTheory.Functor.map_id,
          CategoryTheory.Functor.map_id, Category.id_comp]
      map_comp := fun f g => by
        refine biproduct.hom_ext' _ _ fun q => ?_
        rw [biproduct.ι_map, biproduct.ι_map_assoc, biproduct.ι_map, Pi.comp_apply,
          CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, Category.assoc] }

end KLRAlgebra
