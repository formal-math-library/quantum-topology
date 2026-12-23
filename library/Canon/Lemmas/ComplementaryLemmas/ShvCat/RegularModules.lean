import Canon.InfinityCat.AlgebraObjects
import Canon.Lemmas.InfinityCat.CommutativeModules.ProjInner

/-!
# The algebras as modules over themselves

Every commutative algebra is an algebra in the modules over it.  Here all of these are put together,
so that a family of algebras gives a family of modules.

## Main definitions and results

* `ComplementaryLemmas.regularModules q`: the algebras as algebras in the modules over them.
* `ComplementaryLemmas.lift_const_regularModules`: at one algebra this is `InfinityCat.regularAlgebra`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet InfinityCat

noncomputable section

namespace ComplementaryLemmas

variable {C : SSet.{u}} (q : C ⟶ NFin.{u})

/-- Every commutative algebra as an algebra in the modules over it: a section of the projection from
the modules to the algebras and the pointed finite sets. -/
def regularModules : commutativeAlgebras q ⊗ NFin.{u} ⟶ commutativeModules q where
  app _ := TypeCat.ofHom fun x =>
    { chain := yonedaEquiv.symm x.2
      algebra := yonedaEquiv.symm x.1
      map := (matchedPairs _ semiInertArrows.source).ι ≫
        (yonedaEquiv.symm x.1 ⊗ₘ semiInertArrows.target) ≫ algebraEval q
      map_proj := by simp [algebraEval_comp]
      map_null := fun _ _ _ => rfl
      map_inert := fun v p hv hp => by
        have h := ((isOperadMap_algebraSection q ((yonedaEquiv.symm x.1).app _ v)).2 _
          ⟨hp, fun n σ τ h _ => ⟨τ, h.symm.trans (Category.comp_id σ), Category.comp_id τ⟩⟩).2
        have e : (yonedaEquiv.symm x.1).app _ p.1.1 =
            (SSet.const ((yonedaEquiv.symm x.1).app _ v) : stdSimplex.obj _ ⟶ _).app _ p.1.1 := by
          rw [hv, σ_naturality_apply, σ_naturality_apply, SSet.const_app_vertex]
        exact (congrArg (fun a => IsCoCartesianEdge q ((algebraEval q).app _ (a, _))) e).mpr h }
  naturality _ _ α := ConcreteCategory.hom_ext _ _ fun x => by
    have e : yonedaEquiv.symm ((commutativeAlgebras q).map α x.1) =
      SSet.stdSimplex.map α.unop ≫ yonedaEquiv.symm x.1 :=
        (yonedaEquiv_symm_naturality_left α.unop x.1).symm
    refine CommutativeModuleSimplex.ext (yonedaEquiv_symm_naturality_left α.unop x.2).symm e ?_
    rintro Δ ⟨p, _⟩ ⟨_, _⟩ rfl
    exact congrArg (fun a =>
      (algebraEval q).app Δ (a.app Δ p.1, semiInertArrows.target.app Δ p.2)) e

/-- They are a section of the projection. -/
theorem regularModules_proj : regularModules q ≫ commutativeModules.proj q = 𝟙 _ := by
  refine SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun x => ?_
  exact Prod.ext (yonedaEquiv.apply_symm_apply x.1) (yonedaEquiv.apply_symm_apply x.2)

/-- **At one algebra** this is the algebra in the modules over it. -/
theorem lift_const_regularModules (A : (commutativeAlgebras q) _⦋0⦌) :
    lift (SSet.const A) (𝟙 _) ≫ regularModules q =
      regularAlgebra q A ≫ (commutativeModulesOver q A).ι := by
  refine SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun x => ?_
  have e : yonedaEquiv.symm ((SSet.const A : NFin.{u} ⟶ commutativeAlgebras q).app n x) =
      SSet.const A := by
    rw [← yonedaEquiv_symm_comp, comp_const]
  refine CommutativeModuleSimplex.ext rfl e ?_
  rintro Δ ⟨p, _⟩ ⟨_, _⟩ rfl
  exact congrArg (fun a => (algebraEval q).app Δ (a.app Δ p.1, semiInertArrows.target.app Δ p.2)) e

/-- The objects underlying these modules are the values of the algebras. -/
theorem regularModules_forget : regularModules q ≫ commutativeModules.forget q = algebraEval q := by
  refine SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun x => ?_
  exact congrArg (fun a => (algebraEval q).app n (x.1, a)) (yonedaEquiv.apply_symm_apply x.2)

end ComplementaryLemmas

end
