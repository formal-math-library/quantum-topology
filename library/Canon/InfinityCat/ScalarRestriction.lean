import Canon.InfinityCat.CommutativeModules

/-!
# Restriction of scalars for modules over commutative algebras

The modules over all commutative algebra objects of `C`, with the projection `φ` to the algebras,
form a Cartesian fibration.  An edge `f : A ⟶ B` of algebras thus determines a functor from the
modules over `B` to the modules over `A`, which regards a module over `B` as one over `A`.

## Main definitions

* `InfinityCat.FurtherTheory.IsScalarRestriction q f R`: `R` is restriction of scalars along `f`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory

namespace InfinityCat.FurtherTheory

variable {C : SSet.{u}} (q : C ⟶ NFin.{u})
  {A B : (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}) _⦋0⦌}

/-- A map `R : Mod_B(C) ⟶ Mod_A(C)` is *restriction of scalars along the edge `f : A ⟶ B`* of
commutative algebra objects if it is the functor that the projection `φ` from `Mod(C)`, the
modules over all commutative algebra objects, to the algebras determines at `f`: some homotopy in
`Mod(C)` over `f`, from `R` to the inclusion of `Mod_B(C)`, has a `φ`-Cartesian edge at every
module over `B`.

See more: lurie-ha p.422 ; lurie-ha p.601
Convention: the source's `O` is the commutative operad and `X` its object `⟨1⟩`; the functor is determined up to equivalence, so it is given as a condition on a map; `q` may be any map to `N(Fin_*)`; an edge is Cartesian when its opposite is coCartesian for the opposite map. -/
def IsScalarRestriction (f : Edge A B)
    (R : (underlying (commutativeModulesOver.proj q B) : SSet.{u}) ⟶
      underlying (commutativeModulesOver.proj q A)) : Prop :=
  let E : (commutativeModules q).Subcomplex :=
    fibre (commutativeModules.toFinPointed q) (NFin.pt 1)
  let φ : (E : SSet.{u}) ⟶ (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}) :=
    E.ι ≫ commutativeModules.toAlgebras q
  ∃ h : (underlying (commutativeModulesOver.proj q B) : SSet.{u}) ⊗ Δ[1] ⟶ E,
    h ≫ φ = snd _ _ ≫ yonedaEquiv.symm f.edge ∧
      ι₀ ≫ h ≫ E.ι = R ≫ (underlying (commutativeModulesOver.proj q A)).ι ≫
        (commutativeModulesOver q A).ι ∧
      ι₁ ≫ h ≫ E.ι = (underlying (commutativeModulesOver.proj q B)).ι ≫
        (commutativeModulesOver q B).ι ∧
      ∀ M, IsCoCartesianEdge (opFunctor.map φ)
        (opObjEquiv.symm (yonedaEquiv (lift (const M) (𝟙 Δ[1]) ≫ h)))

end InfinityCat.FurtherTheory
