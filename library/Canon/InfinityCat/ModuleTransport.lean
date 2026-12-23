import Canon.InfinityCat.CommutativeModules

/-!
# Extension and restriction of scalars for modules over commutative algebras

An edge `f : A ⟶ B` of commutative algebra objects transports the modules over `A` to modules
over `B` by coCartesian edges of `Mod(C)^⊗`, and restricts the modules over `B` to modules over
`A` by edges that are Cartesian over the algebras.  Both are determined up to equivalence, so both
are given as conditions on a functor.

## Main definitions

* `InfinityCat.IsModuleTransport q f T`: `T` is transport along `f`.
* `InfinityCat.IsModuleRestriction q f R`: `R` is restriction along `f`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory

namespace InfinityCat

variable {C : SSet.{u}} (q : C ⟶ NFin.{u})
  {A B : (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}) _⦋0⦌}

/-- A map `T : Mod_A(C)^⊗ ⟶ Mod_B(C)^⊗` is *transport along the edge `f : A ⟶ B`* of commutative
algebra objects if a homotopy in `Mod(C)^⊗` from the inclusion of the fibre over `A` to `T`
followed by the inclusion of the fibre over `B` lies over `f` and fixes the pointed finite sets,
and its component at every object is coCartesian for the projection to `CAlg(C) × N(Fin_*)`.

See more: lurie-ha p.601; lurie-ha p.601
Convention: the functor classified by the coCartesian fibration at an edge is determined up to equivalence only and is given as a condition on a map; `q` may be any map to `N(Fin_*)`. -/
def IsModuleTransport (f : Edge A B)
    (T : (commutativeModulesOver q A : SSet.{u}) ⟶ commutativeModulesOver q B) : Prop :=
  ∃ h : (commutativeModulesOver q A : SSet.{u}) ⊗ Δ[1] ⟶ commutativeModules q,
    h ≫ commutativeModules.toAlgebras q = snd _ _ ≫ yonedaEquiv.symm f.edge ∧
      h ≫ commutativeModules.toFinPointed q = fst _ _ ≫ commutativeModulesOver.proj q A ∧
      ι₀ ≫ h = (commutativeModulesOver q A).ι ∧
      ι₁ ≫ h = T ≫ (commutativeModulesOver q B).ι ∧
      ∀ x, IsCoCartesianEdge (commutativeModules.proj q)
        (yonedaEquiv (lift (const x) (𝟙 Δ[1]) ≫ h))

/-- A map `R : Mod_B(C) ⟶ Mod_A(C)` is *restriction along the edge `f : A ⟶ B`* of commutative
algebra objects, the forgetful functor that regards a module over `B` as one over `A`, if it is
the functor that the projection `φ` of the modules over `⟨1⟩` to the algebras determines at `f`:
some homotopy over `f`, from `R` to the inclusion of `Mod_B(C)`, has a `φ`-Cartesian edge at every
module over `B`.

See more: lurie-ha p.422 ; lurie-ha p.601
Convention: the source's `O` is commutative and its `X` is `⟨1⟩`; `q` may be any map to `N(Fin_*)`, and only the stated condition is then meant; the functor is determined up to equivalence, so it is given as a condition on a map; an edge is Cartesian when its opposite is coCartesian for the opposite map. -/
def IsModuleRestriction (f : Edge A B)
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

end InfinityCat
