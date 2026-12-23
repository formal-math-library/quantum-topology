import Canon.InfinityCat.CommutativeModules

/-!
# The underlying object of a module over a commutative algebra

For a commutative algebra object `A` of `q : C ⟶ N(Fin_*)`, forgetting the action carries
`Mod_A(C)`, the fibre of `Mod_A(C)^⊗` over `{*, 1}`, to the underlying infinity-category of `q`.

## Main definitions

* `InfinityCat.moduleForget q A`: the map that forgets the action.
-/

universe u

open CategoryTheory SSet Simplicial

namespace InfinityCat

variable {C : SSet.{u}} (q : C ⟶ NFin.{u})

/-- The forgetful map of `Mod(C)^⊗` lies over pointed finite sets. -/
theorem forget_comp_proj :
    commutativeModules.forget q ≫ q = commutativeModules.toFinPointed q := by
  ext n x
  exact congrArg (fun φ => φ.app n (commutativeModules.diagonalPoint x))
    (CommutativeModuleSimplex.map_proj (q := q) x)

/-- The forgetful functor `Mod_A(C) ⟶ C` from the modules over a commutative algebra object `A`
to the underlying infinity-category: a module goes to its value at the identity of `{*, 1}`.

See more: lurie-ha p.424
Convention: the restriction of the forgetful map of `Mod(C)^⊗` to the fibre over the algebra and over {*, 1}; `q` may be any map to N(Fin_*). -/
noncomputable def moduleForget (A : (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}) _⦋0⦌) :
    (underlying (commutativeModulesOver.proj q A) : SSet.{u}) ⟶ (underlying q : SSet.{u}) :=
  Subcomplex.lift
    ((underlying (commutativeModulesOver.proj q A)).ι ≫ (commutativeModulesOver q A).ι ≫
      commutativeModules.forget q)
    (by
      rintro Δ _ ⟨x, rfl⟩
      obtain ⟨f, hf⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 x.2
      exact (Subcomplex.mem_ofSimplex_obj_iff _ _).2
        ⟨f, hf.trans (ConcreteCategory.congr_hom (congr_app (forget_comp_proj q) Δ) x.1.1).symm⟩)

end InfinityCat
