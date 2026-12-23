import Canon.AlgebraicTopology.Quasicategory.Calculus.Excisive

/-!
# Predifferentials of functors of several variables

A functor to an ∞-category `D` has a differential, a functor to `D` again, and a predifferential, a
functor to the spectrum objects of `D` that lies over the differential.
-/

open CategoryTheory MonoidalClosed Limits Simplicial

namespace SSet

/-- `α : F ⟶ Ω^∞_D ∘ f` *exhibits `f : ∏ C_s ⟶ Sp(D)` as a predifferential of `F`*: `α` exhibits
`Ω^∞_D ∘ f` as a differential of `F`, and `f` itself is reduced and excisive in each variable; `f`
is then `d(F)`. The printed sentence states the first condition alone. The second one is read from
the lines that follow it, where `f` is an object of `Exc_*(∏ C_s, Sp(D))` and is determined by `F`
up to equivalence: without it a functor that is constant at a nonzero spectrum with `Ω^∞` a point
is a predifferential of the zero functor.
See more: Lurie, Higher Algebra, Notation 6.3.5.7.
Catalogue: ht-def-predifferential-of-a-functor. -/
def IsPredifferential.{u} {ι : Type u} (C : ι → SSet.{u}) {D : SSet.{u}}
    {F : ((ihom (∏ᶜ C)).obj D) _⦋0⦌} (f : ∏ᶜ C ⟶ (spectrumObjects D : SSet.{u}))
    (c : (coconeSpace (yonedaEquiv.symm F)) _⦋0⦌) : Prop :=
  coconeApex c = diagramVertex (f ≫ omegaInfty D) ∧ IsDifferentiation C c ∧
    IsReducedInEachVariable C f ∧ IsExcisiveInEachVariable C (fun _ ↦ 1) f

end SSet
