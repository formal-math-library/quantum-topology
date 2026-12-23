import Canon.InfinityCat.PowerFunctor
import Canon.Lemmas.InfinityCat.OverSliceCone

/-!
# Čech nerves in an ∞-category

The Čech nerve of a morphism `f : c → d` of an ∞-category `D` is the simplicial object of `D`
underlying the simplicial power of `f` in the slice of `D` over `d`.  When `D` has fibre
products its value at `[k]` is the fibre product over `d` of `k + 1` copies of `c`.

## Main definitions

* `InfinityCat.IsCechNerve f X`: the simplicial object `X` is a Čech nerve of `f`.
-/

universe u

open CategoryTheory SSet Simplicial Opposite

namespace InfinityCat

variable {D : SSet.{u}}

/-- For a morphism `f` from `c` to `d` of an ∞-category `D`, a simplicial object `X` of `D` is a
Čech nerve of `f` when the slice of `D` over `d` has a power functor `F` of the object `f` such
that `X` is equivalent to the composite of `Δᵒᵖ → Finᵒᵖ`, `F` and the projection of the slice
to `D`.

See more: gaitsgory-rozenblyum-vol1 p.148
See more: gaitsgory-rozenblyum-vol1 p.149
See more: gaitsgory-rozenblyum-vol1 p.148
Convention: the slice over an object is the fat slice, whose objects over `c` are the edges from `c` to `d`; the nerve is determined up to equivalence, so this is a property of `X`; `D` may be any simplicial set, the source's ∞-categories with fibre products being the quasicategories in which Čech nerves exist. -/
def IsCechNerve {c d : D _⦋0⦌} (f : Edge c d)
    (X : nerve (AsSmall.{u} SimplexCategoryᵒᵖ) ⟶ D) : Prop :=
  ∃ F : nerve FintypeCat.Skeleton.{u}ᵒᵖ ⟶ altSliceOver (yonedaEquiv.symm d),
    IsPowerFunctor (altSliceOver.coneVertex d f.edge f.tgt_eq) F ∧
      AreNaturallyEquivalent (simplicialPower F ≫ altSliceOver.forget (yonedaEquiv.symm d)) X

end InfinityCat
