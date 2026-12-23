import Canon.AlgebraicTopology.SimplicialSpace.Segal.Sanity

/-!
# The strict Segal condition on discrete simplicial objects of Delta-generated spaces

A simplicial set `Y` gives a simplicial object of Delta-generated spaces, whose level `n` is the
set of `n`-simplices of `Y` with the discrete topology. Its Segal maps into the ordinary fibre
products are weak homotopy equivalences exactly when the spine maps of `Y` are bijective, that is
when `Y` is strict Segal in the sense of Mathlib.

## Main results

* `HigherCat.weakHomotopyEquivalences_segalMap_discreteSpace_iff`: all Segal maps of the
  simplicial object with discrete levels of `Y` are weak homotopy equivalences exactly when `Y`
  is strict Segal.
-/

open CategoryTheory Limits Opposite Simplicial SegalSanity

namespace HigherCat

/-- A weak homotopy equivalence out of a Delta-generated space in which every path is constant
is injective. -/
theorem injective_of_weakHomotopyEquivalences {A B : DeltaGenerated.{0}} (f : A ⟶ B)
    (hA : ∀ a b : A, Joined a b → a = b) (hf : DeltaGenerated.weakHomotopyEquivalences f) :
    Function.Injective f.hom.hom := fun a b h =>
  hA _ _ (Quotient.exact (hf.1.1 (a₁ := .mk a) (a₂ := .mk b) (congrArg ZerothHomotopy.mk h)))

/-- If the `n`-th Segal map of the simplicial object with discrete levels of a simplicial set
`Y` is a weak homotopy equivalence, the spine map of `Y` is injective in degree `n`. -/
theorem injective_spine_of_weakHomotopyEquivalences_segalMap (Y : SSet.{0}) (n : ℕ)
    (h : DeltaGenerated.weakHomotopyEquivalences ((discreteSpace Y).segalMap n)) :
    Function.Injective (Y.spine n) := fun x y hxy => by
  refine injective_of_weakHomotopyEquivalences _ (fun a b => eq_of_joined_discrete a b) h
    (multiequalizer_point_ext _ _ _ ?_)
  rintro (i | i)
  · exact (congrArg (fun f => f.hom.hom x) (segalMap_ι_inl (discreteSpace Y) n i)).trans
      ((congrArg (fun p => SSet.Path.vertex p i) hxy).trans
        (congrArg (fun f => f.hom.hom y) (segalMap_ι_inl (discreteSpace Y) n i)).symm)
  · exact (congrArg (fun f => f.hom.hom x) (segalMap_ι_inr (discreteSpace Y) n i)).trans
      ((congrArg (fun p => SSet.Path.arrow p i) hxy).trans
        (congrArg (fun f => f.hom.hom y) (segalMap_ι_inr (discreteSpace Y) n i)).symm)

/-- All Segal maps of the simplicial object of Delta-generated spaces with discrete levels of a
simplicial set `Y` are weak homotopy equivalences exactly when `Y` is strict Segal in the sense of
Mathlib. -/
theorem weakHomotopyEquivalences_segalMap_discreteSpace_iff (Y : SSet.{0}) :
    (∀ n, DeltaGenerated.weakHomotopyEquivalences ((discreteSpace Y).segalMap n)) ↔
      Y.IsStrictSegal :=
  ⟨fun h => ⟨fun n => ⟨injective_spine_of_weakHomotopyEquivalences_segalMap Y n (h n),
      surjective_spine_of_weq Y n (h n)⟩⟩,
    fun h n => weq_segalMap_discreteSpace Y n (h.segal n)⟩

end HigherCat
