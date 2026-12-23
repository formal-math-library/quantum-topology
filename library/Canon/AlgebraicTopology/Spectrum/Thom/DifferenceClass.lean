/-
Thom classes of real vector bundles.
-/
import Canon.AlgebraicTopology.CharacteristicClass.Euler
import Canon.AlgebraicTopology.GeneralizedCohomology.Multiplicative
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# Thom classes

Let `E` be a real vector bundle of rank `n` over a space `B`, with projection `π`, and let `E₀` be
the set of its nonzero vectors.  For a multiplicative cohomology theory `A` the groups `Aᵏ(E, E₀)`
form a module over the ring `A*(B)`, in which `x` acts by the product with `π*(x)`.  A Thom class is
a class in `Aⁿ(E, E₀)` that generates this module freely.

## Main definitions

* `TopPair.MultiplicativeCohomologyTheory.thomHom T F E h u`: the product with the class `u`, a
  homomorphism `Aᵏ(B) ⟶ Aᵏ⁺ⁿ(E, E₀)`.
* `TopPair.MultiplicativeCohomologyTheory.IsThomClass T F E u`: the class `u` is a Thom class.
-/

universe u

open CategoryTheory Opposite Bundle

namespace TopPair.MultiplicativeCohomologyTheory

variable (T : MultiplicativeCohomologyTheory.{u}) {B : Type u} [TopologicalSpace B] (F : Type u)
  [NormedAddCommGroup F] [NormedSpace ℝ F] (E : B → Type u) [∀ b, AddCommGroup (E b)]
  [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)] [TopologicalSpace (TotalSpace F E)]
  [FiberBundle F E]

/-- The homomorphism `Aᵏ(B) ⟶ Aᵐ(E, E₀)`, `x ↦ π*(x) u`, for a class `u` in `Aⁿ(E, E₀)` and
`m = k + n`. -/
def thomHom {k n m : ℤ} (h : k + n = m) (u : (T.A n).obj (op (thomPair F E))) :
    (T.A k).obj (op (ofSubset (∅ : Set (TopCat.of B)))) →+ (T.A m).obj (op (thomPair F E)) :=
  ((T.mul (.inr (.inl rfl)) (Set.empty_union _) h).flip u).comp
    ((T.A k).map (subsetMap (TopCat.ofHom ⟨π F E, FiberBundle.continuous_proj F E⟩)
      (Set.mapsTo_empty _ _)).op).hom

/-- **Thom classes** of a real vector bundle `E` of rank `n` over a space `B`, for a multiplicative
cohomology theory `A`: a class `u` in `Aⁿ(E, E₀)`, where `E₀` is the set of the nonzero vectors, is
a Thom class if it generates `A*(E, E₀)` freely as a module over `A*(B)`, that is, if the maps
`Aᵏ(B) ⟶ Aᵏ⁺ⁿ(E, E₀)`, `x ↦ π*(x) u`, are bijective for all integers `k`.

See more: ahr-sigma-orientation-ko-tmf p.9
See more: ahr-sigma-orientation-ko-tmf p.9
Convention: for virtual bundles `V = E − ℝⁿ` of rank 0 with a vector bundle `E` of rank `n`, which are all of them if `B` is compact; then `Rᵏ(B^V)` is `Rᵏ⁺ⁿ(E, E₀)`; the ring spectrum `R` enters through its multiplicative cohomology theory. -/
def IsThomClass [VectorBundle ℝ F E] [FiniteDimensional ℝ F] {n : ℤ}
    (u : (T.A n).obj (op (thomPair F E))) : Prop :=
  n = Module.finrank ℝ F ∧
    ∀ ⦃k m : ℤ⦄ (h : k + n = m), Function.Bijective (T.thomHom F E h u)

end TopPair.MultiplicativeCohomologyTheory
