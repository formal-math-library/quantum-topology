/-
The state space of a surface with several components and the operators of its cylinders.
-/
import Canon.WRT.BHMVSpace
import Mathlib.LinearAlgebra.PiTensorProduct.Basic

/-!
# State spaces of surfaces with several components

The theory of Blanchet, Habegger, Masbaum and Vogel sends a disjoint union of surfaces to the
tensor product of their spaces.  A surface is given here with a partition into open pieces and a
Heegaard splitting of the 3-sphere along each piece, whose space is `WRT.BHMVSpace`.

## Main definitions

* `Export.surfaceStateSpace s R A`: the tensor product of the spaces of the pieces.
* `Export.IsCylinderOperator oF s L T`: `T` is the operator of the cylinder over the surface with
  the link `L` inside.
-/

open scoped Manifold ContDiff TensorProduct

noncomputable section

namespace Export

variable {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  {G₀ : Type*} [TopologicalSpace G₀] {J : ModelWithCorners ℝ E₀ G₀}
  {F : Type*} [TopologicalSpace F] [ChartedSpace G₀ F] [IsManifold J ∞ F] {ι : Type*}
  {U : ι → TopologicalSpace.Opens F} {oU : ∀ i, Manifold.Orientation J (U i)} {g : ι → ℕ}

/-- The **state space `V_p(Σ)` of a surface with several components**: for Heegaard splittings
`s i` along the pieces of a finite partition of `Σ` into open sets, the tensor product over `R`
of the spaces `WRT.BHMVSpace (s i) R A`.  With no piece it is `R`, with one piece the space of
that piece.

See more: standard textbooks
Convention: the space of a disjoint union is by definition the tensor product of those of the pieces, the multiplicativity of the theory; `p` enters through `A`. -/
abbrev surfaceStateSpace (s : ∀ i, WRT.HeegaardSplitting (oU i) (g i)) (R : Type*) [CommRing R]
    (A : Rˣ) : Type _ :=
  ⨂[R] i, WRT.BHMVSpace (s i) R A

variable [T2Space F]

/-- The endomorphism `T` of the state space of the surface is **the operator of the cylinder**
`Σ × ℝ` containing the framed link `L`: the pieces partition `Σ` with the orientations induced
from it, and `T` is the tensor product of the operators `WRT.skeinOperator` of the parts of `L`
over the pieces, each of which puts its part in the collar of its handlebody.

See more: standard textbooks
Convention: the cylinder is `Σ × ℝ` and acts through the collars of the splittings, the greater height being nearer the surface; a relation, with no operator unless the pieces partition the surface compatibly with its orientation. -/
def IsCylinderOperator (oF : Manifold.Orientation J F)
    (s : ∀ i, WRT.HeegaardSplitting (oU i) (g i)) {R : Type*} [CommRing R] {A : Rˣ}
    (L : Skein.FramedLink (J.prod 𝓘(ℝ, ℝ)) (F × ℝ))
    (T : Module.End R (surfaceStateSpace s R A)) : Prop :=
  (∀ x : F, ∃! i, x ∈ U i) ∧ (∀ i, (oU i).Preserves oF Subtype.val) ∧
    ∃ Li : ∀ i, Skein.FramedLink (J.prod 𝓘(ℝ, ℝ)) (U i × ℝ),
      (∀ i, (Li i : Set (U i × ℝ)) = {q | ((q.1 : F), q.2) ∈ L}) ∧
      T = PiTensorProduct.map fun i => WRT.skeinOperator (s i) R A
        (Skein.SkeinModule.mk (Skein.thickenedOrientation (oU i)) R A (Li i))

end Export

end
