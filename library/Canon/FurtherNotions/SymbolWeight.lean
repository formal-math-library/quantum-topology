/-
Weights of the colourings of a shadow in a multiplicity-free category.
-/
import Canon.StatementNotions.ShadowWeight

/-!
# Weights of colourings without multiplicities

In a multiplicity-free category three simple objects have at most one vector in their multiplicity
space, up to scalars.  So the 6j-symbols are scalars, once such vectors are chosen, and the weight
of a colouring of the regions of a shadow is a product.

## Main definitions

* `FurtherNotions.IsMultiplicityFree`: the fusion multiplicities are at most one.
* `FurtherNotions.IsSymbolWeight`: the weight of a colouring as a product of 6j-symbols.
-/

noncomputable section

namespace FurtherNotions

open CategoryTheory MonoidalCategory TensorCat Geometry Geometry.SimplicialComplex FurtherTheory
  FurtherTheory.ShadowFrames StatementNotions

universe w v u

/-- The category `C` is **multiplicity-free**: each simple object `Z` occurs at most once in the
product of two simple objects `X` and `Y`. In a semisimple category over an algebraically closed
field this says that no two simple summands of such a product are isomorphic
(`FurtherNotions.isMultiplicityFree_iff_pairwise`).

See more: walker-wang-3-1-tqfts p.6 -/
def IsMultiplicityFree (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] : Prop :=
  ∀ X Y Z : C, Simple X → Simple Y → Simple Z → fusionCoeff k X Y Z ≤ 1

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {T : SimplicialComplex ℝ E}
  [DecidableEq E] {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] {k : Type w} [Field k] [Linear k C] {θ : 𝟭 C ≅ 𝟭 C}

/-- **The weight of a colouring `φ` by scalar 6j-symbols** is `z`, in a multiplicity-free modular
category.  For a finite closed simple polyhedron exactly one `z` is this weight, the weight
`StatementNotions.shadowWeight` that is defined in every modular category
(`FurtherNotions.SymbolWeight.isSymbolWeight_iff`).  If the three colours at some edge have no vectors
in their multiplicity space, then `z` is `0`.  Otherwise there are vectors at the two ends of the
edges that are normalised for the duality pairing: those at the two ends of an edge of the
triangulation pair to `1`, and so do those of the two edges at a vertex of valence two.  For all
such vectors `z` is the product of `dim (φ Y) ^ χ Y * v ^ gl Y` over the regions `Y` and of their
6j-symbols at the true vertices.

The polyhedron is the space of the finite complex `T`, `ε` orients its regions, and `F` numbers the
germs of its singular edges.  The integer `g Y` is twice the gleam of `Y`, and `v ^ gl Y` is
`r (φ Y) ^ g Y` for the square roots `r` of the twists.

Convention: L = ∅; r: fixed square roots of the twists, for half-integer gleams g / 2; no powers of D, Δ; reversed regions carry dual objects; no circle edge permutes its sheets; admissible φ have normalised vectors, not always symmetric, all with one z, others get 0; default: T not finite, closed and simple.

See more: standard textbooks -/
def IsSymbolWeight (hC : IsModular k θ) (r : TensorCat.SimpleClass C → k)
    (ε : T.RegionOrientation) (F : T.GermFrame) (g : Regions T.space → ℤ)
    (φ : Regions T.space → TensorCat.SimpleClass C) (z : k)
    (_hr : ∀ a, r a ^ 2 = twistScalar k θ a.out := by assumption)
    (_hr' : haveI := hC.1.1; ∀ a, r (TensorCat.SimpleClass.dual k a) = r a := by assumption)
    (_hs : KeepsSheets T := by assumption) (_hm : IsMultiplicityFree k C := by assumption) :
    Prop :=
  have := hC.1.1
  let V := TensorCat.SimpleClass.out
  let col := faceColour φ (TensorCat.SimpleClass.unit k C)
  let number := fun u u' => numberAt k hC.1.2 V ε F col (germVectorOf k V r ε F col u u')
  let IsNormalised := fun u u' =>
    (∀ e, germPairing k hC.1.2 V (u e) (u' e) = 1) ∧ ∀ w, number u u' (.inl w) = 1
  (∃ e : FirstEnds F, Subsingleton (firstSpace V ε F col e)) ∧ z = 0 ∨
    (∃ u u', IsNormalised u u') ∧ ∀ u u', IsNormalised u u' →
      z = (∏ᶠ Y, ribbonScalarDim k θ (φ Y).out ^ regionEuler T Y.1 * r (φ Y) ^ g Y) *
        ∏ᶠ w, number u u' (.inr w)

end FurtherNotions
