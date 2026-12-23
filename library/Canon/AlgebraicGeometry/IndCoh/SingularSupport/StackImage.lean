import Canon.DerivedGeometry.SingularityPullback

/-!
# Images of singular supports along maps of stacks

The singular codifferential of a map `f : Z ⟶ Y` of quasi-smooth Artin stacks goes from the
singularities of `Y` over `Z` to those of `Z`.  The image of a subset of the singularities of `Z`
is its inverse image there, projected to the singularities of `Y`.

## Main definitions

* `ComplementaryLemmas.supportImage f N`: the image in the singularities of `Y` of a subset `N` of those
  of `Z`.
-/

noncomputable section

universe u

open CategoryTheory Simplicial DerivedGeometry DerivedGeometry.Prestack

namespace ComplementaryLemmas

variable {k : Type u} [CommRing k] {Z Y : Prestack k}

/-- The *image* in `Sing(Y)` of a subset `N` of `Sing(Z)` along a map `f : Z ⟶ Y` of quasi-smooth
Artin stacks: the image of `Sing(f)⁻¹(N) ⊆ Sing(Y)_Z` under the projection to `Sing(Y)`.  Its points
are given on affines: for an affine `S` smooth over `Z`, an affine `T` smooth over `Y` and a map
`S → T` over `f`, they are the points of `Sing(T)` under those of `Sing(T)_S` that the singular
codifferential of `S → T` takes to `N`.

See more: arinkin-gaitsgory-singular-support p.84
Convention: any subset `N` and any map `f` of prestacks; the source takes `N` closed and conical and `f` schematic and proper, so that the image is closed. -/
def supportImage (f : Z ⟶ Y) (N : SupportCondition Z) : SupportCondition Y :=
  .ofCharts fun y => {p | ∃ (z : (smoothPoints Z : SSet.{u + 1}) _⦋0⦌)
    (e : SSet.Edge y.1 ((dgPointsMap f).app _ z.1)), ∃ q ∈ N z, DG.LiesOver (edgeMap e) q p}

end ComplementaryLemmas

end
