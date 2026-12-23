/-
The first page of the spectral sequence of the cube of resolutions in the reduced theory, and its
differential.
-/
import Canon.Khovanov.Homology
import Canon.Lemmas.Khovanov.Incidence

/-!
# The first page of the reduced spectral sequence of the cube of resolutions

Kronheimer and Mrowka's spectral sequence of the cube of resolutions of a link has, in the
unreduced theory, a first page with a tensor product of copies of the Frobenius algebra
`V = ⟨v₊, v₋⟩` at every vertex of the cube, one factor for each circle of the resolution, and a
first differential that is built from the multiplication `∇` and the comultiplication `Δ` of `V`
along the edges of the cube.  This is the group of the chains of the Khovanov complex of a
diagram, with the Khovanov differential `KhovanovB.differential ℤ D`.

For a link with a marked point the reduced theory replaces the factor `V` of the circle through
the marked point by its quotient `V / ⟨v₋⟩` at every vertex, and the maps `∇` and `Δ` of the edges
that involve this circle by the maps `∇r` and `Δr` that they induce.  In terms of the chains this
is the quotient by the chains in which the marked circle carries `v₋`, with the induced map.

## Main definitions

* `KhovanovB.markedChains D p`: the chains in which the circle through the arc `p` carries `v₋`;
* `KhovanovB.ReducedFirstPage D p`: the first page in the reduced theory;
* `KhovanovB.reducedFirstDifferential D p`: its differential.
-/

namespace KhovanovB

open Diagram

/-- The chains of the Khovanov complex of `D` in which the circle through the arc `p` carries the
label `true`, which stands for `v₋`: the functions on the enhanced states that vanish at every
enhanced state whose circle through `p` is labelled `false`, which stands for `v₊`.  At a vertex
of the cube these are the tensors whose factor at the marked circle lies in `⟨v₋⟩`. -/
def markedChains (D : PD) (p : D.Edge) : Submodule ℤ (EnhancedState D → ℤ) where
  carrier := {f | ∀ x : EnhancedState D, x.label (D.circleOf x.state p) = false → f x = 0}
  add_mem' := by
    intro f g hf hg x hx
    rw [Pi.add_apply, hf x hx, hg x hx, add_zero]
  zero_mem' := fun _ _ => rfl
  smul_mem' := by
    intro r f hf x hx
    rw [Pi.smul_apply, hf x hx, smul_zero]

/-- The Khovanov differential maps the chains in which the marked circle carries `v₋` to such
chains: the product of `v₋` with any element is a multiple of `v₋`, and both factors of
`Δ v₋ = v₋ ⊗ v₋` are `v₋`. -/
theorem differential_mem_markedChains (D : PD) (p : D.Edge) {f : EnhancedState D → ℤ}
    (hf : f ∈ markedChains D p) : differential ℤ D f ∈ markedChains D p := by
  intro y hy
  rw [differential_apply]
  refine Finset.sum_eq_zero fun x _ => ?_
  by_cases hx : x.label (D.circleOf x.state p) = false
  · rw [hf x hx, zero_mul]
  · have hx' : x.label (D.circleOf x.state p) = true := by simpa using hx
    have h0 : incidence D x y = 0 := by
      rw [incidence_eq_planarCube D.isPlanar]
      exact PlanarCube.incidence_eq_zero_of_marked D.isPlanar p _ _ hx' hy
    rw [h0, Int.cast_zero, mul_zero]

/-- The first page of the spectral sequence of the cube of resolutions in the reduced theory, for
the diagram `D` with a marked point on the arc `p`: the chains of the Khovanov complex of `D`
modulo the chains in which the circle through `p` carries `v₋`.  At every vertex of the cube
this puts the quotient `V / ⟨v₋⟩` in the place of the factor `V` of the marked circle. -/
def ReducedFirstPage (D : PD) (p : D.Edge) : Type :=
  (EnhancedState D → ℤ) ⧸ markedChains D p
deriving AddCommGroup, Module ℤ

/-- The first page `E₁` and the first differential `d₁` of the spectral sequence of the cube of
resolutions in the reduced theory, for a link given by a diagram `D` with a marked point on the
arc `p`.  In the unreduced theory the first page is the group of the chains of the Khovanov
complex of `D`: every vertex of the cube of resolutions carries the tensor product of copies of
`V`, one for each circle of its resolution, with basis the labellings of the circles by `v₊` and
`v₋`, and the differential `KhovanovB.differential ℤ D` is built from the multiplication `∇` and
the comultiplication `Δ` of `V` along the edges of the cube.  The reduced first page
`ReducedFirstPage D p` has the quotient `V / ⟨v₋⟩` in the place of the factor `V` of the circle
through the marked point, at every vertex: it is the quotient of the chains by those in which
this circle carries `v₋`.  The value `reducedFirstDifferential D p` is the map `d₁` that the
differential induces on this quotient.  Along an edge that merges the marked circle with another
circle, or splits it, this is the map `∇r` or `Δr` to which `∇` or `Δ` descends; along the other
edges it is `∇` or `Δ` as before.

See more: kronheimer-mrowka-unknot-detector p.122
See more: kronheimer-mrowka-unknot-detector p.121
Convention: the link is given by a diagram `D`, the marked point by an arc `p`; the normal vector is not used; the cube is Khovanov's, `d₁` going from the 0-resolution to the 1-resolution with the signs of `KhovanovB.differential`; for the source's link `K` take a diagram `D` of its mirror image. -/
def reducedFirstDifferential (D : PD) (p : D.Edge) :
    ReducedFirstPage D p →ₗ[ℤ] ReducedFirstPage D p :=
  (markedChains D p).mapQ (markedChains D p) (differential ℤ D)
    fun _ hf => differential_mem_markedChains D p hf

end KhovanovB
