/-
Gluing a cylinder with a link to the handlebodies of a surface.
-/
import Canon.Export.TQFT.SurfaceStateSpace

/-!
# The operator obtained by gluing a cylinder

The theory assigns to the cylinder over a surface, with a framed link inside, the map of state
spaces given by gluing: a vector presented by links of the handlebodies goes to the vector of the
same handlebodies with the cylinder attached along their boundary.

## Main definitions

* `Export.IsCylinderGluingOperator oF s L T`: `T` has these values on the vectors of links.
-/

open scoped Manifold ContDiff TensorProduct

noncomputable section

namespace Export

variable {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  {G₀ : Type*} [TopologicalSpace G₀] {J : ModelWithCorners ℝ E₀ G₀}
  {F : Type*} [TopologicalSpace F] [ChartedSpace G₀ F] [IsManifold J ∞ F] {ι : Type*}
  {U : ι → TopologicalSpace.Opens F} {oU : ∀ i, Manifold.Orientation J (U i)} {g : ι → ℕ}

/-- The endomorphism `T` of the state space of the surface is the map **given by gluing the
cylinder** `Σ × ℝ` that contains the framed link `L`.  The pieces partition `Σ` with the induced
orientations, and whenever `K i` is a framed link of the `i`-th handlebody outside the collar and
`W i` is its union with the image of the part of `L` over the `i`-th piece under the collar, `T`
sends the product of the vectors of the `K i` to the product of the vectors of the `W i`.

See more: korinman-stated-skein-survey p.39
Convention: the source has one closed connected surface and `R = ℂ`; here any smooth manifold split into open pieces with splittings along them, the space being the tensor product over the pieces, and any ring; the cylinder is `Σ × ℝ`, attached by the collar. -/
def IsCylinderGluingOperator (oF : Manifold.Orientation J F)
    (s : ∀ i, WRT.HeegaardSplitting (oU i) (g i)) {R : Type*} [CommRing R] {A : Rˣ}
    (L : Skein.FramedLink (J.prod 𝓘(ℝ, ℝ)) (F × ℝ))
    (T : Module.End R (surfaceStateSpace s R A)) : Prop :=
  (∀ x : F, ∃! i, x ∈ U i) ∧ (∀ i, (oU i).Preserves oF Subtype.val) ∧
    ∃ Li : ∀ i, Skein.FramedLink (J.prod 𝓘(ℝ, ℝ)) (U i × ℝ),
      (∀ i, (Li i : Set (U i × ℝ)) = {q | ((q.1 : F), q.2) ∈ L}) ∧
      ∀ K W : ∀ i, Skein.FramedLink (𝓡 3) (s i).lower,
        (∀ i, Disjoint (Set.range (s i).collar) (K i : Set (s i).lower)) →
        (∀ i, (W i : Set (s i).lower) =
          (s i).collar '' (Li i : Set (U i × ℝ)) ∪ (K i : Set (s i).lower)) →
        T (PiTensorProduct.tprod R fun i => WRT.BHMVSpace.ofLink (s i) R A (K i)) =
          PiTensorProduct.tprod R fun i => WRT.BHMVSpace.ofLink (s i) R A (W i)

end Export

end
