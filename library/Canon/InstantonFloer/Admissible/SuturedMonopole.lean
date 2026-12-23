/-
Curves in two manifolds that meet the surfaces of a common piece with the same parity.
-/
import Canon.Knot.Basic
import Canon.Manifold.Intersection
import Mathlib.Geometry.Manifold.ContMDiffMap
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Curves that meet the surfaces of a piece with the same parity

A 3-manifold `M` is mapped to two others with closed curves `w` and `w'` in them, for instance by
the inclusions into two closures of a sutured manifold.  The line bundles dual to the curves pull
back to the same class in `H²(M; ℤ/2)` when every closed surface in the interior of `M` crosses both
curves with the same parity: such surfaces, orientable or not, give all of `H₂(M; ℤ/2)`.

## Main definitions

* `InstantonFloer.Admissible.MeetSurfacesWithSameParity`: the curves meet the surfaces of `M` with
  the same parity.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace InstantonFloer.Admissible

variable {HM : Type*} [TopologicalSpace HM] {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  {H : Type*} [TopologicalSpace H] {Y : Type*} [TopologicalSpace Y] [ChartedSpace H Y]
  {H' : Type*} [TopologicalSpace H'] {Y' : Type*} [TopologicalSpace Y'] [ChartedSpace H' Y']

/-- The closed curves `w` in `Y` and `w'` in `Y'` meet the surfaces of the 3-manifold `M` with the
same parity, along the maps `j` and `j'`, which are smooth on its interior.  Let `f` be a smooth map
of a closed surface to the interior of `M` such that `j ∘ f` is transverse to `w` and `j' ∘ f` is
transverse to `w'`; then the two numbers of crossing points are congruent modulo two.  A closed
curve is the image of a link, of any number of components, and its parametrisation does not matter.

For the inclusions of a sutured manifold into two closures this holds exactly if the classes dual to
`w` and `w'` restrict to the same class in `H²(M; ℤ/2)`:
`RefinedNotions.meetSurfacesWithSameParity_iff_map_eq`.  For maps of any `M` that are local
diffeomorphisms on the interior, `RefinedNotions.meetSurfacesWithSameParity_iff_map_interior_eq` says
the same of the classes of the interior.

See more: standard textbooks
Convention: mod 2 intersection numbers with closed surfaces, orientable or not; for maps embedding the interior they say that the classes dual to the curves restrict to one class of H²(M; ℤ/2), otherwise only this; an infinite preimage, excluded by transversality, would count as zero. -/
def MeetSurfacesWithSameParity (J : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) HM)
    (I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H)
    (I' : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H')
    [IsManifold J ∞ M] [IsManifold I ∞ Y] [IsManifold I' ∞ Y']
    (j : M → Y) (w : Set Y) (j' : M → Y') (w' : Set Y') : Prop :=
  ContMDiffOn J I ∞ j (J.interior M) ∧ ContMDiffOn J I' ∞ j' (J.interior M) ∧
    ∃ (n n' : ℕ) (L : Knot.Link I Y n) (L' : Knot.Link I' Y' n'), L.carrier = w ∧ L'.carrier = w' ∧
      ∀ (F : Type) [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
        [IsManifold (𝓡 2) ∞ F] [CompactSpace F] [T2Space F] (f : C^∞⟮𝓡 2, F; J, M⟯),
        range f ⊆ J.interior M →
          (∀ k, Manifold.Transverse (𝓡 2) 𝓘(ℝ, ℝ) I (j ∘ f) (L k)) →
          (∀ k, Manifold.Transverse (𝓡 2) 𝓘(ℝ, ℝ) I' (j' ∘ f) (L' k)) →
            Even (((j ∘ f) ⁻¹' w).ncard + ((j' ∘ f) ⁻¹' w').ncard)

end InstantonFloer.Admissible
