import Canon.AlgebraicGeometry.Variety.RationalMap
import Mathlib.Topology.JacobsonSpace

universe u

open CategoryTheory Limits

namespace AlgebraicGeometry

namespace VarietyRationalMapFurtherChecks2

variable {k : Type u} [Field k] {X : Scheme.{u}}

/-- For an algebraic variety `f : X ⟶ Spec k` (`IsAlgebraicVariety`, in
`Canon.AlgebraicGeometry.Variety.RationalMap`), an open `U` lies in an open `V` as soon as every
closed point of `U` lies in `V`: the underlying space of `X` is a Jacobson space.

See more: none quoted; library lemma.
Catalogue: nt-def-algebraic-variety. -/
theorem le_of_inter_closedPoints_subset (f : X ⟶ Spec (.of k)) [IsAlgebraicVariety f]
    {U V : X.Opens} (h : (U : Set X) ∩ closedPoints X ⊆ (V : Set X) ∩ closedPoints X) :
    U ≤ V := by
  have : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace f
  intro x hx
  by_contra hxV
  obtain ⟨y, ⟨hyU, hyV⟩, hy⟩ := nonempty_inter_closedPoints (Z := (U : Set X) \ (V : Set X))
    ⟨x, hx, hxV⟩ (U.isOpen.isLocallyClosed.inter V.isOpen.isClosed_compl.isLocallyClosed)
  exact hyV (h ⟨hyU, hy⟩).1

/-- For an algebraic variety `f : X ⟶ Spec k` (`IsAlgebraicVariety`, in
`Canon.AlgebraicGeometry.Variety.RationalMap`), inclusion of opens is read off their closed
points: `U ∩ closedPoints X ⊆ V ∩ closedPoints X ↔ U ≤ V`.

See more: none quoted; library lemma.
Catalogue: nt-def-algebraic-variety. -/
theorem inter_closedPoints_subset_iff (f : X ⟶ Spec (.of k)) [IsAlgebraicVariety f]
    (U V : X.Opens) :
    (U : Set X) ∩ closedPoints X ⊆ (V : Set X) ∩ closedPoints X ↔ U ≤ V :=
  ⟨le_of_inter_closedPoints_subset f, fun h ↦ Set.inter_subset_inter_left _ h⟩

/-- For an algebraic variety `f : X ⟶ Spec k` (`IsAlgebraicVariety`, in
`Canon.AlgebraicGeometry.Variety.RationalMap`), an open set of `X` is determined by its closed
points: `U ↦ U ∩ closedPoints X` is injective on the opens of `X`.

See more: none quoted; library lemma.
Catalogue: nt-def-algebraic-variety. -/
theorem inter_closedPoints_injective (f : X ⟶ Spec (.of k)) [IsAlgebraicVariety f] :
    Function.Injective (fun U : X.Opens ↦ (U : Set X) ∩ closedPoints X) :=
  fun _ _ h ↦ le_antisymm (le_of_inter_closedPoints_subset f h.le)
    (le_of_inter_closedPoints_subset f h.ge)

/-- For an algebraic variety `f : X ⟶ Spec k` (`IsAlgebraicVariety`, in
`Canon.AlgebraicGeometry.Variety.RationalMap`), restriction to the subspace of closed points is a
bijection from the opens of `X` onto the opens of `closedPoints X`.

See more: none quoted; library lemma.
Catalogue: nt-def-algebraic-variety. -/
theorem bijective_opens_closedPoints (f : X ⟶ Spec (.of k)) [IsAlgebraicVariety f] :
    Function.Bijective (fun U : X.Opens ↦ (⟨Subtype.val ⁻¹' (U : Set X),
      U.isOpen.preimage continuous_subtype_val⟩ : TopologicalSpace.Opens (closedPoints X))) := by
  refine ⟨fun U V h ↦ inter_closedPoints_injective f ?_, fun W ↦ ?_⟩
  · have h' : Subtype.val ⁻¹' (U : Set X) = (Subtype.val ⁻¹' (V : Set X) : Set (closedPoints X)) :=
      congrArg (fun W : TopologicalSpace.Opens (closedPoints X) ↦ (W : Set (closedPoints X))) h
    rw [Subtype.preimage_coe_eq_preimage_coe_iff] at h'
    show (U : Set X) ∩ closedPoints X = (V : Set X) ∩ closedPoints X
    rw [Set.inter_comm, h', Set.inter_comm]
  · obtain ⟨t, ht, hW⟩ := isOpen_induced_iff.mp W.isOpen
    exact ⟨⟨t, ht⟩, TopologicalSpace.Opens.ext hW⟩

end VarietyRationalMapFurtherChecks2

end AlgebraicGeometry
