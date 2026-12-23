import Canon.AlgebraicTopology.InftyZeroCategory
import Canon.AlgebraicTopology.SimplicialSpace.NFoldSegal
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Connected.Clopen

/-!
# Tests for spaces as `(∞,0)`-categories

Every topological space is an `(∞,0)`-category and conversely; functors are continuous maps,
equivalences are homeomorphisms; the point and the two-point discrete space are different
`(∞,0)`-categories. Link with the `(∞,n)`-categories of the library at `n = 0`: a
Delta-generated space `X` is the `(∞,0)`-category of `CategoryTheory.InftyNCategory.ofSpace X`,
and every `(∞,0)`-category in that sense arises from a space.
-/

namespace CategoryTheory.InftyZeroCategorySanity

universe u

/-- Every topological space is an `(∞,0)`-category, with the same points and topology. -/
theorem exists_homeomorph (X : Type u) [TopologicalSpace X] :
    ∃ C : InftyZeroCategory.{u}, Nonempty (C ≃ₜ X) :=
  ⟨TopCat.of X, ⟨Homeomorph.refl X⟩⟩

/-- Functors between `(∞,0)`-categories are the continuous maps between the spaces. -/
theorem nonempty_hom_equiv (C D : InftyZeroCategory.{u}) : Nonempty ((C ⟶ D) ≃ C(C, D)) :=
  ⟨⟨fun f => f.hom, TopCat.ofHom, fun _ => rfl, fun _ => rfl⟩⟩

/-- Two `(∞,0)`-categories are isomorphic exactly when the spaces are homeomorphic. -/
theorem nonempty_iso_iff (C D : InftyZeroCategory.{u}) :
    Nonempty (C ≅ D) ↔ Nonempty (C ≃ₜ D) :=
  ⟨fun ⟨e⟩ => ⟨TopCat.homeoOfIso e⟩, fun ⟨e⟩ => ⟨TopCat.isoOfHomeo e⟩⟩

/-- The real line is an `(∞,0)`-category. -/
def line : InftyZeroCategory.{0} :=
  TopCat.of ℝ

/-- The point is an `(∞,0)`-category. -/
def point : InftyZeroCategory.{0} :=
  TopCat.of PUnit

/-- The discrete space with two points is an `(∞,0)`-category. -/
def twoPoints : InftyZeroCategory.{0} :=
  TopCat.of Bool

/-- The point and the two-point space are different `(∞,0)`-categories. -/
theorem isEmpty_iso_point_twoPoints : IsEmpty (point ≅ twoPoints) :=
  ⟨fun e => by
    have h := (TopCat.homeoOfIso e).symm.injective
      (Subsingleton.elim (α := PUnit) ((TopCat.homeoOfIso e).symm true)
        ((TopCat.homeoOfIso e).symm false))
    exact Bool.noConfusion h⟩

/-- Every functor from the line to the two-point space is constant: a continuous map from a
connected space to a discrete one. -/
theorem hom_line_twoPoints_const (f : line ⟶ twoPoints) (x y : ℝ) : f.hom x = f.hom y := by
  have : DiscreteTopology twoPoints := inferInstanceAs (DiscreteTopology Bool)
  exact (isPreconnected_univ (α := ℝ)).constant f.hom.continuous.continuousOn (Set.mem_univ x)
    (Set.mem_univ y)

/-- There are exactly two functors from the point to the two-point space. -/
theorem nonempty_hom_point_twoPoints_equiv : Nonempty ((point ⟶ twoPoints) ≃ Bool) :=
  ⟨⟨fun f => f.hom PUnit.unit, fun b => TopCat.ofHom ⟨fun _ => b, continuous_const⟩,
    fun _ => rfl, fun _ => rfl⟩⟩

/-- Link with the `(∞,n)`-categories of the library at `n = 0`: each of them is given by an
`(∞,0)`-category in the present sense, the space it consists of. -/
theorem exists_iso_ofSpace (C : InftyNCategory.{0} 0) :
    ∃ X : DeltaGenerated.{0}, ∃ Y : InftyZeroCategory.{0},
      Y = X.obj ∧ Nonempty (C ≅ InftyNCategory.ofSpace X) :=
  ⟨C.obj.obj fun i => i.elim0, _, rfl,
    ⟨ObjectProperty.isoMk _ (NatIso.ofComponents
      (fun k => eqToIso (congrArg C.obj.obj (funext fun i => i.elim0))) (by
        intro k k' φ
        obtain rfl : k = k' := funext fun i => i.elim0
        obtain rfl : φ = 𝟙 k := funext fun i => i.elim0
        simp))⟩⟩

end CategoryTheory.InftyZeroCategorySanity
