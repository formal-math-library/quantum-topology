/-
A connected surface with given ends is determined by its underlying space.
-/
import Canon.Bordism.TwoDim.CircleAlgebra
import Canon.Lemmas.Bordism.AnnulusCylinder
import Canon.Lemmas.Bordism.TwoDim
import Canon.Lemmas.Surface.FirstCohomologyRank

/-!
# Connected surfaces as morphisms of the bordism category

The source draws the disc and the pair of pants, and a drawing shows a surface only up to
homeomorphism.  This is enough: two connected bordisms of dimension two with the same ends are
equivalent as soon as their spaces are homeomorphic, wherever the homeomorphism takes the ends.  So
the planar models by which the library fixes the elementary bordisms play no role, and every
picture gives the same structure maps on the value of a theory on the circle.

The ranks of the groups of classes of maps to the circle tell the genera of the two surfaces, which
classify them.

## Main results

* `Checks.ConnectedSurface.equiv_iff_nonempty_homeomorph`: connected surfaces with the same ends.
* `Checks.ConnectedSurface.equiv_disc_iff`, `Checks.ConnectedSurface.equiv_cap_iff`,
  `Checks.ConnectedSurface.equiv_pants_iff` and `Checks.ConnectedSurface.equiv_copants_iff`: the
  elementary bordisms.
* `Checks.ConnectedSurface.circleUnit_eq_of_homeomorph`,
  `Checks.ConnectedSurface.circleMul_eq_of_homeomorph`,
  `Checks.ConnectedSurface.circleCounit_eq_of_homeomorph` and
  `Checks.ConnectedSurface.circleComul_eq_of_homeomorph`: the structure maps of the circle.
-/

open scoped Manifold ContDiff
open CategoryTheory Functor
open BordismB Bruschlinsky MorseModel

noncomputable section

namespace Checks.ConnectedSurface

variable {M N : ClosedOrientedManifold 1} {W W' : BordismB M N}

/-- The genus is a topological invariant of connected surfaces with given ends. -/
theorem genus_eq_of_homeomorph [ConnectedSpace W.carrier] (e : W.carrier ≃ₜ W'.carrier)
    (c : ConnectedComponents W.carrier) (c' : ConnectedComponents W'.carrier) :
    genus W c = genus W' c' := by
  have := e.surjective.connectedSpace e.continuous
  obtain ⟨-, h, h₀⟩ := finrank_H1_of_connectedSpace W c
  obtain ⟨-, h', h₀'⟩ := finrank_H1_of_connectedSpace W' c'
  rw [← (pullbackEquiv e).finrank_eq, endCount_of_connectedSpace] at h h₀
  rw [endCount_of_connectedSpace] at h' h₀'
  omega

/-- **Connected surfaces with the same ends are equivalent if and only if their spaces are
homeomorphic.** -/
theorem equiv_iff_nonempty_homeomorph [ConnectedSpace W.carrier] :
    W.Equiv W' ↔ Nonempty (W.carrier ≃ₜ W'.carrier) := by
  refine ⟨fun ⟨ψ, _⟩ => ⟨ψ.toHomeomorph⟩, fun ⟨e⟩ => ?_⟩
  have h : ConnectedSpace W.bendIn.carrier := ‹ConnectedSpace W.carrier›
  have h' : ConnectedSpace W'.bendIn.carrier := e.surjective.connectedSpace e.continuous
  exact equiv_of_bendIn_equiv (equiv_of_genus_eq W.bendIn W'.bendIn
    (genus_eq_of_homeomorph (W := W.bendIn) (W' := W'.bendIn) e))

/-- The bordisms that are equivalent to a connected surface are those whose space is that of the
surface, drawn in any way. -/
theorem equiv_iff_of_homeomorph [ConnectedSpace W'.carrier] {X : Type*} [TopologicalSpace X]
    (e : W'.carrier ≃ₜ X) : W.Equiv W' ↔ Nonempty (W.carrier ≃ₜ X) := by
  refine ⟨fun ⟨ψ, _⟩ => ⟨ψ.toHomeomorph.trans e⟩, fun ⟨f⟩ => ?_⟩
  have : ConnectedSpace W.carrier := (f.trans e.symm).symm.surjective.connectedSpace
    (f.trans e.symm).symm.continuous
  exact equiv_iff_nonempty_homeomorph.2 ⟨f.trans e.symm⟩

/-! ### The elementary bordisms -/

/-- The surface of the elementary bordism `disc` is homeomorphic to the closed unit disc of the
plane. -/
theorem nonempty_homeomorph_disc : Nonempty (disc.carrier ≃ₜ Metric.closedBall (0 : ℂ) 1) := by
  obtain ⟨ι, h, hr, -⟩ := disc_spec
  exact ⟨h.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hr)⟩

/-- The surface of the elementary bordism `pants` is homeomorphic to the planar pair of pants
`pantsRegion`. -/
theorem nonempty_homeomorph_pants : Nonempty (pants.carrier ≃ₜ pantsRegion) := by
  obtain ⟨ι, h, hr, -⟩ := pants_spec
  exact ⟨h.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hr)⟩

/-- **The disc**: a bordism from the empty manifold to the circle is the disc as soon as its space
is a disc. -/
theorem equiv_disc_iff {W : BordismB (ClosedOrientedManifold.empty 1) circle} :
    W.Equiv disc ↔ Nonempty (W.carrier ≃ₜ Metric.closedBall (0 : ℂ) 1) :=
  have := connectedSpace_disc
  equiv_iff_of_homeomorph nonempty_homeomorph_disc.some

/-- **The reversed disc**, likewise. -/
theorem equiv_cap_iff {W : BordismB circle (ClosedOrientedManifold.empty 1)} :
    W.Equiv cap ↔ Nonempty (W.carrier ≃ₜ Metric.closedBall (0 : ℂ) 1) :=
  have := connectedSpace_cap
  equiv_iff_of_homeomorph (W' := cap) nonempty_homeomorph_disc.some

/-- **The pair of pants**: a bordism from two circles to one circle is the pair of pants as soon as
its space is a disc with two holes, whichever of the three boundary circles are the two legs. -/
theorem equiv_pants_iff {W : BordismB (circle.sum circle) circle} :
    W.Equiv pants ↔ Nonempty (W.carrier ≃ₜ pantsRegion) :=
  have := connectedSpace_pants
  equiv_iff_of_homeomorph nonempty_homeomorph_pants.some

/-- **The reversed pair of pants**, likewise. -/
theorem equiv_copants_iff {W : BordismB circle (circle.sum circle)} :
    W.Equiv copants ↔ Nonempty (W.carrier ≃ₜ pantsRegion) :=
  have := connectedSpace_copants
  equiv_iff_of_homeomorph (W' := copants) nonempty_homeomorph_pants.some

/-! ### The structure maps on the value of a theory on the circle -/

variable {k : Type*} [CommRing k] (Z : TQFT 1 (ModuleCat k))

/-- The product is the value of any surface with the ends and the space of a pair of pants. -/
theorem circleMul_eq_of_homeomorph {W : BordismB (circle.sum circle) circle}
    (e : W.carrier ≃ₜ pantsRegion) :
    Z.circleMul = (LaxMonoidal.μ Z.toFunctor circle circle ≫ Z.map (Hom.mk W)).hom := by
  rw [Hom.mk_eq_mk (equiv_pants_iff.2 ⟨e⟩)]
  rfl

/-- The unit is the value of any surface with the end and the space of a disc. -/
theorem circleUnit_eq_of_homeomorph {W : BordismB (ClosedOrientedManifold.empty 1) circle}
    (e : W.carrier ≃ₜ Metric.closedBall (0 : ℂ) 1) :
    Z.circleUnit = (LaxMonoidal.ε Z.toFunctor ≫ Z.map (Hom.mk W)).hom := by
  rw [Hom.mk_eq_mk (equiv_disc_iff.2 ⟨e⟩)]
  rfl

/-- The coproduct is the value of any surface with the ends and the space of a reversed pair of
pants. -/
theorem circleComul_eq_of_homeomorph {W : BordismB circle (circle.sum circle)}
    (e : W.carrier ≃ₜ pantsRegion) :
    Z.circleComul = (Z.map (Hom.mk W) ≫ OplaxMonoidal.δ Z.toFunctor circle circle).hom := by
  rw [Hom.mk_eq_mk (equiv_copants_iff.2 ⟨e⟩)]
  rfl

/-- The counit is the value of any surface with the end and the space of a reversed disc. -/
theorem circleCounit_eq_of_homeomorph {W : BordismB circle (ClosedOrientedManifold.empty 1)}
    (e : W.carrier ≃ₜ Metric.closedBall (0 : ℂ) 1) :
    Z.circleCounit = (Z.map (Hom.mk W) ≫ OplaxMonoidal.η Z.toFunctor).hom := by
  rw [Hom.mk_eq_mk (equiv_cap_iff.2 ⟨e⟩)]
  rfl

end Checks.ConnectedSurface

end
