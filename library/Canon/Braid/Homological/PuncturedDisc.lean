import Canon.Topology.IsotopyClasses
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.Analysis.Complex.Basic

/-!
# Homeomorphisms of a punctured disc

The closed unit disc of the complex plane with a finite set `P` of marked interior points (the
punctures) carries the group of those self-homeomorphisms that fix the boundary circle pointwise
and map `P` onto itself.  Its quotient by the members that are isotopic to the identity inside the
group is the braid group on `P.card` strands, in its description as a mapping class group.

## Main definitions

* `Braid.punctures P`: the punctures as a set of complex numbers.
* `Braid.discHomeoGroup P`: the group of homeomorphisms of the disc described above.
* `Braid.DiscBraidGroup P`: its group of isotopy classes.
-/

namespace Braid

/-- The marked points of the disc, as a set of complex numbers. -/
def punctures (P : Finset (Metric.ball (0 : ℂ) 1)) : Set ℂ :=
  Subtype.val '' (P : Set (Metric.ball (0 : ℂ) 1))

/-- The group of the self-homeomorphisms `h` of the closed unit disc `D` of the complex plane
that fix every point of the boundary circle and map the finite set `P` of marked interior points
onto itself: a point `z` of the disc is marked exactly when `h z` is.

See more: bigelow-braid-groups-linear p.1
Convention: the disc is the closed unit disc centred at the origin; the product of the group is composition, `(h * g) z = h (g z)`. -/
def discHomeoGroup (P : Finset (Metric.ball (0 : ℂ) 1)) :
    Subgroup (Metric.closedBall (0 : ℂ) 1 ≃ₜ Metric.closedBall (0 : ℂ) 1) where
  carrier := {h | (∀ z : Metric.closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → h z = z) ∧
    ∀ z : Metric.closedBall (0 : ℂ) 1, (h z : ℂ) ∈ punctures P ↔ (z : ℂ) ∈ punctures P}
  mul_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    refine ⟨fun z hz => ?_, fun z => ?_⟩
    · show a (b z) = z
      rw [hb z hz, ha z hz]
    · show ((a (b z) : Metric.closedBall (0 : ℂ) 1) : ℂ) ∈ punctures P ↔ _
      rw [ha', hb']
  one_mem' := ⟨fun _ _ => rfl, fun _ => Iff.rfl⟩
  inv_mem' := by
    rintro a ⟨ha, ha'⟩
    refine ⟨fun z hz => ?_, fun z => ?_⟩
    · show a.symm z = z
      rw [Homeomorph.symm_apply_eq, ha z hz]
    · show ((a.symm z : Metric.closedBall (0 : ℂ) 1) : ℂ) ∈ punctures P ↔ _
      rw [← ha' (a.symm z), Homeomorph.apply_symm_apply]

/-- The braid group of the disc with marked points `P`, as a mapping class group: the quotient
group of the group `discHomeoGroup P` of homeomorphisms of the disc that fix the boundary
pointwise and preserve `P` by its normal subgroup of the members that can be joined to the
identity by an isotopy through the group.  It is given as a group: the set of cosets with the
group structure of a quotient by a normal subgroup.  Each stage of such an isotopy fixes the
boundary circle and the marked points, so this is isotopy relative to the boundary and the
marked points.

See more: bigelow-braid-groups-linear p.1 -/
noncomputable abbrev DiscBraidGroup (P : Finset (Metric.ball (0 : ℂ) 1)) : GrpCat :=
  @GrpCat.of (↥(discHomeoGroup P) ⧸ Homeomorph.isotopicToOne (discHomeoGroup P))
    (QuotientGroup.Quotient.group (Homeomorph.isotopicToOne (discHomeoGroup P)))

end Braid
