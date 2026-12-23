/-
Framing numbers in an integral homology sphere.
-/
import Canon.Knot.UnitFramed
import Canon.Lemmas.Knot.Longitude
import Canon.Lemmas.Knot.MeridianInfiniteOrder
import Canon.Lemmas.Manifold3.SurgeryOfHomologySphere

/-!
# Framing numbers in an integral homology sphere

In an integral homology sphere a framed knot has one framing number: the number of full turns of
the framing against the preferred longitude, the parallel that bounds in the complement of the knot.
The definition of `Knot.Tube.HasFraming` by the homology of the complement gives this number.

## Main results

* `Checks.HomologySphereFraming.existsUnique_hasFraming`: there is exactly one framing number.
* `Checks.HomologySphereFraming.hasFraming_iff_isZeroFramed_twist`: it counts the full turns against
  the preferred longitude.
* `Checks.HomologySphereFraming.hasUnitFraming_iff`: a link is unit-framed when these numbers of
  turns are `1` or `-1`.
-/

open Knot
open scoped Manifold ContDiff

namespace Checks.HomologySphereFraming

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {n : ℕ} {L : Link (𝓡 3) M n}

/-- **Exactly one framing number**: in an oriented integral homology sphere the parallel of a
component of a tube is homologous to exactly one multiple of the meridian in the complement of the
component. -/
theorem existsUnique_hasFraming (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M)
    (o : Manifold.Orientation (𝓡 3) M) (T : Tube L) (i : Fin n) : ∃! k : ℤ, T.HasFraming i k := by
  obtain ⟨-, hT2, -, -, hconn, hH⟩ := id hM
  have := hT2
  have := hconn
  have : PathConnectedSpace M := ChartedSpace.pathConnectedSpace_of_modelWithCorners (𝓡 3) M
  have h := T.zpowers_abelianization_meridian_of_subsingleton i (T.isPathConnected_compl_range i)
    (T.meridianLoop i) (fun _ => rfl)
    ((Hurewicz.subsingleton_homology_one_iff ULift.moduleEquiv (T.framingBase i : M)).mp hH)
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 (show T.parallelHomology i ∈
    Subgroup.zpowers (T.meridianHomology i) from h ▸ Subgroup.mem_top _)
  exact ⟨k, hk.symm, fun k' hk' =>
    T.zpow_meridianHomology_injective_of_isIntegralHomologySphere hM o i (hk'.symm.trans hk.symm)⟩

omit [IsManifold (𝓡 3) ∞ M] in
/-- **The framing numbers count full turns**: they are `k` exactly when the tube turned back by `k`
has a parallel that bounds in the complement of each component. -/
theorem hasFraming_iff_isZeroFramed_twist (T : Tube L) (k : Fin n → ℤ) :
    (∀ i, T.HasFraming i (k i)) ↔ (T.twist (-k)).IsZeroFramed := by
  rw [Tube.isZeroFramed_iff_forall_hasFraming_zero]
  refine forall_congr' fun i => ?_
  rw [← T.hasFraming_twist_iff (-k) i (k i), Pi.neg_apply, add_neg_cancel]

/-- **Unit-framed links**: in an oriented integral homology sphere a tube is unit-framed exactly
when the one twist that turns its parallels into preferred longitudes makes one full turn, in either
direction, along each component. -/
theorem hasUnitFraming_iff (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M)
    (o : Manifold.Orientation (𝓡 3) M) (T : Tube L) :
    ∃! k : Fin n → ℤ, (T.twist (-k)).IsZeroFramed ∧
      (T.HasUnitFraming ↔ ∀ i, k i = 1 ∨ k i = -1) := by
  choose k hk hu using existsUnique_hasFraming hM o T
  refine ⟨k, ⟨(hasFraming_iff_isZeroFramed_twist T k).1 hk, ?_⟩, fun k' h' => funext fun i =>
    hu i _ ((hasFraming_iff_isZeroFramed_twist T k').2 h'.1 i)⟩
  constructor
  · rintro ⟨ε, hε⟩ i
    rw [← hu i _ (hε i)]
    exact (Int.units_eq_one_or (ε i)).imp (congrArg Units.val) (congrArg Units.val)
  · exact fun h => ⟨fun i => (Int.isUnit_iff.2 (h i)).unit, fun i => by simpa using hk i⟩

end Checks.HomologySphereFraming
