/-
Uniqueness of the invariant form of a level.
-/
import Canon.Lemmas.ChernSimons.FormUnique.Period
import Canon.Lemmas.ChernSimons.FormUnique.Periodic
import Canon.Lemmas.ChernSimons.FormUnique.TorusExtension
import Canon.Lemmas.ChernSimons.Universal.Classifying

/-!
# The form of a level is unique

For a compact Lie group a level has at most one invariant form: two forms of one level agree on
the velocities of one-parameter loops, by their periods on the bundles that the loops twist over
the four-torus, and these velocities determine an invariant form.

## Main results

* `ChernSimons.IsFormOfLevel.eq`: uniqueness.
-/

open scoped Manifold ContDiff

noncomputable section

namespace ChernSimons

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  {EG BG : Type} [TopologicalSpace EG] [TopologicalSpace BG] [MulAction G EG] {ξ : EG → BG}
  {lam : AlgebraicTopology.singularCohomologyB ℤ BG ℤ 4}
  {p q : LieGroup.InvariantQuadraticForm I G}

/-- **The form of a level is unique** for a compact Lie group. -/
theorem IsFormOfLevel.eq (hp : IsFormOfLevel I G ξ lam p) (hq : IsFormOfLevel I G ξ lam q) :
    p = q :=
  FormUnique.eq_of_forall_loop fun σ => FormUnique.apply_velocity_eq σ hp hq
    σ.bundle.isPrincipalBundle_inv σ.isConnection σ.contMDiff_section (fun _ => rfl) σ.connection_section

end ChernSimons
