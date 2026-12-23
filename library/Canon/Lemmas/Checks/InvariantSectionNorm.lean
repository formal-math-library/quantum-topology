/-
The norms of the values of an invariant section.
-/
import Canon.Lemmas.FurtherTheory.ChernSimons.InvariantValue

/-!
# The norms of the values of an invariant section

The norm of an invariant section `v` is the supremum of the norms of the `v(q)`, for the sections
`q` of the bundle.  For a compact simply connected group and a form with integral periods all of
them are equal.

## Main results

* `Checks.norm_eval_eq_norm`: the norm of `v(q)` is that of `v`.
-/

open Bundle MulOpposite Manifold LieGroup ChernSimons
open FurtherTheory FurtherTheory.BorderedField FurtherTheory.WessZuminoWitten
open scoped Manifold ContDiff

noncomputable section

namespace Checks

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [IsTopologicalGroup G] [T2Space G] [CompactSpace G] [SimplyConnectedSpace G]
  {P : InvariantQuadraticForm I G} [Fact (HasIntegralPeriods I (form P))]
  {W : ChernSimons.BorderedField I G}

/-- The values of an invariant section at all sections of the bundle have its norm. -/
theorem norm_eval_eq_norm (v : InvariantLine W P) (q : Section W) : ‖v.eval q‖ = ‖v‖ := by
  obtain ⟨f, hf, hfp, hfi⟩ := exists_section_eq_boundarySection W
  choose g hg using fun y => W.bundle.exists_smul_eq ((hfp y).trans (q.proj_toFun y).symm)
  let Γ : q.Extension := ⟨g, W.isSmooth.contMDiff_of_smul_eq hf q.contMDiff_toFun hg,
    funext fun x => W.bundle.eq_of_smul_eq_smul (p := W.boundarySection x) (by
      rw [← q.toFun_incl, ← hg, hfi]
      rfl)⟩
  obtain ⟨e, he⟩ := InvariantLine.exists_value_equiv (P := P) Γ
  rw [← e.norm_map v, he, ← norm_line_apply (v.eval q) Γ]
  rfl

/-- The norms of the values of an invariant section are equal. -/
theorem norm_eval_eq_norm_eval (v : InvariantLine W P) (q q' : Section W) :
    ‖v.eval q‖ = ‖v.eval q'‖ := by
  rw [norm_eval_eq_norm, norm_eval_eq_norm]

end Checks
