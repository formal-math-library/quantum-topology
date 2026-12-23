/-
Disjoint unions of bordered fields up to isomorphism.
-/
import Canon.Lemmas.FurtherTheory.ChernSimons.BorderedUnion

/-!
# Disjoint unions up to isomorphism

A bordered field that is isomorphic to a disjoint union of two others is one itself, with the
identifications carried along, and two disjoint unions of the same fields are isomorphic. So the
disjoint unions of two bordered fields are exactly one isomorphism class.

## Main results

* `Checks.UnionIso.exists_disjointUnion_of_iso`
* `Checks.UnionIso.nonempty_disjointUnion_iff`
-/

open Set Function FurtherTheory.BorderedField ChernSimons
open scoped Manifold ContDiff

namespace Checks.UnionIso

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {W₁ W₂ W W' : BorderedField I G}

/-- An isomorphism carries the identifications of a disjoint union to those of another. -/
theorem exists_disjointUnion_of_iso (u : DisjointUnion W₁ W₂ W) (g : W.Iso W') :
    ∃ u' : DisjointUnion W₁ W₂ W', u'.mapLeft = g.map ∘ u.mapLeft ∧
      u'.mapRight = g.map ∘ u.mapRight := by
  have hc : IsCompl (range (homTrans u.homLeft (isoHom g)).base)
      (range (homTrans u.homRight (isoHom g)).base) := by
    change IsCompl (range (g.base ∘ u.homLeft.base)) (range (g.base ∘ u.homRight.base))
    have hb : Bijective g.base := g.base.bijective
    rw [range_comp, range_comp, ← compl_eq_iff_isCompl, ← image_compl_eq hb,
      u.isUnion.1.compl_eq]
  exact ⟨.ofIsUnion (ChernSimons.BorderedField.isUnion_of_isCompl _ _ hc), rfl, rfl⟩

/-- The disjoint unions of two bordered fields are the fields isomorphic to one of them. -/
theorem nonempty_disjointUnion_iff (u : DisjointUnion W₁ W₂ W) :
    Nonempty (DisjointUnion W₁ W₂ W') ↔ Nonempty (W.Iso W') := by
  refine ⟨fun ⟨v⟩ => ?_, fun ⟨g⟩ => ⟨(exists_disjointUnion_of_iso u g).choose⟩⟩
  obtain ⟨h, hl, hr, -⟩ := u.exists_hom v.homLeft v.homRight v.isUnion.1.disjoint
  refine ⟨(exists_iso_of_surjective h fun y => ?_).choose⟩
  obtain ⟨x | x, rfl⟩ := v.bijective_sumElim_base.2 y
  exacts [⟨_, congrFun hl x⟩, ⟨_, congrFun hr x⟩]

end Checks.UnionIso
