/-
The 3D index as a sum over the lattice of the edge equations.
-/
import Canon.Lemmas.Checks.ThreeDIndex.EdgeEquations
import Canon.Lemmas.Checks.ThreeDIndex.IndexSum
import Canon.Lemmas.Checks.TuraevViro.CuspRelations

/-!
# The 3D index as a sum over the lattice of the edge equations

A quad choice removes one angle of each tetrahedron from the equations of an angle structure and
leaves the rows of the Neumann–Zagier matrix.  With torus cusps a set of edges is basic as soon as
their rows are a basis of the lattice spanned by all rows, the number of these edges being forced.
The summand of the index depends only on the combination of the rows given by the weights, and the
index is the sum over that lattice.

## Main results

* `Checks.IndexLattice.sum_angles_iff`: the equation of an edge after a quad choice.
* `Checks.IndexLattice.isBasicEdges_iff`: the number of basic edges is automatic.
* `Checks.IndexLattice.isIndexSum_iff`: the sum over the lattice.
-/

noncomputable section

open Finset HahnSeries TuraevViro TuraevViro.GluedTetrahedra

namespace Checks.IndexLattice

variable {M : Type*} [TopologicalSpace M]

/-- Let the three angles of every tetrahedron add up to `π`.  Then the angles round the edge `e`
add up to `2π` exactly if the angles that a quad choice keeps solve the equation with the row of
`e` as coefficients. -/
theorem sum_angles_iff (T : GluedTetrahedra M) (Q : T.Tet → Fin 3) (α : T.Tet → Fin 3 → ℝ)
    (hα : ∀ t, ∑ j, α t j = Real.pi) (e : T.Edge) :
    ∑ t, ∑ j, (T.edgeCount e t j : ℝ) * α t j = 2 * Real.pi ↔
      ∑ t, (((T.edgeEquationRow Q e t).1 : ℝ) * α t (Q t + 2) +
          ((T.edgeEquationRow Q e t).2 : ℝ) * α t (Q t + 1)) =
        Real.pi * (2 - ∑ t, (T.edgeCount e t (Q t) : ℝ)) := by
  rw [← sub_eq_zero, ThreeDIndex.angleSum_sub_eq T Q e hα, sub_eq_zero]

/-- With torus cusps a set of edges is basic as soon as their rows are a basis of the lattice of
the edge equations. -/
theorem isBasicEdges_iff {T : GluedTetrahedra M} (hT : T.IsTorusCusped) (Q : T.Tet → Fin 3)
    (B : Finset T.Edge) : T.IsBasicEdges Q B ↔
      LinearIndependent ℤ (fun e : {e // e ∈ B} => T.edgeEquationRow Q e.1) ∧
        Submodule.span ℤ (Set.range fun e : {e // e ∈ B} => T.edgeEquationRow Q e.1) =
          Submodule.span ℤ (Set.range (T.edgeEquationRow Q)) := by
  have hspan (B : Finset T.Edge) : (∀ e, T.edgeEquationRow Q e ∈
      Submodule.span ℤ (Set.range fun e : {e // e ∈ B} => T.edgeEquationRow Q e.1)) ↔
      Submodule.span ℤ (Set.range fun e : {e // e ∈ B} => T.edgeEquationRow Q e.1) =
        Submodule.span ℤ (Set.range (T.edgeEquationRow Q)) := by
    refine ⟨fun h => le_antisymm (Submodule.span_mono ?_) (Submodule.span_le.2 ?_), fun h e => ?_⟩
    · rintro _ ⟨e, rfl⟩
      exact ⟨e.1, rfl⟩
    · rintro _ ⟨e, rfl⟩
      exact h e
    · rw [h]
      exact Submodule.subset_span ⟨e, rfl⟩
  rw [IsBasicEdges, hspan]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  obtain ⟨C, hC, hC', hC''⟩ := hT.exists_isBasicEdges Q
  have h1 := finrank_span_eq_card h.1
  have h2 := finrank_span_eq_card hC'
  rw [h.2] at h1
  rw [(hspan C).1 hC'', h1, Fintype.card_coe, Fintype.card_coe] at h2
  rw [h2, hC]

/-- **The index is the sum over the lattice of the edge equations**: with torus cusps the summand
depends only on the combination of the rows that the weights give, and the index is the sum of the
summands over all combinations. -/
theorem isIndexSum_iff {T : GluedTetrahedra M} (hT : T.IsTorusCusped) (Q : T.Tet → Fin 3)
    (ω : T.Tet → Fin 3 → ℤ) (I : LaurentSeries ℤ) : T.IsIndexSum ω I ↔
      ∃ s : SummableFamily ℤ ℤ (Submodule.span ℤ (Set.range (T.edgeEquationRow Q))),
        (∀ (k : T.Edge → ℤ) (x : Submodule.span ℤ (Set.range (T.edgeEquationRow Q))),
          (x : T.Tet → ℤ × ℤ) = ∑ e, k e • T.edgeEquationRow Q e → s x = T.indexSummand ω k) ∧
        s.hsum = I := by
  obtain ⟨φ, hφ⟩ := CuspRelations.exists_addEquiv_rowLattice T Q
  refine (ThreeDIndex.isIndexSum_iff_of_fibres hT (fun k => φ (QuotientAddGroup.mk k))
    (φ.surjective.comp QuotientAddGroup.mk_surjective)
    (fun k l => φ.injective.eq_iff.trans QuotientAddGroup.eq) ω I).trans
    (exists_congr fun s => and_congr_left' ⟨fun h k x hx => ?_, fun h k => h k _ (hφ k)⟩)
  rw [← h, Subtype.ext (hx.trans (hφ k).symm)]

end Checks.IndexLattice

end
