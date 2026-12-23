import Canon.AlgebraicTopology.IteratedIntegral.Fiberwise
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Category.CompHaus.Basic

open CategoryTheory IteratedIntegral

namespace HT.Witnesses.AlgebraicTopology.IteratedIntegral.Fiberwise

/-- The closed unit ball `Dⁿ ⊂ ℝⁿ` as a compact Hausdorff space. -/
noncomputable def disk (n : ℕ) : CompHaus.{0} :=
  have : CompactSpace (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  CompHaus.of (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)

/-- The unit sphere `Sⁿ ⊂ ℝⁿ⁺¹` as a compact Hausdorff space. -/
noncomputable def sphere (n : ℕ) : CompHaus.{0} :=
  have : CompactSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_sphere _ _)
  CompHaus.of (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)

/-- The empty compact Hausdorff space. -/
def empty : CompHaus.{0} := CompHaus.of PEmpty.{1}

/-- The trivial fiberwise space `S¹ × F → S¹` with compact fibre `F`. -/
noncomputable def trivialOver (F : CompHaus.{0}) : Over (TopCat.of Circle) :=
  Over.mk (TopCat.ofHom ⟨(Prod.fst : Circle × F → Circle), continuous_fst⟩)

theorem compactSpace_trivialOver (F : CompHaus.{0}) : CompactSpace (trivialOver F).left :=
  inferInstanceAs (CompactSpace (Circle × F))

/-- Which locus is which: `none = ℓ∞ ↦ 0`, `some 0 = p₁ ↦ 1` (index 1), `some 1 = p₂ ↦ 2`
(index 0). -/
def kind : Option (Fin 2) → Fin 3 := fun p => p.elim 0 Fin.succ

/-- The fibre of `M̄'_{pq}` for `p, q ∈ {ℓ∞, p₁, p₂}` (the diagonal `p₁p₁`, `p₂p₂` is discarded by
`offDiag`; it is `∅` here). -/
noncomputable def trajFibre : Fin 3 → Fin 3 → CompHaus.{0} :=
  ![![disk 3, sphere 2, disk 3], ![disk 0, empty, disk 0], ![empty, empty, empty]]

/-- The compactified Morse data of the cancelling index-1/index-0 pair on the trivial
`(ℝ⁴, U∞')`-bundle over `S¹` (module docstring): `N = 2`, loci `p₁, p₂ ≅ S¹`, `Ā_{p₁} = S¹ × D³`,
`Ā_{p₂} = S¹ × D⁴`, `D̄_{p₁} = S¹ × D¹`, `D̄_{p₂} = S¹ × pt`, `Ā∞ = D̄∞ = S¹ × D⁴`, and `M̄'` as in
`trajFibre`. See more: Watanabe, Some exotic nontrivial elements of the rational homotopy groups of
Diff(S⁴), §3.1, §3.6 (Props 3.9, 3.10, Remark 3.11), §3.10, pp. 17, 24–25, 28.
Catalogue: ht-not-matrices-x-y-omega-adjoining-the-ell-infinity-entries. -/
noncomputable def cancellingPairLoci : CompactifiedLoci Circle 2 where
  ellInf := trivialOver (disk 0)
  locus _ := trivialOver (disk 0)
  asc := ![trivialOver (disk 3), trivialOver (disk 4)]
  desc := ![trivialOver (disk 1), trivialOver (disk 0)]
  ascInf := trivialOver (disk 4)
  descInf := trivialOver (disk 4)
  traj i j := trivialOver (trajFibre (kind i) (kind j))
  compact_asc_desc i := by
    fin_cases i <;> exact ⟨compactSpace_trivialOver _, compactSpace_trivialOver _⟩
  compact_inf := ⟨compactSpace_trivialOver _, compactSpace_trivialOver _⟩
  compact_traj _ _ := compactSpace_trivialOver _

/-- In the model, `M̄'_{p₁p₂}` is nonempty (the flow line from `p₁` to `p₂`) and `M̄'_{p₂p₁}` is
empty. -/
theorem cancellingPairLoci_traj :
    Nonempty (cancellingPairLoci.traj (some 0) (some 1)).left ∧
      IsEmpty (cancellingPairLoci.traj (some 1) (some 0)).left :=
  ⟨⟨((1 : Circle), (⟨0, Metric.mem_closedBall_self zero_le_one⟩ :
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 0)) 1))⟩,
    inferInstanceAs (IsEmpty (Circle × PEmpty.{1}))⟩

end HT.Witnesses.AlgebraicTopology.IteratedIntegral.Fiberwise
