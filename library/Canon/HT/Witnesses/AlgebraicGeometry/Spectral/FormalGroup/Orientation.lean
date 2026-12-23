import Canon.AlgebraicGeometry.Spectral.FormalGroup.Orientation
import Canon.AlgebraicGeometry.Spectral.FormalGroup.Orientation.Sanity

universe u

open CategoryTheory
open scoped Topology Topology.Homotopy

namespace HT.Witnesses.AlgebraicGeometry.Spectral.FormalGroup.Orientation

variable {P : Operad.EInfinityPair.{u}} {R : EInfinityRingSpace P}

/-- Obstruction: a pointed formal hyperplane over a nonzero `π₀R` is presented by a flat
coalgebra `C` whose `π₀C = π₂(C₂)` is nontrivial: the base point is a grouplike element of
`π₀R ⊗ π₀C`, hence nonzero. -/
theorem exists_flatCoalgebra_nontrivial_of_isFormalHyperplane {R₀ : R.Pi0Ring}
    [Nontrivial R₀.ring] {X : CommAlgCat.{u} R₀.ring ⥤ Pointed.{u}}
    (hX : EInfinityRingSpace.IsFormalHyperplane R₀ (X ⋙ forget Pointed)) :
    ∃ C : R.FlatCoalgebra, C.pi0Ring = R₀ ∧
      Nontrivial (π_ 2 (C.toModule.seq.space 2) (C.toModule.seq.base 2)) := by
  obtain ⟨C, rfl, -, ⟨e⟩⟩ := hX
  refine ⟨C, rfl, ?_⟩
  let S := CommAlgCat.of C.pi0Ring.ring C.pi0Ring.ring
  let g := e.hom.app S (X.obj S).point
  have hg : g.1 ≠ 0 := g.2.ne_zero
  have : Nontrivial C.coalg.obj := by
    by_contra hC
    rw [not_nontrivial_iff_subsingleton] at hC
    refine hg ?_
    generalize g.1 = z
    induction z using TensorProduct.induction_on with
    | zero => rfl
    | tmul s c => rw [Subsingleton.elim c 0, TensorProduct.tmul_zero]
    | add x y hx hy => rw [hx, hy, add_zero]
  exact C.pi0Equiv.symm.nontrivial

/-- Obstruction: a preoriented formal hyperplane over a nonzero `π₀R` is presented by a flat
coalgebra `C` whose `π₀C = π₂(C₂)` is nontrivial. -/
theorem exists_flatCoalgebra_nontrivial {R₀ : R.Pi0Ring} [Nontrivial R₀.ring]
    (F : EInfinityRingSpace.PreorientedFormalHyperplane R₀) :
    ∃ C : R.FlatCoalgebra, C.pi0Ring = R₀ ∧
      Nontrivial (π_ 2 (C.toModule.seq.space 2) (C.toModule.seq.base 2)) :=
  exists_flatCoalgebra_nontrivial_of_isFormalHyperplane F.X.property

theorem exists_infiniteLoopSequence_of_preoriented {R₀ : R.Pi0Ring} [Nontrivial R₀.ring]
    (F : EInfinityRingSpace.PreorientedFormalHyperplane R₀) :
    ∃ Y : InfiniteLoopSequence.{u}, Nontrivial (π_ 2 (Y.space 2) (Y.base 2)) := by
  obtain ⟨C, -, hC⟩ := exists_flatCoalgebra_nontrivial F
  exact ⟨C.toModule.seq, hC⟩

end HT.Witnesses.AlgebraicGeometry.Spectral.FormalGroup.Orientation
