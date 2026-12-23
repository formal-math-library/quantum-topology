import Canon.AlgebraicGeometry.Spectral.FormalGroup.PTorsion

universe u

open CategoryTheory TensorProduct
open scoped Topology

namespace HT.Witnesses.AlgebraicGeometry.Spectral.FormalGroup.PTorsion

open EInfinityRingSpace ComplementaryLemmas.ModuleFunctor

variable {P : Operad.EInfinityPair.{u}} {R : EInfinityRingSpace P} {R₀ : R.Pi0Ring}

/-- Obstruction: a formal group over a nontrivial `π₀R` is presented by a flat coalgebra `C`
whose underlying `R`-module has nontrivial `π₀C = π₂(C₂)`. The identity `0 ∈ Ĝ(π₀R)` is a
grouplike element of `π₀R ⊗ π₀C` with counit `1 ≠ 0`, so `π₀C ≠ 0`. -/
theorem nontrivial_pi_two_of_isFormalGroup
    {G : Under (openComponents R) ⥤ SimplicialObject AddCommGrpCat.{u}}
    (hG : IsFormalGroup R₀ G) [Nontrivial R₀.ring] :
    ∃ C : R.FlatCoalgebra, C.pi0Ring = R₀ ∧
      Nontrivial (π_ 2 (C.toModule.seq.space 2) (C.toModule.seq.base 2)) := by
  obtain ⟨C, hC, -, ⟨e⟩⟩ := hG.isFormalHyperplane
  refine ⟨C, hC, ?_⟩
  subst hC
  let := C.coalg.property.2
  let S := CommAlgCat.of C.pi0Ring.ring C.pi0Ring.ring
  let g : GroupLike S (S ⊗[C.pi0Ring.ring] C.coalg.obj) :=
    e.hom.app S (0 : (discrete C.pi0Ring G).obj S)
  have hne : g.val ≠ 0 := g.isGroupLikeElem_val.ne_zero
  have hC : Nontrivial C.coalg.obj := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    refine hne ?_
    induction g.val using TensorProduct.induction_on with
    | zero => rfl
    | tmul s c => rw [Subsingleton.elim c 0, tmul_zero]
    | add a b ha hb => rw [ha, hb, add_zero]
  exact C.pi0Equiv.symm.nontrivial

end HT.Witnesses.AlgebraicGeometry.Spectral.FormalGroup.PTorsion
