import Canon.AlgebraicGeometry.Spectral.FormalGroup.HyperplaneExtension

universe u

open CategoryTheory TensorProduct
open scoped Topology

namespace HT.Witnesses.AlgebraicGeometry.Spectral.FormalGroup.HyperplaneExtension

open EInfinityRingSpace

variable {P : Operad.EInfinityPair.{u}} {R : EInfinityRingSpace P} {R₀ : R.Pi0Ring}

/-- Obstruction: an extension `X_A` over a nontrivial `π₀A` is presented by a flat coalgebra `C`
over `A` whose underlying module has nontrivial `π₀C = π₂(C₂)`. The basepoint of `X_A(π₀A)`
is a grouplike element of `π₀A ⊗ π₀C` with counit `1 ≠ 0`, so `π₀C ≠ 0`. -/
theorem nontrivial_pi_two_of_hyperplaneExtension {I : Ideal R₀.ring}
    {X₀ : I.nilpotentAlgebras.FullSubcategory ⥤ Pointed.{u}} {A : EInfinityRingSpace P}
    {A₀ : A.Pi0Ring} {φ : R₀.ring ⟶ A₀.ring} (E : HyperplaneExtension I X₀ A₀ φ)
    [Nontrivial A₀.ring] :
    ∃ C : A.FlatCoalgebra, C.pi0Ring = A₀ ∧
      Nontrivial (π_ 2 (C.toModule.seq.space 2) (C.toModule.seq.base 2)) := by
  obtain ⟨C, hC, -, ⟨e⟩⟩ := E.isPointedFormalHyperplane
  refine ⟨C, hC, ?_⟩
  subst hC
  let := C.coalg.property.2
  let S := CommAlgCat.of C.pi0Ring.ring C.pi0Ring.ring
  let g : GroupLike S (S ⊗[C.pi0Ring.ring] C.coalg.obj) := e.hom.app S (E.obj.obj S).point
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

end HT.Witnesses.AlgebraicGeometry.Spectral.FormalGroup.HyperplaneExtension
