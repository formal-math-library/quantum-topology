/-
The duals of the category of spin surfaces.
-/
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Category.CylinderInverse
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Category.Zigzag
import Canon.Lemmas.CategoryTheory.ZigzagDual

/-!
# Duals of spin surfaces

The opposite spin surface is a right dual: the second zigzag is an idempotent, by the first one,
and it is the morphism of a spin bordism on a cylinder, so it has a right inverse and is the
identity.

## Main results

* `BordismB.ExtendedSpinSurface.exists_exactPairing_reverse`
-/

open scoped Manifold ContDiff Topology
open Module Set Function CategoryTheory MonoidalCategory
open BordismB.ExtendedSpinSurface (SpinIso ofIso homMk homMk_eq_iff)

noncomputable section

namespace BordismB

namespace ExtendedSpinBordism

variable {S : ExtendedSpinSurface}
  {q : Manifold.RigidSpinStructure (cylinder S.toExtendedSurface.surface).orientation}

/-- A spin bordism on a cylinder whose morphism is idempotent gives the identity. -/
theorem toHom_eq_id_of_idempotent (W : ExtendedSpinBordism S S)
    (hW : W.toExtendedBordismB.toBordismB.Equiv (cylinder S.toExtendedSurface.surface))
    (h : W.toHom ≫ W.toHom = W.toHom) : W.toHom = 𝟙 S := by
  obtain ⟨A, P, -, hP, he⟩ := W.exists_comp_isEquivalent_isCylinder hW
  have hA : W.toHom ≫ A.toHom = 𝟙 S :=
    ((ExtendedSpinSurface.homMk_comp_homMk _ _).trans (homMk_eq_iff.2 he)).trans hP.toHom_eq_id
  calc W.toHom = (W.toHom ≫ W.toHom) ≫ A.toHom := by
        rw [Category.assoc, hA, Category.comp_id]
    _ = 𝟙 S := by rw [h, hA]

/-- **The other zigzag is the identity.** -/
theorem zigzagEnd_eq_id (hb : IsBentProduct S.spin q) :
    zigzagEnd (coevaluation hb).toHom (evaluation hb).toHom = 𝟙 S.reverse := by
  obtain ⟨q', hq'⟩ := exists_isBentProduct S.reverse.spin
  let Q := hq'.productBordism
  obtain ⟨qA, hA₀, hA₁, -, -, eA⟩ := exists_sum Q (coevaluation hb)
  obtain ⟨qB, hB₀, hB₁, -, -, eB⟩ := exists_sum (evaluation hb) Q
  let A₀ : ExtendedSpinBordism (S.reverse.disjointUnion ExtendedSpinSurface.empty)
      (S.reverse.disjointUnion (S.disjointUnion S.reverse)) :=
    ⟨Q.toExtendedBordismB.sum (coevaluation hb).toExtendedBordismB, qA, hA₀, hA₁⟩
  let A := A₀.relabelOut (SpinIso.sumAssoc S.reverse S S.reverse).symm
  let B : ExtendedSpinBordism ((S.reverse.disjointUnion S).disjointUnion S.reverse)
      (ExtendedSpinSurface.empty.disjointUnion S.reverse) :=
    ⟨(evaluation hb).toExtendedBordismB.sum Q.toExtendedBordismB, qB, hB₀, hB₁⟩
  obtain ⟨j₁, j₂, h⟩ := exists_isGluing_zigzag_mate_cylinder S.toExtendedSurface.surface
  obtain ⟨n, r, h₀, h₁, hX⟩ := exists_isGluing_of A B _ h
  let X : ExtendedSpinBordism (S.reverse.disjointUnion ExtendedSpinSurface.empty)
      (ExtendedSpinSurface.empty.disjointUnion S.reverse) := ⟨⟨_, n⟩, r, h₀, h₁⟩
  let Z := (X.relabelIn (SpinIso.sumEmpty S.reverse).symm).relabelOut (SpinIso.emptySum S.reverse)
  have eA' : A.toHom = (S.reverse ◁ (coevaluation hb).toHom) ≫ (α_ S.reverse S S.reverse).inv := by
    rw [toHom_relabelOut, eA, hq'.toHom_productBordism, id_tensorHom]
    rfl
  have eB' : B.toHom = (evaluation hb).toHom ▷ S.reverse := by
    rw [eB, hq'.toHom_productBordism, tensorHom_id]
  have eZ : Z.toHom = zigzagEnd (coevaluation hb).toHom (evaluation hb).toHom := by
    rw [toHom_relabelOut, toHom_relabelIn, show X.toHom = _ from hX.toHom_eq, eA', eB', zigzagEnd]
    simp only [Category.assoc]
    rfl
  rw [← eZ]
  refine toHom_eq_id_of_idempotent Z ⟨Diffeomorph.refl _ _ _, Manifold.Orientation.Preserves.id _,
    ⟨1, one_pos, fun p _ => ?_⟩, ⟨1, one_pos, fun p _ => ?_⟩⟩ ?_
  · rfl
  · rfl
  · rw [eZ]
    exact zigzagEnd_comp_self (zigzag hb)

/-- **The second zigzag identity.** -/
theorem zigzag_mate (hb : IsBentProduct S.spin q) :
    (S.reverse ◁ (coevaluation hb).toHom) ≫ (α_ S.reverse S S.reverse).inv ≫
        ((evaluation hb).toHom ▷ S.reverse) =
      (ρ_ S.reverse).hom ≫ (λ_ S.reverse).inv := by
  have h := zigzagEnd_eq_id hb
  rw [zigzagEnd, Iso.inv_comp_eq, Category.comp_id] at h
  rw [← h]
  simp

/-- The pairing of a spin surface with the opposite one by a bent product cylinder. -/
@[instance_reducible]
def exactPairing (hb : IsBentProduct S.spin q) : ExactPairing S S.reverse where
  coevaluation' := (coevaluation hb).toHom
  evaluation' := (evaluation hb).toHom
  coevaluation_evaluation' := zigzag_mate hb
  evaluation_coevaluation' := zigzag hb

end ExtendedSpinBordism

/-- **The opposite spin surface is a right dual**, by the bent product cylinders. -/
theorem ExtendedSpinSurface.exists_exactPairing_reverse (S : ExtendedSpinSurface) :
    ∃ (q : Manifold.RigidSpinStructure (cylinder S.toExtendedSurface.surface).orientation)
      (h : IsBentProduct S.spin q) (P : ExactPairing S S.reverse),
      P.coevaluation' = homMk (ExtendedSpinBordism.coevaluation h).toLinked ∧
        P.evaluation' = (ExtendedSpinBordism.evaluation h).toHom := by
  obtain ⟨q, hq⟩ := exists_isBentProduct S.spin
  exact ⟨q, hq, ExtendedSpinBordism.exactPairing hq, rfl, rfl⟩

end BordismB

end
