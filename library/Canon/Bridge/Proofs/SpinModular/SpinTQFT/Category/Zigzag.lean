/-
The first zigzag identity of the evaluation and coevaluation spin bordisms.
-/
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Category.Evaluation
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Category.ZigzagPullback
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Category.ZigzagWeight

/-!
# The first zigzag identity

The product cylinder over a spin surface, glued to itself and again to the result, is made of four
cylinders; bending the two middle ends it is the gluing of the coevaluation beside a cylinder and
of a cylinder beside the evaluation, with no correction of the weight.  So the composite of the two
is the composite of the unit isomorphisms.

## Main results

* `BordismB.ExtendedSpinBordism.zigzag`
-/

open scoped Manifold ContDiff
open CategoryTheory MonoidalCategory
open BordismB.ExtendedSpinSurface (SpinIso ofIso homMk_eq_iff)

noncomputable section

namespace BordismB

namespace IsBentProduct

variable {S : ExtendedSpinSurface}
  {q : Manifold.RigidSpinStructure (cylinder S.toExtendedSurface.surface).orientation}

/-- The product cylinder with a bent product structure. -/
def productBordism (hb : IsBentProduct S.spin q) : ExtendedSpinBordism S S :=
  BordismB.ExtendedSpinBordism.mk
    (toExtendedBordismB := ExtendedBordismB.cylinder S.toExtendedSurface.surface
        S.toExtendedSurface.isLagrangian S.toExtendedSurface.isLagrangian)
    (spin := q)
    (restricts_in := hb.1.isSpinRestriction_inCollar)
    (restricts_out := hb.1.isSpinRestriction_outCollar)

theorem toHom_productBordism (hb : IsBentProduct S.spin q) : hb.productBordism.toHom = 𝟙 S :=
  ExtendedSpinBordism.IsCylinder.toHom_eq_id
    (ExtendedSpinBordism.isCylinder_iff.2
      ⟨q, hb.1.isSpinRestriction_inCollar, hb.1.isSpinRestriction_outCollar, hb.1, rfl⟩)

end IsBentProduct

namespace ExtendedSpinBordism

variable {S : ExtendedSpinSurface}
  {q : Manifold.RigidSpinStructure (cylinder S.toExtendedSurface.surface).orientation}

/-- A bordism of identity class has weight zero. -/
theorem weight_eq_zero_of_toHom_eq {W P : ExtendedSpinBordism S S} (h : W.toHom = P.toHom)
    (hP : P.toExtendedBordismB.weight = 0) : W.toExtendedBordismB.weight = 0 :=
  (homMk_eq_iff.1 h).1.trans hP

/-- **The first zigzag identity.** -/
theorem zigzag (hb : IsBentProduct S.spin q) :
    ((coevaluation hb).toHom ▷ S) ≫ (α_ S S.reverse S).hom ≫ (S ◁ (evaluation hb).toHom) =
      (λ_ S).hom ≫ (ρ_ S).inv := by
  let M := S.toExtendedSurface.surface
  let C := cylinder M
  let P := hb.productBordism
  obtain ⟨j₁, j₂, h⟩ := exists_isGluing_self_cylinder C
  obtain ⟨n₁, q₁, a₀, a₁, hX₁⟩ := exists_isGluing_of P P C h
  let X₁ : ExtendedSpinBordism S S := ⟨⟨C, n₁⟩, q₁, a₀, a₁⟩
  obtain ⟨n₂, q₂, c₀, c₁, hX₂⟩ := exists_isGluing_of X₁ X₁ C h
  let X₂ : ExtendedSpinBordism S S := ⟨⟨C, n₂⟩, q₂, c₀, c₁⟩
  have e₁ : X₁.toHom = 𝟙 S := by
    rw [hX₁.toHom_eq, hb.toHom_productBordism, Category.comp_id]
  have e₂ : X₂.toHom = 𝟙 S := by
    rw [hX₂.toHom_eq, e₁, Category.comp_id]
  have hn₂ : n₂ = 0 := weight_eq_zero_of_toHom_eq (e₂.trans hb.toHom_productBordism.symm) rfl
  obtain ⟨r, hr, hP₁, hP₂, hP₃, hP₄⟩ :=
    h.exists_zigzag_marks hb hX₁.2.1 hX₁.2.2 hX₂.2.1 hX₂.2.2
  have hid : C.orientation.Preserves C.orientation id := Manifold.Orientation.Preserves.id _
  let X₃ : ExtendedSpinBordism S S :=
    ⟨⟨C, 0⟩, r,
      c₀.of_isPullback hid contMDiff_id (cylinder M).isLocalDiffeomorph_inCollar.contMDiff
        ⟨1, one_pos, fun _ _ => rfl⟩ hr fun p _ hp => Or.inl ⟨p, hp⟩,
      c₁.of_isPullback hid contMDiff_id C.isLocalDiffeomorph_outCollar.contMDiff
        ⟨1, one_pos, fun _ _ => rfl⟩ hr fun p _ hp => Or.inr ⟨p, hp⟩⟩
  have e₃ : X₃.toHom = 𝟙 S :=
    (toHom_congr X₂ X₃ (Diffeomorph.refl _ _ _) hid ⟨1, one_pos, fun _ _ => rfl⟩
      ⟨1, one_pos, fun _ _ => rfl⟩ hn₂ hr).symm.trans e₂
  let X := (X₃.relabelIn (SpinIso.emptySum S)).relabelOut (SpinIso.sumEmpty S).symm
  have eX : X.toHom = (λ_ S).hom ≫ (ρ_ S).inv := by
    rw [toHom_relabelOut, toHom_relabelIn, e₃, Category.comp_id]
    rfl
  -- the two halves
  obtain ⟨qA, hA₀, hA₁, hAl, hAr, eA⟩ := exists_sum (coevaluation hb) P
  obtain ⟨qB, hB₀, hB₁, hBl, hBr, eB⟩ := exists_sum P (evaluation hb)
  let A₀ : ExtendedSpinBordism (ExtendedSpinSurface.empty.disjointUnion S)
      ((S.disjointUnion S.reverse).disjointUnion S) :=
    ⟨(coevaluation hb).toExtendedBordismB.sum P.toExtendedBordismB, qA, hA₀, hA₁⟩
  let A := A₀.relabelOut (SpinIso.sumAssoc S S.reverse S)
  let B : ExtendedSpinBordism (S.disjointUnion (S.reverse.disjointUnion S))
      (S.disjointUnion ExtendedSpinSurface.empty) :=
    ⟨P.toExtendedBordismB.sum (evaluation hb).toExtendedBordismB, qB, hB₀, hB₁⟩
  have eA' : A.toHom = ((coevaluation hb).toHom ▷ S) ≫ (α_ S S.reverse S).hom := by
    rw [toHom_relabelOut, eA, hb.toHom_productBordism, tensorHom_id]
    rfl
  have eB' : B.toHom = S ◁ (evaluation hb).toHom := by
    rw [eB, hb.toHom_productBordism, id_tensorHom]
  suffices hG : A.IsGluing B X (Sum.elim (j₂ ∘ j₁) (j₁ ∘ j₁)) (Sum.elim (j₂ ∘ j₂) (j₁ ∘ j₂)) by
    rw [← eX, hG.toHom_eq, eA', eB', Category.assoc]
  have hz : BordismB.IsGluing A.toExtendedBordismB.toBordismB B.toExtendedBordismB.toBordismB
      X.toExtendedBordismB.toBordismB (Sum.elim (j₂ ∘ j₁) (j₁ ∘ j₁))
      (Sum.elim (j₂ ∘ j₂) (j₁ ∘ j₂)) := h.zigzag h h
  refine ⟨⟨hz, ?_⟩, ?_, ?_⟩
  · obtain ⟨β, hβ, hL⟩ :=
      (S.disjointUnion (S.reverse.disjointUnion S)).toExtendedSurface.isLagrangian
    refine ⟨β, hβ, ?_⟩
    exact (congrArg (fun k : ℤ => 0 + 0 + (0 + 0) - k)
      (maslovIndexB_zigzag S.toExtendedSurface β hL.1)).symm
  · exact h.isPullback_zigzag_left hAl hAr hP₁ hP₂
  · exact h.isPullback_zigzag_right hBl hBr hP₃ hP₄

end ExtendedSpinBordism

end BordismB

end
