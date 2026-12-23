/-
The units of pants at the head satisfy the triangle, and agree on a new cup.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.TriangleReading
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.PentagonHead
import Canon.Lemmas.BordismPresentation.Presentation.ModularObject.RibbonLaws

/-!
# The triangle of pants at the head

The triangle between paths of a cup and pants, read along the cells from the layers to the heads,
is the triangle at the head in front of every nested product and hence in front of every slots.
With the pentagon it gives the agreement of the two units on a new cup.

## Main results

* `Push.headTriangle_nest`, `Push.headTriangle_slots`, `Push.unitsAgree_of_isRibbon`.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open Canon (BicatSquare)
open Canon.SymmetricMonoidalBicategoryData (nest Layer Layers tensorObj tensorHom tensorHom₂
  tensorIso tensorId compTensorLeft)
open Canon.SymmetricMonoidalComputad (Word LayerReading)

noncomputable section

namespace BordismPresentation.Push

section Abstract

variable {B : Type u₁} [Bicategory.{w, v} B] {a b c d : B} {p₂ P₂ : a ⟶ b} {p₁ P₁ j₀ J₀ : b ⟶ c}
  {p₀ P₀ : c ⟶ d}

/-- A unit cell of the first two of three 1-cells, changed along isomorphisms. -/
theorem conjugate_unit {q Q : a ⟶ b} {r R : b ⟶ a} {o O : a ⟶ d} (i : q ≅ Q) (j : r ≅ R)
    (k : o ≅ O) (U : Q ≫ R ≅ 𝟙 a) :
    𝟙 (q ≫ r ≫ o ≫ 𝟙 d) ⊗≫ (twoCells i j ≪≫ U).hom ▷ (o ≫ 𝟙 d) ⊗≫ 𝟙 (o ≫ 𝟙 d) =
      (threeCells i j k).hom ≫ ((α_ _ _ _).inv ≫ U.hom ▷ O ≫ (λ_ O).hom) ≫
        k.inv ≫ (ρ_ o).inv := by
  simp only [threeCells, twoCells, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  symm
  calc _ = 𝟙 _ ⊗≫ q ◁ j.hom ▷ o ⊗≫ ((q ≫ R) ◁ k.hom ≫ (i.hom ▷ R) ▷ O) ⊗≫ U.hom ▷ O ⊗≫
        k.inv ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ (q ◁ j.hom ≫ i.hom ▷ R) ▷ o ⊗≫ ((Q ≫ R) ◁ k.hom ≫ U.hom ▷ O) ⊗≫
        k.inv ⊗≫ 𝟙 _ := by
      rw [whisker_exchange (i.hom ▷ R) k.hom]; bicategory
    _ = 𝟙 _ ⊗≫ (q ◁ j.hom ≫ i.hom ▷ R) ▷ o ⊗≫ U.hom ▷ o ⊗≫ (k.hom ≫ k.inv) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange U.hom k.hom]; bicategory
    _ = _ := by rw [Iso.hom_inv_id, whisker_exchange i.hom j.hom]; bicategory

/-- A triangle of cells between layers is a triangle of cells between what they are changed
into. -/
theorem triangle_transfer {a b d : B} {p₂ P₂ : a ⟶ b} {p₁ P₁ q Q : b ⟶ a} {p₀ P₀ : a ⟶ d}
    (k : p₂ ≅ P₂) (i₁ : p₁ ≅ P₁) (j : q ≅ Q) (i₀ : p₀ ≅ P₀) (A : Q ≫ P₀ ≅ P₁ ≫ P₀)
    (UB : P₂ ≫ Q ≅ 𝟙 a) (RU : P₂ ≫ P₁ ≅ 𝟙 a)
    (h : 𝟙 (p₂ ≫ p₁ ≫ p₀ ≫ 𝟙 d) ⊗≫
        p₂ ◁ (twoCells i₁ i₀ ≪≫ A.symm ≪≫ (twoCells j i₀).symm).hom ⊗≫
        (twoCells k j ≪≫ UB).hom ▷ (p₀ ≫ 𝟙 d) ⊗≫ 𝟙 (p₀ ≫ 𝟙 d) =
      𝟙 (p₂ ≫ p₁ ≫ p₀ ≫ 𝟙 d) ⊗≫
        (twoCells k i₁ ≪≫ RU).hom ▷ (p₀ ≫ 𝟙 d) ⊗≫ 𝟙 (p₀ ≫ 𝟙 d)) :
    P₂ ◁ A.hom ≫ (α_ _ _ _).inv ≫ RU.hom ▷ P₀ = (α_ _ _ _).inv ≫ UB.hom ▷ P₀ := by
  have e : (threeCells k i₁ i₀).hom ≫ P₂ ◁ A.inv ≫ ((α_ _ _ _).inv ≫ UB.hom ▷ P₀ ≫
        (λ_ P₀).hom) ≫ i₀.inv ≫ (ρ_ p₀).inv =
      (threeCells k i₁ i₀).hom ≫ ((α_ _ _ _).inv ≫ RU.hom ▷ P₀ ≫ (λ_ P₀).hom) ≫
        i₀.inv ≫ (ρ_ p₀).inv := by
    calc _ = ((threeCells k i₁ i₀).hom ≫ P₂ ◁ A.symm.hom ≫ (threeCells k j i₀).inv) ≫
          (threeCells k j i₀).hom ≫ ((α_ _ _ _).inv ≫ UB.hom ▷ P₀ ≫ (λ_ P₀).hom) ≫
            i₀.inv ≫ (ρ_ p₀).inv := by
          simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.symm_hom]
      _ = _ := by
          rw [← conjugate_last, ← conjugate_unit]
          generalize (twoCells i₁ i₀ ≪≫ A.symm ≪≫ (twoCells j i₀).symm).hom = T₁,
            (twoCells k j ≪≫ UB).hom = T₂ at h ⊢
          calc _ = _ := by bicategory
            _ = _ := h
            _ = _ := conjugate_unit k i₁ i₀ RU
  simp only [Category.assoc, cancel_epi] at e
  simp only [← Category.assoc, cancel_mono] at e
  rw [← cancel_epi (P₂ ◁ A.inv), whiskerLeft_inv_hom_assoc]
  simpa only [Category.assoc] using e.symm

end Abstract

attribute [local instance] Canon.Bridge.symMon

variable {N : SymMonBicat.{w, v, u₁}} (D : ModularObjectData N)

/-- The triangle at the head, in front of a nested product. -/
theorem headTriangle_nest (h : D.RigidityLaw)
    (ht : Pseudomonoid.TriangleLaw N.monoidal.twoUnitors D.mul D.unit D.assoc D.leftUnit
      D.rightUnit) (L : List PUnit.{u + 1}) :
    Forest.HeadTriangle D.assoc D.leftUnit D.rightUnit (nest (letterValue D) L) := by
  have key := triangle_paths h ht L
  have hA : assocHead D L =
      twoCells (pantsLayerIso D (letter :: L)) (pantsLayerIso D L) ≪≫
        (Forest.pantsAssoc D.assoc (nest (letterValue D) L)).symm ≪≫
        (twoCells (tensorIso (Iso.refl (𝟙 D.obj)) (pantsLayerIso D L))
          (pantsLayerIso D L)).symm := by
    simp only [assocHead, twoLayers, twoCells]
    congr 2
    refine Iso.ext ?_
    simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, whiskerLeftIso_hom,
      whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, Category.assoc]
    rw [Bicategory.whiskerLeft_comp]
    exact (whisker_exchange_assoc _ _ _).symm
  have hR : rightUnitHead D (letter :: L) =
      twoCells (tensorIso (Iso.refl (𝟙 D.obj)) (cupLayerIso D (letter :: L)))
        (pantsLayerIso D (letter :: L)) ≪≫
        Forest.pantsRightUnit D.rightUnit (nest (letterValue D) (letter :: L)) := by
    simp only [rightUnitHead, twoCells, Iso.trans_assoc]
  have hL : circle.liftCell (leftUnitHead D L).hom =
      (twoCells (tensorIso (Iso.refl (𝟙 D.obj)) (cupLayerIso D (letter :: L)))
        (tensorIso (Iso.refl (𝟙 D.obj)) (pantsLayerIso D L)) ≪≫
        Forest.unitBehind D.leftUnit (nest (letterValue D) L)).hom := by
    have k := lift_twoCells D.obj (cupLayerIso D (letter :: L)) (pantsLayerIso D L)
    refine (Word.liftIso_hom circle (leftUnitHead D L)).symm.trans (congrArg Iso.hom ?_)
    change _ ≪≫ tensorIso (Iso.refl (𝟙 D.obj))
        (twoCells (cupLayerIso D (letter :: L)) (pantsLayerIso D L) ≪≫
          Forest.pantsLeftUnit D.leftUnit (nest (letterValue D) L)) ≪≫ _ = _
    rw [← tensorIso_id_trans, Iso.trans_assoc (tensorIso _ _)]
    refine (Iso.trans_assoc _ _ _).symm.trans ?_
    refine (congrArg (fun e => e ≪≫ _) k).trans ?_
    exact Iso.trans_assoc _ _ _
  rw [hA, hR, hL] at key
  dsimp only [pathValue, Layers.eval, Layer.eval] at key
  exact triangle_transfer (tensorIso (Iso.refl (𝟙 D.obj)) (cupLayerIso D (letter :: L)))
    (pantsLayerIso D (letter :: L)) (tensorIso (Iso.refl (𝟙 D.obj)) (pantsLayerIso D L))
    (pantsLayerIso D L) (Forest.pantsAssoc D.assoc (nest (letterValue D) L))
    (Forest.unitBehind D.leftUnit (nest (letterValue D) L))
    (Forest.pantsRightUnit D.rightUnit (nest (letterValue D) (letter :: L))) (by
      simp only [letterValue, letter] at key ⊢
      generalize (twoCells (pantsLayerIso D (PUnit.unit :: L)) (pantsLayerIso D L) ≪≫ _) = T₁,
        (twoCells (tensorIso (Iso.refl (𝟙 D.obj)) (cupLayerIso D (PUnit.unit :: L)))
          (tensorIso (Iso.refl (𝟙 D.obj)) (pantsLayerIso D L)) ≪≫ _) = T₂,
        (twoCells (tensorIso (Iso.refl (𝟙 D.obj)) (cupLayerIso D (PUnit.unit :: L)))
          (pantsLayerIso D (PUnit.unit :: L)) ≪≫ _) = T₃ at key ⊢
      calc _ = _ := by bicategory
        _ = _ := key
        _ = _ := by bicategory)

/-- The triangle at the head, in front of the slots of colours. -/
theorem headTriangle_slots (h : D.RigidityLaw)
    (ht : Pseudomonoid.TriangleLaw N.monoidal.twoUnitors D.mul D.unit D.assoc D.leftUnit
      D.rightUnit) (q : ℕ) :
    Forest.HeadTriangle D.assoc D.leftUnit D.rightUnit (Forest.slots D.obj q) := by
  have e : ∀ q : ℕ, Forest.slots D.obj q =
      nest (letterValue.{w, v, u₁, 0} D) (List.replicate q letter) := fun q => by
    induction q with
    | zero => rfl
    | succ q ih => simp only [Forest.slots, List.replicate_succ, ih]
  rw [e]
  exact headTriangle_nest D h ht _

/-- For ribbon data the two units agree on a new cup. -/
theorem unitsAgree_of_isRibbon (hD : D.IsRibbon) :
    Forest.UnitsAgree D.leftUnit D.rightUnit :=
  Forest.unitsAgree_of_laws
      (fun q => headPentagon_slots D (rigidityLaw_of_isRibbon hD) (pentagonLaw_of_isRibbon hD) q)
    (fun q => headTriangle_slots D (rigidityLaw_of_isRibbon hD) (triangleLaw_of_isRibbon hD) q)

end BordismPresentation.Push
