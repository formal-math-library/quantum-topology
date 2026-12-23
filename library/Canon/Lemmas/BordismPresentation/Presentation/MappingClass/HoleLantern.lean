/-
The lantern of a product with a torus, seen through its holes.
-/
import Canon.Lemmas.BordismPresentation.Presentation.ModularObject.BubbleAssoc
import Canon.Lemmas.BordismPresentation.Presentation.MappingClass.Hole
import Canon.Lemmas.BordismPresentation.Presentation.MappingClass.SkipTorus

/-!
# The lantern between two holes

The isomorphisms which slide the torus round the pants carry both holes, so the twist of the
skipped pair disappears between the holes with the anomaly, and the twist of the last pair
becomes the twist of the second input.  The lantern then evaluates the product of the left tube,
the inverse right tube and the inverse segment twist between the holes.

## Main results

* `BordismPresentation.MappingClass.holeAfter_skipTwist_inv`: the skipped pair disappears.
* `BordismPresentation.MappingClass.holeAfter_lastTwist_inv`: the last pair becomes a loop.
* `BordismPresentation.MappingClass.holeAfter_tubes`: the evaluation.
-/

universe w v u₁

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

noncomputable section

namespace BordismPresentation.MappingClass

open Planar

variable {N : SymMonBicat.{w, v, u₁}} {D : ModularObjectData N}

/-- The inverse cell of a carried automorphism. -/
theorem carryHom_inv {B : Type*} [Bicategory B] {a b : B} {f g : a ⟶ b} (i : f ≅ g) (x : Aut f) :
    (carryHom i x).inv = i.inv ≫ x.inv ≫ i.hom := by
  show (i.inv ≫ x.inv) ≫ i.hom = _
  rw [Category.assoc]

/-- The right tube's inverse disappears between the holes. -/
theorem epsilonDagger_rightTube_inv_epsilon (h : D.IsAnomalyFree) :
    D.epsilonDagger ≫ (rightTube D).inv ≫ D.epsilon = 𝟙 (𝟙 D.obj) := by
  have hi : (rightTube D).inv =
      D.comul ◁ inLoop (pairLoop N.monoidal.toTensorAssociator (𝟙 _) D.twist.inv) D.mul := by
    show D.comul ◁ (((λ_ D.mul).inv ≫
      (ModularObjectData.factorLoop (𝟙 _) D.twist.inv) ▷ D.mul) ≫ (λ_ D.mul).hom) = _
    simp only [inLoop, Category.assoc]
    rfl
  rw [hi, ← bubble_eq_inLoop, bubble_twistInv_eq_id' D h]

/-- **The skipped pair disappears between the holes.** -/
theorem holeAfter_skipTwist_inv (hD : D.IsAnomalyFree) :
    holeAfter D D.mul (skipTwist D hD.1.1).inv = 𝟙 D.mul := by
  set h := hD.1.1
  set σ := N.symmetric.braiding.bApp D.obj D.obj
  set T := torus D
  let o := fun t : D.obj ⟶ D.obj => outerTorus (β := N.symmetric.braiding) D.mul D.braid t
  let ι := iotaR h ≪≫ o T ≪≫ whiskerLeftIso σ (iotaL h).symm
  let K : D.mul ⟶ σ ≫ D.mul :=
    (λ_ D.mul).inv ≫ (N.monoidal.tensorIdIso D.obj D.obj).inv ▷ D.mul ≫ (o (𝟙 D.obj)).hom ≫
      σ ◁ ((N.monoidal.tensorIdIso D.obj D.obj).hom ▷ D.mul ≫ (λ_ D.mul).hom)
  let K' : σ ≫ D.mul ⟶ D.mul :=
    σ ◁ ((λ_ D.mul).inv ≫ (N.monoidal.tensorIdIso D.obj D.obj).inv ▷ D.mul) ≫
      (o (𝟙 D.obj)).inv ≫ (N.monoidal.tensorIdIso D.obj D.obj).hom ▷ D.mul ≫ (λ_ D.mul).hom
  have hskip : (skipTwist D h).inv = ι.hom ≫ σ ◁ D.mul ◁ (rightTube D).inv ≫ ι.inv := by
    have hx : (skipTwist D h)⁻¹ = carryHom (iotaR h ≪≫ o T).symm
        (beforeHom σ _ (carryHom (iotaL h) (beforeHom D.mul T (rightTube D)⁻¹))) := by
      rw [← skipHom_rightTube h, ← map_inv]
      rfl
    rw [← aut_inv_hom (skipTwist D h), hx]
    simp only [carryHom_hom, beforeHom_hom, aut_inv_hom, ι, Iso.trans_hom, Iso.trans_inv,
      Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerLeft_comp,
      Category.assoc]
  have hA : (ρ_ D.mul).inv ≫ D.mul ◁ D.epsilonDagger ≫ ι.hom =
      K ≫ σ ◁ ((ρ_ D.mul).inv ≫ D.mul ◁ D.epsilonDagger) := by
    have hL : tensorMap₂ N.monoidal.tensor D.epsilonDagger (𝟙 (𝟙 D.obj)) ▷ D.mul ≫
        (iotaL h).inv = (N.monoidal.tensorIdIso D.obj D.obj).hom ▷ D.mul ≫ (λ_ D.mul).hom ≫
          (ρ_ D.mul).inv ≫ D.mul ◁ D.epsilonDagger := by
      rw [Iso.comp_inv_eq]
      simp only [Category.assoc]
      rw [epsilonDagger_iotaL h]
      simp
    simp only [ι, K, Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom, Category.assoc]
    rw [reassoc_of% epsilonDagger_iotaR h, comp_whiskerRight, Category.assoc,
      reassoc_of% outerTorus_natural (β := N.symmetric.braiding) D.mul D.braid D.epsilonDagger,
      ← whiskerLeft_comp, ← whiskerLeft_comp, hL]
    simp [o, σ]
  have hB : ι.inv ≫ D.mul ◁ D.epsilon ≫ (ρ_ D.mul).hom =
      σ ◁ (D.mul ◁ D.epsilon ≫ (ρ_ D.mul).hom) ≫ K' := by
    have hR : (iotaR h).inv ≫ D.mul ◁ D.epsilon ≫ (ρ_ D.mul).hom =
        (tensorMap₂ N.monoidal.tensor (𝟙 (𝟙 D.obj)) D.epsilon ≫
          (N.monoidal.tensorIdIso D.obj D.obj).hom) ▷ D.mul ≫ (λ_ D.mul).hom := by
      rw [Iso.inv_comp_eq, iotaR_epsilon h]
    have hL : (iotaL h).hom ≫ tensorMap₂ N.monoidal.tensor D.epsilon (𝟙 (𝟙 D.obj)) ▷ D.mul =
        D.mul ◁ D.epsilon ≫ (ρ_ D.mul).hom ≫ (λ_ D.mul).inv ≫
          (N.monoidal.tensorIdIso D.obj D.obj).inv ▷ D.mul := by
      rw [← reassoc_of% iotaL_epsilon h]
      simp
    have ho : (o T).inv ≫ tensorMap₂ N.monoidal.tensor (𝟙 (𝟙 D.obj)) D.epsilon ▷ D.mul =
        σ ◁ tensorMap₂ N.monoidal.tensor D.epsilon (𝟙 (𝟙 D.obj)) ▷ D.mul ≫
          (o (𝟙 D.obj)).inv := by
      rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
      exact outerTorus_natural (β := N.symmetric.braiding) D.mul D.braid D.epsilon
    simp only [ι, K', Iso.trans_inv, whiskerLeftIso_inv, Iso.symm_inv, Category.assoc]
    rw [hR, comp_whiskerRight, Category.assoc, reassoc_of% ho, ← whiskerLeft_comp_assoc, hL]
    simp only [whiskerLeft_comp, Category.assoc]
  have hK : K ≫ K' = 𝟙 D.mul := by simp [K, K']
  simp only [holeAfter, hskip, Category.assoc]
  rw [hB, reassoc_of% hA, ← whiskerLeft_comp_assoc, ← whiskerLeft_comp_assoc]
  have hd : D.mul ◁ D.epsilonDagger ≫ D.mul ◁ (rightTube D).inv ≫
      D.mul ◁ D.epsilon ≫ (ρ_ D.mul).hom = (ρ_ D.mul).hom := by
    rw [← whiskerLeft_comp_assoc, ← whiskerLeft_comp_assoc, Category.assoc,
      epsilonDagger_rightTube_inv_epsilon hD, whiskerLeft_id, Category.id_comp]
  simp only [Category.assoc]
  rw [hd, Iso.inv_hom_id, whiskerLeft_id, Category.id_comp, hK]

/-- Between the holes a twist after the torus at the second input becomes a loop on it. -/
theorem holeAfter_lastTwist_inv (hD : D.IsAnomalyFree) (x : D.mul ≫ torus D ⟶ D.mul ≫ torus D) :
    holeAfter D D.mul (x ≫ (lastTwist D hD.1.1).inv) =
      holeAfter D D.mul x ≫
        inLoop (pairLoop N.monoidal.toTensorAssociator (𝟙 _) D.twist.inv) D.mul := by
  set h := hD.1.1
  have hl : (lastTwist D h).inv = (iotaR h).hom ≫
      tensorMap₂ N.monoidal.tensor (𝟙 (𝟙 D.obj)) (outLoop (torus D) D.twist.inv) ▷ D.mul ≫
        (iotaR h).inv := by
    rw [lastTwist_eq, carryHom_inv]
    have ht : (targetHom (torus D) D.twist).inv = outLoop (torus D) D.twist.inv :=
      carryHom_inv _ _
    show (iotaR h).hom ≫
      tensorMap₂ N.monoidal.tensor (𝟙 (𝟙 D.obj)) (targetHom (torus D) D.twist).inv ▷ D.mul ≫
        (iotaR h).inv = _
    rw [ht]
  have hε : outLoop (torus D) D.twist.inv ≫ D.epsilon = D.epsilon ≫ D.twist.inv := by
    rw [outLoop_natural, outLoop_one, inLoop_one]
  have hR : (iotaR h).inv ≫ D.mul ◁ D.epsilon ≫ (ρ_ D.mul).hom =
      (tensorMap₂ N.monoidal.tensor (𝟙 (𝟙 D.obj)) D.epsilon ≫
        (N.monoidal.tensorIdIso D.obj D.obj).hom) ▷ D.mul ≫ (λ_ D.mul).hom := by
    rw [Iso.inv_comp_eq, iotaR_epsilon h]
  have hp : tensorMap₂ N.monoidal.tensor (𝟙 (𝟙 D.obj)) (outLoop (torus D) D.twist.inv) ≫
      tensorMap₂ N.monoidal.tensor (𝟙 (𝟙 D.obj)) D.epsilon ≫
        (N.monoidal.tensorIdIso D.obj D.obj).hom =
      tensorMap₂ N.monoidal.tensor (𝟙 (𝟙 D.obj)) D.epsilon ≫
        (N.monoidal.tensorIdIso D.obj D.obj).hom ≫
          pairLoop N.monoidal.toTensorAssociator (𝟙 _) D.twist.inv := by
    rw [← Category.assoc, ← tensorMap₂_comp, hε, tensorMap₂_comp, Category.assoc]
    simp [pairLoop]
  simp only [holeAfter, hl, Category.assoc]
  rw [hR, ← comp_whiskerRight_assoc, hp]
  simp only [comp_whiskerRight, Category.assoc]
  rw [← reassoc_of% iotaR_epsilon h]
  simp [inLoop]

/-- Cells on the tubes of the torus commute with II on the segment before it. -/
theorem commute_beforeHom_insert (l : Aut (𝟙 (N.monoidal.tensorObj D.obj D.obj)))
    (Y : Aut (D.mul ≫ D.comul)) :
    Commute (beforeHom D.mul (torus D) (insertHom D.comul D.mul l))
      (carryHom (α_ D.mul D.comul D.mul) (afterHom (D.mul ≫ D.comul) D.mul Y)) := by
  refine Iso.ext ?_
  simp only [aut_mul_hom, beforeHom_hom, insertHom_hom, carryHom_hom, afterHom_hom]
  generalize l.hom = l'
  generalize Y.hom = Y'
  calc _ = 𝟙 _ ⊗≫ (Y' ▷ (𝟙 _ ≫ D.mul) ≫ (D.mul ≫ D.comul) ◁ l' ▷ D.mul) ⊗≫ 𝟙 _ := by
        bicategory
    _ = _ := by rw [← whisker_exchange]; bicategory

/-- **The lantern between the holes.** -/
theorem holeAfter_tubes (hD : D.IsAnomalyFree)
    (hH : BalancedPseudomonoid.HexagonLaw' N.symmetric.hexagonators D.mul D.assoc D.braid) :
    holeAfter D D.mul (beforeHom D.mul (torus D) (leftTube D) *
        (beforeHom D.mul (torus D) (rightTube D))⁻¹ *
        (carryHom (α_ D.mul D.comul D.mul)
          (afterHom (D.mul ≫ D.comul) D.mul (segmentTwist D hD.1.1)))⁻¹).hom =
      (targetHom D.mul D.twist * sourceHom D.mul (factorAut D D.twist 1) *
        (sourceHom D.mul (factorAut D 1 D.twist))⁻¹).hom := by
  set h := hD.1.1
  have L := tube_lantern D h hH
  set E := beforeHom D.mul (torus D) (leftTube D)
  set d := beforeHom D.mul (torus D) (rightTube D)
  set X := carryHom (α_ D.mul D.comul D.mul)
    (afterHom (D.mul ≫ D.comul) D.mul (segmentTwist D h))
  set O := targetHom (D.mul ≫ torus D) D.twist
  set P := sourceHom (D.mul ≫ torus D) (factorAut D D.twist 1)
  have hed : Commute E d := (commute_leftTube_rightTube D).map _
  have hEX : Commute E X := commute_beforeHom_insert _ _
  have hdX : Commute d X := commute_beforeHom_insert _ _
  have hO : ∀ y : Aut (D.mul ≫ torus D), Commute O y := fun y =>
    Iso.ext (outLoop_natural y.hom _).symm
  have hP : ∀ y : Aut (D.mul ≫ torus D), Commute P y := fun y =>
    Iso.ext (inLoop_natural _ y.hom).symm
  have hW : ∀ y : Aut (D.mul ≫ torus D), Commute (P * O) y := fun y => (hP y).mul_left (hO y)
  have key : E * d⁻¹ * X⁻¹ = (lastTwist D h)⁻¹ * (skipTwist D h)⁻¹ * P * O :=
    calc E * d⁻¹ * X⁻¹ = (d * X)⁻¹ * E := by
          rw [mul_assoc, show d⁻¹ * X⁻¹ = (d * X)⁻¹ by rw [hdX.eq, mul_inv_rev],
            (hed.mul_right hEX).inv_right.eq]
      _ = (P * O)⁻¹ * ((d * X)⁻¹ * E) * (P * O) := by
          rw [mul_assoc, ← (hW ((d * X)⁻¹ * E)).eq, inv_mul_cancel_left]
      _ = (d * X * (P * O))⁻¹ * E * (P * O) := by group
      _ = (O * d * X * P)⁻¹ * E * (P * O) := by
          rw [show O * d * X * P = d * X * (P * O) by
            rw [mul_assoc O, (hO (d * X)).eq, mul_assoc, (hO P).eq]]
      _ = _ := by rw [← L]; group
  have hs : (sourceHom D.mul (factorAut D 1 D.twist)).inv =
      inLoop (pairLoop N.monoidal.toTensorAssociator (𝟙 _) D.twist.inv) D.mul :=
    carryHom_inv _ _
  rw [key]
  simp only [aut_mul_hom, aut_inv_hom]
  rw [show O.hom = outLoop (D.mul ≫ torus D) D.twist.hom from rfl, holeAfter_outLoop,
    show P.hom = inLoop (pairLoop _ D.twist.hom (𝟙 _)) (D.mul ≫ torus D) from rfl,
    holeAfter_inLoop, holeAfter_lastTwist_inv hD, holeAfter_skipTwist_inv hD, Category.id_comp,
    hs]
  simp only [sourceHom_hom]
  rw [show (targetHom D.mul D.twist).hom = outLoop D.mul D.twist.hom from rfl, outLoop_natural,
    Category.assoc, inLoop_natural_assoc]
  rfl

end BordismPresentation.MappingClass
