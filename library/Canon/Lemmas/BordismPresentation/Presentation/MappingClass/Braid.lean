/-
Twists of the torus carried through the multiplication.
-/
import Canon.Lemmas.BordismPresentation.Presentation.MappingClass.Frame
import Canon.Lemmas.BordismPresentation.Presentation.MappingClass.Interchange
import Canon.Lemmas.BordismPresentation.Presentation.MappingClass.TubeLantern
import Canon.Lemmas.BordismPresentation.Presentation.MappingClass.Unit
import Canon.Lemmas.BordismPresentation.Presentation.Planar.Comodule
import Canon.Lemmas.BordismPresentation.Presentation.ModularObject.RibbonLaws

/-!
# Twists which slide through the pants

The automorphisms of `T` which `iotaR`, or `iotaL`, carries from `m ≫ T` to the same automorphism
at an input form a subgroup, and they are known by their values on `u ≫ T`.  There the two tubes
are one, so the braid relation of the right tube with the loop gives that of the left tube.

## Main definitions

* `BordismPresentation.MappingClass.carriedRight`, `carriedLeft`: the subgroups.

## Main results

* `eq_of_mem_carriedRight`, `eq_of_mem_carriedLeft`: their elements are known at the unit.
* `rightTube_mem_carriedRight`, `leftTube_mem_carriedLeft`.
* `leftTube_braid`, `rightTube_braid`: each tube braids with what the other braids with.
* `joinTube_braid`, `joinTube_braid'`: the tube joining two tori braids with their loops.
-/

universe w v u₁

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

noncomputable section

namespace BordismPresentation.MappingClass

open Planar

variable {N : SymMonBicat.{w, v, u₁}} (D : ModularObjectData N)

/-- An automorphism of `T` at the second input of a multiplication. -/
def onRight : Aut (torus D) →* Aut (N.monoidal.tensorHom (𝟙 D.obj) (torus D) ≫ D.mul) :=
  (afterHom _ D.mul).comp
    ((tensorAut N.monoidal.toTensorAssociator).comp (MonoidHom.inr (Aut (𝟙 D.obj)) _))

/-- An automorphism of `T` at the first input of a multiplication. -/
def onLeft : Aut (torus D) →* Aut (N.monoidal.tensorHom (torus D) (𝟙 D.obj) ≫ D.mul) :=
  (afterHom _ D.mul).comp
    ((tensorAut N.monoidal.toTensorAssociator).comp (MonoidHom.inl _ (Aut (𝟙 D.obj))))

@[simp]
theorem onRight_hom (x : Aut (torus D)) :
    (onRight D x).hom = tensorMap₂ N.monoidal.tensor (𝟙 (𝟙 D.obj)) x.hom ▷ D.mul :=
  rfl

@[simp]
theorem onLeft_hom (x : Aut (torus D)) :
    (onLeft D x).hom = tensorMap₂ N.monoidal.tensor x.hom (𝟙 (𝟙 D.obj)) ▷ D.mul :=
  rfl

variable {D} (h : D.IsRibbon)

/-- The automorphisms which `iotaR` carries to the second input. -/
def carriedRight : Subgroup (Aut (torus D)) :=
  MonoidHom.eqLocus ((carryHom (iotaR h)).comp (beforeHom D.mul (torus D))) (onRight D)

/-- The automorphisms which `iotaL` carries to the first input. -/
def carriedLeft : Subgroup (Aut (torus D)) :=
  MonoidHom.eqLocus ((carryHom (iotaL h)).comp (beforeHom D.mul (torus D))) (onLeft D)

/-- Membership in `carriedRight`, as an equation of cells. -/
theorem mem_carriedRight {x : Aut (torus D)} :
    x ∈ carriedRight h ↔ D.mul ◁ x.hom ≫ (iotaR h).hom =
      (iotaR h).hom ≫ tensorMap₂ N.monoidal.tensor (𝟙 (𝟙 D.obj)) x.hom ▷ D.mul :=
  ⟨fun e => (Iso.inv_comp_eq _).1 (congrArg Iso.hom e),
    fun e => Iso.ext ((Iso.inv_comp_eq _).2 e)⟩

/-- Membership in `carriedLeft`, as an equation of cells. -/
theorem mem_carriedLeft {x : Aut (torus D)} :
    x ∈ carriedLeft h ↔ D.mul ◁ x.hom ≫ (iotaL h).hom =
      (iotaL h).hom ≫ tensorMap₂ N.monoidal.tensor x.hom (𝟙 (𝟙 D.obj)) ▷ D.mul :=
  ⟨fun e => (Iso.inv_comp_eq _).1 (congrArg Iso.hom e),
    fun e => Iso.ext ((Iso.inv_comp_eq _).2 e)⟩

/-- An automorphism carried to the second input is known at the unit. -/
theorem eq_of_mem_carriedRight {x y : Aut (torus D)} (hx : x ∈ carriedRight h)
    (hy : y ∈ carriedRight h)
    (e : beforeHom D.unit (torus D) x = beforeHom D.unit (torus D) y) : x = y :=
  Iso.ext (eq_of_unit_right (unitIso D) (iotaR h) ((mem_carriedRight h).1 hx)
    ((mem_carriedRight h).1 hy) (congrArg Iso.hom e))

/-- An automorphism carried to the first input is known at the unit. -/
theorem eq_of_mem_carriedLeft {x y : Aut (torus D)} (hx : x ∈ carriedLeft h)
    (hy : y ∈ carriedLeft h)
    (e : beforeHom D.unit (torus D) x = beforeHom D.unit (torus D) y) : x = y :=
  Iso.ext (eq_of_unit_left (unitIso' D) (iotaL h) ((mem_carriedLeft h).1 hx)
    ((mem_carriedLeft h).1 hy) (congrArg Iso.hom e))

/-- The right tube is carried to the second input. -/
theorem rightTube_mem_carriedRight : rightTube D ∈ carriedRight h :=
  (mem_carriedRight h).2 (iotaR_rightTube h)

/-- The left tube is carried to the first input. -/
theorem leftTube_mem_carriedLeft : leftTube D ∈ carriedLeft h :=
  (mem_carriedLeft h).2 (iotaL_leftTube h)

/-- If II is linear on the left, `A` is carried to the second input. -/
theorem loop_mem_carriedRight {b : Aut (torus D)} (hb : b.hom = D.dehnTwistA)
    (hX : IsLinearLeft D D.dehnTwistIIInv) : b ∈ carriedRight h :=
  (mem_carriedRight h).2 (by
    rw [hb, dehnTwistA_eq_torusLoop]
    exact iotaR_torusLoop h hX)

/-- If II is linear on the right, `A` is carried to the first input. -/
theorem loop_mem_carriedLeft {b : Aut (torus D)} (hb : b.hom = D.dehnTwistA)
    (hX : IsLinearRight D D.dehnTwistIIInv) : b ∈ carriedLeft h :=
  (mem_carriedLeft h).2 (by
    rw [hb, dehnTwistA_eq_torusLoop]
    exact iotaL_torusLoop h hX)

/-- **The left tube braids with the loop**, as the right tube does. -/
theorem leftTube_braid {b : Aut (torus D)} (hb : b ∈ carriedLeft h)
    (hd : rightTube D * b * rightTube D = b * rightTube D * b) :
    leftTube D * b * leftTube D = b * leftTube D * b := by
  have he := leftTube_mem_carriedLeft h
  refine eq_of_mem_carriedLeft h (mul_mem (mul_mem he hb) he) (mul_mem (mul_mem hb he) hb) ?_
  rw [map_mul, map_mul, map_mul, map_mul,
    beforeHom_unit_leftTube D (ribbonLaw_of_isRibbon h) (biadjointLaw_of_isRibbon h), ← map_mul,
      ← map_mul, hd,
    map_mul, map_mul]

/-- **The right tube braids with the loop**, as the left tube does. -/
theorem rightTube_braid {b : Aut (torus D)} (hb : b ∈ carriedRight h)
    (he : leftTube D * b * leftTube D = b * leftTube D * b) :
    rightTube D * b * rightTube D = b * rightTube D * b := by
  have hd := rightTube_mem_carriedRight h
  refine eq_of_mem_carriedRight h (mul_mem (mul_mem hd hb) hd) (mul_mem (mul_mem hb hd) hb) ?_
  rw [map_mul, map_mul, map_mul, map_mul,
    ← beforeHom_unit_leftTube D (ribbonLaw_of_isRibbon h) (biadjointLaw_of_isRibbon h), ← map_mul,
      ← map_mul, he,
    map_mul, map_mul]

/-- Carrying along an isomorphism is injective. -/
theorem carryHom_injective {B : Type*} [Bicategory B] {a c : B} {f g : a ⟶ c} (i : f ≅ g) :
    Function.Injective (carryHom i) := fun x y e => Iso.ext (by
  simpa using congrArg (fun t => i.hom ≫ Iso.hom t ≫ i.inv) e)

/-- `iotaR` carries II to the left tube at the second input. -/
theorem carryHom_iotaR_segmentTwist :
    carryHom (iotaR h) (carryHom (α_ D.mul D.comul D.mul)
        (afterHom (D.mul ≫ D.comul) D.mul (segmentTwist D h))) = onRight D (leftTube D) :=
  Iso.ext (by
    simp only [carryHom_hom, afterHom_hom, segmentTwist_hom, onRight_hom, Category.assoc]
    rw [Iso.inv_comp_eq, iotaR_segmentTwist h])

/-- II on the segment before a torus braids with its loop, as the left tube does. -/
theorem segment_braid {b : Aut (torus D)} (hb : b ∈ carriedRight h)
    (he : leftTube D * b * leftTube D = b * leftTube D * b) :
    let X := carryHom (α_ D.mul D.comul D.mul)
      (afterHom (D.mul ≫ D.comul) D.mul (segmentTwist D h))
    X * beforeHom D.mul (torus D) b * X =
      beforeHom D.mul (torus D) b * X * beforeHom D.mul (torus D) b := by
  intro X
  refine carryHom_injective (iotaR h) ?_
  have hb' : carryHom (iotaR h) (beforeHom D.mul (torus D) b) = onRight D b := hb
  rw [map_mul, map_mul, map_mul, map_mul, hb', carryHom_iotaR_segmentTwist h, ← map_mul,
    ← map_mul, he, map_mul, map_mul]

/-- The automorphisms of `m ≫ T` on the second of two tori and the segment before it. -/
def segmentPart : Aut (D.mul ≫ torus D) →* Aut (torus D ≫ torus D) :=
  (carryHom (α_ D.comul D.mul (torus D)).symm).comp (beforeHom D.comul (D.mul ≫ torus D))

/-- `segmentPart` keeps an automorphism of the torus. -/
theorem segmentPart_beforeHom (b : Aut (torus D)) :
    segmentPart (beforeHom D.mul (torus D) b) = beforeHom (torus D) (torus D) b := by
  apply carryHom_injective (α_ D.comul D.mul (torus D))
  rw [carryHom_beforeHom]
  exact Iso.ext (by simp [segmentPart])

/-- **The joining tube braids with the loop after it**, as the left tube does with the loop. -/
theorem joinTube_braid' {b : Aut (torus D)} (hb : b ∈ carriedRight h)
    (he : leftTube D * b * leftTube D = b * leftTube D * b) :
    joinTube D h * beforeHom (torus D) (torus D) b * joinTube D h =
      beforeHom (torus D) (torus D) b * joinTube D h * beforeHom (torus D) (torus D) b := by
  let X := carryHom (α_ D.mul D.comul D.mul)
    (afterHom (D.mul ≫ D.comul) D.mul (segmentTwist D h))
  have ha : joinTube D h = segmentPart X := rfl
  rw [ha, ← segmentPart_beforeHom, ← map_mul, ← map_mul, ← map_mul, ← map_mul]
  exact congrArg segmentPart (segment_braid h hb he)

/-- `torusComul` carries II at the source to the right tube next to an identity. -/
theorem carryHom_torusComul_segmentTwist :
    carryHom (torusComul D h) (carryHom (α_ D.comul D.mul D.comul).symm
        (beforeHom D.comul (D.mul ≫ D.comul) (segmentTwist D h))) =
      beforeHom D.comul _ (tensorAut N.monoidal.toTensorAssociator
        (rightTube D, (1 : Aut (𝟙 D.obj)))) :=
  Iso.ext (by
    simp only [carryHom_hom, beforeHom_hom, tensorAut_hom, Iso.symm_hom, Iso.symm_inv,
      Category.assoc]
    rw [Iso.inv_comp_eq]
    exact torusComul_segmentTwist D h)

/-- `torusComul` carries an automorphism that `iotaL` carries. -/
theorem carryHom_torusComul_afterHom {b : Aut (torus D)} (hb : b ∈ carriedLeft h) :
    carryHom (torusComul D h) (afterHom (torus D) D.comul b) =
      beforeHom D.comul _ (tensorAut N.monoidal.toTensorAssociator (b, (1 : Aut (𝟙 D.obj)))) :=
  Iso.ext (by
    simp only [carryHom_hom, afterHom_hom, beforeHom_hom, tensorAut_hom]
    rw [Iso.inv_comp_eq]
    exact torusComul_natural D h _ _ ((mem_carriedLeft h).1 hb))

/-- **The joining tube braids with the loop before it**, as the right tube does with the loop. -/
theorem joinTube_braid {b : Aut (torus D)} (hb : b ∈ carriedLeft h)
    (hd : rightTube D * b * rightTube D = b * rightTube D * b) :
    joinTube D h * afterHom (torus D) (torus D) b * joinTube D h =
      afterHom (torus D) (torus D) b * joinTube D h * afterHom (torus D) (torus D) b := by
  let Φ : Aut (torus D ≫ D.comul) →* Aut (torus D ≫ torus D) :=
    (carryHom (α_ (torus D) D.comul D.mul)).comp (afterHom (torus D ≫ D.comul) D.mul)
  let W := carryHom (α_ D.comul D.mul D.comul).symm
    (beforeHom D.comul (D.mul ≫ D.comul) (segmentTwist D h))
  have ha : joinTube D h = Φ W := Iso.ext (by
    simp [Φ, W, joinTube, joinHom])
  have hΦ : afterHom (torus D) (torus D) b = Φ (afterHom (torus D) D.comul b) :=
    Iso.ext (by simp [Φ])
  let P : Aut (torus D) →* Aut (D.comul ≫ N.monoidal.tensorHom (torus D) (𝟙 D.obj)) :=
    (beforeHom D.comul _).comp
      ((tensorAut N.monoidal.toTensorAssociator).comp (MonoidHom.inl _ (Aut (𝟙 D.obj))))
  rw [ha, hΦ, ← map_mul, ← map_mul, ← map_mul, ← map_mul]
  refine congrArg Φ (carryHom_injective (torusComul D h) ?_)
  simp only [map_mul, W, carryHom_torusComul_afterHom h hb, carryHom_torusComul_segmentTwist h]
  change P (rightTube D) * P b * P (rightTube D) = P b * P (rightTube D) * P b
  rw [← map_mul, ← map_mul, hd, map_mul, map_mul]

end BordismPresentation.MappingClass
