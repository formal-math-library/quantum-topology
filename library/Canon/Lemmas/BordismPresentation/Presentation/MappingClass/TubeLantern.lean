/-
The lantern of a product with a torus.
-/
import Canon.Lemmas.BordismPresentation.Presentation.MappingClass.Elements
import Canon.Lemmas.BordismPresentation.Presentation.ModularObject.AnomalyCylinder
import Canon.Lemmas.BordismPresentation.Presentation.Planar.ReverseHexagon
import Canon.Lemmas.BordismPresentation.Presentation.ModularObject.RibbonLaws

/-!
# The lantern on `m ≫ T`

Through the left Frobeniusator `m ≫ T` is a product of three inputs after `(1 ⊗ Δ) ≫ a⁻¹`: the
first input of `m` and the two tubes of the second one's torus.  The twists of pairs and of
inputs become the twist of the first input, II, the two tubes of `T`, the twist of the output and
two more, the last pair and the skipped pair, so that the lantern is a relation between them.

## Main definitions

* `MappingClass.planarHom`: automorphisms of the product of three inputs on `m ≫ T`.
* `MappingClass.lastTwist`, `MappingClass.skipTwist`: the twists of the last and skipped pair.

## Main results

* `MappingClass.planarHom_input₁`, `planarHom_input₂`, `planarHom_input₃`,
  `planarHom_firstPair`, `planarHom_output`: the images.
* `MappingClass.tube_lantern`: the relation.
-/

universe w v u₁

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

noncomputable section

namespace BordismPresentation.MappingClass

open Planar

section Generic

variable {B : Type u₁} [Bicategory.{w, v} B] {a b : B}

/-- An automorphism of an identity acting at the target. -/
def targetHom (f : a ⟶ b) : Aut (𝟙 b) →* Aut f :=
  (carryHom (ρ_ f)).comp (beforeHom f (𝟙 b))

/-- An automorphism of an identity acting at the source. -/
def sourceHom (f : a ⟶ b) : Aut (𝟙 a) →* Aut f :=
  (carryHom (λ_ f)).comp (afterHom (𝟙 a) f)

@[simp]
theorem targetHom_hom (f : a ⟶ b) (x : Aut (𝟙 b)) : (targetHom f x).hom = outLoop f x.hom :=
  rfl

@[simp]
theorem sourceHom_hom (f : a ⟶ b) (x : Aut (𝟙 a)) : (sourceHom f x).hom = inLoop x.hom f :=
  rfl

/-- Automorphisms at the source are central. -/
theorem commute_sourceHom {f : a ⟶ b} (y : Aut (𝟙 a)) (x : Aut f) : Commute (sourceHom f y) x :=
  commute_conj_leftUnitor _ _ _

/-- Automorphisms at the target are central. -/
theorem commute_targetHom {f : a ⟶ b} (y : Aut (𝟙 b)) (x : Aut f) : Commute (targetHom f y) x :=
  Iso.ext (outLoop_natural _ _).symm

variable (S : TensorAssociator B) {X Y X' Y' : B}

/-- Two automorphisms tensored. -/
def tensorAut {f : X ⟶ X'} {g : Y ⟶ Y'} : Aut f × Aut g →* Aut (S.tensorHom f g) where
  toFun p := S.tensorHomIso p.1 p.2
  map_one' := Iso.ext (tensorMap₂_id S.tensor f g)
  map_mul' _ _ := Iso.ext (tensorMap₂_comp S.tensor _ _ _ _)

@[simp]
theorem tensorAut_hom {f : X ⟶ X'} {g : Y ⟶ Y'} (p : Aut f × Aut g) :
    (tensorAut S p).hom = tensorMap₂ S.tensor p.1.hom p.2.hom :=
  rfl

end Generic

variable {N : SymMonBicat.{w, v, u₁}} (D : ModularObjectData N)

variable {D} in
/-- A loop of the first factor slides past the right unitor. -/
theorem inLoop_rApp (x : 𝟙 D.obj ⟶ 𝟙 D.obj) :
    inLoop (pairLoop N.monoidal.toTensorAssociator x (𝟙 (𝟙 _)))
        (N.monoidal.tensorUnit.rApp D.obj) =
      outLoop (N.monoidal.tensorUnit.rApp D.obj) x := by
  have hn := N.monoidal.tensorUnit.rightUnitor.hom.naturality_naturality (a := D.obj) (b := D.obj)
    (f := 𝟙 D.obj) (g := 𝟙 D.obj) x
  have hi := N.monoidal.tensorUnit.rightUnitor.hom.naturality_id D.obj
  refine Eq.trans ?_ ((inLoop_eq_outLoop_of_square (N.monoidal.tensorUnit.rApp D.obj)
    (((Bicategory.Prod.sectL N.carrier N.monoidal.tensorUnit.unit).toPseudofunctor.comp
      N.monoidal.tensor).mapId D.obj) ((Pseudofunctor.id N.carrier).mapId D.obj)
    (N.monoidal.tensorUnit.rightUnitor.hom.naturality (𝟙 D.obj)) hi hn).trans ?_)
  · congr 1
    change _ = ((N.monoidal.tensor.mapId _).inv ≫
      tensorMap₂ N.monoidal.tensor (𝟙 (𝟙 D.obj)) (𝟙 (𝟙 _))) ≫
        tensorMap₂ N.monoidal.tensor x (𝟙 (𝟙 _)) ≫
          tensorMap₂ N.monoidal.tensor (𝟙 (𝟙 D.obj)) (𝟙 (𝟙 _)) ≫
            (N.monoidal.tensor.mapId _).hom
    simp [pairLoop, TensorAssociator.tensorIdIso, tensorMap₂_id]
  · erw [Category.id_comp, Category.comp_id]
    rfl

/-- The product of three inputs. -/
abbrev product₃ := leftProduct (S := N.monoidal.toTensorAssociator) D.mul

/-- The three inputs seen from `m ≫ T`. -/
abbrev spread := N.monoidal.tensorHom (𝟙 D.obj) D.comul ≫
  N.monoidal.assocInvApp D.obj D.obj D.obj

/-- The left Frobeniusator as an isomorphism. -/
def frobeniusIso (h : D.IsRibbon) :
    spread D ≫ N.monoidal.tensorHom D.mul (𝟙 D.obj) ≅ D.mul ≫ D.comul where
  hom := (α_ _ _ _).hom ≫ D.frobeniusatorLeft
  inv := D.frobeniusatorLeftInv ≫ (α_ _ _ _).inv
  hom_inv_id := by
    rw [Category.assoc, reassoc_of% (rigidityLaw_of_isRibbon h).1.1, Iso.hom_inv_id]
  inv_hom_id := by
    rw [Category.assoc, Iso.inv_hom_id_assoc, (rigidityLaw_of_isRibbon h).1.2]

/-- `m ≫ T` as a product of three inputs. -/
def planarIso (h : D.IsRibbon) : spread D ≫ product₃ D ≅ D.mul ≫ torus D :=
  (α_ _ _ _).symm ≪≫ whiskerRightIso (frobeniusIso D h) D.mul ≪≫ α_ _ _ _

/-- Automorphisms of the product of three inputs, on `m ≫ T`. -/
def planarHom (h : D.IsRibbon) : Aut (product₃ D) →* Aut (D.mul ≫ torus D) :=
  (carryHom (planarIso D h)).comp (beforeHom (spread D) (product₃ D))

/-- The twist of the first two inputs. -/
def firstAut : Aut (product₃ D) :=
  afterHom _ D.mul (tensorAut N.monoidal.toTensorAssociator
    (targetHom D.mul D.twist, (1 : Aut (𝟙 D.obj))))

/-- The twist of the last two inputs. -/
def lastAut : Aut (product₃ D) :=
  carryHom D.assoc.symm (beforeHom (N.monoidal.assocApp D.obj D.obj D.obj)
    (rightProduct (S := N.monoidal.toTensorAssociator) D.mul)
    (afterHom _ D.mul (tensorAut N.monoidal.toTensorAssociator
      ((1 : Aut (𝟙 D.obj)), targetHom D.mul D.twist))))

/-- The twist of the first and last inputs, the first carried past the second. -/
def skipAut : Aut (product₃ D) :=
  carryHom (innerBraid D.mul D.braid).symm
    (beforeHom (N.monoidal.tensorHom (N.symmetric.braiding.bApp D.obj D.obj) (𝟙 D.obj))
      (product₃ D) (lastAut D))

/-- An automorphism of each of the three inputs. -/
def inputAut (x y z : Aut (𝟙 D.obj)) : Aut (product₃ D) :=
  sourceHom (product₃ D) (carryHom (N.monoidal.tensorIdIso _ _)
    (tensorAut N.monoidal.toTensorAssociator (factorAut D x y, z)))

/-- The twist of the last pair on `m ≫ T`. -/
def lastTwist (h : D.IsRibbon) : Aut (D.mul ≫ torus D) :=
  planarHom D h (lastAut D)

/-- The twist of the skipped pair on `m ≫ T`. -/
def skipTwist (h : D.IsRibbon) : Aut (D.mul ≫ torus D) :=
  planarHom D h (skipAut D)

/-- The twist of the first input on `m ≫ T`. -/
theorem planarHom_input₁ (h : D.IsRibbon) :
    planarHom D h (inputAut D D.twist 1 1) =
      sourceHom (D.mul ≫ torus D) (factorAut D D.twist 1) := by
  refine Iso.ext ?_
  show (planarIso D h).inv ≫ spread D ◁ inLoop (pairLoop _ (pairLoop _ D.twist.hom (𝟙 _)) (𝟙 _))
      (product₃ D) ≫ (planarIso D h).hom = inLoop (pairLoop _ D.twist.hom (𝟙 _)) _
  have e : spread D ◁ inLoop (pairLoop _ (pairLoop _ D.twist.hom (𝟙 _)) (𝟙 _)) (product₃ D) =
      inLoop (pairLoop _ D.twist.hom (𝟙 _)) (spread D ≫ product₃ D) := by
    rw [← outLoop_whiskerRight, outLoop_comp₂, ← inLoop_assocInvApp, pairLoop_id,
      ← outLoop_whiskerRight, outLoop_tensor_first, ← inLoop_comp₁, ← inLoop_comp₁]
  rw [e, inLoop_natural, Iso.inv_hom_id_assoc]

/-- The twist of the second input on `m ≫ T` is II. -/
theorem planarHom_input₂ (h : D.IsRibbon) :
    planarHom D h (inputAut D 1 D.twist 1) =
      carryHom (α_ _ _ _) (afterHom (D.mul ≫ D.comul) D.mul (segmentTwist D h)) := by
  refine Iso.ext ?_
  show (planarIso D h).inv ≫ spread D ◁ inLoop (pairLoop _ (pairLoop _ (𝟙 _) D.twist.hom) (𝟙 _))
      (product₃ D) ≫ (planarIso D h).hom =
    (α_ _ _ _).inv ≫ D.dehnTwistII ▷ D.mul ≫ (α_ _ _ _).hom
  simp only [planarIso, frobeniusIso, Iso.trans_inv, Iso.trans_hom, Iso.symm_inv, Iso.symm_hom,
    whiskerRightIso_inv, whiskerRightIso_hom, inLoop, pairLoop, ModularObjectData.dehnTwistII,
    ModularObjectData.middleCircle, ModularObjectData.factorLoop]
  bicategory

/-- The twist of the third input on `m ≫ T` is the right tube. -/
theorem planarHom_input₃ (h : D.IsRibbon) :
    planarHom D h (inputAut D 1 1 D.twist) =
      beforeHom D.mul (torus D) (rightTube D) := by
  refine Iso.ext ?_
  show (planarIso D h).inv ≫ spread D ◁ inLoop (pairLoop _ (pairLoop _ (𝟙 _) (𝟙 _)) D.twist.hom)
      (product₃ D) ≫ (planarIso D h).hom =
    D.mul ◁ D.comul ◁ inLoop (pairLoop _ (𝟙 _) D.twist.hom) D.mul
  have e : spread D ◁ inLoop (pairLoop _ (pairLoop _ (𝟙 _) (𝟙 _)) D.twist.hom) (product₃ D) =
      (α_ _ _ _).inv ≫ outLoop (spread D ≫ N.monoidal.tensorHom D.mul (𝟙 D.obj))
        (pairLoop _ (𝟙 _) D.twist.hom) ▷ D.mul ≫ (α_ _ _ _).hom := by
    rw [pairLoop_id, inLoop_comp₁, ← outLoop_tensor_second, outLoop_comp₂]
    simp
  rw [e]
  simp only [planarIso, Iso.trans_inv, Iso.trans_hom, Iso.symm_inv, Iso.symm_hom,
    whiskerRightIso_inv, whiskerRightIso_hom, Category.assoc, Iso.hom_inv_id_assoc,
    ← comp_whiskerRight_assoc]
  rw [outLoop_natural, Iso.inv_hom_id_assoc, outLoop_comp₂, ← outLoop_whiskerRight]
  simp

/-- The twist of the first pair on `m ≫ T` is the left tube. -/
theorem planarHom_firstPair (h : D.IsRibbon) :
    planarHom D h (firstAut D) = beforeHom D.mul (torus D) (leftTube D) := by
  refine Iso.ext ?_
  show (planarIso D h).inv ≫ spread D ◁
      (tensorMap₂ N.monoidal.tensor (outLoop D.mul D.twist.hom) (𝟙 (𝟙 D.obj)) ▷ D.mul) ≫
        (planarIso D h).hom =
    D.mul ◁ D.comul ◁ inLoop (pairLoop _ D.twist.hom (𝟙 _)) D.mul
  rw [tensorMap₂_outLoop_left]
  have e : spread D ◁ (outLoop (N.monoidal.tensorHom D.mul (𝟙 D.obj))
      (pairLoop _ D.twist.hom (𝟙 _)) ▷ D.mul) =
      (α_ _ _ _).inv ≫ outLoop (spread D ≫ N.monoidal.tensorHom D.mul (𝟙 D.obj))
        (pairLoop _ D.twist.hom (𝟙 _)) ▷ D.mul ≫ (α_ _ _ _).hom := by
    rw [outLoop_comp₂]
    simp
  rw [e]
  simp only [planarIso, Iso.trans_inv, Iso.trans_hom, Iso.symm_inv, Iso.symm_hom,
    whiskerRightIso_inv, whiskerRightIso_hom, Category.assoc, Iso.hom_inv_id_assoc,
    ← comp_whiskerRight_assoc]
  rw [outLoop_natural, Iso.inv_hom_id_assoc, outLoop_comp₂, ← outLoop_whiskerRight]
  simp

/-- The twist of the output on `m ≫ T`. -/
theorem planarHom_output (h : D.IsRibbon) :
    planarHom D h (targetHom (product₃ D) D.twist) = targetHom (D.mul ≫ torus D) D.twist := by
  refine Iso.ext ?_
  show (planarIso D h).inv ≫ spread D ◁ outLoop (product₃ D) D.twist.hom ≫ (planarIso D h).hom =
    outLoop _ D.twist.hom
  rw [← outLoop_comp₂, outLoop_natural, Iso.inv_hom_id_assoc]

/-- **The lantern on `m ≫ T`.** -/
theorem tube_lantern (h : D.IsRibbon)
    (h' : BalancedPseudomonoid.HexagonLaw' N.symmetric.hexagonators D.mul D.assoc D.braid) :
    beforeHom D.mul (torus D) (leftTube D) * skipTwist D h * lastTwist D h =
      targetHom (D.mul ≫ torus D) D.twist * beforeHom D.mul (torus D) (rightTube D) *
        carryHom (α_ _ _ _) (afterHom (D.mul ≫ D.comul) D.mul (segmentTwist D h)) *
          sourceHom (D.mul ≫ torus D) (factorAut D D.twist 1) := by
  rw [← planarHom_firstPair D h, skipTwist, lastTwist, ← planarHom_output D h,
    ← planarHom_input₁ D h, ← planarHom_input₂ D h, ← planarHom_input₃ D h]
  simp only [← map_mul]
  refine congrArg (planarHom D h) (Iso.ext ?_)
  exact lantern_of_hexagons N.sylleptic.compatR (hexagonLaw_of_isRibbon h) h'
      (balanceLaw_of_isRibbon h)

end BordismPresentation.MappingClass
