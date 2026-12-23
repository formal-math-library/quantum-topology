/-
The copants as the product with a cup followed by copants.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Planar.Module

/-!
# Frames of the copants

Restricted to a unit, the Frobeniusators write `Δ` as a product with `u ≫ Δ`: the left one as
`r⁻¹ ≫ (1 ⊗ uΔ) ≫ a⁻¹ ≫ (m ⊗ 1)` and the right one as `l⁻¹ ≫ (uΔ ⊗ 1) ≫ a ≫ (1 ⊗ m)`.  As `uΔ`
is adjoint to `m ≫ e`, the Ribbon relation moves the twist of one leg of `uΔ` to the other.

## Main definitions

* `BordismPresentation.MappingClass.leftFrame`, `rightFrame`: the two 1-cells.
* `BordismPresentation.MappingClass.leftFrameIso`, `rightFrameIso`: their isomorphisms with `Δ`.

## Main results

* `BordismPresentation.MappingClass.outLoop_unit_comul`: the twist moves round the bend of `uΔ`.
* `BordismPresentation.MappingClass.beforeHom_unit_leftTube`: `u ◁ e = u ◁ d` on the torus.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

noncomputable section

namespace BordismPresentation.MappingClass

open Planar

section Adjoint

variable {B : Type u} [Bicategory.{w, v} B] {a b : B}

/-- Two loops which agree on `g` agree on its adjoint `f`. -/
theorem outLoop_eq_of_inLoop_eq {f : a ⟶ b} {g : b ⟶ a} (η : 𝟙 b ⟶ g ≫ f) (ε : f ≫ g ⟶ 𝟙 a)
    (hz : rightZigzag η ε = (ρ_ f).hom ≫ (λ_ f).inv) {x y : 𝟙 b ⟶ 𝟙 b}
    (h : inLoop x g = inLoop y g) : outLoop f x = outLoop f y := by
  have e : ∀ z : 𝟙 b ⟶ 𝟙 b,
      outLoop f z = 𝟙 f ⊗≫ f ◁ η ⊗≫ f ◁ (inLoop z g ▷ f) ⊗≫ ε ▷ f ⊗≫ 𝟙 f := fun z => by
    calc outLoop f z = outLoop f z ≫ (ρ_ f).inv ≫ rightZigzag η ε ≫ (λ_ f).hom := by
          rw [hz]; simp
      _ = 𝟙 f ⊗≫ f ◁ (inLoop z (𝟙 b) ≫ η) ⊗≫ ε ▷ f ⊗≫ 𝟙 f := by
          rw [inLoop_one]; simp only [rightZigzag, outLoop]; bicategory
      _ = _ := by rw [inLoop_natural, inLoop_comp₁]; bicategory
  rw [e x, e y, h]

end Adjoint

variable {N : SymMonBicat.{w, v, u}} (D : ModularObjectData N)

/-- The product with `uΔ` on the right: `r⁻¹ ≫ (1 ⊗ uΔ) ≫ a⁻¹ ≫ (m ⊗ 1)`. -/
def leftFrame : D.obj ⟶ N.monoidal.tensorObj D.obj D.obj :=
  N.monoidal.tensorUnit.rightUnitor.inv.app D.obj ≫
    N.monoidal.tensorHom (𝟙 D.obj) (D.unit ≫ D.comul) ≫
      N.monoidal.assocInvApp D.obj D.obj D.obj ≫ N.monoidal.tensorHom D.mul (𝟙 D.obj)

/-- The product with `uΔ` on the left: `l⁻¹ ≫ (uΔ ⊗ 1) ≫ a ≫ (1 ⊗ m)`. -/
def rightFrame : D.obj ⟶ N.monoidal.tensorObj D.obj D.obj :=
  N.monoidal.tensorUnit.leftUnitor.inv.app D.obj ≫
    N.monoidal.tensorHom (D.unit ≫ D.comul) (𝟙 D.obj) ≫
      N.monoidal.assocApp D.obj D.obj D.obj ≫ N.monoidal.tensorHom (𝟙 D.obj) D.mul

/-- The left frame is the copants: `φ_l` at the unit, then the right unitor. -/
def leftFrameIso (h : D.RigidityLaw) : leftFrame D ≅ D.comul :=
  whiskerLeftIso _
      (whiskerRightIso (N.monoidal.tensorCompLeft D.obj D.unit D.comul) _ ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso _ (frobeniusatorLeftIso D h) ≪≫ (α_ _ _ _).symm ≪≫
          whiskerRightIso D.rightUnit D.comul) ≪≫
    (α_ _ _ _).symm ≪≫
      whiskerRightIso
        ({ hom := N.monoidal.tensorUnit.rightUnitor.counit.hom.as.app D.obj
           inv := N.monoidal.tensorUnit.rightUnitor.counit.inv.as.app D.obj
           hom_inv_id := congrArg (fun t => t.as.app D.obj)
             N.monoidal.tensorUnit.rightUnitor.counit.hom_inv_id
           inv_hom_id := congrArg (fun t => t.as.app D.obj)
             N.monoidal.tensorUnit.rightUnitor.counit.inv_hom_id } :
          N.monoidal.tensorUnit.rightUnitor.inv.app D.obj ≫ N.monoidal.tensorUnit.rApp D.obj ≅
            𝟙 D.obj) D.comul ≪≫
        λ_ D.comul

/-- The right frame is the copants: `φ_r` at the unit, then the left unitor. -/
def rightFrameIso (h : D.RigidityLaw) : rightFrame D ≅ D.comul :=
  whiskerLeftIso _
      (whiskerRightIso (N.monoidal.tensorCompRight D.unit D.comul D.obj) _ ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso _ (frobeniusatorRightIso D h) ≪≫ (α_ _ _ _).symm ≪≫
          whiskerRightIso D.leftUnit D.comul) ≪≫
    (α_ _ _ _).symm ≪≫
      whiskerRightIso
        ({ hom := N.monoidal.tensorUnit.leftUnitor.counit.hom.as.app D.obj
           inv := N.monoidal.tensorUnit.leftUnitor.counit.inv.as.app D.obj
           hom_inv_id := congrArg (fun t => t.as.app D.obj)
             N.monoidal.tensorUnit.leftUnitor.counit.hom_inv_id
           inv_hom_id := congrArg (fun t => t.as.app D.obj)
             N.monoidal.tensorUnit.leftUnitor.counit.inv_hom_id } :
          N.monoidal.tensorUnit.leftUnitor.inv.app D.obj ≫ N.monoidal.tensorUnit.lApp D.obj ≅
            𝟙 D.obj) D.comul ≪≫
        λ_ D.comul

/-- **The twist moves round the bend** of `uΔ`: on its two legs it gives the same 2-cell. -/
theorem outLoop_unit_comul (hL : D.RibbonLaw) (hB : D.BiadjointLaw) :
    outLoop (D.unit ≫ D.comul)
        (pairLoop N.monoidal.toTensorAssociator D.twist.hom (𝟙 _)) =
      outLoop (D.unit ≫ D.comul)
        (pairLoop N.monoidal.toTensorAssociator (𝟙 _) D.twist.hom) := by
  obtain ⟨⟨-, hm⟩, -, -, -, he⟩ := hB
  refine outLoop_eq_of_inLoop_eq
    (𝟙 (𝟙 _) ⊗≫ D.eta ⊗≫ D.mul ◁ D.muDagger ▷ D.comul ⊗≫
      𝟙 ((D.mul ≫ D.counit) ≫ D.unit ≫ D.comul))
    (𝟙 ((D.unit ≫ D.comul) ≫ D.mul ≫ D.counit) ⊗≫ D.unit ◁ D.epsilon ▷ D.counit ⊗≫
      D.nuDagger) ?_ ?_
  · calc _ = 𝟙 _ ⊗≫ (D.unit ≫ D.comul) ◁ D.eta ⊗≫
          D.unit ◁ ((D.comul ≫ D.mul) ◁ D.muDagger ≫ D.epsilon ▷ (D.counit ≫ D.unit)) ▷
            D.comul ⊗≫ D.nuDagger ▷ (D.unit ≫ D.comul) ⊗≫ 𝟙 _ := by
          simp only [rightZigzag]; bicategory
      _ = 𝟙 _ ⊗≫ D.unit ◁ rightZigzag D.eta D.epsilon ⊗≫
          rightZigzag D.muDagger D.nuDagger ▷ D.comul ⊗≫ 𝟙 _ := by
          rw [whisker_exchange]; simp only [rightZigzag]; bicategory
      _ = _ := by rw [hm, he]; bicategory
  · simp only [inLoop, pairLoop, comp_whiskerRight]
    rw [hL]

/-- **`u ◁ e = u ◁ d`**: before the torus the cup moves the twist from one tube to the other. -/
theorem beforeHom_unit_leftTube (hL : D.RibbonLaw) (hB : D.BiadjointLaw) :
    beforeHom D.unit (torus D) (leftTube D) = beforeHom D.unit (torus D) (rightTube D) := by
  have key : ∀ x : Aut (𝟙 (N.monoidal.tensorObj D.obj D.obj)),
      (beforeHom D.unit (torus D) (insertHom D.comul D.mul x)).hom =
        (α_ D.unit D.comul D.mul).inv ≫ outLoop (D.unit ≫ D.comul) x.hom ▷ D.mul ≫
          (α_ D.unit D.comul D.mul).hom := fun x => by
    simp only [beforeHom_hom, insertHom_hom, outLoop]
    generalize x.hom = f
    bicategory
  refine Iso.ext ?_
  simp only [leftTube, rightTube, key]
  exact congrArg (fun t => (α_ D.unit D.comul D.mul).inv ≫ t ▷ D.mul ≫ (α_ _ _ _).hom)
    (outLoop_unit_comul D hL hB)

end BordismPresentation.MappingClass
