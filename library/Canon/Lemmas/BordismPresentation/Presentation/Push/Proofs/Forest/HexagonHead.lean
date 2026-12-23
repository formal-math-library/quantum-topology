/-
The hexagon of a braiding at the head holds.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Planar.ReverseHexagon
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.HeadHexagon
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.HexagonPaths
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.PentagonHead

/-!
# The hexagon of pants at the head

The hexagon between paths of pants, read along the cells from the layers to the heads, is the
hexagon at the head in front of every nested product and hence in front of every slots.

## Main results

* `Push.headHexagon_nest`, `Push.headHexagon_slots`.
* `Push.headHexagon_reverseBraid`: the hexagon of the reverse braiding at the head, from the
  second hexagon.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open Canon (BicatSquare)
open Canon.SymmetricMonoidalBicategoryData (nest Layer Layers tensorObj tensorHom tensorHom₂
  tensorIso tensorId compTensorLeft braiding swapHead)
open Canon.SymmetricMonoidalComputad (Word LayerReading)

noncomputable section

namespace BordismPresentation.Push

section Abstract

variable {B : Type u₁} [Bicategory.{w, v} B] {x y z : B} {σ' s : x ⟶ x} {p' P' a₁ A : x ⟶ y}
  {σ : y ⟶ y} {p P : y ⟶ z}

/-- Equations of cells between layers are equations of cells between what they are changed
into, for the hexagon. -/
theorem hexagon_transfer (j' : p' ≅ P') (j : p ≅ P) (k : a₁ ≅ A) (PA : A ≫ P ≅ P' ≫ P)
    (g : P ≅ σ ≫ P) (g' : P' ≅ σ' ≫ P') (S : (σ' ≫ s) ≫ P' ≅ A ≫ σ) (E : A ≅ s ≫ A)
    (h : 𝟙 (p' ≫ p ≫ 𝟙 z) ⊗≫
        (twoCells j' j ≪≫ PA.symm ≪≫ (twoCells k j).symm).hom ⊗≫
        a₁ ◁ ((ρ_ p ≪≫ j) ≪≫ g ≪≫ (twoCells (Iso.refl σ) j).symm).hom ⊗≫
        (twoCells k (Iso.refl σ) ≪≫ S.symm ≪≫ α_ _ _ _ ≪≫
          (threeCells (Iso.refl σ') (Iso.refl s) j').symm).hom ▷ (p ≫ 𝟙 z) ⊗≫
        (σ' ≫ s) ◁ (twoCells j' j ≪≫ PA.symm ≪≫ (twoCells k j).symm).hom ⊗≫
        𝟙 (σ' ≫ s ≫ a₁ ≫ p ≫ 𝟙 z) =
      𝟙 (p' ≫ p ≫ 𝟙 z) ⊗≫
        ((ρ_ p' ≪≫ j') ≪≫ g' ≪≫ (twoCells (Iso.refl σ') j').symm).hom ▷ (p ≫ 𝟙 z) ⊗≫
        σ' ◁ (twoCells j' j ≪≫ PA.symm ≪≫ (twoCells k j).symm).hom ⊗≫
        σ' ◁ ((ρ_ a₁ ≪≫ k) ≪≫ E ≪≫ (twoCells (Iso.refl s) k).symm).hom ▷ (p ≫ 𝟙 z) ⊗≫
        𝟙 (σ' ≫ s ≫ a₁ ≫ p ≫ 𝟙 z)) :
    A ◁ g.hom ≫ (α_ _ _ _).inv ≫ S.inv ▷ P ≫ (α_ _ _ _).hom ≫ (σ' ≫ s) ◁ PA.inv ≫
        (α_ _ _ _).hom =
      (PA ≪≫ whiskerRightIso g' P ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso _ PA.symm ≪≫
          (α_ _ _ _).symm).hom ≫ (α_ _ _ _).hom ≫ σ' ◁ (E.hom ▷ P ≫ (α_ _ _ _).hom) := by
  have key : (twoCells j' j).hom ≫ (𝟙 (P' ≫ P) ⊗≫ PA.inv ⊗≫ A ◁ g.hom ⊗≫ S.inv ▷ P ⊗≫
        (σ' ≫ s) ◁ PA.inv ⊗≫ 𝟙 (σ' ≫ s ≫ A ≫ P)) ≫
        (whiskerLeftIso σ' (whiskerLeftIso s (twoCells k j))).inv =
      (twoCells j' j).hom ≫ (𝟙 (P' ≫ P) ⊗≫ g'.hom ▷ P ⊗≫ σ' ◁ PA.inv ⊗≫ σ' ◁ E.hom ▷ P ⊗≫
        𝟙 (σ' ≫ s ≫ A ≫ P)) ≫ (whiskerLeftIso σ' (whiskerLeftIso s (twoCells k j))).inv := by
    simp only [twoCells, threeCells, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.refl_hom,
      Iso.refl_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom,
      whiskerRightIso_inv, id_whiskerRight, Category.comp_id, Category.id_comp] at h ⊢
    refine (Eq.trans ?_ h).trans ?_
    · symm
      calc
        _ = 𝟙 _ ⊗≫ (j'.hom ▷ p ⊗≫ P' ◁ j.hom) ⊗≫ PA.inv ⊗≫ A ◁ j.inv ⊗≫
            (k.inv ▷ p ≫ a₁ ◁ (j.hom ≫ g.hom ≫ σ ◁ j.inv)) ⊗≫ k.hom ▷ (σ ≫ p) ⊗≫ S.inv ▷ p ⊗≫
            (σ' ≫ s) ◁ j'.inv ▷ p ⊗≫ (σ' ≫ s) ◁ (j'.hom ▷ p ⊗≫ P' ◁ j.hom) ⊗≫
            (σ' ≫ s) ◁ PA.inv ⊗≫ (σ' ≫ s) ◁ (A ◁ j.inv ≫ k.inv ▷ p) ⊗≫ 𝟙 _ := by bicategory
        _ = 𝟙 _ ⊗≫ (j'.hom ▷ p ⊗≫ P' ◁ j.hom) ⊗≫ PA.inv ⊗≫ A ◁ (j.inv ≫ j.hom) ⊗≫ A ◁ g.hom ⊗≫
            A ◁ σ ◁ j.inv ⊗≫ (k.inv ≫ k.hom) ▷ (σ ≫ p) ⊗≫ S.inv ▷ p ⊗≫
            (σ' ≫ s) ◁ (j'.inv ≫ j'.hom) ▷ p ⊗≫ ((σ' ≫ s) ≫ P') ◁ j.hom ⊗≫
            (σ' ≫ s) ◁ PA.inv ⊗≫ (σ' ≫ s) ◁ (A ◁ j.inv ≫ k.inv ▷ p) ⊗≫ 𝟙 _ := by
          rw [← whisker_exchange]; bicategory
        _ = 𝟙 _ ⊗≫ (j'.hom ▷ p ⊗≫ P' ◁ j.hom) ⊗≫ PA.inv ⊗≫ A ◁ g.hom ⊗≫
            ((A ≫ σ) ◁ j.inv ≫ S.inv ▷ p) ⊗≫ ((σ' ≫ s) ≫ P') ◁ j.hom ⊗≫
            (σ' ≫ s) ◁ PA.inv ⊗≫ (σ' ≫ s) ◁ (A ◁ j.inv ≫ k.inv ▷ p) ⊗≫ 𝟙 _ := by
          rw [Iso.inv_hom_id, Iso.inv_hom_id, Iso.inv_hom_id]; bicategory
        _ = 𝟙 _ ⊗≫ (j'.hom ▷ p ⊗≫ P' ◁ j.hom) ⊗≫ PA.inv ⊗≫ A ◁ g.hom ⊗≫ S.inv ▷ P ⊗≫
            ((σ' ≫ s) ≫ P') ◁ (j.inv ≫ j.hom) ⊗≫
            (σ' ≫ s) ◁ PA.inv ⊗≫ (σ' ≫ s) ◁ (A ◁ j.inv ≫ k.inv ▷ p) ⊗≫ 𝟙 _ := by
          rw [whisker_exchange]; bicategory
        _ = _ := by rw [Iso.inv_hom_id]; bicategory
    · calc
        _ = 𝟙 _ ⊗≫ j'.hom ▷ p ⊗≫ g'.hom ▷ p ⊗≫ σ' ◁ (j'.inv ≫ j'.hom) ▷ p ⊗≫
            (σ' ≫ P') ◁ j.hom ⊗≫ σ' ◁ PA.inv ⊗≫ σ' ◁ A ◁ j.inv ⊗≫
            σ' ◁ (k.inv ≫ k.hom) ▷ p ⊗≫ σ' ◁ E.hom ▷ p ⊗≫ σ' ◁ s ◁ k.inv ▷ p ⊗≫ 𝟙 _ := by
          bicategory
        _ = 𝟙 _ ⊗≫ j'.hom ▷ p ⊗≫ (g'.hom ▷ p ≫ (σ' ≫ P') ◁ j.hom) ⊗≫ σ' ◁ PA.inv ⊗≫
            σ' ◁ (A ◁ j.inv ≫ E.hom ▷ p) ⊗≫ σ' ◁ s ◁ k.inv ▷ p ⊗≫ 𝟙 _ := by
          rw [Iso.inv_hom_id, Iso.inv_hom_id]; bicategory
        _ = _ := by rw [← whisker_exchange, whisker_exchange E.hom]; bicategory
  have key' := (cancel_mono _).1 ((cancel_epi _).1 key)
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom]
  calc _ = 𝟙 _ ⊗≫ (PA.hom ≫ PA.inv) ⊗≫ A ◁ g.hom ⊗≫ S.inv ▷ P ⊗≫ (σ' ≫ s) ◁ PA.inv ⊗≫
        𝟙 _ := by rw [Iso.hom_inv_id]; bicategory
    _ = PA.hom ≫ (𝟙 (P' ≫ P) ⊗≫ PA.inv ⊗≫ A ◁ g.hom ⊗≫ S.inv ▷ P ⊗≫ (σ' ≫ s) ◁ PA.inv ⊗≫
        𝟙 (σ' ≫ s ≫ A ≫ P)) := by bicategory
    _ = _ := by rw [key']; bicategory

end Abstract

section Monoidal

variable {B : Type u₁} [Bicategory.{w, v} B] [Canon.SymmetricMonoidalBicategory B] (x : B)
  {a b : B} {f F : a ⟶ b} {σ : a ⟶ a}

/-- An absorption behind a letter, changed along an isomorphism. -/
theorem lift_absorb (i : f ≅ F) (g : F ≅ σ ≫ F) :
    (whiskerLeftIso _ (tensorId x b).symm ≪≫ compTensorLeft x f (𝟙 b)).hom ≫
        tensorHom₂ (𝟙 (𝟙 x)) ((ρ_ f ≪≫ i) ≪≫ g ≪≫ (twoCells (Iso.refl σ) i).symm).hom ≫
        (whiskerLeftIso _ (whiskerLeftIso _ (tensorId x b).symm ≪≫ compTensorLeft x f (𝟙 b)) ≪≫
          compTensorLeft x σ (f ≫ 𝟙 b)).inv =
      ((ρ_ _ ≪≫ tensorIso (Iso.refl (𝟙 x)) i) ≪≫
        (tensorIso (Iso.refl (𝟙 x)) g ≪≫ (compTensorLeft x σ F).symm) ≪≫
        (twoCells (Iso.refl _) (tensorIso (Iso.refl (𝟙 x)) i)).symm).hom := by
  have h₁ := congrArg Iso.hom (lift_oneCell x i)
  have h₂ := congrArg Iso.inv (lift_twoCells x (Iso.refl σ) i)
  rw [Canon.SymmetricMonoidalBicategoryData.tensorIso_refl] at h₂
  rw [Iso.trans_hom, Iso.trans_hom (α := ρ_ _)] at h₁
  rw [Iso.trans_inv, Iso.trans_inv (α := twoCells _ _)] at h₂
  rw [Iso.trans_hom (α := ρ_ f ≪≫ i), Iso.trans_hom (α := g), Iso.symm_hom, tensorHom₂_id_comp,
    tensorHom₂_id_comp, Category.assoc, Category.assoc]
  erw [h₂]
  erw [reassoc_of% h₁]
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]
  rfl

end Monoidal

attribute [local instance] Canon.Bridge.symMon

variable {N : SymMonBicat.{w, v, u₁}} (D : ModularObjectData N)

/-- The cell of the braiding between the layers, read from the heads. -/
theorem braidHead_eq (L : List PUnit.{u + 1}) :
    braidHead D L = (ρ_ _ ≪≫ pantsLayerIso D L) ≪≫
      Forest.pantsBraid D.mul D.braid (nest (letterValue D) L) ≪≫
      (twoCells (Iso.refl (swapHead D.obj D.obj (nest (letterValue D) L)))
        (pantsLayerIso D L)).symm := by
  refine Iso.ext ?_
  simp only [braidHead, twoCells, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.refl_inv,
    whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv,
    id_whiskerRight, Category.comp_id]
  bicategory

/-- The slide past the pants between the layers, read from the heads. -/
theorem pantsPassage_eq (L : List PUnit.{u + 1}) :
    pantsPassage D L =
      twoCells (tensorIso (Iso.refl (𝟙 D.obj)) (pantsLayerIso D L)) (Iso.refl _) ≪≫
        (Forest.pantsSlide D.mul (nest (letterValue D) L)).symm ≪≫ α_ _ _ _ ≪≫
        (threeCells (Iso.refl _) (Iso.refl _) (pantsLayerIso D (letter :: L))).symm := by
  refine Iso.ext ?_
  simp only [pantsPassage, twoCells, threeCells, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
    Iso.refl_hom, Iso.refl_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom,
    whiskerRightIso_inv, id_whiskerRight, Category.comp_id, Category.id_comp]
  bicategory

-- The two forms of the equation are compared by normalising both.
set_option maxHeartbeats 600000 in
/-- The hexagon at the head, in front of a nested product. -/
theorem headHexagon_nest (h : D.RigidityLaw)
    (hc : BalancedPseudomonoid.HexagonLaw N.symmetric.hexagonators D.mul D.assoc D.braid)
    (L : List PUnit.{u + 1}) :
    Forest.HeadHexagon D.assoc D.braid (nest (letterValue D) L) := by
  have key := pants_hexagon_paths h (assocHead D) (fun L => matches_assocHead D h L) hc L
  have hT : ∀ L : List PUnit.{u + 1}, assocHead D L =
      twoCells (pantsLayerIso D (letter :: L)) (pantsLayerIso D L) ≪≫
        (Forest.pantsAssoc D.assoc (nest (letterValue D) L)).symm ≪≫
        (twoCells (tensorIso (Iso.refl (𝟙 D.obj)) (pantsLayerIso D L))
          (pantsLayerIso D L)).symm := fun L => by
    simp only [assocHead, twoLayers, twoCells]
    congr 2
    refine Iso.ext ?_
    simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, whiskerLeftIso_hom,
      whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, Category.assoc]
    rw [Bicategory.whiskerLeft_comp]
    exact (whisker_exchange_assoc _ _ _).symm
  rw [hT, pantsPassage_eq, braidHead_eq, braidHead_eq] at key
  dsimp only [Word.liftCell, pathValue, Layers.eval, Layers.evalLift, Layers.lift] at key
  rw [lift_absorb] at key
  refine hexagon_transfer (pantsLayerIso D (letter :: L)) (pantsLayerIso D L)
    (tensorIso (Iso.refl (𝟙 D.obj)) (pantsLayerIso D L))
    (Forest.pantsAssoc D.assoc (nest (letterValue D) L))
    (Forest.pantsBraid D.mul D.braid (nest (letterValue D) L))
    (Forest.pantsBraid D.mul D.braid (nest (letterValue D) (letter :: L)))
    (Forest.pantsSlide D.mul (nest (letterValue D) L))
    (Forest.pantsBraidBehind D.braid (nest (letterValue D) L)) ?_
  simp only [letterValue, letter] at key ⊢
  dsimp only [Layer.eval] at key
  generalize Forest.pantsBraid D.mul D.braid (nest (fun _ => D.obj) (PUnit.unit :: L)) = g' at key ⊢
  simp only [Forest.pantsBraidBehind]
  generalize Forest.pantsBraid D.mul D.braid (nest (fun _ => D.obj) L) = g at key ⊢
  generalize tensorIso (Iso.refl (𝟙 D.obj)) g = g₁ at key ⊢
  generalize compTensorLeft D.obj (swapHead D.obj D.obj (nest (fun _ => D.obj) L))
    (Forest.pantsHead D.mul (nest (fun _ => D.obj) L)) = C at key ⊢
  generalize Forest.pantsAssoc D.assoc (nest (fun _ => D.obj) L) = PA at key ⊢
  generalize Forest.pantsSlide D.mul (nest (fun _ => D.obj) L) = S at key ⊢
  simp only [Iso.trans_hom, Iso.symm_hom] at key ⊢
  calc _ = _ := by bicategory
    _ = _ := key
    _ = _ := by bicategory

/-- The hexagon at the head, in front of the slots of colours, for any braiding satisfying the
hexagon. -/
theorem headHexagon_slots (h : D.RigidityLaw) (c : D.mul ≅ braiding D.obj D.obj ≫ D.mul)
    (hc : BalancedPseudomonoid.HexagonLaw N.symmetric.hexagonators D.mul D.assoc c) (q : ℕ) :
    Forest.HeadHexagon D.assoc c (Forest.slots D.obj q) := by
  have e : ∀ q : ℕ, Forest.slots D.obj q =
      nest (letterValue.{w, v, u₁, 0} D) (List.replicate q letter) := fun q => by
    induction q with
    | zero => rfl
    | succ q ih => simp only [Forest.slots, List.replicate_succ, ih]
  rw [e]
  exact headHexagon_nest { D with braid := c } h hc _

/-- With the second hexagon, the reverse braiding satisfies the hexagon at the head. -/
theorem headHexagon_reverseBraid (h : D.RigidityLaw)
    (h' : BalancedPseudomonoid.HexagonLaw' N.symmetric.hexagonators D.mul D.assoc D.braid) (q : ℕ) :
    Forest.HeadHexagon D.assoc
      (Planar.reverseBraid N.symmetric.syllepsis D.mul D.braid :
        D.mul ≅ braiding D.obj D.obj ≫ D.mul) (Forest.slots D.obj q) :=
  headHexagon_slots D h _ (Planar.hexagonLaw_reverseBraid N.sylleptic.compatR h') q

end BordismPresentation.Push
