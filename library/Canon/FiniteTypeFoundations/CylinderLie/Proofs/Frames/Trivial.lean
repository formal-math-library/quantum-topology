/-
A frame with trivial caps under its leaves is the product.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Decomp.Deletion
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Decomp.FramePlat
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Decomp.TwistPowers
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Frames.IdentityWord
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Frames.UnitLegs

/-!
# Frames with trivial caps

Trivial caps take the legs of the leaves of a frame to empty bands, on which its clasps with
leaves do nothing.  So what is left is the frame without leaves, the identity.

## Main results

* `FiniteTypeFoundations.CylinderLie.IsFrame.withCap_trivial`: with trivial caps under its leaves
  a frame is the product.
-/

open CategoryTheory MonoidalCategory TangleB TangleB.RibbonCat Braid
open Autonomous.WordCat (Slab IsPath)
open FiniteTypeFoundations.LinkedRings

noncomputable section

namespace FiniteTypeFoundations.CylinderLie

variable {g m : ℕ}

/-- The frame with trivial caps under its leaves is, in every slot, the frame without leaves. -/
theorem plug_one_capBody_frame (col : Fin m → LeafSite g m)
    (hW : IsPath (pairSigns (g + m))
      (platSlabs g (g + m) (frameTwists col) (frameCrossings col)) (pairSigns g)) :
    SlotEq (fun φ : ofList (pairSigns g) ⟶ ofList (pairSigns g) =>
        {x : CobordismClass g g | PresentsHom φ x})
      (plug (cup true) (cap' true) 1
        (capBody (platSlabs g (g + m) (frameTwists col) (frameCrossings col)) hW))
      (frameEnds g ≫ wordMap (frameCrossings (Fin.elim0 : Fin 0 → LeafSite g 0)) (frameBands g) ≫
        frameTops g) := by
  rw [capBody_frame, show frameCap col = fun i =>
    twistPowApp (frameTwists col (Fin.natAdd g i)) (pt true) ▷ pt false ≫ cap' true from
    funext fun i => by rw [twistPowApp_pt]; rfl]
  refine (plug_one_leafPlat (cup true) (cap' true) (fun σ B E => presentsHom_linkedPair' σ B E)
    _ _ _ _ (fun i => twistPowApp (frameTwists col (Fin.natAdd g i)))
    (fun i X => isEventFamily_twistPowApp _ X) fun i => twistPowApp_unit _).trans (.of_eq ?_)
  rw [braidMap_units col _ (by simp [legsLastBraid, carryCups, mul_assoc]) _ _
    (by simp [frameBands, length_legsList]; omega)
    (legsList_unit m)]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  obtain ⟨W, hWd⟩ : ∃ W, W = wordMap (frameCrossings (Fin.elim0 : Fin 0 → LeafSite g 0))
    (frameBands g) := ⟨_, rfl⟩
  rw [← hWd, whisker_exchange_assoc, ← whiskerLeft_comp_assoc, Category.assoc,
    Iso.inv_hom_id_assoc, emptyArcs_capsMany, MonoidalCategory.whiskerLeft_id]
  simp

/-- **With trivial caps under its leaves a frame is the product.** -/
theorem IsFrame.withCap_trivial {col : Fin m → LeafSite g m} {R : LagrangianClass g (g + m)}
    {X₁ : LagrangianClass m 0} (hR : IsFrame col R) (hX : IsSlotCap 1 X₁) :
    withCap R X₁ = idClass g := by
  obtain ⟨E, habs, hE⟩ := exists_presentsHom_plug g
  have h₀ := (isFrame_nil_idClass (g := g)).2
  have hid : PresentsHom (E ≫ plug (cup true) (cap' true) 1 (capBody _ h₀.isPath))
      (idClass g).1 := by
    refine habs ⟨_, h₀.isPath, ?_, h₀⟩
    rw [plug, braidMap_one, clasped_id, capBody]
    show _ = (ρ_ (ofList (pairSigns g))).inv ≫ ofList (pairSigns g) ◁ (𝟙 (𝟙_ RibbonCat) ≫
      𝟙 (𝟙_ RibbonCat)) ≫ ofList (pairSigns g) ◁ 𝟙 (𝟙_ RibbonCat) ≫ eqToHom _ ≫ _
    have c₀ : IsPath (S := RibbonCat.sig) (pairSigns g) [] (pairSigns g ++ []) :=
      (List.append_nil _).symm
    rw [Category.id_comp, MonoidalCategory.whiskerLeft_id, Category.id_comp, Category.id_comp,
      show (ρ_ (ofList (pairSigns g))).inv = ofWord [] c₀ from rfl,
      ofWord_nil_eqToHom (List.append_nil _).symm c₀]
    exact ((eqToHom_trans_assoc _ _ _).trans (Category.id_comp _)).symm
  have hm := hE (c := 1) hR.2 (by simpa using hX) hR.2.isPath
  have hval : ∀ {x y : ofList (pairSigns g) ⟶ ofList (pairSigns g)},
      SlotEq (fun φ : ofList (pairSigns g) ⟶ ofList (pairSigns g) =>
        {z : CobordismClass g g | PresentsHom φ z}) x y →
      {z : CobordismClass g g | PresentsHom (E ≫ x) z} = {z | PresentsHom (E ≫ y) z} :=
    fun {x y} h => by
      have e := h.comp_left E (𝟙_ _) (𝟙_ _) ((λ_ _).inv ≫ (ρ_ _).inv) ((ρ_ _).hom ≫ (λ_ _).hom)
      simpa using e
  have h1 := (hval ((plug_one_capBody_frame col hR.2.isPath).trans
    (plug_one_capBody_frame Fin.elim0 h₀.isPath).symm)).subset hm
  obtain ⟨W, hW, e, hb⟩ := h1
  obtain ⟨W', hW', e', hb'⟩ := hid
  exact Subtype.ext (hb.eq_of_ofWord_eq hb' fun _ _ => e.trans e'.symm)

end FiniteTypeFoundations.CylinderLie

end
