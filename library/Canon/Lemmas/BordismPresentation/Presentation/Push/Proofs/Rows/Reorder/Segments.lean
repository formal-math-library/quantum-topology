/-
Twists of segments of a component carried along exchanges of its pairs.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Planar.Bridge
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Rows.Reorder.Moves

/-!
# Segments past an exchange of pairs

A twist of segments in front of two pair layers, scanned along either order, passes the exchange
of the two pairs.  So the exchanges among the pairs of a component carry the twists of segments
of its row to such twists, whatever stands behind.

## Main definitions

* `Push.rowLoops`: the automorphisms of a state given by twists of segments of its newest row.

## Main results

* `Push.rowLoops_swapAt`: an exchange carries them to themselves.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open Canon.SymmetricMonoidalBicategoryData (Layer)

noncomputable section

namespace BordismPresentation.Push

open MappingClass

attribute [local instance] Canon.Bridge.symMon

variable {N : SymMonBicat.{w, v, u₁}} (D : ModularObjectData N) {q : ℕ}

/-- The automorphisms of a state given by twists of segments of the row of its newest colour. -/
abbrev rowLoops (ps : List (Fin q × Fin q)) (g : ℕ) (L : List PUnit.{u + 1}) :
    Subgroup (Aut ((⟨q + 1, constNest 0 L, loops q g ++ olderPairs ps⟩ : State L).value D)) :=
  (frontSegments D ps g L).map (endsHom D (loops q g ++ olderPairs ps) (constNest 0 L))

variable {D}

/-- A cell of pairs scanned through a further pair is that cell behind the pair. -/
theorem scanPair_cell {B : Type*} [Bicategory B] {W W₁ Q U : B} {ℓ : W ⟶ W₁} {O₁ : W₁ ⟶ Q}
    {O : W ⟶ Q} {P : Q ⟶ Q} {X Y : Q ⟶ Q} {d : Q ⟶ U} (c : ℓ ≫ O₁ ≅ O ≫ P) (k : X ⟶ Y) :
    ℓ ◁ O₁ ◁ (k ▷ d) ≫ ((α_ ℓ O₁ (Y ≫ d)).symm ≪≫ whiskerRightIso c _ ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso O (α_ P Y d).symm).hom =
      ((α_ ℓ O₁ (X ≫ d)).symm ≪≫ whiskerRightIso c _ ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso O (α_ P X d).symm).hom ≫ O ◁ (P ◁ k) ▷ d := by
  dsimp [whiskerLeftIso, whiskerRightIso]
  calc _ = 𝟙 _ ⊗≫ ((ℓ ≫ O₁) ◁ (k ▷ d) ≫ c.hom ▷ (Y ≫ d)) ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [whisker_exchange]; bicategory

/-- A cell of the first of two portions, behind a further factor. -/
theorem cons_portion {B : Type*} [Bicategory B] {a : B} {P X X' Y Z Z' : a ⟶ a} (A : X ≅ Z ≫ Y)
    (A' : X' ≅ Z' ≫ Y) (k : Z ⟶ Z') :
    P ◁ (A.hom ≫ k ▷ Y ≫ A'.inv) = (whiskerLeftIso P A ≪≫ (α_ P Z Y).symm).hom ≫
      (P ◁ k) ▷ Y ≫ (whiskerLeftIso P A' ≪≫ (α_ P Z' Y).symm).inv := by
  simp

/-- A cell of two factors in front of the first of two portions. -/
theorem head_portion {B : Type*} [Bicategory B] {a : B} {P P' Q Q' X Z Y : a ⟶ a}
    (R : P ≫ Q ≅ Q' ≫ P') (A : X ≅ Z ≫ Y) :
    (whiskerLeftIso P (whiskerLeftIso Q A ≪≫ (α_ _ _ _).symm) ≪≫ (α_ P (Q ≫ Z) Y).symm).hom ≫
        ((α_ P Q Z).symm ≪≫ whiskerRightIso R Z ≪≫ α_ Q' P' Z).hom ▷ Y ≫
        (whiskerLeftIso Q' (whiskerLeftIso P' A ≪≫ (α_ _ _ _).symm) ≪≫
          (α_ Q' (P' ≫ Z) Y).symm).inv =
      (α_ P Q X).inv ≫ R.hom ▷ X ≫ (α_ Q' P' X).hom := by
  dsimp [whiskerLeftIso, whiskerRightIso]
  calc _ = 𝟙 _ ⊗≫ ((P ≫ Q) ◁ A.hom ≫ R.hom ▷ (Z ≫ Y)) ⊗≫ Q' ◁ P' ◁ A.inv ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ R.hom ▷ X ⊗≫ Q' ◁ P' ◁ (A.hom ≫ A.inv) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; bicategory
    _ = _ := by rw [Iso.hom_inv_id]; bicategory

/-- A cell of the pairs behind a further pair of the component is that cell scanned through it. -/
theorem loopsCell_cons (L : List PUnit.{u + 1}) (ps : List (Fin q × Fin q)) {g g' : ℕ}
    (κ : pairsRun D (loops q g) ⟶ pairsRun D (loops q g')) :
    layerValue D (.pair L) ◁ loopsCell (PUnit.unit :: PUnit.unit :: L) ps κ ≫
        (stateCell D (.of (.pair L)) ⟨q + 1, constNest 0 (PUnit.unit :: PUnit.unit :: L),
          loops q g' ++ olderPairs ps⟩).hom =
      (stateCell D (.of (.pair L)) ⟨q + 1, constNest 0 (PUnit.unit :: PUnit.unit :: L),
          loops q g ++ olderPairs ps⟩).hom ≫
        loopsCell (g := g + 1) (g' := g' + 1) L ps
          (Forest.pairAct D.mul (D.unit ≫ D.comul) (0 : Fin (q + 1)) 0 ◁ κ) := by
  refine (scanPair_cell (scanActCell D (.of (.pair L))
    (constNest (0 : Fin (q + 1)) (PUnit.unit :: PUnit.unit :: L))) _).trans ?_
  refine congrArg (fun z => _ ≫ _ ◁ z ▷ _) ?_
  exact cons_portion (P := Forest.pairAct D.mul (D.unit ≫ D.comul) (0 : Fin (q + 1)) 0)
    (pairsRunAppend D _ _) (pairsRunAppend D _ _) κ

/-- The exchange at the head on the tails. -/
theorem loopsCell_head (L : List PUnit.{u + 1}) (ps : List (Fin q × Fin q)) (g : ℕ) :
    loopsCell.{w, v, u₁, u} L ps (swapAt D q (g + 2) 0).hom =
      tailCell (constNest (0 : Fin (q + 1)) L)
        (reorderCell D 0 0 0 0 (loops q g ++ olderPairs ps)) := by
  refine congrArg (fun z => _ ◁ z ▷ _) ?_
  exact head_portion ((ColourMap.pair D (0 : Fin (q + 1)) 0).pairNat 0 0)
    (pairsRunAppend D (loops q g) (olderPairs ps))

variable (hl : HasLayerLaws.{w, v, u₁, u} D) (he : HasEndsLaws.{w, v, u₁, u} D)
  (ps : List (Fin q × Fin q))
include hl he

/-- **An exchange of two pairs of a component carries the twists of segments of its row** to such
twists. -/
theorem rowLoops_swapAt : ∀ (g j : ℕ), j + 2 ≤ g → ∀ (L : List PUnit.{u + 1})
    {z : Aut ((⟨q + 1, constNest 0 L, loops q g ++ olderPairs ps⟩ : State L).value D)},
    z ∈ rowLoops D ps g L → ∃ z' ∈ rowLoops D ps g L,
      z.hom ≫ loopsCell L ps (swapAt D q g j).hom =
        loopsCell L ps (swapAt D q g j).hom ≫ z'.hom
  | g + 2, 0, _, L, _, ⟨x, hx, rfl⟩ => by
    let f : Layer RibbonLayer (PUnit.unit :: PUnit.unit :: L)
        (PUnit.unit :: PUnit.unit :: PUnit.unit :: PUnit.unit :: L) :=
      .cons PUnit.unit (.cons PUnit.unit (.of (.pair L)))
    let K := constNest (0 : Fin (q + 1)) (PUnit.unit :: PUnit.unit :: PUnit.unit :: PUnit.unit :: L)
    let rest := loops q g ++ olderPairs ps
    refine ⟨endsHom D _ _ (scanEnds D f ⟨q + 1, K, rest⟩ x), ⟨_,
      frontSegments_mapped_le (hl.colours (q + 1)) ps g (ν := scanMove D f K)
        (isStable_scanMove hl f K) ⟨x, hx, rfl⟩, rfl⟩, ?_⟩
    rw [loopsCell_head]
    have h₁ := endsHom_pair D ((0 : Fin (q + 1)), 0) ((0, 0) :: rest) (constNest 0 L) x
    have h₂ := endsHom_pair D ((0 : Fin (q + 1)), 0) rest
      (L := PUnit.unit :: PUnit.unit :: L) (constNest 0 (PUnit.unit :: PUnit.unit :: L)) x
    have h₃ := endsHom_pair D ((0 : Fin (q + 1)), 0) ((0, 0) :: rest) (constNest 0 L)
      (scanEnds D f ⟨q + 1, K, rest⟩ x)
    refine (congrArg (· ≫ _) (h₁.trans (congrArg (fun y => _ ≫ _ ◁ y ≫ _) h₂))).trans ?_
    refine (reorder_pairLayers D 0 0 0 0 (constNest 0 L) rest
      (endsHom D rest K x).hom).trans ?_
    exact congrArg (fun y => _ ≫ y) ((congrArg (fun y => _ ≫ _ ◁ y ≫ _)
      (he.scan f ⟨q + 1, K, rest⟩ x).symm).trans h₃.symm)
  | g + 1, j + 1, hj, L, _, ⟨x, hx, rfl⟩ => by
    obtain ⟨_, ⟨x', hx', rfl⟩, e⟩ := rowLoops_swapAt g j (by omega)
      (PUnit.unit :: PUnit.unit :: L) ⟨x, hx, rfl⟩
    refine ⟨endsHom D _ _ x', ⟨x', hx', rfl⟩, ?_⟩
    have h₁ := endsHom_pair D ((0 : Fin (q + 1)), 0) (loops q g ++ olderPairs ps)
      (constNest 0 L) x
    have h₂ := endsHom_pair D ((0 : Fin (q + 1)), 0) (loops q g ++ olderPairs ps)
      (constNest 0 L) x'
    have hs := loopsCell_cons L ps (swapAt D q g j).hom
    have key : ∀ {W W' Q : N.carrier} {ℓ : W ⟶ W'} {X : W' ⟶ Q} {Y : W ⟶ Q} (s : ℓ ≫ X ≅ Y)
        {a b c : X ⟶ X} {d : Y ⟶ Y}, a ≫ c = c ≫ b → ℓ ◁ c ≫ s.hom = s.hom ≫ d →
        (s.inv ≫ ℓ ◁ a ≫ s.hom) ≫ d = d ≫ s.inv ≫ ℓ ◁ b ≫ s.hom := by
      intro W W' Q ℓ X Y s a b c d h₀ hc
      have hd : d = s.inv ≫ ℓ ◁ c ≫ s.hom :=
        (Iso.inv_hom_id_assoc s d).symm.trans (congrArg (s.inv ≫ ·) hc.symm)
      simp only [hd, Category.assoc, Iso.hom_inv_id_assoc]
      rw [← whiskerLeft_comp_assoc, h₀, whiskerLeft_comp_assoc]
    exact (congrArg (· ≫ _) h₁).trans
      ((key _ e hs).trans (congrArg (fun y => _ ≫ y) h₂.symm))

end BordismPresentation.Push
