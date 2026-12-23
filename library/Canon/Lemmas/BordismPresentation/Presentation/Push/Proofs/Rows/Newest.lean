/-
Rows of handles along maps which keep the newest colour.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Bouquet
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.CapMaps
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.Collide
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.PairCarries
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.MoveSquares.Carried

/-!
# Rows of handles along maps which keep the newest colour

The scans of a torus and of a row of handles commute with a map of colours which keeps the newest
colour and carries it compatibly with the merge, whatever it does to the older colours.  A join is
such a map.

## Main definitions

* `Push.keepingNewest`: a map of colours which keeps the newest.
* `Push.keptLoops`: the pairs of a component along it.

## Main results

* `Push.isCompatible_keptHandles`: the scan of a row of handles along it.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open Canon (BicatSquare)
open Canon.BicatSquare
open Canon.SymmetricMonoidalBicategoryData (Layers)

noncomputable section

namespace BordismPresentation.Push

attribute [local instance] Canon.Bridge.symMon

variable {N : SymMonBicat.{w, v, u₁}} {D : ModularObjectData N} {q r : ℕ} (f : Fin q → Fin (r + 1))
  (H : Forest.slots D.obj (q + 1) ⟶ Forest.slots D.obj (r + 1))
  (cH : ∀ c, Forest.Carries (Forest.act D.mul (q + 1) c)
    (Forest.act D.mul (r + 1) (Fin.cases 0 f c)) H)

/-- A map of colours which keeps the newest. -/
abbrev keepingNewest : ColourMap D (q + 1) (r + 1) :=
  ⟨Fin.cases 0 f, H, cH⟩

variable (hG : Forest.addAll D.unit (q + 1) ≫ (keepingNewest f H cH).hom ≅
  Forest.addAll D.unit (r + 1))

/-- Its square at the forest of one circle of the newest colour. -/
abbrev keptSquare :=
  Forest.mapSquare (keepingNewest f H cH) hG (newestLetter.{u} q)

/-- The pairs of a component along it. -/
def keptLoops : (g : ℕ) → BicatSquare (pairsRun D (loops q g)) (pairsRun D (loops r g)) H H
  | 0 => BicatSquare.id _
  | g + 1 => BicatSquare.paste (ColourMap.pairNat (keepingNewest f H cH) 0 0) (keptLoops g)

variable (h : D.RigidityLaw)
  (hm : IsCompatible
    (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 D.obj)) (cH 0)) (cH 0))
    (BicatSquare.paste (Forest.pantsHeadNat D.mul H) (cH 0))
    (Forest.merge D.mul D.assoc (q + 1) 0) (Forest.merge D.mul D.assoc (r + 1) 0))
include hm

set_option maxHeartbeats 400000 in
/-- The scan of a torus is natural in such a map. -/
theorem isCompatible_keptTorus :
    IsCompatible
      (BicatSquare.paste (idSides (pathValue D (torusPath.{w, v, u₁, u} D h)))
        (keptSquare.{w, v, u₁, u} f H cH hG))
      (BicatSquare.paste (keptSquare f H cH hG) (ColourMap.pairNat (keepingNewest f H cH) 0 0))
      (torusScan D h q) (torusScan D h r) := by
  have hp := Forest.isCompatible_passSelf D.braid D.assoc ((keepingNewest f H cH).carries 0) hm
  have m1 := Forest.isCompatible_mapSquare_merge (L := ([] : List PUnit.{u + 1})) D.assoc
    hG hm (PUnit.unit : NestColouring (q + 1) [])
  have k1 := Forest.isCompatible_mapSquare_keep (keepingNewest f H cH) hG
    (L := [letter.{u}, letter.{u}]) (L' := [letter.{u}]) (cs := newestLetter.{u} q)
    (col := ((0 : Fin (q + 1)), (0 : Fin (q + 1)), PUnit.unit))
    (S := Forest.mergeCell D.assoc 0 PUnit.unit)
    (S' := Forest.mergeCell D.assoc ((keepingNewest f H cH).toFun 0) PUnit.unit)
    (pantsLayerIso D ([] : List PUnit.{u + 1}))
  have h1 := k1 m1
  have m2 := Forest.isCompatible_mapSquare_merge (L := [letter.{u}]) D.assoc
    hG hm (newestLetter.{u} q)
  have k2 := Forest.isCompatible_mapSquare_keep (keepingNewest f H cH) hG
    (L := [letter.{u}, letter.{u}, letter.{u}]) (L' := [letter.{u}, letter.{u}])
    (cs := ((0 : Fin (q + 1)), (0 : Fin (q + 1)), PUnit.unit))
    (col := ((0 : Fin (q + 1)), (0 : Fin (q + 1)), (0 : Fin (q + 1)), PUnit.unit))
    (S := Forest.mergeCell D.assoc 0 (newestLetter.{u} q))
    (S' := Forest.mergeCell D.assoc ((keepingNewest f H cH).toFun 0) (newestLetter.{u} r))
    (pantsLayerIso D [letter.{u}])
  have h2 := k2 m2
  have hpass : ∀ n : ℕ,
      Forest.pairCarries D.mul D.assoc D.braid (D.unit ≫ D.comul) (0 : Fin (n + 1)) 0 0 =
        Forest.pairCarriesOf (D.unit ≫ D.comul) (Forest.passSelf D.mul D.assoc D.braid (n + 1) 0)
          (Forest.passSelf D.mul D.assoc D.braid (n + 1) 0) := fun n =>
    congrArg (fun z => Forest.pairCarriesOf (D.unit ≫ D.comul) z z)
      (dif_pos rfl : Forest.pass D.mul D.assoc D.braid (n + 1) 0 0 = _)
  have hc : IsCompatible
      (BicatSquare.paste
        (BicatSquare.tensor (BicatSquare.id (𝟙 D.obj))
          (ColourMap.pairNat (keepingNewest f H cH) 0 0))
        ((keepingNewest f H cH).carries 0))
      (BicatSquare.paste ((keepingNewest f H cH).carries 0)
        (ColourMap.pairNat (keepingNewest f H cH) 0 0))
      (Forest.pairCarries D.mul D.assoc D.braid (D.unit ≫ D.comul) (0 : Fin (q + 1)) 0 0)
      (Forest.pairCarries D.mul D.assoc D.braid (D.unit ≫ D.comul) (0 : Fin (r + 1)) 0 0) := by
    rw [ColourMap.pairNat, pairPass_eq, hpass, hpass]
    exact Forest.isCompatible_pairCarriesOf _ hp hp
  have hb := Forest.isCompatible_mapSquare_pair (L := ([] : List PUnit.{u + 1}))
    (F := (keepingNewest f H cH)) hG
    (D.unit ≫ D.comul) (0 : Fin (q + 1)) 0 (PUnit.unit : NestColouring (q + 1) [])
  rw [← pairPass_eq] at hb
  have h3 := Forest.isCompatible_mapSquare_lift
    (((isCompatible_idSides (pairLayerIso D ([] : List PUnit.{u + 1}))).pasteRight _).trans hb) hc
  have h0 : IsCompatible
      (BicatSquare.paste (idSides (𝟙 _)) (keptSquare.{w, v, u₁, u} f H cH hG))
      (BicatSquare.paste (keptSquare f H cH hG) (BicatSquare.id (keepingNewest f H cH).hom))
      (idSides (Forest.openForest D.mul D.unit (q + 1) (newestLetter.{u} q)))
      (idSides (Forest.openForest D.mul D.unit (r + 1) (newestLetter.{u} r))) := by
    rw [← id_id]
    exact (isCompatible_id_paste _).trans (isCompatible_paste_id _).symm
  have h4 := h3.compFaces (h2.compFaces (h1.compFaces h0))
  rw [paste_idSides, paste_idSides, paste_idSides] at h4
  let p₀ : Layers RibbonLayer [letter.{u}] [letter.{u}] :=
    .cons (.cons letter (.of (.pair ([] : List PUnit.{u + 1})))) (.cons (.of (.pants [letter.{u}]))
      (.cons (.of (.pants ([] : List PUnit.{u + 1}))) (.nil _)))
  have h5 : IsCompatible (BicatSquare.paste (idSides (pathValue D p₀))
        (keptSquare.{w, v, u₁, u} f H cH hG))
      (BicatSquare.paste (keptSquare f H cH hG)
        (BicatSquare.paste (ColourMap.pairNat (keepingNewest f H cH) 0 0)
          (BicatSquare.paste (BicatSquare.id (keepingNewest f H cH).hom)
            (BicatSquare.paste (BicatSquare.id (keepingNewest f H cH).hom)
              (BicatSquare.id (keepingNewest f H cH).hom)))))
      (pathOpenCell D p₀ (newestLetter.{u} q)) (pathOpenCell D p₀ (newestLetter.{u} r)) := h4
  exact h5.trans ((((((isCompatible_id_paste (BicatSquare.paste
      (BicatSquare.id (keepingNewest f H cH).hom)
        (BicatSquare.id (keepingNewest f H cH).hom))).trans
    (isCompatible_id_paste (BicatSquare.id (keepingNewest f H cH).hom))).pasteLeft
      (ColourMap.pairNat (keepingNewest f H cH) 0 0)).trans
    (isCompatible_paste_id (ColourMap.pairNat (keepingNewest f H cH) 0 0))).pasteLeft
      (keptSquare.{w, v, u₁, u} f H cH hG)))

/-- The scan of a row of handles is natural in such a map. -/
theorem isCompatible_keptHandles : ∀ g : ℕ,
    IsCompatible
      (BicatSquare.paste (idSides (pathValue D (handlesPath.{w, v, u₁, u} D h g)))
        (keptSquare.{w, v, u₁, u} f H cH hG))
      (BicatSquare.paste (keptSquare f H cH hG) (keptLoops f H cH g))
      (handlesScan D h q g) (handlesScan D h r g)
  | 0 => by
    rw [show idSides (pathValue D (handlesPath.{w, v, u₁, u} D h 0)) = BicatSquare.id _ from
      (id_id _).symm]
    exact (isCompatible_id_paste _).trans (isCompatible_paste_id _).symm
  | g + 1 =>
    ((isCompatible_idSides _).pasteRight _).trans <| by
      rw [← paste_idSides]
      exact (isCompatible_paste_assoc _ _ _).trans
        (((isCompatible_keptHandles g).pasteLeft _).trans
          ((isCompatible_paste_assoc _ _ _).symm.trans
            (((isCompatible_keptTorus f H cH hG h hm).pasteRight _).trans
              (isCompatible_paste_assoc _ _ _))))

end BordismPresentation.Push
