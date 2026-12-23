/-
The cells of layers at the head along maps of colours.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.LiftSquares

/-!
# Layers at the head along maps of colours

The merge, the exchange, the cup and the pair at the head of an open forest, in front of them any
cell of the layer, are carried along a map of colours whose squares commute with the merge, the
passage and the absorption of the colours involved.

## Main results

* `Push.Forest.isCompatible_mapSquare_merge`, `Push.Forest.isCompatible_mapSquare_exchange`,
  `Push.Forest.isCompatible_mapSquare_unit`, `Push.Forest.isCompatible_mapSquare_pair`.
-/

universe o w v u

open CategoryTheory Bicategory
open Canon Canon.SymmetricMonoidalBicategoryData BicatSquare

noncomputable section

namespace BordismPresentation.Push.Forest

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] {a : M}
  {m : tensorObj a a ⟶ a} {i : unit ⟶ a}
  (α : tensorHom m (𝟙 a) ≫ m ≅ (associator a a a).hom ≫ tensorHom (𝟙 a) m ≫ m)
  (l : tensorHom i (𝟙 a) ≫ m ≅ (leftUnitor a).hom) {q q' : ℕ} (F : ColourMap m q q')
  (h : addAll i q ≫ F.hom ≅ addAll i q') {L : List PUnit.{o + 1}}

/-- A carried cell keeping the slots is carried when followed by the unit of the slots. -/
theorem isCompatible_mapSquare_keep {L' : List PUnit.{o + 1}}
    {g g₀ : nest (letterObj a) L ⟶ nest (letterObj a) L'} (ι : g ≅ g₀)
    {cs : NestColouring q L'} {col : NestColouring q L}
    {S : g₀ ≫ openForest m i q cs ≅ openForest m i q col}
    {S' : g₀ ≫ openForest m i q' (cs.map F.toFun) ≅ openForest m i q' (col.map F.toFun)}
    (hS : BicatSquare.IsCompatible (BicatSquare.paste (BicatSquare.idSides g₀) (mapSquare F h cs))
      (mapSquare F h col) S S') :
    BicatSquare.IsCompatible (BicatSquare.paste (BicatSquare.idSides g) (mapSquare F h cs))
      (BicatSquare.paste (mapSquare F h col) (BicatSquare.id F.hom))
      (whiskerRightIso ι _ ≪≫ S ≪≫ (ρ_ _).symm) (whiskerRightIso ι _ ≪≫ S' ≪≫ (ρ_ _).symm) :=
  ((isCompatible_idSides ι).pasteRight _).trans (hS.trans (isCompatible_paste_id _).symm)

variable {F}

/-- The merge is carried. -/
theorem isCompatible_mapSquare_merge {c : Fin q}
    (hc : BicatSquare.IsCompatible
      (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 a)) (F.carries c)) (F.carries c))
      (BicatSquare.paste (pantsHeadNat m F.hom) (F.carries c))
      (merge m α q c) (merge m α q' (F.toFun c)))
    (cs : NestColouring q L) :
    BicatSquare.IsCompatible
      (BicatSquare.paste (BicatSquare.idSides (pantsHead m (nest (letterObj a) L)))
        (mapSquare F h (L := PUnit.unit :: L) (c, cs)))
      (mapSquare F h (L := PUnit.unit :: PUnit.unit :: L) (c, c, cs))
      (mergeCell α c cs) (mergeCell α (F.toFun c) (cs.map F.toFun)) := by
  have k := isCompatible_mergeCell α (s := mapSquare F h cs) (F.carries c) hc
  rw [stepSquare_mapSquare₂, pantsHeadNat_id, stepSquare_mapSquare,
    BicatSquare.paste_changeSides] at k
  have k' := k.changeSides
    (tensorIso (Iso.refl _) (tensorId a (nest (letterObj a) L)) ≪≫ tensorId a _) (Iso.refl _)
  rw [BicatSquare.changeSides_changeSides, BicatSquare.changeSides_changeSides] at k'
  simpa [BicatSquare.changeSides_refl] using k'

/-- The exchange is carried. -/
theorem isCompatible_mapSquare_exchange {c d : Fin q}
    {p : Carries (shift (act m q c)) (act m q c) (act m q d)}
    {p' : Carries (shift (act m q' (F.toFun c))) (act m q' (F.toFun c)) (act m q' (F.toFun d))}
    (hp : BicatSquare.IsCompatible
      (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 a)) (F.carries d)) (F.carries c))
      (BicatSquare.paste (F.carries c).shift (F.carries d)) p p')
    (cs : NestColouring q L) :
    BicatSquare.IsCompatible
      (BicatSquare.paste (BicatSquare.idSides (swapHead a a (nest (letterObj a) L)))
        (mapSquare F h (L := PUnit.unit :: PUnit.unit :: L) (d, c, cs)))
      (mapSquare F h (L := PUnit.unit :: PUnit.unit :: L) (c, d, cs))
      (exchangeCell p cs) (exchangeCell p' (cs.map F.toFun)) := by
  have k := isCompatible_exchangeCell (s := mapSquare F h cs) (F.carries c) (F.carries d) hp
  rw [swapHeadNat_id, stepSquare_mapSquare₂, stepSquare_mapSquare₂,
    BicatSquare.paste_changeSides] at k
  have k' := k.changeSides
    (tensorIso (Iso.refl _) (tensorId a (nest (letterObj a) L)) ≪≫ tensorId a _) (Iso.refl _)
  rw [BicatSquare.changeSides_changeSides, BicatSquare.changeSides_changeSides] at k'
  simpa [BicatSquare.changeSides_refl] using k'

/-- The cup is carried. -/
theorem isCompatible_mapSquare_unit {c : Fin q}
    (hc : BicatSquare.IsCompatible (BicatSquare.paste (cupHeadNat i F.hom) (F.carries c))
      (BicatSquare.id F.hom) (absorb m l q c) (absorb m l q' (F.toFun c)))
    (cs : NestColouring q L) :
    BicatSquare.IsCompatible
      (BicatSquare.paste (BicatSquare.idSides (cupHead i (nest (letterObj a) L)))
        (mapSquare F h (L := PUnit.unit :: L) (c, cs)))
      (mapSquare F h cs)
      (unitCell l c cs) (unitCell l (F.toFun c) (cs.map F.toFun)) := by
  have k := isCompatible_unitCell l (s := mapSquare F h cs) (F.carries c) hc
  rw [cupHeadNat_id, stepSquare_mapSquare, BicatSquare.paste_changeSides,
    BicatSquare.changeSides_refl] at k
  exact k

/-- The pair is carried. -/
theorem isCompatible_mapSquare_pair (k : unit ⟶ tensorObj a a) (c d : Fin q)
    (cs : NestColouring q L) :
    BicatSquare.IsCompatible
      (BicatSquare.paste (BicatSquare.idSides (coevHead k (nest (letterObj a) L)))
        (mapSquare F h (L := PUnit.unit :: PUnit.unit :: L) (c, d, cs)))
      (BicatSquare.paste (mapSquare F h cs) (pairSquare k (F.carries c) (F.carries d)))
      (pairCell k c d cs) (pairCell k (F.toFun c) (F.toFun d) (cs.map F.toFun)) := by
  have k' := isCompatible_pairCell k (s := mapSquare F h cs) (F.carries c) (F.carries d)
  rw [coevHeadNat_id, stepSquare_mapSquare₂, BicatSquare.paste_changeSides,
    BicatSquare.changeSides_refl] at k'
  exact k'

end BordismPresentation.Push.Forest
