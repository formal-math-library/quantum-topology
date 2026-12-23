/-
Planar loops carried along pushes of maps of colours.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.DropMoves
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Planar.Bridge
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Planar.MapsNatural

/-!
# Twists of segments along pushes

A map of colours carries each pair to the pair of the images, so it commutes with putting in the
pairs at their ends.  Hence the push along such a map carries an automorphism given by the ends to
the mapped one, and when the map carries exchanges it carries planar loops of a state to twists of
segments of the ends of the image.

## Main results

* `Push.pairCell_map`: a pair along a map of colours.
* `Push.endsMove_endsMapped`: mapped ends with the pairs put in.
* `Push.endsHom_pushCell`: pushes carry automorphisms given by the ends to the mapped ones.
* `Push.DropMove.exists_segments_endsHom`: a good map carries planar loops to twists of segments.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open Canon (BicatSquare)
open Canon.SymmetricMonoidalBicategoryData (nest coevHead)

noncomputable section

namespace BordismPresentation.Push

open MappingClass

attribute [local instance] Canon.Bridge.symMon

variable {N : SymMonBicat.{w, v, u₁}} {D : ModularObjectData N} {q r : ℕ} (F : ColourMap D q r)
  (h : Forest.addAll D.unit q ≫ F.hom ≅ Forest.addAll D.unit r) {L : List PUnit.{u + 1}}

/-- A pair at the head is carried to the pair of the images. -/
theorem pairCell_map (a b : Fin q) (cs : NestColouring q L) :
    Forest.pairCell (i := D.unit) (m := D.mul) (D.unit ≫ D.comul) (F.toFun a) (F.toFun b)
        (cs.map F.toFun) =
      whiskerLeftIso _
          (Forest.mapCell F h (L := PUnit.unit :: PUnit.unit :: L) (a, b, cs)).symm ≪≫
        (α_ _ _ _).symm ≪≫
        whiskerRightIso
          (Forest.pairCell (i := D.unit) (m := D.mul) (D.unit ≫ D.comul) a b cs) _ ≪≫
        α_ _ _ _ ≪≫ whiskerLeftIso _ (F.pairNat a b).symm ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (Forest.mapCell F h cs) _ := by
  have k := Forest.isCompatible_mapSquare_pair (F := F) (i := D.unit) h (D.unit ≫ D.comul) a b cs
  rw [← pairPass_eq] at k
  exact Forest.eq_of_mapSquare (L' := PUnit.unit :: PUnit.unit :: L) (G := F) (h := h) (hG := h)
    (cs := (a, b, cs)) (col := cs) (σ := (F.pairNat a b).symm) k

/-- The pairs and the cell of the map, behind an open forest. -/
def pairsMapIso (ps : List (Fin q × Fin q)) (cs : NestColouring q L) :
    (Forest.openForest D.mul D.unit q cs ≫ pairsRun D ps) ≫ F.hom ≅
      Forest.openForest D.mul D.unit r (cs.map F.toFun) ≫ pairsRun D (F.mapPairs ps) :=
  α_ _ _ _ ≪≫ whiskerLeftIso _ (F.pairsNat ps).symm ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (Forest.mapCell F h cs) _

/-- **Mapped ends with the pairs put in are the ends with the pairs put in, mapped.** -/
theorem endsMove_endsMapped : ∀ (ps : List (Fin q × Fin q)) {L : List PUnit.{u + 1}}
    (cs : NestColouring q L)
    (x : Aut (Forest.openForest D.mul D.unit q (endsColouring ps cs))),
    (endsMove D (F.mapPairs ps) (cs.map F.toFun)).pull (endsMapped D F h ps cs x) =
      carryHom (pairsMapIso F h ps cs) (afterHom _ F.hom ((endsMove D ps cs).pull x))
  | [], L, cs, x => by
    have key : ∀ {B : Type u₁} [Bicategory.{w, v} B] {Y X X' : B} {f : Y ⟶ X} {F : X ⟶ X'}
        {g : Y ⟶ X'} (m : f ≫ F ≅ g),
        (λ_ g ≪≫ (ρ_ g).symm : 𝟙 Y ≫ g ≅ g ≫ 𝟙 X') =
          whiskerLeftIso (𝟙 Y) m.symm ≪≫ (α_ _ _ _).symm ≪≫
            whiskerRightIso (λ_ f ≪≫ (ρ_ f).symm) F ≪≫
            (α_ _ _ _ ≪≫ whiskerLeftIso f (ρ_ F ≪≫ (λ_ F).symm).symm ≪≫ (α_ _ _ _).symm ≪≫
              whiskerRightIso m (𝟙 X')) := by
      intro B _ Y X X' f F g m
      refine Iso.ext ?_
      dsimp [whiskerLeftIso, whiskerRightIso]
      calc _ = 𝟙 _ ⊗≫ (m.inv ≫ m.hom) ⊗≫ 𝟙 _ := by rw [Iso.inv_hom_id]; bicategory
        _ = _ := by bicategory
    exact (Move.pull_mapped (Forest.mapCell F h cs) (pairsMapIso F h [] cs)
      (λ_ _ ≪≫ (ρ_ _).symm) (key (Forest.mapCell F h cs)) x).symm
  | p :: ps, L, cs, x => by
    have key : ∀ {B : Type u₁} [Bicategory.{w, v} B] {Y Y' X X' : B} {k : Y' ⟶ Y}
        {O₂ : Y ⟶ X} {O : Y' ⟶ X} {O₂' : Y ⟶ X'} {O' : Y' ⟶ X'} {E : X ⟶ X} {E' : X' ⟶ X'}
        {R : X ⟶ X} {R' : X' ⟶ X'} {F : X ⟶ X'} (c : k ≫ O₂ ≅ O ≫ E) (c' : k ≫ O₂' ≅ O' ≫ E')
        (m₂ : O₂ ≫ F ≅ O₂') (m : O ≫ F ≅ O') (π : F ≫ E' ≅ E ≫ F) (n : F ≫ R' ≅ R ≫ F),
        c' = whiskerLeftIso k m₂.symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso c F ≪≫ α_ _ _ _ ≪≫
          whiskerLeftIso O π.symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso m E' →
        ((α_ _ _ _).symm ≪≫ whiskerRightIso c' R' ≪≫ α_ _ _ _ :
            k ≫ O₂' ≫ R' ≅ O' ≫ E' ≫ R') =
          whiskerLeftIso k (α_ _ _ _ ≪≫ whiskerLeftIso O₂ n.symm ≪≫ (α_ _ _ _).symm ≪≫
              whiskerRightIso m₂ R').symm ≪≫
            (α_ _ _ _).symm ≪≫
            whiskerRightIso ((α_ _ _ _).symm ≪≫ whiskerRightIso c R ≪≫ α_ _ _ _) F ≪≫
            (α_ _ _ _ ≪≫ whiskerLeftIso O
                ((α_ _ _ _).symm ≪≫ whiskerRightIso π R' ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso E n ≪≫
                  (α_ _ _ _).symm).symm ≪≫
              (α_ _ _ _).symm ≪≫ whiskerRightIso m (E' ≫ R')) := by
      intro B _ Y Y' X X' k O₂ O O₂' O' E E' R R' F c c' m₂ m π n hc
      subst hc
      refine Iso.ext ?_
      dsimp [whiskerLeftIso, whiskerRightIso]
      symm
      calc _ = 𝟙 _ ⊗≫ k ◁ m₂.inv ▷ R' ⊗≫ ((k ≫ O₂) ◁ n.hom ≫ c.hom ▷ (R ≫ F)) ⊗≫
            O ◁ E ◁ n.inv ⊗≫ O ◁ π.inv ▷ R' ⊗≫ m.hom ▷ (E' ≫ R') ⊗≫ 𝟙 _ := by bicategory
        _ = 𝟙 _ ⊗≫ k ◁ m₂.inv ▷ R' ⊗≫ c.hom ▷ (F ≫ R') ⊗≫
            O ◁ E ◁ (n.hom ≫ n.inv) ⊗≫ O ◁ π.inv ▷ R' ⊗≫ m.hom ▷ (E' ≫ R') ⊗≫ 𝟙 _ := by
          rw [whisker_exchange]; bicategory
        _ = _ := by rw [Iso.hom_inv_id]; bicategory
    have e := endsMove_endsMapped ps (L := PUnit.unit :: PUnit.unit :: L) (p.1, p.2, cs) x
    rw [endsMove, Move.pull_comp]
    refine (Move.pull_comp _ _ _).trans ((congrArg _ e).trans
      (Move.pull_mapped _ (pairsMapIso F h (p :: ps) cs) _ ?_ _).symm)
    exact key _ _ _ _ (F.pairNat p.1 p.2) (F.pairsNat ps) (pairCell_map F h p.1 p.2 cs)

/-- **The push along a map of colours carries automorphisms given by the ends to the mapped
ones.** -/
theorem endsHom_pushCell (d : Forest.dropAll D.counit q ⟶ F.hom ≫ Forest.dropAll D.counit r)
    (ps : List (Fin q × Fin q)) (cs : NestColouring q L)
    (x : Aut (Forest.openForest D.mul D.unit q (endsColouring ps cs))) :
    (endsHom D ps cs x).hom ≫ F.pushCell h cs ps d =
      F.pushCell h cs ps d ≫
        (endsHom D (F.mapPairs ps) (cs.map F.toFun) (endsMapped D F h ps cs x)).hom := by
  have key : ∀ {B : Type u₁} [Bicategory.{w, v} B] {Y X X' U : B} {O : Y ⟶ X} {O' : Y ⟶ X'}
      {P : X ⟶ X} {P' : X' ⟶ X'} {F : X ⟶ X'} {E : X ⟶ U} {E' : X' ⟶ U} (n : F ≫ P' ≅ P ≫ F)
      (m : O ≫ F ≅ O') (d : E ⟶ F ≫ E') (y : O ≫ P ⟶ O ≫ P),
      ((α_ O P E).inv ≫ y ▷ E ≫ (α_ O P E).hom) ≫ O ◁ (P ◁ d) ≫
          (whiskerLeftIso O ((α_ _ _ _).symm ≪≫ whiskerRightIso n.symm E' ≪≫ α_ _ _ _) ≪≫
            (α_ _ _ _).symm ≪≫ whiskerRightIso m _).hom =
        (O ◁ (P ◁ d) ≫
            (whiskerLeftIso O ((α_ _ _ _).symm ≪≫ whiskerRightIso n.symm E' ≪≫ α_ _ _ _) ≪≫
              (α_ _ _ _).symm ≪≫ whiskerRightIso m _).hom) ≫
          (α_ O' P' E').inv ≫
            ((α_ _ _ _ ≪≫ whiskerLeftIso O n.symm ≪≫ (α_ _ _ _).symm ≪≫
                whiskerRightIso m P').inv ≫ y ▷ F ≫
              (α_ _ _ _ ≪≫ whiskerLeftIso O n.symm ≪≫ (α_ _ _ _).symm ≪≫
                whiskerRightIso m P').hom) ▷ E' ≫ (α_ _ _ _).hom := by
    intro B _ Y X X' U O O' P P' F E E' n m d y
    generalize hi : (α_ _ _ _ ≪≫ whiskerLeftIso O n.symm ≪≫ (α_ _ _ _).symm ≪≫
      whiskerRightIso m P' : (O ≫ P) ≫ F ≅ O' ≫ P') = i
    have hq : (whiskerLeftIso O ((α_ _ _ _).symm ≪≫ whiskerRightIso n.symm E' ≪≫ α_ _ _ _) ≪≫
        (α_ _ _ _).symm ≪≫ whiskerRightIso m _).hom =
        𝟙 (O ≫ P ≫ F ≫ E') ⊗≫ i.hom ▷ E' ⊗≫ 𝟙 (O' ≫ P' ≫ E') := by
      subst hi
      dsimp [whiskerLeftIso, whiskerRightIso]
      bicategory
    rw [hq]
    calc
      _ = 𝟙 _ ⊗≫ (y ▷ E ≫ (O ≫ P) ◁ d) ⊗≫ i.hom ▷ E' ⊗≫ 𝟙 _ := by bicategory
      _ = 𝟙 _ ⊗≫ (O ≫ P) ◁ d ⊗≫ (i.hom ≫ i.inv) ▷ E' ⊗≫ y ▷ F ▷ E' ⊗≫ i.hom ▷ E' ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange, Iso.hom_inv_id]; bicategory
      _ = _ := by bicategory
  have e := endsMove_endsMapped F h ps cs x
  refine (key (F.pairsNat ps) (Forest.mapCell F h cs) d _).trans ?_
  exact congrArg (fun z : Aut (Forest.openForest D.mul D.unit r (cs.map F.toFun) ≫
      pairsRun D (F.mapPairs ps)) => F.pushCell h cs ps d ≫
    (α_ _ _ _).inv ≫ z.hom ▷ Forest.dropAll D.counit r ≫ (α_ _ _ _).hom) e.symm

variable {F} {h}

/-- **A map which carries exchanges carries twists of segments by its push.** -/
theorem DropMove.exists_segments_endsHom (hl : HasLayerLaws.{w, v, u₁, u} D) (M : DropMove D q r)
    (hM : M.map.IsBraidNatural D.unit D.braid D.assoc D.leftUnit) (ps : List (Fin q × Fin q))
    (cs : NestColouring q L)
    {x : Aut (Forest.openForest D.mul D.unit q (endsColouring ps cs))}
    (hx : x ∈ segments D (endsColouring ps cs)) :
    ∃ x' ∈ segments D (endsColouring (M.map.mapPairs ps) (cs.map M.map.toFun)),
      (endsHom D ps cs x).hom ≫ M.push cs ps =
        M.push cs ps ≫ (endsHom D (M.map.mapPairs ps) (cs.map M.map.toFun) x').hom :=
  ⟨_, endsMapped_mem_segments M.cups hM hl ps cs hx, endsHom_pushCell M.map M.cups M.drop ps cs x⟩

end BordismPresentation.Push
