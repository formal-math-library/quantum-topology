import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.States.Reading
import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.States.LayerMap
import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.States.Layers
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Normal.RobustCongruence
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Normal.SwallowtailRobust

/-!
# The moves asked of a stage

Layers with a removal and inserting families for some colours have the moves at the head when a
congruence of cells of their paths contains the moves of exchanges, the interchanges and slides of
the removal and of every insertion, and straightens the zigzags of the first colour.  Robust cells
of elbow layers have them, and such a congruence pulls back to one of coloured layers with the
moves that the reading asks.

## Main definitions

* `CobordismLow.HasHeadMoves`: the moves at the head.
* `CobordismLow.colourMap`: coloured layers mapped to layers with these families.
* `CobordismLow.stageIns`, `CobordismLow.stageRem`: the families after one further colour.

## Main results

* `CobordismLow.hasHeadMoves_isRobust`: robust cells of elbow layers.
* `CobordismLow.FreeFramed.hasColouredMoves_pullback`: the pullback to coloured layers.
-/

namespace CobordismLow

open CategoryTheory Bicategory Canon Canon.SymmetricMonoidalBicategoryData
  SymmetricMonoidalBicategory Canon.SymmetricMonoidalComputad

universe w v u t

variable {O : Type t} {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]
  {obj : O → M} {a b : O} {G : List O → List O → Type t}
  {hom : ∀ {L L' : List O}, G L L' → (nest obj L ⟶ nest obj L')} {K : Type t}
  {e : tensorObj (obj a) (obj b) ⟶ unit} {d : K → (unit ⟶ tensorObj (obj a) (obj b))}

section Cells

variable {c : unit ⟶ tensorObj (obj a) (obj b)} {ins : ∀ L, G L (a :: b :: L)}
  {rem : ∀ L, G (a :: b :: L) L} (η : ∀ L, hom (ins L) ≅ coevHead c (nest obj L))
  (ε : ∀ L, hom (rem L) ≅ evHead e (nest obj L))

/-- A letter slides past an inserting layer. -/
abbrev insertSlide (x : O) (L : List O) :
    (Layers.cons (.cons x (.of (ins L)))
        (.cons (.swap x a (b :: L)) (.single (.cons a (.swap x b L))))).eval obj hom ≅
      (Layers.single (.of (ins (x :: L)))).eval obj hom :=
  whiskerRightIso (tensorIso (Iso.refl _) (η L)) _ ≪≫
    whiskerLeftIso _ (whiskerLeftIso _ (ρ_ _)) ≪≫ coevHeadSlide c (obj x) (nest obj L) ≪≫
      (η (x :: L)).symm ≪≫ (ρ_ _).symm

/-- A letter slides past a removing layer. -/
abbrev removeSlide (x : O) (L : List O) :
    (Layers.cons (.swap x a (b :: L))
        (.cons (.cons a (.swap x b L)) (.single (.of (rem (x :: L)))))).eval obj hom ≅
      (Layers.single (.cons x (.of (rem L)))).eval obj hom :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerRightIso (ε (x :: L)) _ ≪≫ ρ_ _)) ≪≫
    evHeadSlide e (obj x) (nest obj L) ≪≫ (tensorIso (Iso.refl _) (ε L)).symm ≪≫ (ρ_ _).symm

/-- The zigzag of an inserting layer on the first letter, straightened by a cusp. -/
abbrev straightenFst
    (φ' : SymmetricMonoidalBicategoryData.zigzagFst e (c ≫ braiding (obj a) (obj b)) ≅ 𝟙 (obj a))
    (L : List O) :
    (Layers.cons (.cons a (.of (ins L)))
        (.cons (.cons a (.swap a b L)) (.single (.of (rem (a :: L)))))).eval obj hom ≅
      (Layers.nil (G := G) (a :: L)).eval obj hom :=
  whiskerRightIso (tensorIso (Iso.refl _) (η L)) _ ≪≫
    whiskerLeftIso _ (whiskerLeftIso _ (whiskerRightIso (ε (a :: L)) _ ≪≫ ρ_ _)) ≪≫
      cuspFstHead φ' (nest obj L)

/-- The zigzag of an inserting layer on the second letter, straightened by a cusp. -/
abbrev straightenSnd
    (φ : SymmetricMonoidalBicategoryData.zigzagSnd e (c ≫ braiding (obj a) (obj b)) ≅ 𝟙 (obj b))
    (L : List O) :
    (Layers.cons (.of (ins (b :: L)))
        (.cons (.swap a b (b :: L)) (.single (.cons b (.of (rem L)))))).eval obj hom ≅
      (Layers.nil (G := G) (b :: L)).eval obj hom :=
  whiskerRightIso (η (b :: L)) _ ≪≫
    whiskerLeftIso _ (whiskerLeftIso _
      (whiskerRightIso (tensorIso (Iso.refl _) (ε L)) _ ≪≫ ρ_ _)) ≪≫
      cuspSndHead φ (nest obj L)

end Cells

variable {rem : ∀ L, G (a :: b :: L) L} {ins : K → ∀ L, G L (a :: b :: L)}

/-- A congruence has the moves at the head of the removal and of the inserting families, with
cusps of the colour `k₀`. -/
structure HasHeadMoves (ε : ∀ L, hom (rem L) ≅ evHead e (nest obj L))
    (η : ∀ k L, hom (ins k L) ≅ coevHead (d k) (nest obj L)) (k₀ : K)
    (φ' : SymmetricMonoidalBicategoryData.zigzagFst e (d k₀ ≫ braiding (obj a) (obj b)) ≅
      𝟙 (obj a))
    (φ : SymmetricMonoidalBicategoryData.zigzagSnd e (d k₀ ≫ braiding (obj a) (obj b)) ≅
      𝟙 (obj b))
    (P : ∀ {L L' : List O} {p q : Layers G L L'},
      (p.eval obj hom ≅ q.eval obj hom) → Prop) : Prop where
  /-- The cells form a congruence. -/
  congruence : IsLayerCongruence (obj := obj) (hom := hom) P
  /-- An exchange slides past a layer. -/
  slide (x y : O) {L L' : List O} (f : Layer G L L') : P ((Move.slide x y f).eval obj hom)
  /-- Two opposite exchanges cancel. -/
  involution (x y : O) (L : List O) : P ((Move.involution (G := G) x y L).eval obj hom)
  /-- The braid move. -/
  braid (x y z : O) (L : List O) : P ((Move.braid (G := G) x y z L).eval obj hom)
  /-- The removal commutes with a layer further to the right. -/
  natEv {L L' : List O} (f : Layer G L L') : P (removeInterchange ε f)
  /-- An insertion commutes with a layer further to the right. -/
  natIns (k : K) {L L' : List O} (f : Layer G L L') : P (insertInterchange (η k) f)
  /-- A letter slides past a removed pair. -/
  slideEv (x : O) (L : List O) : P (removeSlide ε x L)
  /-- A letter slides past an inserted pair. -/
  slideIns (k : K) (x : O) (L : List O) : P (insertSlide (η k) x L)
  /-- The zigzag on the first letter is straightened. -/
  zigzagFst (L : List O) : P (straightenFst (η k₀) ε φ' L)
  /-- The zigzag on the second letter is straightened. -/
  zigzagSnd (L : List O) : P (straightenSnd (η k₀) ε φ L)

section Stage

variable (G) in
/-- The removal after one further colour. -/
@[reducible]
def stageRem (rem : ∀ L, G (a :: b :: L) L) (L : List O) :
    InsertLayer a b G (a :: b :: L) L :=
  .old (rem L)

variable (G) in
/-- The inserting families after one further colour, which is `none`. -/
@[reducible]
def stageIns (ins : K → ∀ L, G L (a :: b :: L)) :
    Option K → ∀ L, InsertLayer a b G L (a :: b :: L)
  | none, L => .ins L
  | some k, L => .old (ins k L)

variable (d) in
/-- The 1-morphisms of the colours after one further. -/
@[reducible]
def stageColour (d' : unit ⟶ tensorObj (obj a) (obj b)) :
    Option K → (unit ⟶ tensorObj (obj a) (obj b))
  | none => d'
  | some k => d k

/-- The layers of the inserting families name their 1-morphisms. -/
@[reducible]
def stageIso (η : ∀ k L, hom (ins k L) ≅ coevHead (d k) (nest obj L))
    (d' : unit ⟶ tensorObj (obj a) (obj b)) :
    ∀ k L, InsertLayer.eval hom d' (stageIns G ins k L) ≅
      coevHead (stageColour d d' k) (nest obj L)
  | none, _ => Iso.refl _
  | some k, L => η k L

end Stage

section Base

variable {c : unit ⟶ tensorObj (obj a) (obj b)}
  {φ' : SymmetricMonoidalBicategoryData.zigzagFst e (c ≫ braiding (obj a) (obj b)) ≅ 𝟙 (obj a)}
  {φ : SymmetricMonoidalBicategoryData.zigzagSnd e (c ≫ braiding (obj a) (obj b)) ≅ 𝟙 (obj b)}

/-- Robust cells of elbow layers have the moves at the head, the coevaluation being the only
colour, when the cusps satisfy the swallowtail. -/
theorem hasHeadMoves_isRobust (H : GaugeCoherent obj c) (hab : a ≠ b)
    (hsw : (zigzagCoevIso e (c ≫ braiding (obj a) (obj b))).hom ≫
        (c ≫ braiding (obj a) (obj b)) ◁ tensorHom₂ φ.hom (𝟙 (𝟙 (obj a))) =
      (c ≫ braiding (obj a) (obj b)) ◁ tensorHom₂ (𝟙 (𝟙 (obj b))) φ'.hom) :
    HasHeadMoves (K := PUnit.{t + 1}) (hom := ElbowLayer.eval obj e c) (rem := ElbowLayer.ev)
      (ins := fun _ => ElbowLayer.coev) (d := fun _ => c) (fun _ => Iso.refl _)
      (fun _ _ => Iso.refl _) PUnit.unit φ' φ (fun {_ _ _ _} m => PairNormal.IsRobust φ m) := by
  have hR : ∀ {L L' : List O} {p q : Layers (ElbowLayer a b) L L'} (m : ElbowMove a b p q),
      PairNormal.IsRobust φ (m.eval (ElbowIsos.ofCusps φ' φ)) := fun m =>
    PairNormal.isRobust_of_swallowtail H hab hsw m
  refine ⟨PairNormal.isLayerCongruence_isRobust H hab, fun x y _ _ f => hR (.ofMove (.slide x y f)),
    fun x y L => hR (.ofMove (.involution x y L)),
    fun x y z L => hR (.ofMove (.braid x y z L)), fun f => ?_, fun _ _ _ f => ?_,
    fun x L => ?_, fun _ x L => ?_, fun L => ?_, fun L => ?_⟩
  · convert hR (.natEv f) using 1
    ext
    simp [removeNat, ElbowMove.eval]
  · convert hR (.natCoev f) using 1
    ext
    simp [insertNat, ElbowMove.eval]
  · convert hR (.slideEv x L) using 1
    ext
    simp [ElbowMove.eval, ElbowIsos.ofCusps, tensorIso_refl]
  · convert hR (.slideCoev x L) using 1
    ext
    simp [ElbowMove.eval, ElbowIsos.ofCusps, tensorIso_refl]
  · convert hR (.zigzagFst L) using 1
    ext
    simp [ElbowMove.eval, ElbowIsos.ofCusps, tensorIso_refl]
  · convert hR (.zigzagSnd L) using 1
    ext
    simp [ElbowMove.eval, ElbowIsos.ofCusps, tensorIso_refl]

end Base

/-- Coloured layers mapped to layers with a removal and inserting families. -/
@[reducible]
def colourMap (ε : ∀ L, hom (rem L) ≅ evHead e (nest obj L))
    (η : ∀ k L, hom (ins k L) ≅ coevHead (d k) (nest obj L)) :
    LayerMap (ColourLayer.eval obj e d) hom where
  map f := match f with
    | .ev L => rem L
    | .ins k L => ins k L
  iso f := match f with
    | .ev L => ε L
    | .ins k L => η k L

end CobordismLow

namespace CobordismLow.FreeFramed

open CategoryTheory Bicategory Canon Canon.SymmetricMonoidalBicategoryData
  SymmetricMonoidalBicategory Canon.SymmetricMonoidalComputad
open Canon.Bord2.Oriented (Point)

universe w v u

variable {ι : Type} {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]
  {I : (colouredCusps ι).Interpretation M} {G : List Point → List Point → Type}
  {hom : ∀ {L L' : List Point}, G L L' → (nest I.obj L ⟶ nest I.obj L')}
  {rem : ∀ L, G (Point.plus :: Point.minus :: L) L}
  {ins : Option ι → ∀ L, G L (Point.plus :: Point.minus :: L)}
  {ε : ∀ L, hom (rem L) ≅ evHead (colouredEv I) (nest I.obj L)}
  {η : ∀ k L, hom (ins k L) ≅ coevHead (colouredInsert I k) (nest I.obj L)}
  {φ' : SymmetricMonoidalBicategoryData.zigzagFst (colouredEv I)
    (colouredInsert I none ≫ braiding (I.obj Point.plus) (I.obj Point.minus)) ≅
      𝟙 (I.obj Point.plus)}
  {φ : SymmetricMonoidalBicategoryData.zigzagSnd (colouredEv I)
    (colouredInsert I none ≫ braiding (I.obj Point.plus) (I.obj Point.minus)) ≅
      𝟙 (I.obj Point.minus)}
  {P : ∀ {L L' : List Point} {p q : Layers G L L'},
    (p.eval I.obj hom ≅ q.eval I.obj hom) → Prop}

/-- A congruence with the moves at the head gives, pulled back, one with the moves that the
reading of coloured cusps asks. -/
theorem hasColouredMoves_pullback (h : CobordismLow.HasHeadMoves ε η none φ' φ P) :
    HasColouredMoves φ' φ (fun {_ _ _ _} m => (colourMap ε η).pullback P m) where
  congruence := (colourMap ε η).isLayerCongruence_pullback h.congruence
  slide x y _ _ f := (colourMap ε η).pullback_slide.2 (h.slide x y _)
  involution x y L := (colourMap ε η).pullback_involution.2 (h.involution x y L)
  braid x y z L := (colourMap ε η).pullback_braid.2 (h.braid x y z L)
  natEv {_ _} f := by
    have k := ((colourMap ε η).pullback_removeInterchange (P := P) (rem := ColourLayer.ev)
      (fun _ => Iso.refl _) (f := f)).2 (by
        convert h.natEv ((colourMap ε η).layer f) using 1
        ext
        simp [removeNat])
    convert k using 1
    ext
    simp [removeNat]
  natIns j {_ _} f := by
    have k := ((colourMap ε η).pullback_insertInterchange (P := P) (ins := ColourLayer.ins j)
      (fun _ => Iso.refl _) (f := f)).2 (by
        convert h.natIns j ((colourMap ε η).layer f) using 1
        ext
        simp [insertNat])
    convert k using 1
    ext
    simp [insertNat]
  slideEv x L := by
    change P _
    convert h.slideEv x L using 1
    ext
    simp [LayerMap.pathIso, LayerMap.layerIso, tensorIso_refl]
  slideIns j x L := by
    change P _
    convert h.slideIns j x L using 1
    ext
    simp [LayerMap.pathIso, LayerMap.layerIso, tensorIso_refl]
  zigzagFst L := by
    change P _
    convert h.zigzagFst L using 1
    ext
    simp [LayerMap.pathIso, LayerMap.layerIso, tensorIso_refl, ElbowMove.eval, ElbowIsos.ofCusps]
  zigzagSnd L := by
    change P _
    convert h.zigzagSnd L using 1
    ext
    simp [LayerMap.pathIso, LayerMap.layerIso, ElbowMove.eval, ElbowIsos.ofCusps]

end CobordismLow.FreeFramed
