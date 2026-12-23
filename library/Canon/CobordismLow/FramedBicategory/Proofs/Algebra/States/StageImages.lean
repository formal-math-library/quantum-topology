import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.States.Members
import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.States.StageMoves

/-!
# The moves of a stage on the layers of the one before

The layers of a stage are mapped into those of the next, which has one more colour. Members go
to members, so the moves at the head of the removal and of the old colours hold on the images.

## Main definitions

* `CobordismLow.oldMap`: the layers of a stage among those of the next.

## Main results

* `CobordismLow.Inserted.pullback_oldMap`: members go to members.
* `CobordismLow.HasHeadMoves.inserted_slideEv` and the other moves on the images.
-/

namespace CobordismLow

open CategoryTheory Bicategory Canon Canon.SymmetricMonoidalBicategoryData
  SymmetricMonoidalBicategory

universe w v u t

variable {O : Type t} {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]
  {obj : O → M} {a b : O} {G : List O → List O → Type t}
  {hom : ∀ {L L' : List O}, G L L' → (nest obj L ⟶ nest obj L')}
  {d : unit ⟶ tensorObj (obj a) (obj b)}
  {C : ∀ {L L' : List O} {p q : Layers G L L'}, (p.eval obj hom ≅ q.eval obj hom) → Prop}

variable (hom d) in
/-- The layers of a stage among those with one further inserted pair. -/
@[reducible]
def oldMap : LayerMap hom (InsertLayer.eval (a := a) (b := b) hom d) where
  map f := .old f
  iso _ := Iso.refl _

/-- The image of a layer is one. -/
theorem isImageLayer_layer : ∀ {L L' : List O} (g : Layer G L L'),
    IsImageLayer hom d ((oldMap hom d).layer g) g ((oldMap hom d).layerIso g)
  | _, _, .swap x y L => .swap x y L
  | _, _, .of f => .old f
  | _, _, .cons x g => .cons x (isImageLayer_layer g)

/-- The image of a path is one. -/
theorem isImage_path : ∀ {L L' : List O} (q : Layers G L L'),
    IsImage hom d ((oldMap hom d).path q) q ((oldMap hom d).pathIso q)
  | _, _, .nil L => .nil L
  | _, _, .cons g q => .cons (isImageLayer_layer g) (isImage_path q)

/-- A layer that is an image is the image. -/
theorem IsImageLayer.eq_layer {L L' : List O} {f : Layer (InsertLayer a b G) L L'}
    {g : Layer G L L'} {ι : f.eval obj (InsertLayer.eval hom d) ≅ g.eval obj hom}
    (h : IsImageLayer hom d f g ι) : f = (oldMap hom d).layer g := by
  induction h with
  | swap => rfl
  | old => rfl
  | cons x _ ih => exact congrArg (Layer.cons x) ih

/-- Members go to members. -/
theorem Inserted.pullback_oldMap {L L' : List O} {p q : Layers G L L'}
    {m : p.eval obj hom ≅ q.eval obj hom} (hm : C m) :
    (oldMap hom d).pullback (fun {_ _ _ _} κ => Inserted d C κ) m :=
  Inserted.of_image (isImage_path p) (isImage_path q) hm

namespace HasHeadMoves

variable {K : Type t} {e : tensorObj (obj a) (obj b) ⟶ unit}
  {c : K → (unit ⟶ tensorObj (obj a) (obj b))} {rem : ∀ L, G (a :: b :: L) L}
  {ins : K → ∀ L, G L (a :: b :: L)} {ε : ∀ L, hom (rem L) ≅ evHead e (nest obj L)}
  {η : ∀ k L, hom (ins k L) ≅ coevHead (c k) (nest obj L)} {k₀ : K}
  {φ' : SymmetricMonoidalBicategoryData.zigzagFst e (c k₀ ≫ braiding (obj a) (obj b)) ≅
    𝟙 (obj a)}
  {φ : SymmetricMonoidalBicategoryData.zigzagSnd e (c k₀ ≫ braiding (obj a) (obj b)) ≅
    𝟙 (obj b)}
  (h : HasHeadMoves ε η k₀ φ' φ (fun {_ _ _ _} m => C m))

include h

/-- Two opposite exchanges cancel. -/
theorem inserted_involution (x y : O) (L : List O) :
    Inserted d C ((Move.involution (G := InsertLayer a b G) x y L).eval obj
      (InsertLayer.eval hom d)) :=
  (oldMap hom d).pullback_involution.1 (Inserted.pullback_oldMap (h.involution x y L))

/-- The braid move. -/
theorem inserted_braid (x y z : O) (L : List O) :
    Inserted d C ((Move.braid (G := InsertLayer a b G) x y z L).eval obj
      (InsertLayer.eval hom d)) :=
  (oldMap hom d).pullback_braid.1 (Inserted.pullback_oldMap (h.braid x y z L))

/-- An exchange slides past the image of a layer. -/
theorem inserted_slide (x y : O) {L L' : List O} {f : Layer (InsertLayer a b G) L L'}
    {g : Layer G L L'} {ι : f.eval obj (InsertLayer.eval hom d) ≅ g.eval obj hom}
    (hf : IsImageLayer hom d f g ι) :
    Inserted d C ((Move.slide x y f).eval obj (InsertLayer.eval hom d)) := by
  obtain rfl := hf.eq_layer
  exact (oldMap hom d).pullback_slide.1 (Inserted.pullback_oldMap (h.slide x y g))

/-- The removal commutes with the image of a layer. -/
theorem inserted_natEv {L L' : List O} {f : Layer (InsertLayer a b G) L L'} {g : Layer G L L'}
    {ι : f.eval obj (InsertLayer.eval hom d) ≅ g.eval obj hom} (hf : IsImageLayer hom d f g ι) :
    Inserted d C (removeInterchange (rem := stageRem G rem)
      (hom := InsertLayer.eval (a := a) (b := b) hom d) ε f) := by
  obtain rfl := hf.eq_layer
  convert ((oldMap hom d).pullback_removeInterchange (P := fun {_ _ _ _} κ => Inserted d C κ)
    ε).1 (Inserted.pullback_oldMap (h.natEv g)) using 1
  ext
  simp [removeNat]

/-- An insertion of an old colour commutes with the image of a layer. -/
theorem inserted_natIns (k : K) {L L' : List O} {f : Layer (InsertLayer a b G) L L'}
    {g : Layer G L L'} {ι : f.eval obj (InsertLayer.eval hom d) ≅ g.eval obj hom}
    (hf : IsImageLayer hom d f g ι) :
    Inserted d C (insertInterchange (ins := stageIns G ins (some k))
      (hom := InsertLayer.eval (a := a) (b := b) hom d) (stageIso η d (some k)) f) := by
  obtain rfl := hf.eq_layer
  convert ((oldMap hom d).pullback_insertInterchange (P := fun {_ _ _ _} κ => Inserted d C κ)
    (η k)).1 (Inserted.pullback_oldMap (h.natIns k g)) using 1
  ext
  simp [insertNat]

/-- A letter slides past a removed pair. -/
theorem inserted_slideEv (x : O) (L : List O) :
    Inserted d C (removeSlide (rem := stageRem G rem)
      (hom := InsertLayer.eval (a := a) (b := b) hom d) ε x L) := by
  have k := Inserted.pullback_oldMap (d := d) (h.slideEv x L)
  change Inserted d C _ at k
  convert k using 1
  ext
  simp [LayerMap.pathIso, LayerMap.layerIso, tensorIso_refl]

/-- A letter slides past a pair of an old colour. -/
theorem inserted_slideIns (k : K) (x : O) (L : List O) :
    Inserted d C (insertSlide (ins := stageIns G ins (some k))
      (hom := InsertLayer.eval (a := a) (b := b) hom d) (stageIso η d (some k)) x L) := by
  have j := Inserted.pullback_oldMap (d := d) (h.slideIns k x L)
  change Inserted d C _ at j
  convert j using 1
  ext
  simp [LayerMap.pathIso, LayerMap.layerIso, tensorIso_refl]

/-- The zigzag on the first letter is straightened. -/
theorem inserted_zigzagFst (L : List O) :
    Inserted d C (straightenFst (ins := stageIns G ins (some k₀)) (rem := stageRem G rem)
      (hom := InsertLayer.eval (a := a) (b := b) hom d) (stageIso η d (some k₀)) ε φ' L) := by
  have j := Inserted.pullback_oldMap (d := d) (h.zigzagFst L)
  change Inserted d C _ at j
  convert j using 1
  ext
  simp [LayerMap.pathIso, LayerMap.layerIso, tensorIso_refl]

/-- The zigzag on the second letter is straightened. -/
theorem inserted_zigzagSnd (L : List O) :
    Inserted d C (straightenSnd (ins := stageIns G ins (some k₀)) (rem := stageRem G rem)
      (hom := InsertLayer.eval (a := a) (b := b) hom d) (stageIso η d (some k₀)) ε φ L) := by
  have j := Inserted.pullback_oldMap (d := d) (h.zigzagSnd L)
  change Inserted d C _ at j
  convert j using 1
  ext
  simp [LayerMap.pathIso, LayerMap.layerIso, tensorIso_refl]

end HasHeadMoves

end CobordismLow
