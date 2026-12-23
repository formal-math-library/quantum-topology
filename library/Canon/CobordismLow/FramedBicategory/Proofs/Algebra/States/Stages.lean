import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.States.NewPairMoves
import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.States.StageImages
import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.States.StageInsertion
import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.States.StageRemoval
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.SlideTwice.CoevForward
import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.States.PathInterchange

/-!
# The moves of a stage

An extended layer is the image of a layer or is, by a member, the new pair at the head followed by
an image. So a move that holds of the images and of the new pair holds of every extended layer,
and one further colour keeps the moves at the head.

## Main results

* `CobordismLow.HasHeadMoves.stage`: one further colour keeps the moves at the head.
* `CobordismLow.Inserted.slide_all`: exchanges slide past every extended layer.
* `CobordismLow.Inserted.removeInterchange_all`, `CobordismLow.Inserted.insertInterchange_all`:
  a removal and an insertion commute with every extended layer.
-/

namespace CobordismLow

open CategoryTheory Bicategory Canon Canon.SymmetricMonoidalBicategoryData
  SymmetricMonoidalBicategory

universe w v u t

variable {O : Type t} {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]
  {obj : O → M} {a b : O} {G : List O → List O → Type t}
  {hom : ∀ {L L' : List O}, G L L' → (nest obj L ⟶ nest obj L')}

section Reduction

variable {d : unit ⟶ tensorObj (obj a) (obj b)}
  {C : ∀ {L L' : List O} {p q : Layers G L L'}, (p.eval obj hom ≅ q.eval obj hom) → Prop}
  (hI : IsLayerCongruence (obj := obj) (hom := InsertLayer.eval hom d)
    (fun {_ _ _ _} m => Inserted d C m))
  (hC : IsLayerCongruence (obj := obj) (hom := hom) C)

include hI hC

/-- An exchange slides past every extended layer if it does past the images and the new pair. -/
theorem Inserted.slide_all (x y : O)
    (himage : ∀ {L L' : List O} {f : Layer (InsertLayer a b G) L L'} {g : Layer G L L'}
      {ι : f.eval obj (InsertLayer.eval hom d) ≅ g.eval obj hom}, IsImageLayer hom d f g ι →
        Inserted d C ((Move.slide x y f).eval obj (InsertLayer.eval hom d)))
    (hins : ∀ L, Inserted d C ((Move.slide (G := InsertLayer a b G) x y (.of (.ins L))).eval obj
      (InsertLayer.eval hom d)))
    {L L' : List O} (f : Layer (InsertLayer a b G) L L') :
    Inserted d C ((Move.slide x y f).eval obj (InsertLayer.eval hom d)) := by
  rcases isImageLayer_or_pair hC f with ⟨g, ι, hf⟩ | ⟨q, p, ι, κ, hp, hκ⟩
  · exact himage hf
  have hpath : ∀ {L L' : List O} {p : Layers (InsertLayer a b G) L L'} {q : Layers G L L'}
      {ι : p.eval obj (InsertLayer.eval hom d) ≅ q.eval obj hom}, IsImage hom d p q ι →
        Inserted d C (slidePathIso (hom := InsertLayer.eval hom d) x y p) := by
    intro L L' p q ι hp
    induction hp with
    | nil L => rw [slidePathIso_nil]; exact hI.refl _
    | cons hf _ ih => exact mem_slidePathIso_cons hI x y (himage hf) ih
  rw [← slidePathIso_single]
  exact mem_slidePathIso_transfer hI x y (hI.symm hκ)
    (mem_slidePathIso_cons hI x y (hins L) (hpath hp))

variable {e : tensorObj (obj a) (obj b) ⟶ unit} {rem : ∀ L, InsertLayer a b G (a :: b :: L) L}
  {ε : ∀ L, InsertLayer.eval hom d (rem L) ≅ evHead e (nest obj L)}

/-- A removal commutes with every extended layer if it does with images and the new pair. -/
theorem Inserted.removeInterchange_all
    (himage : ∀ {L L' : List O} {f : Layer (InsertLayer a b G) L L'} {g : Layer G L L'}
      {ι : f.eval obj (InsertLayer.eval hom d) ≅ g.eval obj hom}, IsImageLayer hom d f g ι →
        Inserted d C (removeInterchange ε f))
    (hins : ∀ L, Inserted d C (removeInterchange ε (Layer.of (InsertLayer.ins L))))
    {L L' : List O} (f : Layer (InsertLayer a b G) L L') :
    Inserted d C (removeInterchange ε f) := by
  rcases isImageLayer_or_pair hC f with ⟨g, ι, hf⟩ | ⟨q, p, ι, κ, hp, hκ⟩
  · exact himage hf
  have hpath : ∀ {L L' : List O} {p : Layers (InsertLayer a b G) L L'} {q : Layers G L L'}
      {ι : p.eval obj (InsertLayer.eval hom d) ≅ q.eval obj hom}, IsImage hom d p q ι →
        Inserted d C (removePathIso ε p) := by
    intro L L' p q ι hp
    induction hp with
    | nil L => rw [removePathIso_nil]; exact hI.refl _
    | cons hf _ ih => exact mem_removePathIso_cons hI (himage hf) ih
  rw [← removePathIso_single]
  exact mem_removePathIso_transfer hI (hI.symm hκ)
    (mem_removePathIso_cons hI (hins L) (hpath hp))

variable {c : unit ⟶ tensorObj (obj a) (obj b)} {ins : ∀ L, InsertLayer a b G L (a :: b :: L)}
  {η : ∀ L, InsertLayer.eval hom d (ins L) ≅ coevHead c (nest obj L)}

/-- An insertion commutes with every extended layer if it does with images and the new pair. -/
theorem Inserted.insertInterchange_all
    (himage : ∀ {L L' : List O} {f : Layer (InsertLayer a b G) L L'} {g : Layer G L L'}
      {ι : f.eval obj (InsertLayer.eval hom d) ≅ g.eval obj hom}, IsImageLayer hom d f g ι →
        Inserted d C (insertInterchange η f))
    (hins : ∀ L, Inserted d C (insertInterchange η (Layer.of (InsertLayer.ins L))))
    {L L' : List O} (f : Layer (InsertLayer a b G) L L') :
    Inserted d C (insertInterchange η f) := by
  rcases isImageLayer_or_pair hC f with ⟨g, ι, hf⟩ | ⟨q, p, ι, κ, hp, hκ⟩
  · exact himage hf
  have hpath : ∀ {L L' : List O} {p : Layers (InsertLayer a b G) L L'} {q : Layers G L L'}
      {ι : p.eval obj (InsertLayer.eval hom d) ≅ q.eval obj hom}, IsImage hom d p q ι →
        Inserted d C (insertPathIso η p) := by
    intro L L' p q ι hp
    induction hp with
    | nil L => rw [insertPathIso_nil]; exact hI.refl _
    | cons hf _ ih => exact mem_insertPathIso_cons hI (himage hf) ih
  rw [← insertPathIso_single]
  exact mem_insertPathIso_transfer hI (hI.symm hκ)
    (mem_insertPathIso_cons hI (hins L) (hpath hp))

end Reduction

variable {K : Type t} {e : tensorObj (obj a) (obj b) ⟶ unit}
  {d : K → (unit ⟶ tensorObj (obj a) (obj b))}
  {rem : ∀ L, G (a :: b :: L) L} {ins : K → ∀ L, G L (a :: b :: L)}
  {ε : ∀ L, hom (rem L) ≅ evHead e (nest obj L)}
  {η : ∀ k L, hom (ins k L) ≅ coevHead (d k) (nest obj L)} {k₀ : K}
  {φ' : SymmetricMonoidalBicategoryData.zigzagFst e (d k₀ ≫ braiding (obj a) (obj b)) ≅ 𝟙 (obj a)}
  {φ : SymmetricMonoidalBicategoryData.zigzagSnd e (d k₀ ≫ braiding (obj a) (obj b)) ≅ 𝟙 (obj b)}
  {P : ∀ {L L' : List O} {p q : Layers G L L'}, (p.eval obj hom ≅ q.eval obj hom) → Prop}

/-- One further colour keeps the moves at the head. -/
theorem HasHeadMoves.stage (h : HasHeadMoves ε η k₀ φ' φ P)
    (d' : unit ⟶ tensorObj (obj a) (obj b)) :
    HasHeadMoves (hom := InsertLayer.eval hom d') (d := stageColour d d')
      (rem := stageRem G rem) (ins := stageIns G ins) (fun L => ε L) (stageIso η d') (some k₀)
      φ' φ (fun {_ _ _ _} m => Inserted d' P m) := by
  have hC := h.congruence
  have hI : IsLayerCongruence (obj := obj) (hom := InsertLayer.eval hom d')
      (fun {_ _ _ _} m => Inserted d' P m) := isLayerCongruence_inserted hC h.slide
  have hw : ∀ {L L' : List O} {u u' : SwapWord L L'} (m : SwapMove u u'),
      P ((u.pathIso hom).symm ≪≫ m.eval obj ≪≫ u'.pathIso hom) := fun m =>
    mem_wordMove hC h.involution h.braid h.slide m
  refine ⟨hI, fun x y _ _ f => Inserted.slide_all hI hC x y (fun hf => h.inserted_slide x y hf)
      (fun L => Inserted.slide_ins (slideTwiceCoev obj d') hw x y L) f,
    h.inserted_involution, h.inserted_braid,
    fun f => Inserted.removeInterchange_all hI hC (fun hf => h.inserted_natEv hf)
      (fun L => h.natEv_ins d' L) f,
    fun k _ _ f => ?_, h.inserted_slideEv, fun k x L => ?_, h.inserted_zigzagFst,
    h.inserted_zigzagSnd⟩
  · cases k with
    | none =>
      exact Inserted.insertInterchange_all hI hC (fun hf => Inserted.natNew_image hC hf)
        (fun L => Inserted.natNew_ins L) f
    | some k =>
      exact Inserted.insertInterchange_all hI hC (fun hf => h.inserted_natIns k hf)
        (fun L => h.natIns_ins d' k L) f
  · cases k with
    | none => exact Inserted.slideNew hw x L
    | some k => exact h.inserted_slideIns k x L

end CobordismLow
