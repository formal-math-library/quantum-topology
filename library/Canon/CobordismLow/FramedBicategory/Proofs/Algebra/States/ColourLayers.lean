import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.States.HeadRemoval
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Strictify.Braiding.EvSquare
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Strictify.Zigzags.First

/-!
# Layers of an evaluation and coloured insertions

One layer removes a pair at the head and, for each colour, one inserts it, by the 1-morphism of
the colour.  The evaluation and the 1-morphism of each colour are read by these layers; they
slide, their braidings with a letter match the slides of the letter, and cusps of one colour
match the moves which straighten its zigzags.

## Main definitions

* `CobordismLow.ColourLayer`: the layers, with `ColourLayer.eval`.
* `CobordismLow.evalReading`, `CobordismLow.colourReading`: their readings.

## Main results

* `CobordismLow.mem_exchange_evalReading`, `CobordismLow.mem_exchange_colourReading`.
* `CobordismLow.exists_matches_braidingNat_eval`, `CobordismLow.exists_matches_braidingNat_colour`.
* `CobordismLow.isNatural_zigzagFst_colour`, `CobordismLow.isNatural_zigzagSnd_colour`.
-/

namespace CobordismLow

open CategoryTheory Bicategory Canon Canon.SymmetricMonoidalBicategoryData
  SymmetricMonoidalBicategory Canon.SymmetricMonoidalComputad

universe w v u t

/-- The removal of the pair and the insertions of the pair in the colours. -/
inductive ColourLayer {O : Type t} (a b : O) (K : Type t) : List O → List O → Type t
  /-- The pair at the head is removed. -/
  | ev (L : List O) : ColourLayer a b K (a :: b :: L) L
  /-- The pair is inserted at the head in a colour. -/
  | ins (k : K) (L : List O) : ColourLayer a b K L (a :: b :: L)

variable {O : Type t} {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]
  (obj : O → M) {a b : O} {K : Type t} (e : tensorObj (obj a) (obj b) ⟶ unit)
  (d : K → (unit ⟶ tensorObj (obj a) (obj b)))

/-- The 1-morphism named by a coloured layer. -/
@[reducible]
def ColourLayer.eval : ∀ {L L' : List O}, ColourLayer a b K L L' → (nest obj L ⟶ nest obj L')
  | _, _, .ev L => evHead e (nest obj L)
  | _, _, .ins k L => coevHead (d k) (nest obj L)

/-- The evaluation is read by its layer. -/
@[reducible]
def evalReading : PathReading obj (ColourLayer a b K) (ColourLayer.eval obj e d)
    (.tensor (.of a) (.of b)) .unit e where
  path l := Layers.cons (.of (.ev l)) (.nil l)
  square l := BicatSquare.changeEnds (associatorReadingIso (obj a) (obj b) (nest obj l)).symm
    (Iso.refl _) (BicatSquare.changeSides (Iso.refl _) (ρ_ _).symm
      (BicatSquare.equivalenceSquare (associator (obj a) (obj b) (nest obj l))
        (tensorHom e (𝟙 (nest obj l)))
        (SymmetricMonoidalBicategoryData.leftUnitor (nest obj l)).hom))

/-- The 1-morphism of a colour is read by its layer. -/
@[reducible]
def colourReading (k : K) : PathReading obj (ColourLayer a b K) (ColourLayer.eval obj e d) .unit
    (.tensor (.of a) (.of b)) (d k) where
  path l := Layers.cons (.of (.ins k l)) (.nil _)
  square l := (PathReading.coev obj e (d k)).square l

variable {obj e d}

/-- The square of the evaluation is that of a removing layer. -/
theorem square_removeReading_refl (l : List O) :
    (removeReading (hom := ColourLayer.eval obj e d) (e := e) (rem := ColourLayer.ev (K := K))
      (fun _ => Iso.refl _)).square l = (evalReading obj e d).square l := by
  simp only [Iso.refl_symm, Iso.refl_trans]

/-- The square of a colour is that of an inserting layer. -/
theorem square_insertReading_refl (k : K) (l : List O) :
    (insertReading (hom := ColourLayer.eval obj e d) (c := d k) (ins := ColourLayer.ins k)
      (fun _ => Iso.refl _)).square l = (colourReading obj e d k).square l := by
  simp only [Iso.refl_symm, Iso.refl_trans]

variable {P : ∀ {L L' : List O} {p q : Layers (ColourLayer a b K) L L'},
    (p.eval obj (ColourLayer.eval obj e d) ≅ q.eval obj (ColourLayer.eval obj e d)) → Prop}

/-- The evaluation slides in a congruence containing its interchanges with layers. -/
theorem mem_exchange_evalReading
    (h : IsLayerCongruence (obj := obj) (hom := ColourLayer.eval obj e d) P)
    (hev : ∀ {L L' : List O} (f : Layer (ColourLayer a b K) L L'),
      P (p := .cons (.cons a (.cons b f)) (.single (.of (.ev L'))))
        (q := .cons (.of (.ev L)) (.single f))
        (whiskerLeftIso _ (ρ_ _) ≪≫ evHeadNat e (f.eval obj (ColourLayer.eval obj e d)) ≪≫
          whiskerLeftIso _ (ρ_ _).symm))
    {l l' : List O} (q : Layers (ColourLayer a b K) l l') :
    P (p := ((evalReading obj e d).path l).append q)
      (q := ((q.lift b).lift a).append ((evalReading obj e d).path l'))
      (((evalReading obj e d).path l).evalAppend obj _ q ≪≫
        LayerReading.exchange ((evalReading obj e d).square l) ((evalReading obj e d).square l') q
          ≪≫ (((q.lift b).lift a).evalAppend obj _ ((evalReading obj e d).path l')).symm) := by
  have k := mem_exchange_remove (fun _ => Iso.refl _) (e := e) (rem := ColourLayer.ev (K := K)) h
    (fun f => by
      convert hev f using 1
      ext
      simp [removeNat]) q
  rw [square_removeReading_refl, square_removeReading_refl] at k
  exact k

/-- A colour slides in a congruence containing its interchanges with layers. -/
theorem mem_exchange_colourReading
    (h : IsLayerCongruence (obj := obj) (hom := ColourLayer.eval obj e d) P) (k : K)
    (hins : ∀ {L L' : List O} (f : Layer (ColourLayer a b K) L L'),
      P (p := .cons f (.single (.of (.ins k L'))))
        (q := .cons (.of (.ins k L)) (.single (.cons a (.cons b f))))
        (whiskerLeftIso _ (ρ_ _) ≪≫ coevHeadNat (d k) (f.eval obj (ColourLayer.eval obj e d)) ≪≫
          whiskerLeftIso _ (ρ_ _).symm))
    {l l' : List O} (q : Layers (ColourLayer a b K) l l') :
    P (p := ((colourReading obj e d k).path l).append ((q.lift b).lift a))
      (q := q.append ((colourReading obj e d k).path l'))
      (((colourReading obj e d k).path l).evalAppend obj _ ((q.lift b).lift a) ≪≫
        LayerReading.exchange ((colourReading obj e d k).square l)
          ((colourReading obj e d k).square l') q ≪≫
        (q.evalAppend obj _ ((colourReading obj e d k).path l')).symm) := by
  have j := mem_exchange_insert (fun _ => Iso.refl _) (c := d k) (ins := ColourLayer.ins k) h
    (fun f => by
      convert hins f using 1
      ext
      simp [insertNat]) q
  rw [square_insertReading_refl, square_insertReading_refl] at j
  exact j

/-- The naturality of the braiding of a letter at a colour matches the slide of the letter past
the inserted pair. -/
theorem exists_matches_braidingNat_colour (k : K)
    (hsl : ∀ (x : O) (L : List O),
      P (p := Layers.cons (.cons x (.of (.ins k L)))
            (.cons (.swap x a (b :: L)) (.single (.cons a (.swap x b L)))))
        (q := Layers.single (.of (.ins k (x :: L))))
        (whiskerLeftIso _ (whiskerLeftIso _ (ρ_ _)) ≪≫
          coevHeadSlide (d k) (obj x) (nest obj L) ≪≫ (ρ_ _).symm))
    (x : O) (l : List O) :
    ∃ m : ((((PathReading.id (.of x)).tensor (colourReading obj e d k)).comp
          (braidReading (.of x) (.tensor (.of a) (.of b)))).path l).eval obj
            (ColourLayer.eval obj e d) ≅
        (((braidReading (.of x) .unit).comp
          ((colourReading obj e d k).tensor (PathReading.id (.of x)))).path l).eval obj
          (ColourLayer.eval obj e d),
      P m ∧ BicatSquare.IsNatural
        ((((PathReading.id (.of x)).tensor (colourReading obj e d k)).comp
          (braidReading (.of x) (.tensor (.of a) (.of b)))).square l)
        (((braidReading (.of x) .unit).comp
          ((colourReading obj e d k).tensor (PathReading.id (.of x)))).square l)
        (tensorHom₂ (braidingNat (𝟙 (obj x)) (d k)).hom (𝟙 (𝟙 (nest obj l)))) m.hom := by
  obtain ⟨m, hm, hn⟩ := PathReading.exists_matches_braidingNat_coev (e := e) (c := d k)
    (P := fun {L _ _ _} m => ∀ y L₀, L = y :: L₀ → HEq m
      (whiskerLeftIso (tensorHom (𝟙 (obj y)) (coevHead (d k) (nest obj L₀)))
          (whiskerLeftIso (swapHead (obj y) (obj a) (nest obj (b :: L₀)))
            (ρ_ (tensorHom (𝟙 (obj a)) (swapHead (obj y) (obj b) (nest obj L₀))))) ≪≫
        coevHeadSlide (d k) (obj y) (nest obj L₀) ≪≫ (ρ_ _).symm))
    (fun y L₀ y' L₁ h => by cases h; rfl) x l
  obtain rfl := eq_of_heq (hm x l rfl)
  exact ⟨_, hsl x l, hn⟩

set_option maxHeartbeats 800000 in
-- The steps are squares of paths of elbow layers, compared with those of coloured layers.
/-- The naturality of the braiding of a letter at the evaluation matches the slide of the letter
past the removed pair, undone. -/
theorem exists_matches_braidingNat_eval
    (h : IsLayerCongruence (obj := obj) (hom := ColourLayer.eval obj e d) P)
    (k : K)
    (hsl : ∀ (x : O) (L : List O),
      P (p := Layers.cons (.swap x a (b :: L))
            (.cons (.cons a (.swap x b L)) (.single (.of (.ev (x :: L))))))
        (q := Layers.single (.cons x (.of (.ev L))))
        (whiskerLeftIso _ (whiskerLeftIso _ (ρ_ _)) ≪≫ evHeadSlide e (obj x) (nest obj L) ≪≫
          (ρ_ _).symm))
    (x : O) (l : List O) :
    ∃ m : ((((PathReading.id (.of x)).tensor (evalReading obj e d)).comp
          (braidReading (.of x) .unit)).path l).eval obj (ColourLayer.eval obj e d) ≅
        (((braidReading (.of x) (.tensor (.of a) (.of b))).comp
          ((evalReading obj e d).tensor (PathReading.id (.of x)))).path l).eval obj
          (ColourLayer.eval obj e d),
      P m ∧ BicatSquare.IsNatural
        ((((PathReading.id (.of x)).tensor (evalReading obj e d)).comp
          (braidReading (.of x) .unit)).square l)
        (((braidReading (.of x) (.tensor (.of a) (.of b))).comp
          ((evalReading obj e d).tensor (PathReading.id (.of x)))).square l)
        (tensorHom₂ (braidingNat (𝟙 (obj x)) e).hom (𝟙 (𝟙 (nest obj l)))) m.hom := by
  refine ⟨_, h.symm (hsl x l), ?_⟩
  have hS := ((PathReading.isCompatible_id_tensor_ev (e := e) (c := d k) x l).comp
    (PathReading.isCompatible_braidReading_unit (G := ElbowLayer a b)
      (layerHom := ElbowLayer.eval obj e (d k)) x l)).changeSides (compTensorRight _ _ _)
    (Layers.evalAppend obj (ElbowLayer.eval obj e (d k))
      (Layers.single (.cons x (.of (.ev l)))) (.nil _)).symm
  have hT := ((PathReading.isCompatible_braidReading_pair (G := ElbowLayer a b)
      (layerHom := ElbowLayer.eval obj e (d k)) x a b l).comp
    (PathReading.isCompatible_ev_tensor_id (e := e) (c := d k) x l)).changeSides
    (compTensorRight _ _ _)
    (Layers.evalAppend obj (ElbowLayer.eval obj e (d k))
      (.cons (.swap x a (b :: l)) (.single (.cons a (.swap x b l))))
      (Layers.single (.of (.ev (x :: l))))).symm
  refine BicatSquare.IsNatural.congr hS.symm hT.symm ?_
  have j := BicatSquare.IsNatural.comp_changeSides_left
    (isNatural_evHeadSlide e (obj x) (nest obj l))
    (e₁ := (ρ_ (tensorHom (𝟙 (obj x)) (evHead e (nest obj l)))).symm)
    (e₂ := Iso.refl _)
    (e₁' := whiskerLeftIso _ (ρ_ _).symm) (e₂' := (ρ_ (evHead e (nest obj (x :: l)))).symm)
    (C := compTensorRight _ _ (nest obj l)) (C' := compTensorRight _ _ (nest obj l))
    (E := (Layers.evalAppend obj (ElbowLayer.eval obj e (d k))
      (Layers.single (.cons x (.of (.ev l)))) (.nil (x :: l))).symm)
    (E' := (Layers.evalAppend obj (ElbowLayer.eval obj e (d k))
      (.cons (.swap x a (b :: l)) (.single (.cons a (.swap x b l))))
      (Layers.single (.of (.ev (x :: l))))).symm)
    (p' := tensorHom₂ (braidingNat (𝟙 (obj x)) e).hom (𝟙 (𝟙 (nest obj l))))
    (q' := (whiskerLeftIso _ (whiskerLeftIso _ (ρ_ _)) ≪≫
      evHeadSlide e (obj x) (nest obj l) ≪≫ (ρ_ _).symm).symm.hom) ?_ ?_
  · rw [BicatSquare.changeSides_refl] at j
    exact j
  · change (_ ≫ tensorHom₂ _ _) = (_ ≫ _ ≫ _) ≫ _
    simp [compTensorRight, tensorHom₂, ← PrelaxFunctor.map₂_comp, unitors_equal]
  · dsimp [Layers.evalAppend, Layers.eval, Layers.single, Layer.eval, ElbowLayer.eval, nest,
      whiskerLeftIso, whiskerRightIso]
    generalize evHeadSlide e (obj x) (nest obj l) = σ
    bicategory

variable (obj e d) in
/-- The reading of the zigzag of a colour on the first letter. -/
@[reducible]
def zigzagFstColourReading (k : K) :
    PathReading obj (ColourLayer a b K) (ColourLayer.eval obj e d) (.of a) (.of a)
      (SymmetricMonoidalBicategoryData.zigzagFst e (d k ≫ braiding (obj a) (obj b))) :=
  (PathReading.rightUnitor (.of a)).comp
    (((PathReading.id (.of a)).tensor ((colourReading obj e d k).comp (PathReading.swap a b))).comp
      ((PathReading.assocInv (.of a) (.of b) (.of a)).comp
        (((evalReading obj e d).tensor (PathReading.id (.of a))).comp
          (PathReading.leftUnitor (.of a)))))

variable (obj e d) in
/-- The reading of the zigzag of a colour on the second letter. -/
@[reducible]
def zigzagSndColourReading (k : K) :
    PathReading obj (ColourLayer a b K) (ColourLayer.eval obj e d) (.of b) (.of b)
      (SymmetricMonoidalBicategoryData.zigzagSnd e (d k ≫ braiding (obj a) (obj b))) :=
  (PathReading.leftUnitorInv (.of b)).comp
    ((((colourReading obj e d k).comp (PathReading.swap a b)).tensor (PathReading.id (.of b))).comp
      ((PathReading.assoc (.of b) (.of a) (.of b)).comp
        (((PathReading.id (.of b)).tensor (evalReading obj e d)).comp
          (PathReading.rightUnitorInv (.of b)))))

variable {k : K}
  (φ' : SymmetricMonoidalBicategoryData.zigzagFst e (d k ≫ braiding (obj a) (obj b)) ≅ 𝟙 (obj a))
  (φ : SymmetricMonoidalBicategoryData.zigzagSnd e (d k ≫ braiding (obj a) (obj b)) ≅ 𝟙 (obj b))

/-- A cusp on the first letter matches the move which straightens the zigzag of its colour. -/
theorem isNatural_zigzagFst_colour (l : List O) :
    BicatSquare.IsNatural ((zigzagFstColourReading obj e d k).square l)
      ((PathReading.id (G := ColourLayer a b K) (layerHom := ColourLayer.eval obj e d)
        (.of a)).square l)
      (tensorHom₂ φ'.hom (𝟙 (𝟙 (nest obj l))))
      ((ElbowMove.zigzagFst l).eval (ElbowIsos.ofCusps φ' φ)).hom :=
  PathReading.isNatural_zigzagFst φ' φ l

/-- A cusp on the second letter matches the move which straightens the zigzag of its colour. -/
theorem isNatural_zigzagSnd_colour (l : List O) :
    BicatSquare.IsNatural ((zigzagSndColourReading obj e d k).square l)
      ((PathReading.id (G := ColourLayer a b K) (layerHom := ColourLayer.eval obj e d)
        (.of b)).square l)
      (tensorHom₂ φ.hom (𝟙 (𝟙 (nest obj l))))
      ((ElbowMove.zigzagSnd l).eval (ElbowIsos.ofCusps φ' φ)).hom :=
  PathReading.isNatural_zigzagSnd φ' φ l

end CobordismLow
