import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Strictify.Elbows
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Normal.ZigzagLift.Cells

/-!
# A family of layers inserting a pair at the head slides

In paths over any layers, let a layer insert a pair at the head of every list, by a given
1-morphism up to invertible 2-cells.  The 1-morphism is then read by this layer, and it slides in
every congruence containing its interchanges with single layers.

## Main definitions

* `CobordismLow.insertReading`: the reading of the 1-morphism as the inserting layer.
* `CobordismLow.insertNat`, `CobordismLow.insertInterchange`: its interchanges.

## Main results

* `CobordismLow.mem_exchange_insert`: the inserting layer slides.
-/

namespace CobordismLow

open CategoryTheory Bicategory Canon Canon.SymmetricMonoidalBicategoryData
  SymmetricMonoidalBicategory Canon.SymmetricMonoidalComputad

universe w v u t

section Bicat

variable {B : Type u} [Bicategory.{w, v} B] {x x' y y' : B} {h k : x ⟶ y} {h' k' : x' ⟶ y'}
  {f f₁ : x ⟶ x'} {g g₁ : y ⟶ y'}

/-- Changes of ends and of sides commute. -/
theorem changeEnds_changeSides (P : h ≅ k) (Q : h' ≅ k') (p : f ≅ f₁) (q : g ≅ g₁)
    (s : BicatSquare h h' f g) :
    BicatSquare.changeEnds P Q (BicatSquare.changeSides p q s) =
      BicatSquare.changeSides p q (BicatSquare.changeEnds P Q s) := by
  ext
  simp [whisker_exchange, whisker_exchange_assoc]

/-- A square with identity sides, its ends changed alike, has identity sides. -/
theorem changeEnds_idSides (P : h ≅ k) :
    BicatSquare.changeEnds P P (BicatSquare.idSides h) = BicatSquare.idSides k := by
  ext
  simp

end Bicat

variable {O : Type t} {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]
  {obj : O → M} {G : List O → List O → Type t}
  {hom : ∀ {L L' : List O}, G L L' → (nest obj L ⟶ nest obj L')}

/-- Two letters in front of a path, one layer at a time. -/
theorem evalLiftPair_cons (a b : O) {L L' L'' : List O} (f : Layer G L L')
    (p : Layers G L' L'') :
    ((Layers.cons f p).lift b).evalLift obj hom a ≪≫
        tensorIso (Iso.refl _) ((Layers.cons f p).evalLift obj hom b) =
      whiskerLeftIso ((Layer.cons a (Layer.cons b f)).eval obj hom)
          ((p.lift b).evalLift obj hom a ≪≫ tensorIso (Iso.refl _) (p.evalLift obj hom b)) ≪≫
        tensorComp (𝟙 (obj a)) _ (𝟙 (obj a)) _ ≪≫
          tensorIso (λ_ (𝟙 (obj a))) (compTensorLeft (obj b) _ _) :=
  compTensorLeft_step (obj a) _ _ _

variable {a b : O} {c : unit ⟶ tensorObj (obj a) (obj b)} {ins : ∀ L, G L (a :: b :: L)}
  (η : ∀ L, hom (ins L) ≅ coevHead c (nest obj L))

/-- The inserting layer reads its 1-morphism. -/
@[reducible]
def insertReading : PathReading obj G hom .unit (.tensor (.of a) (.of b)) c where
  path l := Layers.cons (.of (ins l)) (.nil _)
  square l := BicatSquare.changeEnds (Iso.refl _)
    (associatorReadingIso (obj a) (obj b) (nest obj l)).symm
    (BicatSquare.changeSides (Iso.refl _) ((η l).symm ≪≫ (ρ_ _).symm)
      (BicatSquare.equivalenceSquare (SymmetricMonoidalBicategoryData.leftUnitor (nest obj l))
        (tensorHom c (𝟙 (nest obj l))) (associator (obj a) (obj b) (nest obj l)).hom))

/-- The insertion commutes with a 1-morphism further to the right. -/
def insertNat {L L' : List O} (f : nest obj L ⟶ nest obj L') :
    BicatSquare (hom (ins L)) (hom (ins L')) f
      (tensorHom (𝟙 (obj a)) (tensorHom (𝟙 (obj b)) f)) :=
  BicatSquare.changeEnds (η L).symm (η L').symm (coevHeadNat c f)

/-- The interchange of the inserting layer with a layer further to the right. -/
abbrev insertInterchange {L L' : List O} (f : Layer G L L') :
    (Layers.cons f (.single (.of (ins L')))).eval obj hom ≅
      (Layers.cons (.of (ins L)) (.single (.cons a (.cons b f)))).eval obj hom :=
  whiskerLeftIso _ (ρ_ _) ≪≫ insertNat η (f.eval obj hom) ≪≫ whiskerLeftIso _ (ρ_ _).symm

/-- The insertion commutes with a path further to the right. -/
def insertPathIso {L L' : List O} (q : Layers G L L') :
    (q.append (.single (.of (ins L')))).eval obj hom ≅
      (Layers.cons (.of (ins L)) ((q.lift b).lift a)).eval obj hom :=
  q.evalAppend obj hom _ ≪≫ whiskerLeftIso _ (ρ_ _) ≪≫ insertNat η (q.eval obj hom) ≪≫
    whiskerLeftIso _
      ((q.lift b).evalLift obj hom a ≪≫ tensorIso (Iso.refl _) (q.evalLift obj hom b)).symm

/-- The insertion commutes with a composite by composing the two squares. -/
theorem insertNat_comp {L L' L'' : List O} (f : nest obj L ⟶ nest obj L')
    (f' : nest obj L' ⟶ nest obj L'') :
    insertNat η (f ≫ f') =
      BicatSquare.changeSides (Iso.refl _)
        (tensorComp (𝟙 (obj a)) (tensorHom (𝟙 (obj b)) f) (𝟙 (obj a))
            (tensorHom (𝟙 (obj b)) f') ≪≫
          tensorIso (λ_ (𝟙 (obj a))) (compTensorLeft (obj b) f f'))
        ((insertNat η f).comp (insertNat η f')) := by
  simp only [insertNat]
  rw [coevHeadNat_comp, changeEnds_changeSides, comp_changeEnds]

/-- The insertion commutes with an identity trivially. -/
theorem insertNat_id (L : List O) :
    insertNat η (𝟙 (nest obj L)) =
      BicatSquare.changeSides (Iso.refl _)
        (tensorIso (Iso.refl _) (tensorId (obj b) (nest obj L)) ≪≫
          tensorId (obj a) (tensorObj (obj b) (nest obj L))).symm
        (BicatSquare.idSides (hom (ins L))) := by
  simp only [insertNat]
  rw [coevHeadNat_id, changeEnds_changeSides, changeEnds_idSides]

/-- The cell of a path begins with the interchange of its first layer. -/
theorem insertPathIso_cons {L L' L'' : List O} (f : Layer G L L') (p : Layers G L' L'') :
    insertPathIso η (.cons f p) =
      whiskerLeftIso (f.eval obj hom) (insertPathIso η p) ≪≫
        ((Layers.cons f (.single (.of (ins L')))).evalAppend obj hom ((p.lift b).lift a) ≪≫
          whiskerRightIso (insertInterchange η f) _ ≪≫
          ((Layers.cons (.of (ins L)) (.single (.cons a (.cons b f)))).evalAppend obj hom
            ((p.lift b).lift a)).symm) := by
  simp only [insertPathIso]
  rw [evalLiftPair_cons]
  simp only [insertNat_comp, Layers.evalAppend, BicatSquare.changeSides, BicatSquare.comp]
  exact coevPath_conj _ _ _ _ _

/-- The cell of the empty path is trivial. -/
theorem insertPathIso_nil (L : List O) : insertPathIso η (.nil L) = Iso.refl _ := by
  ext
  simp only [insertPathIso, insertNat_id, Layers.evalAppend]
  rw [show ((Layers.nil (G := G) L).lift b).evalLift obj hom a ≪≫
      tensorIso (Iso.refl _) ((Layers.nil (G := G) L).evalLift obj hom b) =
      (tensorIso (Iso.refl _) (tensorId (obj b) (nest obj L)) ≪≫
        tensorId (obj a) (tensorObj (obj b) (nest obj L))).symm from Iso.ext rfl]
  generalize tensorIso (Iso.refl _) (tensorId (obj b) (nest obj L)) ≪≫
    tensorId (obj a) (tensorObj (obj b) (nest obj L)) = T
  simp [Layers.eval, whiskerLeftIso, whiskerRightIso]
  bicategory

/-- The cell of a single layer is its interchange. -/
theorem insertPathIso_single {L L' : List O} (f : Layer G L L') :
    insertPathIso η (.single f) = insertInterchange η f := by
  refine (insertPathIso_cons η f (.nil L')).trans ?_
  rw [insertPathIso_nil]
  ext
  simp [Layers.evalAppend, insertInterchange, whiskerLeftIso, whiskerRightIso]

/-- The cell of a path follows a cell of the path. -/
theorem insertPathIso_natural {L L' : List O} {p q : Layers G L L'}
    (κ : p.eval obj hom ≅ q.eval obj hom) :
    insertPathIso η q =
      (p.evalAppend obj hom (.single (.of (ins L'))) ≪≫ whiskerRightIso κ _ ≪≫
          (q.evalAppend obj hom _).symm).symm ≪≫
        insertPathIso η p ≪≫
        whiskerLeftIso _ ((p.lift b).evalLift obj hom a ≪≫
          tensorIso (Iso.refl _) (p.evalLift obj hom b ≪≫ tensorIso (Iso.refl _) κ ≪≫
            (q.evalLift obj hom b).symm) ≪≫ ((q.lift b).evalLift obj hom a).symm) := by
  have hn : (insertNat η (p.eval obj hom)).hom ≫
      hom (ins L) ◁ tensorHom₂ (𝟙 (𝟙 (obj a))) (tensorHom₂ (𝟙 (𝟙 (obj b))) κ.hom) =
        κ.hom ▷ hom (ins L') ≫ (insertNat η (q.eval obj hom)).hom := by
    have h := coevHeadNat_natural c κ.hom
    simp only [BicatSquare.IsNatural] at h
    simp only [insertNat, BicatSquare.changeEnds]
    dsimp [whiskerLeftIso, whiskerRightIso]
    simp only [Category.assoc]
    rw [← whisker_exchange, ← reassoc_of% h, whisker_exchange_assoc]
  have ht : tensorHom₂ (𝟙 (𝟙 (obj a))) (p.evalLift obj hom b).inv ≫
      tensorHom₂ (𝟙 (𝟙 (obj a))) ((p.evalLift obj hom b).hom ≫
        tensorHom₂ (𝟙 (𝟙 (obj b))) κ.hom ≫ (q.evalLift obj hom b).inv) =
      tensorHom₂ (𝟙 (𝟙 (obj a))) (tensorHom₂ (𝟙 (𝟙 (obj b))) κ.hom) ≫
        tensorHom₂ (𝟙 (𝟙 (obj a))) (q.evalLift obj hom b).inv := by
    rw [← HomFunctor.tensorHom₂_comp, ← HomFunctor.tensorHom₂_comp, Iso.inv_hom_id_assoc]
  apply Iso.ext
  simp only [insertPathIso]
  simp [whiskerLeftIso, whiskerRightIso, tensorIso] at hn ⊢
  erw [← whiskerLeft_comp_assoc _ (tensorHom₂ (𝟙 (𝟙 (obj a))) (p.evalLift obj hom b).inv),
    ht, whiskerLeft_comp_assoc, reassoc_of% hn, inv_hom_whiskerRight_assoc]

/-- The exchange of the insertion is its interchange with the path, undone. -/
theorem exchange_insert {l l' : List O} (q : Layers G l l') :
    LayerReading.exchange ((insertReading η).square l) ((insertReading η).square l') q =
      whiskerRightIso (ρ_ _) _ ≪≫
        whiskerLeftIso _
          ((q.lift b).evalLift obj hom a ≪≫ tensorIso (Iso.refl _) (q.evalLift obj hom b)) ≪≫
        (insertNat η (q.eval obj hom)).symm ≪≫ whiskerLeftIso _ (ρ_ _).symm := by
  have h₁ := fun m : List O => BicatSquare.isCompatible_changeEnds (Iso.refl _)
    (associatorReadingIso (obj a) (obj b) (nest obj m)).symm
    (BicatSquare.changeSides (Iso.refl _) ((η m).symm ≪≫ (ρ_ _).symm)
      (BicatSquare.equivalenceSquare (SymmetricMonoidalBicategoryData.leftUnitor (nest obj m))
        (tensorHom c (𝟙 (nest obj m))) (associator (obj a) (obj b) (nest obj m)).hom))
  have hs := Word.isCompatible_slide_pair (hom := hom) a b q
  have hA := (h₁ l).comp hs.symm
  have hB := (BicatSquare.isCompatible_refl (leftUnitorNat (q.eval obj hom))).comp (h₁ l')
  refine Iso.ext (BicatSquare.IsNatural.eq_transport
    ((Word.unit : Word O).readingInverse obj l) ?_).symm
  refine BicatSquare.IsNatural.congr hA hB ?_
  rw [BicatSquare.comp_changeSides, BicatSquare.comp_changeSides_right]
  refine (BicatSquare.isNatural_equivalenceSquare
    (leftUnitorNat (q.eval obj hom))
    (BicatSquare.tensor (coevSquare c) (BicatSquare.id (q.eval obj hom)))
    (associatorNat (𝟙 (obj a)) (𝟙 (obj b)) (q.eval obj hom))).changeSides ?_ ?_
  · rw [coevSquare_eq, ← BicatSquare.changeSides_refl (BicatSquare.id (q.eval obj hom)),
      BicatSquare.tensor_changeSides, BicatSquare.tensor_idSides_id, tensorIso_refl]
    simp [whiskerLeftIso, whiskerRightIso]
  · change _ = (coevHeadNat c (q.eval obj hom)).inv ≫ _
    simp only [insertNat]
    generalize coevHeadNat c (q.eval obj hom) = W
    generalize (q.lift b).evalLift obj hom a ≪≫
      tensorIso (Iso.refl _) (q.evalLift obj hom b) = E
    simp [whiskerLeftIso, whiskerRightIso, whisker_exchange_assoc]

variable {P : ∀ {L L' : List O} {p q : Layers G L L'},
    (p.eval obj hom ≅ q.eval obj hom) → Prop}

/-- An insertion slides in a congruence containing its interchanges with single layers. -/
theorem mem_exchange_insert (h : IsLayerCongruence (obj := obj) (hom := hom) P)
    (hins : ∀ {L L' : List O} (f : Layer G L L'), P (insertInterchange η f))
    {l l' : List O} (q : Layers G l l') :
    P (p := ((insertReading η).path l).append ((q.lift b).lift a))
      (q := q.append ((insertReading η).path l'))
      (((insertReading η).path l).evalAppend obj hom ((q.lift b).lift a) ≪≫
        LayerReading.exchange ((insertReading η).square l) ((insertReading η).square l') q ≪≫
        (q.evalAppend obj hom ((insertReading η).path l')).symm) := by
  have hp : ∀ {L L' : List O} (r : Layers G L L'),
      P (p := r.append (.single (.of (ins L'))))
        (q := Layers.cons (.of (ins L)) ((r.lift b).lift a)) (insertPathIso η r) := by
    intro L L' r
    induction r with
    | nil L =>
      rw [insertPathIso_nil]
      exact h.refl _
    | cons f r ih =>
      rw [insertPathIso_cons]
      exact h.trans (h.prepend f ih) (h.append ((r.lift b).lift a) (hins f))
  convert h.symm (hp q) using 1
  rw [exchange_insert]
  ext
  simp only [insertPathIso, Layers.evalAppend]
  generalize insertNat η (q.eval obj hom) = W
  generalize (q.lift b).evalLift obj hom a ≪≫
    tensorIso (Iso.refl _) (q.evalLift obj hom b) = E
  simp [whiskerLeftIso, whiskerRightIso]

end CobordismLow
