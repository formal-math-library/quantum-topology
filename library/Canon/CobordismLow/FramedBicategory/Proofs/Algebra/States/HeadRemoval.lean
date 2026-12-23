import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.States.HeadInsertion

/-!
# A family of layers removing a pair at the head slides

In paths over any layers, let a layer remove a pair at the head of every list, by a given
1-morphism up to invertible 2-cells.  The 1-morphism is then read by this layer, and it slides in
every congruence containing its interchanges with single layers.

## Main definitions

* `CobordismLow.removeReading`: the reading of the 1-morphism as the removing layer.
* `CobordismLow.removeNat`, `CobordismLow.removeInterchange`: its interchanges.

## Main results

* `CobordismLow.mem_exchange_remove`: the removing layer slides.
-/

namespace CobordismLow

open CategoryTheory Bicategory Canon Canon.SymmetricMonoidalBicategoryData
  SymmetricMonoidalBicategory Canon.SymmetricMonoidalComputad

universe w v u t

variable {O : Type t} {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]
  {obj : O → M} {G : List O → List O → Type t}
  {hom : ∀ {L L' : List O}, G L L' → (nest obj L ⟶ nest obj L')}
  {a b : O} {e : tensorObj (obj a) (obj b) ⟶ unit} {rem : ∀ L, G (a :: b :: L) L}
  (ε : ∀ L, hom (rem L) ≅ evHead e (nest obj L))

/-- The removing layer reads its 1-morphism. -/
@[reducible]
def removeReading : PathReading obj G hom (.tensor (.of a) (.of b)) .unit e where
  path l := Layers.cons (.of (rem l)) (.nil l)
  square l := BicatSquare.changeEnds (associatorReadingIso (obj a) (obj b) (nest obj l)).symm
    (Iso.refl _) (BicatSquare.changeSides (Iso.refl _) ((ε l).symm ≪≫ (ρ_ _).symm)
      (BicatSquare.equivalenceSquare (associator (obj a) (obj b) (nest obj l))
        (tensorHom e (𝟙 (nest obj l)))
        (SymmetricMonoidalBicategoryData.leftUnitor (nest obj l)).hom))

/-- The removal commutes with a 1-morphism further to the right. -/
def removeNat {L L' : List O} (f : nest obj L ⟶ nest obj L') :
    BicatSquare (hom (rem L)) (hom (rem L'))
      (tensorHom (𝟙 (obj a)) (tensorHom (𝟙 (obj b)) f)) f :=
  BicatSquare.changeEnds (ε L).symm (ε L').symm (evHeadNat e f)

/-- The interchange of the removing layer with a layer further to the right. -/
abbrev removeInterchange {L L' : List O} (f : Layer G L L') :
    (Layers.cons (.cons a (.cons b f)) (.single (.of (rem L')))).eval obj hom ≅
      (Layers.cons (.of (rem L)) (.single f)).eval obj hom :=
  whiskerLeftIso _ (ρ_ _) ≪≫ removeNat ε (f.eval obj hom) ≪≫ whiskerLeftIso _ (ρ_ _).symm

/-- The removal commutes with a path further to the right. -/
def removePathIso {L L' : List O} (q : Layers G L L') :
    (((q.lift b).lift a).append (.single (.of (rem L')))).eval obj hom ≅
      (Layers.cons (.of (rem L)) q).eval obj hom :=
  ((q.lift b).lift a).evalAppend obj hom _ ≪≫
    whiskerRightIso
      ((q.lift b).evalLift obj hom a ≪≫ tensorIso (Iso.refl _) (q.evalLift obj hom b)) _ ≪≫
    whiskerLeftIso _ (ρ_ _) ≪≫ removeNat ε (q.eval obj hom)

/-- The removal commutes with a composite by composing the two squares. -/
theorem removeNat_comp {L L' L'' : List O} (f : nest obj L ⟶ nest obj L')
    (f' : nest obj L' ⟶ nest obj L'') :
    removeNat ε (f ≫ f') =
      BicatSquare.changeSides
        (tensorComp (𝟙 (obj a)) (tensorHom (𝟙 (obj b)) f) (𝟙 (obj a))
            (tensorHom (𝟙 (obj b)) f') ≪≫
          tensorIso (λ_ (𝟙 (obj a))) (compTensorLeft (obj b) f f'))
        (Iso.refl _) ((removeNat ε f).comp (removeNat ε f')) := by
  simp only [removeNat]
  rw [evHeadNat_comp, changeEnds_changeSides, comp_changeEnds]

/-- The removal commutes with an identity trivially. -/
theorem removeNat_id (L : List O) :
    removeNat ε (𝟙 (nest obj L)) =
      BicatSquare.changeSides
        (tensorIso (Iso.refl _) (tensorId (obj b) (nest obj L)) ≪≫
          tensorId (obj a) (tensorObj (obj b) (nest obj L))).symm
        (Iso.refl _) (BicatSquare.idSides (hom (rem L))) := by
  simp only [removeNat]
  rw [evHeadNat_id, changeEnds_changeSides, changeEnds_idSides]

/-- The cell of a path begins with the interchange of its first layer. -/
theorem removePathIso_cons {L L' L'' : List O} (f : Layer G L L') (p : Layers G L' L'') :
    removePathIso ε (.cons f p) =
      whiskerLeftIso ((Layer.cons a (Layer.cons b f)).eval obj hom) (removePathIso ε p) ≪≫
        ((Layers.cons (.cons a (.cons b f)) (.single (.of (rem L')))).evalAppend obj hom p ≪≫
          whiskerRightIso (removeInterchange ε f) _ ≪≫
          ((Layers.cons (.of (rem L)) (.single f)).evalAppend obj hom p).symm) := by
  simp only [removePathIso]
  rw [evalLiftPair_cons]
  simp only [removeNat_comp, Layers.evalAppend, BicatSquare.changeSides, BicatSquare.comp]
  exact evPath_conj _ _ _ _ _

/-- The cell of the empty path is trivial. -/
theorem removePathIso_nil (L : List O) : removePathIso ε (.nil L) = Iso.refl _ := by
  ext
  simp only [removePathIso, removeNat_id, Layers.evalAppend]
  rw [show ((Layers.nil (G := G) L).lift b).evalLift obj hom a ≪≫
      tensorIso (Iso.refl _) ((Layers.nil (G := G) L).evalLift obj hom b) =
      (tensorIso (Iso.refl _) (tensorId (obj b) (nest obj L)) ≪≫
        tensorId (obj a) (tensorObj (obj b) (nest obj L))).symm from Iso.ext rfl]
  generalize tensorIso (Iso.refl _) (tensorId (obj b) (nest obj L)) ≪≫
    tensorId (obj a) (tensorObj (obj b) (nest obj L)) = T
  simp [Layers.eval, whiskerLeftIso, whiskerRightIso]
  bicategory

/-- The cell of a single layer is its interchange. -/
theorem removePathIso_single {L L' : List O} (f : Layer G L L') :
    removePathIso ε (.single f) = removeInterchange ε f := by
  refine (removePathIso_cons ε f (.nil L')).trans ?_
  rw [removePathIso_nil]
  ext
  simp [Layers.evalAppend, removeInterchange, whiskerLeftIso, whiskerRightIso]

/-- The cell of a path follows a cell of the path. -/
theorem removePathIso_natural {L L' : List O} {p q : Layers G L L'}
    (κ : p.eval obj hom ≅ q.eval obj hom) :
    removePathIso ε q =
      (((p.lift b).lift a).evalAppend obj hom (.single (.of (rem L'))) ≪≫
          whiskerRightIso ((p.lift b).evalLift obj hom a ≪≫
            tensorIso (Iso.refl _) (p.evalLift obj hom b ≪≫ tensorIso (Iso.refl _) κ ≪≫
              (q.evalLift obj hom b).symm) ≪≫ ((q.lift b).evalLift obj hom a).symm) _ ≪≫
          (((q.lift b).lift a).evalAppend obj hom _).symm).symm ≪≫
        removePathIso ε p ≪≫ whiskerLeftIso _ κ := by
  have hn : (removeNat ε (p.eval obj hom)).hom ≫ hom (rem L) ◁ κ.hom =
      tensorHom₂ (𝟙 (𝟙 (obj a))) (tensorHom₂ (𝟙 (𝟙 (obj b))) κ.hom) ▷ hom (rem L') ≫
        (removeNat ε (q.eval obj hom)).hom := by
    have h := evHeadNat_natural e κ.hom
    simp only [BicatSquare.IsNatural] at h
    simp only [removeNat, BicatSquare.changeEnds]
    dsimp [whiskerLeftIso, whiskerRightIso]
    simp only [Category.assoc]
    rw [← whisker_exchange, ← reassoc_of% h, whisker_exchange_assoc]
  have ht : tensorHom₂ (𝟙 (𝟙 (obj a))) ((q.evalLift obj hom b).hom ≫
        tensorHom₂ (𝟙 (𝟙 (obj b))) κ.inv ≫ (p.evalLift obj hom b).inv) ≫
      tensorHom₂ (𝟙 (𝟙 (obj a))) (p.evalLift obj hom b).hom ≫
        tensorHom₂ (𝟙 (𝟙 (obj a))) (tensorHom₂ (𝟙 (𝟙 (obj b))) κ.hom) =
      tensorHom₂ (𝟙 (𝟙 (obj a))) (q.evalLift obj hom b).hom := by
    rw [← HomFunctor.tensorHom₂_comp, ← HomFunctor.tensorHom₂_comp]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, ← HomFunctor.tensorHom₂_comp,
      Iso.inv_hom_id, HomFunctor.tensorHom₂_id, Category.comp_id]
  apply Iso.ext
  simp only [removePathIso]
  simp [whiskerLeftIso, whiskerRightIso, tensorIso] at hn ⊢
  have ht' := congrArg (fun m => m ▷ hom (rem L')) ht
  simp only [comp_whiskerRight] at ht'
  erw [hn, reassoc_of% ht']

/-- The exchange of the removal is its interchange with the path, undone. -/
theorem exchange_remove {l l' : List O} (q : Layers G l l') :
    LayerReading.exchange ((removeReading ε).square l) ((removeReading ε).square l') q =
      whiskerRightIso (ρ_ _) _ ≪≫ (removeNat ε (q.eval obj hom)).symm ≪≫
        whiskerRightIso
          ((q.lift b).evalLift obj hom a ≪≫
            tensorIso (Iso.refl _) (q.evalLift obj hom b)).symm _ ≪≫
        whiskerLeftIso _ (ρ_ _).symm := by
  have h₁ := fun m : List O => BicatSquare.isCompatible_changeEnds
    (associatorReadingIso (obj a) (obj b) (nest obj m)).symm (Iso.refl _)
    (BicatSquare.changeSides (Iso.refl _) ((ε m).symm ≪≫ (ρ_ _).symm)
      (BicatSquare.equivalenceSquare (associator (obj a) (obj b) (nest obj m))
        (tensorHom e (𝟙 (nest obj m)))
        (SymmetricMonoidalBicategoryData.leftUnitor (nest obj m)).hom))
  have hA := (h₁ l).comp (BicatSquare.isCompatible_refl (leftUnitorNat (q.eval obj hom)))
  have hB := (Word.isCompatible_slide_pair (hom := hom) a b q).symm.comp (h₁ l')
  refine Iso.ext (BicatSquare.IsNatural.eq_transport
    ((Word.tensor (.of a) (.of b)).readingInverse obj l) ?_).symm
  refine BicatSquare.IsNatural.congr hA hB ?_
  rw [BicatSquare.comp_changeSides_left, BicatSquare.comp_changeSides]
  refine (BicatSquare.isNatural_equivalenceSquare
    (associatorNat (𝟙 (obj a)) (𝟙 (obj b)) (q.eval obj hom))
    (BicatSquare.tensor (evSquare e) (BicatSquare.id (q.eval obj hom)))
    (leftUnitorNat (q.eval obj hom))).changeSides ?_ ?_
  · rw [evSquare_eq, ← BicatSquare.changeSides_refl (BicatSquare.id (q.eval obj hom)),
      BicatSquare.tensor_changeSides, BicatSquare.tensor_idSides_id, tensorIso_refl]
    simp [whiskerLeftIso, whiskerRightIso]
    erw [← comp_whiskerRight, ← SymmetricMonoidalBicategoryData.tensor.map₂_comp]
    simp
    erw [SymmetricMonoidalBicategoryData.tensor.map₂_id]
    simp
  · change _ = (evHeadNat e (q.eval obj hom)).inv ≫ _
    simp only [removeNat]
    generalize evHeadNat e (q.eval obj hom) = W
    generalize (q.lift b).evalLift obj hom a ≪≫
      tensorIso (Iso.refl _) (q.evalLift obj hom b) = E
    simp [whiskerLeftIso, whiskerRightIso, whisker_exchange_assoc]

variable {P : ∀ {L L' : List O} {p q : Layers G L L'},
    (p.eval obj hom ≅ q.eval obj hom) → Prop}

/-- A removal slides in a congruence containing its interchanges with single layers. -/
theorem mem_exchange_remove (h : IsLayerCongruence (obj := obj) (hom := hom) P)
    (hrem : ∀ {L L' : List O} (f : Layer G L L'), P (removeInterchange ε f))
    {l l' : List O} (q : Layers G l l') :
    P (p := ((removeReading ε).path l).append q)
      (q := ((q.lift b).lift a).append ((removeReading ε).path l'))
      (((removeReading ε).path l).evalAppend obj hom q ≪≫
        LayerReading.exchange ((removeReading ε).square l) ((removeReading ε).square l') q ≪≫
        (((q.lift b).lift a).evalAppend obj hom ((removeReading ε).path l')).symm) := by
  have hp : ∀ {L L' : List O} (r : Layers G L L'),
      P (p := ((r.lift b).lift a).append (.single (.of (rem L'))))
        (q := Layers.cons (.of (rem L)) r) (removePathIso ε r) := by
    intro L L' r
    induction r with
    | nil L =>
      rw [removePathIso_nil]
      exact h.refl _
    | cons f r ih =>
      rw [removePathIso_cons]
      exact h.trans (h.prepend (.cons a (.cons b f)) ih) (h.append r (hrem f))
  convert h.symm (hp q) using 1
  rw [exchange_remove]
  ext
  simp only [removePathIso, Layers.evalAppend]
  generalize removeNat ε (q.eval obj hom) = W
  generalize (q.lift b).evalLift obj hom a ≪≫
    tensorIso (Iso.refl _) (q.evalLift obj hom b) = E
  simp [whiskerLeftIso, whiskerRightIso]

end CobordismLow
