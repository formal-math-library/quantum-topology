/-
The values of two joined components read on paths of layers.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Bouquet.Comparison
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.PentagonReading
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Moves.HeadCells
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.HandleSentences

/-!
# Two components joined, on paths

Two rows of handles in succession are one row, by associators and a unitor alone, so their paths
are equal.  Hence a cell at the seam of two components which is matched by a cell of paths gives,
between the values of the components, the cell which this path cell gives between their paths.

## Main definitions

* `Push.surfacePath`: a closed surface is the value of the path of its component.
* `Push.seamCell`: a cell of paths at the seam of two components.

## Main results

* `Push.closedPathIso_component`: the path isomorphism of a component is `surfacePath`.
* `Push.exists_seam_join`, `Push.exists_seam_split`: the standard cells are cells at the seam.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open Canon.SymmetricMonoidalBicategoryData (nest Layer Layers IsIdentification)
open Canon.SymmetricMonoidalComputad (Word Sentence LayerReading)
open BordismPresentation.Generation
open BordismPresentation.MappingClass (surface tower torus)

noncomputable section

namespace BordismPresentation.Push

attribute [local instance] Canon.Bridge.symMon

section Transfer

variable {B : Type u₁} [Bicategory.{w, v} B] {o : B} {Sa Sb Sc Ta Tb Tc Pa Pb Pc PP : o ⟶ o}
  (ea : Sa = Ta) (eb : Sb = Tb) (ec : Sc = Tc) (A : Ta ≅ Pa) (B' : Tb ≅ Pb) (C : Tc ≅ Pc)
  (app : Pa ≫ Pb ≅ PP)
include ea eb ec

/-- A cell read on paths, between equal values. -/
theorem readCell_transfer {η : Ta ≫ Tb ⟶ Tc} {J : Sa ≫ Sb ⟶ Sc} (hJ : HEq J η) (R : PP ⟶ Pc)
    (hη : η ≫ C.hom = (whiskerRightIso A Tb ≪≫ whiskerLeftIso Pa B' ≪≫ app).hom ≫ R) :
    J ≫ (eqToIso ec ≪≫ C).hom =
      (whiskerRightIso (eqToIso ea ≪≫ A) Sb ≪≫
        whiskerLeftIso Pa (eqToIso eb ≪≫ B') ≪≫ app).hom ≫ R := by
  subst ea eb ec
  obtain rfl := eq_of_heq hJ
  simpa using hη

/-- A cell read on paths backwards, between equal values. -/
theorem readCell_transfer_back {η : Tc ⟶ Ta ≫ Tb} {J : Sc ⟶ Sa ≫ Sb} (hJ : HEq J η)
    (R : Pc ⟶ PP)
    (hη : η ≫ (whiskerRightIso A Tb ≪≫ whiskerLeftIso Pa B' ≪≫ app).hom = C.hom ≫ R) :
    J ≫ (whiskerRightIso (eqToIso ea ≪≫ A) Sb ≪≫
        whiskerLeftIso Pa (eqToIso eb ≪≫ B') ≪≫ app).hom =
      (eqToIso ec ≪≫ C).hom ≫ R := by
  subst ea eb ec
  obtain rfl := eq_of_heq hJ
  simpa using hη

end Transfer

variable {N : SymMonBicat.{w, v, u₁}} (D : ModularObjectData N) (h : D.RigidityLaw)

/-- A row of handles as a sentence of generators. -/
abbrev rowSentence (g : ℕ) : Sentence GeneratorHom.{u} circle circle :=
  toLayered (handles g)

/-- A component as a sentence of generators. -/
abbrev componentSentence (g : ℕ) : Sentence GeneratorHom.{u} .unit .unit :=
  .comp (.of .cup) (.comp (rowSentence g) (.of .cap))

/-- The value of a component is the closed surface. -/
theorem componentSentence_eval (g : ℕ) :
    layeredValue.{w, v, u₁, u} D (componentSentence g) = surface D g :=
  congrArg (fun x => D.unit ≫ x ≫ D.counit) (layeredValue_handles (D := D) g)

/-- A closed surface is the value of the path of its component. -/
def surfacePath (g : ℕ) :
    surface D g ≅ pathValue D (componentPath.{w, v, u₁, u} h g) :=
  eqToIso (componentSentence_eval.{w, v, u₁, u} D g).symm ≪≫
    (ribbonReading D h).closedCell (componentSentence g)

/-- The path isomorphism of a component is that of its surface. -/
theorem closedPathIso_component (g : ℕ) :
    eqToIso (MappingClass.sentence_closedComponent.{w, v, u₁, u} D g).symm ≪≫
        closedPathIso h (closedComponentSentence g) =
      surfacePath D h g := by
  obtain ⟨e, he⟩ : Classification.IsEqNorm (N := N) (o := fun _ : PUnit.{u + 1} => D.obj)
      (val := @dataHom _ D) (closedComponentSentence.{u} g) :=
    (Classification.IsEqNorm.comp ⟨rfl, rfl⟩ (isEqNorm_handles g)).comp ⟨rfl, rfl⟩
  have key : ∀ {C : Type v} [Category.{w} C] {A B B' E F : C} (i : B ≅ B')
      (p : A = B) (e : B = B') (e' : B' = E) (p' : A = E) (c : E ≅ F),
      i = eqToIso e → eqToIso p ≪≫ i ≪≫ eqToIso e' ≪≫ c = eqToIso p' ≪≫ c := by
    rintro C _ A B B' E F i rfl rfl rfl p' c rfl
    simp
  exact key _ _ e _ _ _ he

/-- The rows of two components are one row, by associators and a unitor. -/
def rowsJoined : (a b : ℕ) →
    (layeredValue.{w, v, u₁, u} D (rowSentence a) ≫ layeredValue D (rowSentence b) ≅
      layeredValue D (rowSentence (b + a)))
  | 0, _ => λ_ _
  | a + 1, b => α_ _ _ _ ≪≫ whiskerLeftIso _ (rowsJoined a b)

/-- It is the identification of the paths. -/
theorem isMatched_rowsJoined : ∀ a b : ℕ,
    (ribbonReading D h).IsMatched
      (fun {_ _ _ _} m => IsIdentification (obj := letterValue D)
        (hom := fun f => layerValue D f) m)
      (f := .comp (rowSentence.{u} a) (rowSentence b)) (g := rowSentence (b + a))
      (rowsJoined D a b)
  | 0, _ => LayerReading.isMatched_idComp
      Canon.SymmetricMonoidalBicategoryData.isLayerCongruence_isIdentification _
  | a + 1, b =>
    have hI := Canon.SymmetricMonoidalBicategoryData.isLayerCongruence_isIdentification
      (obj := letterValue.{w, v, u₁, u} D) (hom := fun f => layerValue D f)
    (LayerReading.isMatched_compAssoc hI (toLayered (RibbonGen₁.m.comp RibbonGen₁.Δ))
      (rowSentence a) (rowSentence b)).trans hI ((isMatched_rowsJoined a b).whiskerLeft hI _)

/-- Two rows joined are the standard joined rows. -/
theorem rowsJoined_heq : ∀ a b : ℕ,
    HEq (rowsJoined.{w, v, u₁, u} D a b) (StandardHandle.towerAdd D a b)
  | 0, b => by
    change HEq (λ_ _) (λ_ _)
    exact congr_arg_heq (fun x => λ_ x) (layeredValue_handles b)
  | a + 1, b => by
    have key : ∀ {Ta Ta' Tb Tb' Tc Tc' : D.obj ⟶ D.obj} (i : Ta ≫ Tb ≅ Tc)
        (i' : Ta' ≫ Tb' ≅ Tc'), Ta = Ta' → Tb = Tb' → Tc = Tc' → HEq i i' →
        HEq (α_ (torus D) Ta Tb ≪≫ whiskerLeftIso (torus D) i)
          (α_ (torus D) Ta' Tb' ≪≫ whiskerLeftIso (torus D) i') := by
      rintro Ta Ta' Tb Tb' Tc Tc' i i' rfl rfl rfl hi
      rw [eq_of_heq hi]
    exact key (rowsJoined D a b) _ (layeredValue_handles (D := D) a)
      (layeredValue_handles (D := D) b)
      (layeredValue_handles (D := D) (b + a)) (rowsJoined_heq a b)

/-- The cap of one component and the cup of the next. -/
abbrev seamPath : Layers RibbonLayer [letter.{u}] [letter.{u}] :=
  .cons (.of (.cap [])) (.cons (.of (.cup [])) (.nil _))

/-- Two components in succession with a path at their seam. -/
abbrev seamedPath (a b : ℕ) (p : Layers RibbonLayer [letter.{u}] [letter.{u}]) :
    Layers RibbonLayer ([] : List PUnit.{u + 1}) [] :=
  (Layers.cons (.of (.cup [])) (.nil _)).append ((handlesPath.{w, v, u₁, u} D h a).append
    (p.append ((handlesPath D h b).append (.cons (.of (.cap [])) (.nil _)))))

/-- A cell of paths at the seam of two components. -/
def seamCell (a b : ℕ) {p p' : Layers RibbonLayer [letter.{u}] [letter.{u}]}
    (m : pathValue D p ⟶ pathValue D p') :
    pathValue D (seamedPath.{w, v, u₁, u} D h a b p) ⟶ pathValue D (seamedPath D h a b p') :=
  (Layers.evalAppend _ _ _ _).hom ≫ _ ◁ ((Layers.evalAppend _ _ _ _).hom ≫
    _ ◁ ((Layers.evalAppend _ _ _ _).hom ≫ m ▷ _ ≫ (Layers.evalAppend _ _ _ _).inv) ≫
      (Layers.evalAppend _ _ _ _).inv) ≫ (Layers.evalAppend _ _ _ _).inv

variable (a b : ℕ)

/-- Two components in succession are read through their seam. -/
def seamReading :
    layeredValue.{w, v, u₁, u} D (componentSentence a) ≫ layeredValue D (componentSentence b) ≅
      D.unit ≫ layeredValue D (rowSentence a) ≫ (D.counit ≫ D.unit) ≫
        layeredValue D (rowSentence b) ≫ D.counit :=
  α_ _ _ _ ≪≫ whiskerLeftIso _ (α_ _ _ _ ≪≫ whiskerLeftIso _ (α_ _ _ _).symm)

/-- One component is read through an empty seam. -/
def joinedReading :
    D.unit ≫ layeredValue.{w, v, u₁, u} D (rowSentence a) ≫ 𝟙 D.obj ≫
        layeredValue D (rowSentence b) ≫ D.counit ≅
      layeredValue D (componentSentence (b + a)) :=
  whiskerLeftIso _ (whiskerLeftIso _ (λ_ _) ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (rowsJoined D a b) _)

/-- The readings are identifications of the paths. -/
theorem isMatched_seamReading :
    (ribbonReading D h).IsMatched
        (fun {_ _ _ _} m => IsIdentification (obj := letterValue D)
        (hom := fun f => layerValue D f) m)
        (f := .comp (componentSentence.{u} a) (componentSentence b))
        (g := .comp (.of .cup) (.comp (rowSentence a)
          (.comp (.comp (.of .cap) (.of .cup)) (.comp (rowSentence b) (.of .cap)))))
        (seamReading D a b) ∧
      (ribbonReading D h).IsMatched
        (fun {_ _ _ _} m => IsIdentification (obj := letterValue D)
        (hom := fun f => layerValue D f) m)
        (f := .comp (.of .cup) (.comp (rowSentence.{u} a)
          (.comp (.id circle) (.comp (rowSentence b) (.of .cap)))))
        (g := componentSentence (b + a)) (joinedReading D a b) := by
  have hI := Canon.SymmetricMonoidalBicategoryData.isLayerCongruence_isIdentification
    (obj := letterValue.{w, v, u₁, u} D) (hom := fun f => layerValue D f)
  exact ⟨(LayerReading.isMatched_compAssoc hI (.of .cup) (.comp (rowSentence a) (.of .cap))
      (componentSentence b)).trans hI
      (((LayerReading.isMatched_compAssoc hI (rowSentence a) (.of .cap)
        (componentSentence b)).trans hI
        (((LayerReading.isMatched_compAssoc hI (.of .cap) (.of .cup)
          (.comp (rowSentence b) (.of .cap))).symm hI).whiskerLeft hI _)).whiskerLeft hI _),
    ((((LayerReading.isMatched_idComp hI (.comp (rowSentence b) (.of .cap))).whiskerLeft hI
      (rowSentence a)).trans hI (((LayerReading.isMatched_compAssoc hI (rowSentence a)
        (rowSentence b) (.of .cap)).symm hI).trans hI
          ((isMatched_rowsJoined D h a b).whiskerRight hI _))).whiskerLeft hI _)⟩

/-- The standard join and split, read through the seam. -/
theorem seamReading_heq :
    HEq (StandardHandle.join D a b)
        (((seamReading.{w, v, u₁, u} D a b).hom ≫
          D.unit ◁ layeredValue D (rowSentence a) ◁
            D.mu ▷ (layeredValue D (rowSentence b) ≫ D.counit)) ≫
          (joinedReading D a b).hom) ∧
      HEq (StandardHandle.split D a b)
        (((joinedReading.{w, v, u₁, u} D a b).inv ≫
          D.unit ◁ layeredValue D (rowSentence a) ◁
            D.muDagger ▷ (layeredValue D (rowSentence b) ≫ D.counit)) ≫
          (seamReading D a b).inv) := by
  have key : ∀ {Ta Ta' Tb Tb' Tc Tc' : D.obj ⟶ D.obj} (i : Ta ≫ Tb ≅ Tc)
      (i' : Ta' ≫ Tb' ≅ Tc'), Ta' = Ta → Tb' = Tb → Tc' = Tc → HEq i' i →
      HEq ((𝟙 _ : (D.unit ≫ Ta ≫ D.counit) ≫ D.unit ≫ Tb ≫ D.counit ⟶ _) ⊗≫
          (D.unit ≫ Ta) ◁ D.mu ▷ (Tb ≫ D.counit) ⊗≫ D.unit ◁ i.hom ▷ D.counit)
          (((α_ _ _ _ ≪≫ whiskerLeftIso D.unit (α_ _ _ _ ≪≫ whiskerLeftIso Ta'
              (α_ D.counit D.unit (Tb' ≫ D.counit)).symm)).hom ≫
            D.unit ◁ Ta' ◁ D.mu ▷ (Tb' ≫ D.counit)) ≫
            (whiskerLeftIso D.unit (whiskerLeftIso Ta' (λ_ _) ≪≫ (α_ _ _ _).symm ≪≫
              whiskerRightIso i' D.counit)).hom) ∧
        HEq (D.unit ◁ i.inv ▷ D.counit ⊗≫ (D.unit ≫ Ta) ◁ D.muDagger ▷ (Tb ≫ D.counit) ⊗≫
            (𝟙 _ : _ ⟶ (D.unit ≫ Ta ≫ D.counit) ≫ D.unit ≫ Tb ≫ D.counit))
          (((whiskerLeftIso D.unit (whiskerLeftIso Ta' (λ_ _) ≪≫ (α_ _ _ _).symm ≪≫
              whiskerRightIso i' D.counit)).inv ≫
            D.unit ◁ Ta' ◁ D.muDagger ▷ (Tb' ≫ D.counit)) ≫
            (α_ _ _ _ ≪≫ whiskerLeftIso D.unit (α_ _ _ _ ≪≫ whiskerLeftIso Ta'
              (α_ D.counit D.unit (Tb' ≫ D.counit)).symm)).inv) := by
    rintro Ta Ta' Tb Tb' Tc Tc' i i' rfl rfl rfl hi
    rw [eq_of_heq hi]
    simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom,
      whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv]
    exact ⟨heq_of_eq (by bicategory), heq_of_eq (by bicategory)⟩
  exact key (StandardHandle.towerAdd D a b) (rowsJoined D a b) (layeredValue_handles (D := D) a)
    (layeredValue_handles (D := D) b) (layeredValue_handles (D := D) (b + a))
    (rowsJoined_heq D a b)

/-- **The join of two components is a cell at their seam.** -/
theorem exists_seam_join :
    ∃ (e : (componentPath.{w, v, u₁, u} h a).append (componentPath h b) =
        seamedPath.{w, v, u₁, u} D h a b seamPath)
      (e' : seamedPath.{w, v, u₁, u} D h a b (.nil _) = componentPath h (b + a)),
      StandardHandle.join D a b ≫ (surfacePath.{w, v, u₁, u} D h (b + a)).hom =
        (whiskerRightIso (surfacePath.{w, v, u₁, u} D h a) _ ≪≫
          whiskerLeftIso _ (surfacePath D h b) ≪≫
            (Layers.evalAppend (letterValue D) (fun f => layerValue D f) _ _).symm).hom ≫
          eqToHom (congrArg (pathValue D) e) ≫ seamCell D h a b (muHead D []) ≫
            eqToHom (congrArg (pathValue D) e') := by
  obtain ⟨hs, ht⟩ := isMatched_seamReading.{w, v, u₁, u} D h a b
  have e := (hs []).choose_spec.1.choose
  have e' := (ht []).choose_spec.1.choose
  refine ⟨e, e', ?_⟩
  have hm := (matches_muHead h ([] : List PUnit.{u + 1})).whiskerRight
    (.comp (rowSentence b) (.of .cap))
  have hl := ((LayerReading.Matches.of_identification hs [] e).trans
    ((hm.whiskerLeft (rowSentence a)).whiskerLeft (.of .cup))).trans
      (LayerReading.Matches.of_identification ht [] e')
  have hc := hl.closedCell
  rw [LayerReading.closedCell_comp] at hc
  refine (readCell_transfer (componentSentence_eval D a).symm (componentSentence_eval D b).symm
    (componentSentence_eval D (b + a)).symm _ _ _ _ (seamReading_heq D a b).1 _ hc).trans
      (congrArg _ (Category.assoc _ _ _))

/-- **The split of a component is a cell at the seam.** -/
theorem exists_seam_split :
    ∃ (e : componentPath h (b + a) = seamedPath.{w, v, u₁, u} D h a b (.nil _))
      (e' : seamedPath.{w, v, u₁, u} D h a b seamPath =
        (componentPath.{w, v, u₁, u} h a).append (componentPath h b)),
      StandardHandle.split D a b ≫ (whiskerRightIso (surfacePath.{w, v, u₁, u} D h a) _ ≪≫
          whiskerLeftIso _ (surfacePath D h b) ≪≫
            (Layers.evalAppend (letterValue D) (fun f => layerValue D f) _ _).symm).hom =
        (surfacePath.{w, v, u₁, u} D h (b + a)).hom ≫
          eqToHom (congrArg (pathValue D) e) ≫ seamCell D h a b (muDaggerHead D []) ≫
            eqToHom (congrArg (pathValue D) e') := by
  obtain ⟨hs, ht⟩ := isMatched_seamReading.{w, v, u₁, u} D h a b
  have hI := Canon.SymmetricMonoidalBicategoryData.isLayerCongruence_isIdentification
    (obj := letterValue.{w, v, u₁, u} D) (hom := fun f => layerValue D f)
  have e := ((ht.symm hI) []).choose_spec.1.choose
  have e' := ((hs.symm hI) []).choose_spec.1.choose
  refine ⟨e, e', ?_⟩
  have hm := (matches_muDaggerHead h ([] : List PUnit.{u + 1})).whiskerRight
    (.comp (rowSentence b) (.of .cap))
  have hl := ((LayerReading.Matches.of_identification (ht.symm hI) [] e).trans
    ((hm.whiskerLeft (rowSentence a)).whiskerLeft (.of .cup))).trans
      (LayerReading.Matches.of_identification (hs.symm hI) [] e')
  have hc := hl.closedCell
  rw [LayerReading.closedCell_comp] at hc
  refine (readCell_transfer_back (componentSentence_eval D a).symm (componentSentence_eval D b).symm
    (componentSentence_eval D (b + a)).symm _ _ _ _ (seamReading_heq D a b).2 _ hc).trans
      (congrArg _ (Category.assoc _ _ _))

end BordismPresentation.Push
