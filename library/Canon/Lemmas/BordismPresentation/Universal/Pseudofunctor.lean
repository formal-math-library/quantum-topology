/-
The strict pseudofunctor out of a free symmetric monoidal bicategory given by a model.
-/
import Canon.Lemmas.BordismPresentation.Universal.StructureCells

/-!
# The pseudofunctor of a model

For coordinates `c` of a bicategory `F` free on a presentation and a model `φ` in `N`, an object
goes to the value of its word, a 1-morphism to the value of its sentence and a 2-morphism to the
value of any of its paragraphs. Identities and composites go to identities and composites, so
the comparison cells are equalities.

* `BordismPresentation.Universal.Coordinates.liftValue`: the value of a 2-morphism at lifts.
* `BordismPresentation.Universal.Coordinates.pseudofunctor`: the pseudofunctor `F → N`.
* `BordismPresentation.Universal.Coordinates.pseudofunctor_obj_word`,
  `pseudofunctor_map_sentence`: its values on words and sentences.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

noncomputable section

namespace BordismPresentation.Universal.Coordinates

variable {P : SymmetricMonoidalPresentation.{u}} {F : SymMonBicat.{u, u, u}}
  (c : Coordinates P F) {N : SymMonBicat.{w, v, u₁}} (φ : P.Model N)

/-- The value of a 2-morphism between 1-morphisms with given sentences. -/
def liftValue : {x y : F.carrier} → {lx : c.ObjLift x} → {ly : c.ObjLift y} → {g h : x ⟶ y} →
    (lg : c.HomLift lx ly g) → (lh : c.HomLift lx ly h) → (g ⟶ h) →
      (φ.sentence lg.1 ⟶ φ.sentence lh.1)
  | _, _, ⟨_, rfl⟩, ⟨_, rfl⟩, _, _, ⟨_, .refl _⟩, ⟨_, .refl _⟩, η => c.value φ η

/-- The sentence of an identity has the identity as value. -/
theorem sentence_idLift {x : F.carrier} (lx : c.ObjLift x) (l : c.HomLift lx lx (𝟙 x)) :
    φ.sentence l.1 = 𝟙 (φ.word lx.1) := by
  obtain ⟨a, rfl⟩ := lx
  obtain rfl : l = ⟨idSentence a, HEq.rfl⟩ := Subsingleton.elim _ _
  rfl

/-- The sentence of a composite has the composite as value. -/
theorem sentence_compLift {x y z : F.carrier} {lx : c.ObjLift x} {ly : c.ObjLift y}
    {lz : c.ObjLift z} {f : x ⟶ y} {g : y ⟶ z} (lf : c.HomLift lx ly f)
    (lg : c.HomLift ly lz g) (l : c.HomLift lx lz (f ≫ g)) :
    φ.sentence l.1 = φ.sentence lf.1 ≫ φ.sentence lg.1 := by
  obtain ⟨a, rfl⟩ := lx
  obtain ⟨b, rfl⟩ := ly
  obtain ⟨d, rfl⟩ := lz
  obtain ⟨s, ⟨⟩⟩ := lf
  obtain ⟨t, ⟨⟩⟩ := lg
  obtain rfl : l = ⟨t.comp s, HEq.rfl⟩ := Subsingleton.elim _ _
  rfl

variable {c φ}

/-- The value at lifts of an identity 2-morphism is the identity. -/
theorem liftValue_id {x y : F.carrier} {lx : c.ObjLift x} {ly : c.ObjLift y} {g : x ⟶ y}
    (lg : c.HomLift lx ly g) : c.liftValue φ lg lg (𝟙 g) = 𝟙 (φ.sentence lg.1) := by
  obtain ⟨a, rfl⟩ := lx
  obtain ⟨b, rfl⟩ := ly
  obtain ⟨s, ⟨⟩⟩ := lg
  exact (c.corresponds_id φ s).value_eq

/-- The value at lifts of a vertical composite is the composite of the values. -/
theorem liftValue_comp {x y : F.carrier} {lx : c.ObjLift x} {ly : c.ObjLift y} {f g h : x ⟶ y}
    (lf : c.HomLift lx ly f) (lg : c.HomLift lx ly g) (lh : c.HomLift lx ly h) (η : f ⟶ g)
    (θ : g ⟶ h) :
    c.liftValue φ lf lh (η ≫ θ) = c.liftValue φ lf lg η ≫ c.liftValue φ lg lh θ := by
  obtain ⟨a, rfl⟩ := lx
  obtain ⟨b, rfl⟩ := ly
  obtain ⟨r, ⟨⟩⟩ := lf
  obtain ⟨s, ⟨⟩⟩ := lg
  obtain ⟨t, ⟨⟩⟩ := lh
  exact ((c.corresponds_value φ η).comp (c.corresponds_value φ θ)).value_eq

/-- The value at lifts of a left whiskering is the left whiskering of the value. -/
theorem liftValue_whiskerLeft {x y z : F.carrier} {lx : c.ObjLift x} {ly : c.ObjLift y}
    {lz : c.ObjLift z} {f : x ⟶ y} {g h : y ⟶ z} (lf : c.HomLift lx ly f)
    (lg : c.HomLift ly lz g) (lh : c.HomLift ly lz h) (l : c.HomLift lx lz (f ≫ g))
    (l' : c.HomLift lx lz (f ≫ h)) (η : g ⟶ h) :
    c.liftValue φ l l' (f ◁ η) = eqToHom (c.sentence_compLift φ lf lg l) ≫
      φ.sentence lf.1 ◁ c.liftValue φ lg lh η ≫
        eqToHom (c.sentence_compLift φ lf lh l').symm := by
  obtain ⟨a, rfl⟩ := lx
  obtain ⟨b, rfl⟩ := ly
  obtain ⟨d, rfl⟩ := lz
  obtain ⟨r, ⟨⟩⟩ := lf
  obtain ⟨s, ⟨⟩⟩ := lg
  obtain ⟨t, ⟨⟩⟩ := lh
  obtain rfl : l = ⟨s.comp r, HEq.rfl⟩ := Subsingleton.elim _ _
  obtain rfl : l' = ⟨t.comp r, HEq.rfl⟩ := Subsingleton.elim _ _
  exact ((c.corresponds_value φ η).whiskerLeft r).value_eq.trans
    ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- The value at lifts of a right whiskering is the right whiskering of the value. -/
theorem liftValue_whiskerRight {x y z : F.carrier} {lx : c.ObjLift x} {ly : c.ObjLift y}
    {lz : c.ObjLift z} {f g : x ⟶ y} {h : y ⟶ z} (lf : c.HomLift lx ly f)
    (lg : c.HomLift lx ly g) (lh : c.HomLift ly lz h) (l : c.HomLift lx lz (f ≫ h))
    (l' : c.HomLift lx lz (g ≫ h)) (η : f ⟶ g) :
    c.liftValue φ l l' (η ▷ h) = eqToHom (c.sentence_compLift φ lf lh l) ≫
      c.liftValue φ lf lg η ▷ φ.sentence lh.1 ≫
        eqToHom (c.sentence_compLift φ lg lh l').symm := by
  obtain ⟨a, rfl⟩ := lx
  obtain ⟨b, rfl⟩ := ly
  obtain ⟨d, rfl⟩ := lz
  obtain ⟨r, ⟨⟩⟩ := lf
  obtain ⟨s, ⟨⟩⟩ := lg
  obtain ⟨t, ⟨⟩⟩ := lh
  obtain rfl : l = ⟨t.comp r, HEq.rfl⟩ := Subsingleton.elim _ _
  obtain rfl : l' = ⟨t.comp s, HEq.rfl⟩ := Subsingleton.elim _ _
  exact ((c.corresponds_value φ η).whiskerRight t).value_eq.trans
    ((Category.id_comp _).trans (Category.comp_id _)).symm


/-- The value at lifts of an associator is the associator. -/
theorem liftValue_associator {x y z t : F.carrier} {lx : c.ObjLift x} {ly : c.ObjLift y}
    {lz : c.ObjLift z} {lt : c.ObjLift t} {f : x ⟶ y} {g : y ⟶ z} {h : z ⟶ t}
    (lf : c.HomLift lx ly f) (lg : c.HomLift ly lz g) (lh : c.HomLift lz lt h)
    (lfg : c.HomLift lx lz (f ≫ g)) (lgh : c.HomLift ly lt (g ≫ h))
    (l : c.HomLift lx lt ((f ≫ g) ≫ h)) (l' : c.HomLift lx lt (f ≫ g ≫ h)) :
    c.liftValue φ l l' (α_ f g h).hom = eqToHom (c.sentence_compLift φ lfg lh l) ≫
      eqToHom (c.sentence_compLift φ lf lg lfg) ▷ φ.sentence lh.1 ≫
        (α_ (φ.sentence lf.1) (φ.sentence lg.1) (φ.sentence lh.1)).hom ≫
          φ.sentence lf.1 ◁ eqToHom (c.sentence_compLift φ lg lh lgh).symm ≫
            eqToHom (c.sentence_compLift φ lf lgh l').symm := by
  obtain ⟨a, rfl⟩ := lx
  obtain ⟨b, rfl⟩ := ly
  obtain ⟨d, rfl⟩ := lz
  obtain ⟨e, rfl⟩ := lt
  obtain ⟨r, ⟨⟩⟩ := lf
  obtain ⟨s, ⟨⟩⟩ := lg
  obtain ⟨k, ⟨⟩⟩ := lh
  obtain rfl : lfg = ⟨s.comp r, HEq.rfl⟩ := Subsingleton.elim _ _
  obtain rfl : lgh = ⟨k.comp s, HEq.rfl⟩ := Subsingleton.elim _ _
  obtain rfl : l = ⟨k.comp (s.comp r), HEq.rfl⟩ := Subsingleton.elim _ _
  obtain rfl : l' = ⟨(k.comp s).comp r, HEq.rfl⟩ := Subsingleton.elim _ _
  refine (c.correspondsIso_associator φ r s k).1.value_eq.trans ?_
  exact (((Category.id_comp _).trans (congrArg (· ≫ _) (id_whiskerRight _ _))).trans
    ((Category.id_comp _).trans ((congrArg ((α_ _ _ _).hom ≫ ·)
      ((Category.comp_id _).trans (Bicategory.whiskerLeft_id _ _))).trans
        (Category.comp_id _)))).symm

/-- The value at lifts of a left unitor is the left unitor. -/
theorem liftValue_leftUnitor {x y : F.carrier} {lx : c.ObjLift x} {ly : c.ObjLift y} {f : x ⟶ y}
    (li : c.HomLift lx lx (𝟙 x)) (lf : c.HomLift lx ly f) (l : c.HomLift lx ly (𝟙 x ≫ f)) :
    c.liftValue φ l lf (λ_ f).hom = eqToHom (c.sentence_compLift φ li lf l) ≫
      eqToHom (c.sentence_idLift φ lx li) ▷ φ.sentence lf.1 ≫ (λ_ (φ.sentence lf.1)).hom := by
  obtain ⟨a, rfl⟩ := lx
  obtain ⟨b, rfl⟩ := ly
  obtain ⟨r, ⟨⟩⟩ := lf
  obtain rfl : li = ⟨idSentence a, HEq.rfl⟩ := Subsingleton.elim _ _
  obtain rfl : l = ⟨r.comp (idSentence a), HEq.rfl⟩ := Subsingleton.elim _ _
  refine (c.correspondsIso_leftUnitor φ r).1.value_eq.trans ?_
  exact ((Category.id_comp _).trans ((congrArg (· ≫ _) (id_whiskerRight _ _)).trans
    (Category.id_comp _))).symm

/-- The value at lifts of a right unitor is the right unitor. -/
theorem liftValue_rightUnitor {x y : F.carrier} {lx : c.ObjLift x} {ly : c.ObjLift y}
    {f : x ⟶ y} (li : c.HomLift ly ly (𝟙 y)) (lf : c.HomLift lx ly f)
    (l : c.HomLift lx ly (f ≫ 𝟙 y)) :
    c.liftValue φ l lf (ρ_ f).hom = eqToHom (c.sentence_compLift φ lf li l) ≫
      φ.sentence lf.1 ◁ eqToHom (c.sentence_idLift φ ly li) ≫ (ρ_ (φ.sentence lf.1)).hom := by
  obtain ⟨a, rfl⟩ := lx
  obtain ⟨b, rfl⟩ := ly
  obtain ⟨r, ⟨⟩⟩ := lf
  obtain rfl : li = ⟨idSentence b, HEq.rfl⟩ := Subsingleton.elim _ _
  obtain rfl : l = ⟨(idSentence b).comp r, HEq.rfl⟩ := Subsingleton.elim _ _
  refine (c.correspondsIso_rightUnitor φ r).1.value_eq.trans ?_
  exact ((Category.id_comp _).trans ((congrArg (· ≫ _) (Bicategory.whiskerLeft_id _ _)).trans
    (Category.id_comp _))).symm

variable (c φ)

/-- The pseudofunctor from the free bicategory to `N` given by a model: objects, 1-morphisms and
2-morphisms go to the values of their words, sentences and paragraphs. -/
def pseudofunctor : Pseudofunctor F.carrier N.carrier where
  obj x := φ.word (c.objLift x).1
  map {x y} g := φ.sentence (c.homLift (c.objLift x) (c.objLift y) g).1
  map₂ η := c.liftValue φ (c.homLift _ _ _) (c.homLift _ _ _) η
  map₂_id _ := liftValue_id _
  map₂_comp η θ := liftValue_comp _ _ _ η θ
  mapId _ := eqToIso (c.sentence_idLift φ _ _)
  mapComp _ _ := eqToIso (c.sentence_compLift φ _ _ _)
  map₂_whisker_left f _ _ η :=
    liftValue_whiskerLeft (c.homLift _ _ f) (c.homLift _ _ _) (c.homLift _ _ _) _ _ η
  map₂_whisker_right η h :=
    liftValue_whiskerRight (c.homLift _ _ _) (c.homLift _ _ _) (c.homLift _ _ h) _ _ η
  map₂_associator f g h :=
    liftValue_associator (c.homLift _ _ f) (c.homLift _ _ g) (c.homLift _ _ h)
      (c.homLift _ _ _) (c.homLift _ _ _) _ _
  map₂_left_unitor f := liftValue_leftUnitor (c.homLift _ _ _) (c.homLift _ _ f) _
  map₂_right_unitor f := liftValue_rightUnitor (c.homLift _ _ _) (c.homLift _ _ f) _

/-- The pseudofunctor takes the object of a word to the value of the word. -/
theorem pseudofunctor_obj_word (a : FreeMonoidalCategory P.gen₀) :
    (c.pseudofunctor φ).obj (c.word a) = φ.word a :=
  congrArg (fun l : c.ObjLift (c.word a) => φ.word l.1) (c.objLift_word a)

/-- The pseudofunctor takes the 1-morphism of a sentence to the value of the sentence. -/
theorem pseudofunctor_map_sentence {a b : FreeMonoidalCategory P.gen₀}
    (f : BinarySentence P.gen₁ a b) :
    HEq ((c.pseudofunctor φ).map (c.sentence f)) (φ.sentence f) := by
  change HEq (φ.sentence (c.homLift (c.objLift (c.word a)) (c.objLift (c.word b))
    (c.sentence f)).1) _
  generalize c.homLift (c.objLift (c.word a)) (c.objLift (c.word b)) (c.sentence f) = l
  revert l
  rw [c.objLift_word a, c.objLift_word b]
  intro l
  obtain rfl : l = ⟨f, HEq.rfl⟩ := Subsingleton.elim _ _
  rfl

end BordismPresentation.Universal.Coordinates
