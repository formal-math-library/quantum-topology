/-
The four cells of the pseudofunctor given by a model, and its values written at lifts.
-/
import Canon.Lemmas.BordismPresentation.Universal.TensorComparison
import Canon.Lemmas.Bicategory.IdentitySymmetricHomomorphism

/-!
# The cells of the pseudofunctor of a model

For coordinates `c` of a free bicategory `F` and a model `φ` in `N`, the cells `ω`, `γ`, `δ`, `u`
of the pseudofunctor `c.pseudofunctor φ` at objects are those at their lifts. The operations of
`F` on words and sentences are recorded as words and sentences, and the values of the
pseudofunctor and of its cells at words and sentences with each lift in view as the lift of a
word or of a sentence, so that it can be replaced by that word or sentence.

* `BordismPresentation.Universal.Coordinates.omegaCell`, `gammaCell`, `deltaCell`, `braidCell`:
  the cells.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

noncomputable section

namespace BordismPresentation.Universal.Coordinates

variable {P : SymmetricMonoidalPresentation.{u}} {F : SymMonBicat.{u, u, u}}
  (c : Coordinates P F) {N : SymMonBicat.{w, v, u₁}} (φ : P.Model N)

/-- The associativity cell `ω` of the pseudofunctor given by a model. -/
def omegaCell (x y z : F.carrier) :
    TensorComparison.AssocCell (c.tensorComparison φ).hom x y z :=
  omegaLift (c.objLift x) (c.objLift y) (c.objLift z) (c.objLift _) (c.objLift _) (c.objLift _)
    (c.objLift _) (c.homLift _ _ _)

/-- The left unit cell `γ` of the pseudofunctor given by a model. -/
def gammaCell (x : F.carrier) :
    TensorComparison.LeftUnitCell (U := F.monoidal.tensorUnit) (U' := N.monoidal.tensorUnit)
      (c.tensorComparison φ).hom (c.unitComparison φ).hom x :=
  gammaLift (c.objLift _) (c.objLift x) (c.objLift _) (c.homLift _ _ _)

/-- The right unit cell `δ` of the pseudofunctor given by a model. -/
def deltaCell (x : F.carrier) :
    TensorComparison.RightUnitCell (U := F.monoidal.tensorUnit) (U' := N.monoidal.tensorUnit)
      (c.tensorComparison φ).hom (c.unitComparison φ).hom x :=
  deltaLift (c.objLift _) (c.objLift x) (c.objLift _) (c.homLift _ _ _)

/-- The braiding cell `u` of the pseudofunctor given by a model. -/
def braidCell (x y : F.carrier) :
    TensorComparison.BraidingCell (c.tensorComparison φ).hom
      F.sylleptic.toBraidedMonoidalBicategory N.sylleptic.toBraidedMonoidalBicategory x y :=
  braidLift (c.objLift x) (c.objLift y) (c.objLift _) (c.objLift _) (c.homLift _ _ _)

/-- An object goes to the value of the word of its lift. -/
theorem pseudofunctor_obj (x : F.carrier) :
    (c.pseudofunctor φ).obj x = φ.word (c.objLift x).1 :=
  rfl

/-- A 1-morphism goes to the value of the sentence of its lift. -/
theorem pseudofunctor_map {x y : F.carrier} (g : x ⟶ y) :
    (c.pseudofunctor φ).map g = φ.sentence (c.homLift (c.objLift x) (c.objLift y) g).1 :=
  rfl

/-- A 2-morphism goes to its value at the lifts. -/
theorem pseudofunctor_map₂ {x y : F.carrier} {g h : x ⟶ y} (η : g ⟶ h) :
    (c.pseudofunctor φ).map₂ η =
      c.liftValue φ (c.homLift (c.objLift x) (c.objLift y) g)
        (c.homLift (c.objLift x) (c.objLift y) h) η :=
  rfl

/-- The value at lifts of an invertible 2-morphism, which is invertible. -/
def liftValueIso {x y : F.carrier} {lx : c.ObjLift x} {ly : c.ObjLift y} {g h : x ⟶ y}
    (lg : c.HomLift lx ly g) (lh : c.HomLift lx ly h) (e : g ≅ h) :
    φ.sentence lg.1 ≅ φ.sentence lh.1 where
  hom := c.liftValue φ lg lh e.hom
  inv := c.liftValue φ lh lg e.inv
  hom_inv_id := by rw [← liftValue_comp, e.hom_inv_id, liftValue_id]
  inv_hom_id := by rw [← liftValue_comp, e.inv_hom_id, liftValue_id]

/-- An invertible 2-morphism goes to its invertible value at the lifts. -/
theorem pseudofunctor_map₂Iso {x y : F.carrier} {g h : x ⟶ y} (e : g ≅ h) :
    (c.pseudofunctor φ).map₂Iso e =
      c.liftValueIso φ (c.homLift (c.objLift x) (c.objLift y) g)
        (c.homLift (c.objLift x) (c.objLift y) h) e :=
  rfl

/-- At the lifts by sentences, the value of an invertible 2-morphism is any that corresponds to
it. -/
theorem liftValueIso_eq {a b : FreeMonoidalCategory P.gen₀} {f g : BinarySentence P.gen₁ a b}
    {η : c.sentence f ≅ c.sentence g} {ν : φ.sentence f ≅ φ.sentence g}
    (h : c.CorrespondsIso φ η ν) :
    c.liftValueIso φ (lx := ⟨a, rfl⟩) (ly := ⟨b, rfl⟩) ⟨f, HEq.rfl⟩ ⟨g, HEq.rfl⟩ η = ν :=
  Iso.ext h.1.value_eq

/-- At the lifts by sentences, the value of a 2-morphism is any that corresponds to it. -/
theorem liftValue_eq {a b : FreeMonoidalCategory P.gen₀} {f g : BinarySentence P.gen₁ a b}
    {η : c.sentence f ⟶ c.sentence g} {ν : φ.sentence f ⟶ φ.sentence g}
    (h : c.Corresponds φ η ν) :
    c.liftValue φ (lx := ⟨a, rfl⟩) (ly := ⟨b, rfl⟩) ⟨f, HEq.rfl⟩ ⟨g, HEq.rfl⟩ η = ν :=
  h.value_eq

section Words

variable {a b d a' b' : FreeMonoidalCategory P.gen₀}

/-- A tensor product of words is a word. -/
theorem tensorObj_word : F.monoidal.tensorObj (c.word a) (c.word b) = c.word (a.tensor b) :=
  rfl

/-- The unit object is a word. -/
theorem unit_word : F.monoidal.tensorUnit.unit = c.word .unit :=
  rfl

/-- The identity of a word is a sentence. -/
theorem id_word : 𝟙 (c.word a) = c.sentence (idSentence a) :=
  rfl

/-- A composite of sentences is a sentence. -/
theorem comp_sentence (f : BinarySentence P.gen₁ a b) (g : BinarySentence P.gen₁ b d) :
    c.sentence f ≫ c.sentence g = c.sentence (g.comp f) :=
  rfl

/-- A tensor product of sentences is a sentence. -/
theorem tensorHom_sentence (f : BinarySentence P.gen₁ a a') (g : BinarySentence P.gen₁ b b') :
    F.monoidal.tensorHom (c.sentence f) (c.sentence g) = c.sentence (f.tensor g) :=
  rfl

/-- An associator at words is a sentence. -/
theorem assocApp_word :
    F.monoidal.assocApp (c.word a) (c.word b) (c.word d) =
      c.sentence (symSentence (.assoc a b d)) :=
  rfl

/-- An inverse associator at words is a sentence. -/
theorem assocInvApp_word :
    F.monoidal.assocInvApp (c.word a) (c.word b) (c.word d) =
      c.sentence (invSentence (.assoc a b d)) :=
  rfl

/-- A left unitor at a word is a sentence. -/
theorem lApp_word :
    F.monoidal.tensorUnit.lApp (c.word a) = c.sentence (symSentence (.leftUnitor a)) :=
  rfl

/-- A right unitor at a word is a sentence. -/
theorem rApp_word :
    F.monoidal.tensorUnit.rApp (c.word a) = c.sentence (invSentence (.rightUnitor a)) :=
  rfl

/-- An inverse right unitor at a word is a sentence. -/
theorem rInvApp_word :
    F.monoidal.tensorUnit.rInvApp (c.word a) = c.sentence (symSentence (.rightUnitor a)) :=
  rfl

/-- A braiding at words is a sentence. -/
theorem bApp_word :
    F.sylleptic.braiding.bApp (c.word a) (c.word b) = c.sentence (symSentence (.braid a b)) :=
  rfl

/-- The comparison with the identity of a word is an equality. -/
theorem pseudofunctor_mapId (a : FreeMonoidalCategory P.gen₀) :
    (c.pseudofunctor φ).mapId (c.word a) =
      eqToIso (c.sentence_idLift φ (c.objLift (c.word a))
        (c.homLift (c.objLift (c.word a)) (c.objLift (c.word a)) (c.sentence (idSentence a)))) :=
  rfl

/-- The comparison with a composite of sentences is an equality. -/
theorem pseudofunctor_mapComp (f : BinarySentence P.gen₁ a b) (g : BinarySentence P.gen₁ b d) :
    (c.pseudofunctor φ).mapComp (c.sentence f) (c.sentence g) =
      eqToIso (c.sentence_compLift φ
        (c.homLift (c.objLift (c.word a)) (c.objLift (c.word b)) (c.sentence f))
        (c.homLift (c.objLift (c.word b)) (c.objLift (c.word d)) (c.sentence g))
        (c.homLift (c.objLift (c.word a)) (c.objLift (c.word d)) (c.sentence (g.comp f)))) :=
  rfl

/-- The value of the pseudofunctor at a tensor product of words. -/
theorem comp_pseudofunctor_obj (a b : FreeMonoidalCategory P.gen₀) :
    (F.monoidal.tensor.comp (c.pseudofunctor φ)).obj (c.word a, c.word b) =
      φ.word (c.objLift (c.word (a.tensor b))).1 :=
  rfl

/-- The tensor product of the values at two objects. -/
theorem prod_pseudofunctor_obj (x y : F.carrier) :
    (((c.pseudofunctor φ).prod (c.pseudofunctor φ)).comp N.monoidal.tensor).obj (x, y) =
      N.monoidal.tensorObj (φ.word (c.objLift x).1) (φ.word (c.objLift y).1) :=
  rfl

/-- The components of the tensor comparison at words are identities along equalities. -/
theorem tensorComparison_app (a b : FreeMonoidalCategory P.gen₀) :
    (c.tensorComparison φ).hom.app (c.word a, c.word b) =
      eqToHom (word_tensorLift (φ := φ) (c.objLift (c.word a)) (c.objLift (c.word b))
        (c.objLift (c.word (a.tensor b)))) :=
  rfl

/-- The naturality cells of the tensor comparison at sentences are unitor squares. -/
theorem tensorComparisonNat_tensorComparison (f : BinarySentence P.gen₁ a a')
    (g : BinarySentence P.gen₁ b b') :
    tensorComparisonNat (c.tensorComparison φ).hom (c.sentence f) (c.sentence g) =
      squareOfEq
        (word_tensorLift (φ := φ) (c.objLift (c.word a)) (c.objLift (c.word b))
          (c.objLift (c.word (a.tensor b))))
        (word_tensorLift (φ := φ) (c.objLift (c.word a')) (c.objLift (c.word b'))
          (c.objLift (c.word (a'.tensor b'))))
        (sentence_tensorLift (c.homLift (c.objLift (c.word a)) (c.objLift (c.word a'))
            (c.sentence f))
          (c.homLift (c.objLift (c.word b)) (c.objLift (c.word b')) (c.sentence g))
          (c.homLift (c.objLift (c.word (a.tensor b))) (c.objLift (c.word (a'.tensor b')))
            (c.sentence (f.tensor g)))) :=
  rfl

/-- The component of the unit comparison is an identity along the equality at the unit word. -/
theorem unitComparison_hom :
    (c.unitComparison φ).hom =
      (equivalenceOfEq (word_unitLift (φ := φ) (c.objLift (c.word .unit)))).hom :=
  rfl

/-- The cell `ω` at words, with its lifts in view. -/
theorem omegaCell_word (a b d : FreeMonoidalCategory P.gen₀) :
    c.omegaCell φ (c.word a) (c.word b) (c.word d) =
      omegaLift (c.objLift (c.word a)) (c.objLift (c.word b)) (c.objLift (c.word d))
        (c.objLift (c.word (a.tensor b))) (c.objLift (c.word (b.tensor d)))
        (c.objLift (c.word ((a.tensor b).tensor d))) (c.objLift (c.word (a.tensor (b.tensor d))))
        (c.homLift (c.objLift (c.word ((a.tensor b).tensor d)))
          (c.objLift (c.word (a.tensor (b.tensor d))))
          (c.sentence (symSentence (.assoc a b d)))) :=
  rfl

/-- The cell `γ` at a word, with its lifts in view. -/
theorem gammaCell_word (a : FreeMonoidalCategory P.gen₀) :
    c.gammaCell φ (c.word a) =
      gammaLift (c.objLift (c.word .unit)) (c.objLift (c.word a))
        (c.objLift (c.word (FreeMonoidalCategory.tensor .unit a)))
        (c.homLift (c.objLift (c.word (FreeMonoidalCategory.tensor .unit a)))
          (c.objLift (c.word a)) (c.sentence (symSentence (.leftUnitor a)))) :=
  rfl

/-- The cell `δ` at a word, with its lifts in view. -/
theorem deltaCell_word (a : FreeMonoidalCategory P.gen₀) :
    c.deltaCell φ (c.word a) =
      deltaLift (c.objLift (c.word .unit)) (c.objLift (c.word a))
        (c.objLift (c.word (a.tensor .unit)))
        (c.homLift (c.objLift (c.word (a.tensor .unit))) (c.objLift (c.word a))
          (c.sentence (invSentence (.rightUnitor a)))) :=
  rfl

/-- The cell `u` at words, with its lifts in view. -/
theorem braidCell_word (a b : FreeMonoidalCategory P.gen₀) :
    c.braidCell φ (c.word a) (c.word b) =
      braidLift (c.objLift (c.word a)) (c.objLift (c.word b)) (c.objLift (c.word (a.tensor b)))
        (c.objLift (c.word (b.tensor a)))
        (c.homLift (c.objLift (c.word (a.tensor b))) (c.objLift (c.word (b.tensor a)))
          (c.sentence (symSentence (.braid a b)))) :=
  rfl

end Words

end BordismPresentation.Universal.Coordinates
