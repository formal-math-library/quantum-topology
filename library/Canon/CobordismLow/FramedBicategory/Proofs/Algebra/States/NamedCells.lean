import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.States.FreeLetters

/-!
# Structural cells with their names

In a symmetric monoidal bicategory `M` with an object for each letter, take the words of letters as
objects, the 1-morphisms between their values together with a sentence for them, and the
2-morphisms which are the value of some paragraph. They have the structure of a symmetric monoidal
bicategory, with the cells of `M` as underlying cells, and parallel 2-morphisms are equal. So two
structural cells of `M` at given objects are equal as soon as the same composites are formed from
letters: the underlying cells of those are read off without evaluating any paragraph.

## Main definitions

* `CobordismLow.Named`: a word of letters, naming an object.
* `CobordismLow.Named.letter`: a letter.

## Main results

* `CobordismLow.Named.val_hom_eq`: parallel invertible named cells have equal underlying cells.
-/

namespace CobordismLow

open CategoryTheory Bicategory CategoryTheory.Prod Canon Canon.SymmetricMonoidalBicategoryData
  Canon.SymmetricMonoidalComputad Canon.SymmetricMonoidalPresentation

universe w v u t

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] {O : Type t}

/-- A word of letters, naming an object. -/
structure Named (obj : O → M) where
  /-- The word. -/
  word : Word O

namespace Named

variable {obj : O → M}

/-- The object that a word names. -/
abbrev val (a : Named obj) : M := a.word.eval obj

/-- A 1-morphism together with a sentence for it. -/
structure Hom (a b : Named obj) where
  /-- The sentence. -/
  sentence : Sentence (letters O).Hom a.word b.word
  /-- The 1-morphism. -/
  val : a.val ⟶ b.val
  /-- The 1-morphism is the value of the sentence. -/
  eval_eq : (letterModel obj).evalHom sentence = val

/-- A 2-morphism which is the value of a paragraph. -/
structure Cell {a b : Named obj} (f g : Hom a b) where
  /-- The 2-morphism. -/
  val : f.val ⟶ g.val
  /-- Some paragraph has this value. -/
  exists_eval_heq :
    ∃ p : (letters O).toSymmetricMonoidalComputad.Paragraph f.sentence g.sentence,
      HEq ((letterModel obj).eval₂ p) val

/-- A letter. -/
@[reducible]
def letter (obj : O → M) (i : O) : Named obj := ⟨.of i⟩

/-! ### The bicategory of named cells -/

instance : CategoryStruct (Named obj) where
  Hom := Hom
  id a := ⟨.id a.word, 𝟙 a.val, rfl⟩
  comp f g :=
    ⟨.comp f.sentence g.sentence, f.val ≫ g.val, congrArg₂ _ f.eval_eq g.eval_eq⟩

/-- Named 2-morphisms are equal when the underlying ones are. -/
theorem Cell.ext {a b : Named obj} {f g : a ⟶ b} {η θ : Cell f g} (h : η.val = θ.val) :
    η = θ := by
  cases η; cases θ; cases h; rfl

instance homCategory (a b : Named obj) : Category (a ⟶ b) where
  Hom := Cell
  id f := ⟨𝟙 f.val, .id f.sentence, by obtain ⟨_, _, rfl⟩ := f; rfl⟩
  comp {f g h} η θ := ⟨η.val ≫ θ.val, by
    obtain ⟨_, _, rfl⟩ := f; obtain ⟨_, _, rfl⟩ := g; obtain ⟨_, _, rfl⟩ := h
    obtain ⟨_, p, ⟨⟩⟩ := η; obtain ⟨_, q, ⟨⟩⟩ := θ
    exact ⟨.comp p q, .rfl⟩⟩
  id_comp η := Cell.ext (Category.id_comp η.val)
  comp_id η := Cell.ext (Category.comp_id η.val)
  assoc η θ ζ := Cell.ext (Category.assoc η.val θ.val ζ.val)

/-- The invertible 2-morphism that a coherence symbol names. -/
@[reducible]
def symbol {a b : Named obj} {f g : a ⟶ b}
    (c : (letters O).toSymmetricMonoidalComputad.Coherence f.sentence g.sentence)
    (e : f.val ≅ g.val) (h : HEq ((letterModel obj).evalCoherence c) e) : f ≅ g where
  hom := ⟨e.hom, .coh c, by
    obtain ⟨_, _, rfl⟩ := f; obtain ⟨_, _, rfl⟩ := g; cases h; rfl⟩
  inv := ⟨e.inv, .cohInv c, by
    obtain ⟨_, _, rfl⟩ := f; obtain ⟨_, _, rfl⟩ := g; cases h; rfl⟩
  hom_inv_id := Cell.ext e.hom_inv_id
  inv_hom_id := Cell.ext e.inv_hom_id

/-- Whiskering on the left. -/
@[reducible]
def whiskerLeftCell {a b c : Named obj} (f : a ⟶ b) {g h : b ⟶ c} (η : Cell g h) :
    Cell (f ≫ g) (f ≫ h) where
  val := f.val ◁ η.val
  exists_eval_heq := by
    obtain ⟨s, _, rfl⟩ := f; obtain ⟨_, _, rfl⟩ := g; obtain ⟨_, _, rfl⟩ := h
    obtain ⟨_, p, ⟨⟩⟩ := η
    exact ⟨.whiskerLeft s p, .rfl⟩

/-- Whiskering on the right. -/
@[reducible]
def whiskerRightCell {a b c : Named obj} {f g : a ⟶ b} (η : Cell f g) (h : b ⟶ c) :
    Cell (f ≫ h) (g ≫ h) where
  val := η.val ▷ h.val
  exists_eval_heq := by
    obtain ⟨_, _, rfl⟩ := f; obtain ⟨_, _, rfl⟩ := g; obtain ⟨s, _, rfl⟩ := h
    obtain ⟨_, p, ⟨⟩⟩ := η
    exact ⟨.whiskerRight p s, .rfl⟩

instance : Bicategory (Named obj) where
  homCategory := homCategory
  whiskerLeft f _ _ η := whiskerLeftCell f η
  whiskerRight η h := whiskerRightCell η h
  associator f g h := Iso.symm (symbol (f := f ≫ (g ≫ h)) (g := (f ≫ g) ≫ h)
    (.compAssoc f.sentence g.sentence h.sentence) (α_ f.val g.val h.val).symm (by
      obtain ⟨_, _, rfl⟩ := f; obtain ⟨_, _, rfl⟩ := g; obtain ⟨_, _, rfl⟩ := h; rfl))
  leftUnitor f := symbol (f := 𝟙 _ ≫ f) (.idComp f.sentence) (λ_ f.val) (by
    obtain ⟨_, _, rfl⟩ := f; rfl)
  rightUnitor f := symbol (f := f ≫ 𝟙 _) (.compId f.sentence) (ρ_ f.val) (by
    obtain ⟨_, _, rfl⟩ := f; rfl)
  whiskerLeft_id f g := Cell.ext (whiskerLeft_id f.val g.val)
  whiskerLeft_comp f _ _ _ η θ := Cell.ext (whiskerLeft_comp f.val (Cell.val η) (Cell.val θ))
  id_whiskerLeft η := Cell.ext (id_whiskerLeft (Cell.val η))
  comp_whiskerLeft f g _ _ η := Cell.ext (comp_whiskerLeft f.val g.val (Cell.val η))
  id_whiskerRight f g := Cell.ext (id_whiskerRight f.val g.val)
  comp_whiskerRight η θ h := Cell.ext (comp_whiskerRight (Cell.val η) (Cell.val θ) h.val)
  whiskerRight_id η := Cell.ext (whiskerRight_id (Cell.val η))
  whiskerRight_comp η g h := Cell.ext (whiskerRight_comp (Cell.val η) g.val h.val)
  whisker_assoc f _ _ η h := Cell.ext (whisker_assoc f.val (Cell.val η) h.val)
  whisker_exchange η θ := Cell.ext (whisker_exchange (Cell.val η) (Cell.val θ))
  pentagon f g h k := Cell.ext (pentagon f.val g.val h.val k.val)
  triangle f g := Cell.ext (triangle f.val g.val)

/-! ### The monoidal structure -/

/-- The product of two words. -/
@[reducible]
def prodObj (a b : Named obj) : Named obj := ⟨.tensor a.word b.word⟩

/-- The product of two 1-morphisms. -/
@[reducible]
def prodHom {a a' b b' : Named obj} (f : a ⟶ a') (g : b ⟶ b') : prodObj a b ⟶ prodObj a' b' :=
  Hom.mk (.tensor f.sentence g.sentence) (tensorHom f.val g.val)
    (congrArg₂ _ f.eval_eq g.eval_eq)

/-- The product of two 2-morphisms. -/
@[reducible]
def prodCell {a a' b b' : Named obj} {f g : a ⟶ a'} {f' g' : b ⟶ b'} (η : f ⟶ g)
    (θ : f' ⟶ g') : prodHom f f' ⟶ prodHom g g' :=
  Cell.mk (f := prodHom f f') (g := prodHom g g') (tensorHom₂ (Cell.val η) (Cell.val θ)) (by
    obtain ⟨_, _, rfl⟩ := f; obtain ⟨_, _, rfl⟩ := g
    obtain ⟨_, _, rfl⟩ := f'; obtain ⟨_, _, rfl⟩ := g'
    obtain ⟨_, p, ⟨⟩⟩ := η; obtain ⟨_, q, ⟨⟩⟩ := θ
    exact ⟨.tensor p q, .rfl⟩)

/-- A pair of underlying 1-morphisms. -/
@[reducible]
def pairHom {a b : Named obj × Named obj} (f : a ⟶ b) :
    (a.1.val, a.2.val) ⟶ (b.1.val, b.2.val) :=
  f.1.val ×ₘ f.2.val

/-- A pair of underlying 2-morphisms. -/
@[reducible]
def pairCell {a b : Named obj × Named obj} {f g : a ⟶ b} (η : f ⟶ g) :
    pairHom f ⟶ pairHom g :=
  Cell.val η.1 ×ₘ Cell.val η.2

/-- The product. -/
@[reducible]
def prod : Pseudofunctor (Named obj × Named obj) (Named obj) where
  obj a := prodObj a.1 a.2
  map f := prodHom f.1 f.2
  map₂ η := prodCell η.1 η.2
  mapId a := Iso.symm (symbol (f := 𝟙 (prodObj a.1 a.2)) (g := prodHom (𝟙 a.1) (𝟙 a.2))
    (Coherence.tensorId (G := (letters O).toSymmetricMonoidalComputad) a.1.word a.2.word)
    (tensorId a.1.val a.2.val).symm .rfl)
  mapComp f g := Iso.symm (symbol (f := prodHom f.1 f.2 ≫ prodHom g.1 g.2)
    (g := prodHom (f.1 ≫ g.1) (f.2 ≫ g.2))
    (.tensorComp f.1.sentence f.2.sentence g.1.sentence g.2.sentence)
    (tensorComp f.1.val f.2.val g.1.val g.2.val) (by
      obtain ⟨⟨_, _, rfl⟩, ⟨_, _, rfl⟩⟩ := f
      obtain ⟨⟨_, _, rfl⟩, ⟨_, _, rfl⟩⟩ := g
      rfl))
  map₂_id f := Cell.ext (tensor.map₂_id (pairHom f))
  map₂_comp η θ := Cell.ext (tensor.map₂_comp (pairCell η) (pairCell θ))
  map₂_whisker_left f _ _ η := Cell.ext (tensor.map₂_whisker_left (pairHom f) (pairCell η))
  map₂_whisker_right η h := Cell.ext (tensor.map₂_whisker_right (pairCell η) (pairHom h))
  map₂_associator f g h :=
    Cell.ext (tensor.map₂_associator (pairHom f) (pairHom g) (pairHom h))
  map₂_left_unitor f := Cell.ext (tensor.map₂_left_unitor (pairHom f))
  map₂_right_unitor f := Cell.ext (tensor.map₂_right_unitor (pairHom f))

/-- The associator with its inverse. -/
@[reducible]
def assoc (a b c : Named obj) : prodObj (prodObj a b) c ≌ prodObj a (prodObj b c) where
  hom := Hom.mk (.assoc a.word b.word c.word) (associator a.val b.val c.val).hom rfl
  inv := Hom.mk (.assocInv a.word b.word c.word) (associator a.val b.val c.val).inv rfl
  unit := symbol
    (Coherence.assocUnit (G := (letters O).toSymmetricMonoidalComputad) a.word b.word c.word)
    (associator a.val b.val c.val).unit .rfl
  counit := symbol
    (Coherence.assocCounit (G := (letters O).toSymmetricMonoidalComputad) a.word b.word c.word)
    (associator a.val b.val c.val).counit .rfl
  left_triangle := Iso.ext (Cell.ext (associator a.val b.val c.val).left_triangle_hom)

/-- The left unitor with its inverse. -/
@[reducible]
def oneProd (a : Named obj) : prodObj ⟨.unit⟩ a ≌ a where
  hom := Hom.mk (.leftUnitor a.word) (leftUnitor a.val).hom rfl
  inv := Hom.mk (.leftUnitorInv a.word) (leftUnitor a.val).inv rfl
  unit := symbol (Coherence.leftUnitorUnit (G := (letters O).toSymmetricMonoidalComputad) a.word)
    (leftUnitor a.val).unit .rfl
  counit := symbol
    (Coherence.leftUnitorCounit (G := (letters O).toSymmetricMonoidalComputad) a.word)
    (leftUnitor a.val).counit .rfl
  left_triangle := Iso.ext (Cell.ext (leftUnitor a.val).left_triangle_hom)

/-- The right unitor with its inverse. -/
@[reducible]
def prodOne (a : Named obj) : a ≌ prodObj a ⟨.unit⟩ where
  hom := Hom.mk (.rightUnitor a.word) (rightUnitor a.val).hom rfl
  inv := Hom.mk (.rightUnitorInv a.word) (rightUnitor a.val).inv rfl
  unit := symbol (Coherence.rightUnitorUnit (G := (letters O).toSymmetricMonoidalComputad) a.word)
    (rightUnitor a.val).unit .rfl
  counit := symbol
    (Coherence.rightUnitorCounit (G := (letters O).toSymmetricMonoidalComputad) a.word)
    (rightUnitor a.val).counit .rfl
  left_triangle := Iso.ext (Cell.ext (rightUnitor a.val).left_triangle_hom)

/-- The braiding. -/
@[reducible]
def swap (a b : Named obj) : prodObj a b ⟶ prodObj b a :=
  Hom.mk (.braiding a.word b.word) (braiding a.val b.val) rfl

instance : SymmetricMonoidalBicategoryData (Named obj) where
  unit := ⟨.unit⟩
  tensor := prod
  associator := assoc
  associatorNat {a a' b b' c c'} f g h := Iso.symm (symbol
    (f := (assoc a b c).hom ≫ prodHom f (prodHom g h))
    (g := prodHom (prodHom f g) h ≫ (assoc a' b' c').hom)
    (.assocNat f.sentence g.sentence h.sentence) (associatorNat f.val g.val h.val).symm (by
      obtain ⟨_, _, rfl⟩ := f; obtain ⟨_, _, rfl⟩ := g; obtain ⟨_, _, rfl⟩ := h; rfl))
  leftUnitor := oneProd
  leftUnitorNat {a a'} f := Iso.symm (symbol
    (f := (oneProd a).hom ≫ f) (g := prodHom (𝟙 _) f ≫ (oneProd a').hom)
    (.leftUnitorNat f.sentence) (leftUnitorNat f.val).symm (by obtain ⟨_, _, rfl⟩ := f; rfl))
  rightUnitor := prodOne
  rightUnitorNat {a a'} f := Iso.symm (symbol
    (f := (prodOne a).hom ≫ prodHom f (𝟙 _)) (g := f ≫ (prodOne a').hom)
    (.rightUnitorNat f.sentence) (rightUnitorNat f.val).symm (by obtain ⟨_, _, rfl⟩ := f; rfl))
  braiding := swap
  braidingNat {a a' b b'} f g := Iso.symm (symbol
    (f := swap a b ≫ prodHom g f) (g := prodHom f g ≫ swap a' b')
    (.braidingNat f.sentence g.sentence) (braidingNat f.val g.val).symm (by
      obtain ⟨_, _, rfl⟩ := f; obtain ⟨_, _, rfl⟩ := g; rfl))
  pentagonator a b c d := symbol
    (Coherence.pentagonator (G := (letters O).toSymmetricMonoidalComputad)
      a.word b.word c.word d.word)
    (pentagonator a.val b.val c.val d.val) .rfl
  middleUnit a b := symbol
    (Coherence.middleUnit (G := (letters O).toSymmetricMonoidalComputad) a.word b.word)
    (middleUnit a.val b.val) .rfl
  leftUnit a b := symbol
    (Coherence.leftUnit (G := (letters O).toSymmetricMonoidalComputad) a.word b.word)
    (leftUnit a.val b.val) .rfl
  rightUnit a b := symbol
    (Coherence.rightUnit (G := (letters O).toSymmetricMonoidalComputad) a.word b.word)
    (rightUnit a.val b.val) .rfl
  hexagonatorForward a b c := symbol
    (Coherence.hexagonatorForward (G := (letters O).toSymmetricMonoidalComputad)
      a.word b.word c.word)
    (hexagonatorForward a.val b.val c.val) .rfl
  hexagonatorReverse a b c := symbol
    (Coherence.hexagonatorReverse (G := (letters O).toSymmetricMonoidalComputad)
      a.word b.word c.word)
    (hexagonatorReverse a.val b.val c.val) .rfl
  syllepsis a b := symbol
    (Coherence.syllepsis (G := (letters O).toSymmetricMonoidalComputad) a.word b.word)
    (syllepsis a.val b.val) .rfl

/-! ### Coherence -/

/-- Parallel named 2-morphisms are equal. -/
theorem cell_eq {a b : Named obj} {f g : a ⟶ b} (η θ : f ⟶ g) : η = θ := by
  obtain ⟨s, _, rfl⟩ := f; obtain ⟨t, _, rfl⟩ := g
  obtain ⟨_, p, ⟨⟩⟩ := η; obtain ⟨_, q, ⟨⟩⟩ := θ
  exact Cell.ext (congrArg ModelWords.value (LetterWords.hom₂_eq (obj := obj)
    (x := ClassWords.mk a.word) (y := ClassWords.mk b.word) (f := s) (g := t)
    (ClassWords.cellMk p) (ClassWords.cellMk q)))

/-- Parallel invertible named 2-morphisms are equal. -/
theorem iso_eq {a b : Named obj} {f g : a ⟶ b} (η θ : f ≅ g) : η = θ :=
  Iso.ext (cell_eq _ _)

instance : SymmetricMonoidalBicategory (Named obj) where
  isTransformation :=
    { associatorNat_natural := fun _ _ _ => cell_eq _ _
      associatorNat_id := fun _ _ _ => iso_eq _ _
      associatorNat_comp := fun _ _ _ _ _ _ => iso_eq _ _
      leftUnitorNat_natural := fun _ => cell_eq _ _
      leftUnitorNat_id := fun _ => iso_eq _ _
      leftUnitorNat_comp := fun _ _ => iso_eq _ _
      rightUnitorNat_natural := fun _ => cell_eq _ _
      rightUnitorNat_id := fun _ => iso_eq _ _
      rightUnitorNat_comp := fun _ _ => iso_eq _ _
      braidingNat_natural := fun _ _ => cell_eq _ _
      braidingNat_id := fun _ _ => iso_eq _ _
      braidingNat_comp := fun _ _ _ _ => iso_eq _ _ }
  isModification :=
    { pentagonator_natural := fun _ _ _ _ => cell_eq _ _
      middleUnit_natural := fun _ _ => cell_eq _ _
      leftUnit_natural := fun _ _ => cell_eq _ _
      rightUnit_natural := fun _ _ => cell_eq _ _
      hexagonatorForward_natural := fun _ _ _ => cell_eq _ _
      hexagonatorReverse_natural := fun _ _ _ => cell_eq _ _
      syllepsis_natural := fun _ _ => cell_eq _ _ }
  sm1 _ _ _ _ _ := cell_eq _ _
  sm2i _ _ _ := cell_eq _ _
  sm2ii _ _ _ := cell_eq _ _
  sm3i _ _ _ _ := cell_eq _ _
  sm3ii _ _ _ _ := cell_eq _ _
  sm4 _ _ _ _ := cell_eq _ _
  sm5 _ _ _ := cell_eq _ _
  sm6i _ _ _ := iso_eq _ _
  sm6ii _ _ _ := iso_eq _ _
  sm7 _ _ := cell_eq _ _

/-- **Parallel structural cells are equal**: invertible named cells with the same ends have the
same underlying cell. -/
theorem val_hom_eq {a b : Named obj} {f g : a ⟶ b} (η θ : f ≅ g) :
    Cell.val η.hom = Cell.val θ.hom :=
  congrArg Cell.val (cell_eq η.hom θ.hom)

end Named

end CobordismLow
