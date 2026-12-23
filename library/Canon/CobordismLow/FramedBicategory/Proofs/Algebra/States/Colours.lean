import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.States.Cusps
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Substitution

/-!
# Elbows with coloured insertions

The computad with the evaluation, the coevaluation, an inserted pair for each colour and the two
cusps. When each colour stands for the right or for the left adjoint of the evaluation, its
sentences and pastings lie over those of the cusps of the free fully dual pair, and an
interpretation of these gives one of the coloured computad.

## Main definitions

* `CobordismLow.FreeFramed.ColouredElbow`, `CobordismLow.FreeFramed.ColouredCusp`.
* `CobordismLow.FreeFramed.colouredCusps`: the computad.
* `CobordismLow.FreeFramed.sentenceColours`, `CobordismLow.FreeFramed.IsCoevFree`.
* `CobordismLow.FreeFramed.forgetColours`, `CobordismLow.FreeFramed.forgetParagraph`.
* `CobordismLow.FreeFramed.colourValues`: the interpretation under colours of given kinds.

## Main results

* `CobordismLow.FreeFramed.evalHom_colourValues`, `CobordismLow.FreeFramed.eval₂_colourValues`.
-/

universe w v u

namespace CobordismLow.FreeFramed

open CategoryTheory Bicategory Canon Canon.SymmetricMonoidalBicategoryData
  Canon.SymmetricMonoidalComputad Canon.SymmetricMonoidalPresentation
open Canon.Bord2.Oriented (Point plusWord minusWord)

/-- The evaluation, the coevaluation, and an insertion of a pair of each colour. -/
inductive ColouredElbow (ι : Type) : Word Point → Word Point → Type
  /-- The evaluation. -/
  | ev : ColouredElbow ι (.tensor plusWord minusWord) .unit
  /-- The coevaluation. -/
  | coev : ColouredElbow ι .unit (.tensor plusWord minusWord)
  /-- The insertion of a colour. -/
  | ins (i : ι) : ColouredElbow ι .unit (.tensor plusWord minusWord)

variable {ι : Type}

/-- The colour of an elbow, if it has one. -/
@[reducible]
def ColouredElbow.colours : ∀ {a b : Word Point}, ColouredElbow ι a b → List ι
  | _, _, .ev => []
  | _, _, .coev => []
  | _, _, .ins i => [i]

/-- An elbow which is not the coevaluation. -/
def ColouredElbow.IsCoevFree : ∀ {a b : Word Point}, ColouredElbow ι a b → Prop
  | _, _, .coev => False
  | _, _, _ => True

/-- The colours of a coloured sentence, in the order of writing. -/
@[simp]
def sentenceColours : ∀ {a b : Word Point}, Sentence (ColouredElbow ι) a b → List ι
  | _, _, .of f => f.colours
  | _, _, .comp f g => sentenceColours f ++ sentenceColours g
  | _, _, .tensor f g => sentenceColours f ++ sentenceColours g
  | _, _, _ => []

/-- A sentence without the coevaluation: only colours insert pairs. -/
def IsCoevFree : ∀ {a b : Word Point}, Sentence (ColouredElbow ι) a b → Prop
  | _, _, .of f => f.IsCoevFree
  | _, _, .comp f g => IsCoevFree f ∧ IsCoevFree g
  | _, _, .tensor f g => IsCoevFree f ∧ IsCoevFree g
  | _, _, _ => True

/-- The zigzag of the positive point in coloured elbows. -/
abbrev colouredZigzagPlus : Sentence (ColouredElbow ι) plusWord plusWord :=
  .comp (.rightUnitor plusWord) (.comp
    (.tensor (.id plusWord) (.comp (.of .coev) (.braiding plusWord minusWord)))
    (.comp (.assocInv plusWord minusWord plusWord)
      (.comp (.tensor (.of .ev) (.id plusWord)) (.leftUnitor plusWord))))

/-- The zigzag of the negative point in coloured elbows. -/
abbrev colouredZigzagMinus : Sentence (ColouredElbow ι) minusWord minusWord :=
  .comp (.leftUnitorInv minusWord) (.comp
    (.tensor (.comp (.of .coev) (.braiding plusWord minusWord)) (.id minusWord))
    (.comp (.assoc minusWord plusWord minusWord)
      (.comp (.tensor (.id minusWord) (.of .ev)) (.rightUnitorInv minusWord))))

/-- The cusps and their inverses; no colour takes part in one. -/
inductive ColouredCusp (ι : Type) : ∀ {a b : Word Point},
    Sentence (ColouredElbow ι) a b → Sentence (ColouredElbow ι) a b → Type
  /-- A zigzag of the positive point dies. -/
  | plusDeath : ColouredCusp ι colouredZigzagPlus (.id plusWord)
  /-- A zigzag of the positive point is born. -/
  | plusBirth : ColouredCusp ι (.id plusWord) colouredZigzagPlus
  /-- A zigzag of the negative point dies. -/
  | minusDeath : ColouredCusp ι colouredZigzagMinus (.id minusWord)
  /-- A zigzag of the negative point is born. -/
  | minusBirth : ColouredCusp ι (.id minusWord) colouredZigzagMinus

/-- The computad of coloured elbows and cusps. -/
@[reducible]
def colouredCusps (ι : Type) : SymmetricMonoidalComputad.{0} where
  Obj := Point
  Hom := ColouredElbow ι
  Hom₂ := ColouredCusp ι

section Identifications

variable {M : Type u} [Bicategory.{w, v} M]

/-- A composite of identifications is one. -/
theorem eqToIso_whisker {a b c : M} {f f' : a ⟶ b} {g g' : b ⟶ c} (p : f = f') (q : g = g') :
    whiskerRightIso (eqToIso p) g ≪≫ whiskerLeftIso f' (eqToIso q) =
      eqToIso (congrArg₂ (· ≫ ·) p q) := by
  subst p q
  ext
  simp

/-- A tensor product of identifications is one. -/
theorem eqToIso_tensor [SymmetricMonoidalBicategory M] {a a' b b' : M} {f f' : a ⟶ a'}
    {g g' : b ⟶ b'} (p : f = f') (q : g = g') :
    tensorIso (eqToIso p) (eqToIso q) = eqToIso (congrArg₂ tensorHom p q) := by
  subst p q
  ext
  exact tensor.map₂_id _

end Identifications

variable (kind : ι → Bool)

/-- The elbow under a coloured one: an insertion is the right adjoint of the evaluation where its
kind is true, the left adjoint elsewhere. -/
@[reducible]
def ColouredElbow.forget : ∀ {a b : Word Point}, ColouredElbow ι a b → Elbow a b
  | _, _, .ev => .ev
  | _, _, .coev => .coev
  | _, _, .ins i => cond (kind i) .evRight .evLeft

/-- The elbow under a coloured one, as a sentence. -/
abbrev forgetElbow {a b : Word Point} (f : ColouredElbow ι a b) : Sentence Elbow a b :=
  .of (f.forget kind)

/-- The sentence under a coloured sentence. -/
abbrev forgetColours {a b : Word Point} (f : Sentence (ColouredElbow ι) a b) :
    Sentence Elbow a b :=
  f.substitute (forgetElbow kind)

/-- The cusp under a coloured one. -/
@[reducible]
def ColouredCusp.forget : ∀ {a b : Word Point} {f g : Sentence (ColouredElbow ι) a b},
    ColouredCusp ι f g →
      (restrictComputad cusps).Hom₂ (forgetColours kind f) (forgetColours kind g)
  | _, _, _, _, .plusDeath => ⟨.cuspPlusDeath, .plusDeath⟩
  | _, _, _, _, .plusBirth => ⟨.cuspPlusBirth, .plusBirth⟩
  | _, _, _, _, .minusDeath => ⟨.cuspMinusDeath, .minusDeath⟩
  | _, _, _, _, .minusBirth => ⟨.cuspMinusBirth, .minusBirth⟩

/-- The pasting of cusps under a coloured one. -/
abbrev forgetParagraph {a b : Word Point} {f g : Sentence (ColouredElbow ι) a b}
    (π : (colouredCusps ι).Paragraph f g) :
    (restrictComputad cusps).Paragraph (forgetColours kind f) (forgetColours kind g) :=
  substituteParagraph (C := ColouredCusp ι) (C' := (restrictComputad cusps).Hom₂)
    (forgetElbow kind) (fun η => .of (η.forget kind)) π

section Values

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]

/-- The values of the coloured elbows in an interpretation of the cusps: a colour has the value of
the elbow under it. -/
@[reducible]
def colourHom (I : (restrictComputad cusps).Interpretation M) {a b : Word Point}
    (f : ColouredElbow ι a b) : a.eval I.obj ⟶ b.eval I.obj :=
  I.hom (f.forget kind)

/-- The interpretation of the coloured computad by an interpretation of the cusps. -/
@[reducible]
def colourValues (I : (restrictComputad cusps).Interpretation M) :
    (colouredCusps ι).Interpretation M where
  obj := I.obj
  hom := colourHom kind I
  hom₂ η := match η with
    | .plusDeath => I.hom₂ ⟨Cell.cuspPlusDeath, .plusDeath⟩
    | .plusBirth => I.hom₂ ⟨Cell.cuspPlusBirth, .plusBirth⟩
    | .minusDeath => I.hom₂ ⟨Cell.cuspMinusDeath, .minusDeath⟩
    | .minusBirth => I.hom₂ ⟨Cell.cuspMinusBirth, .minusBirth⟩

/-- In fully dual data a colour is the right or the left adjoint of the evaluation by its kind. -/
abbrev colourData (D : FullyDualData M) : (colouredCusps ι).Interpretation M :=
  colourValues kind (Free.restrictInterpretation D.toModel)

variable (I : (restrictComputad cusps).Interpretation M)

/-- The value of a coloured sentence is that of the sentence under it. -/
theorem evalHom_colourValues {a b : Word Point} (f : Sentence (ColouredElbow ι) a b) :
    (colourValues kind I).evalHom f = I.evalHom (forgetColours kind f) := by
  induction f with
  | comp f g hf hg => exact congrArg₂ (· ≫ ·) hf hg
  | tensor f g hf hg => exact congrArg₂ tensorHom hf hg
  | _ => rfl

/-- The comparison of the two values of a coloured sentence is an identification. -/
theorem substituteIso_colourValues {a b : Word Point} (f : Sentence (ColouredElbow ι) a b) :
    substituteIso (hom := colourHom kind I) (hom' := fun e => I.hom e) (forgetElbow kind)
        (fun _ => Iso.refl _) f = eqToIso (evalHom_colourValues kind I f) := by
  induction f with
  | comp f g hf hg =>
    simp only [substituteIso, hf, hg]
    exact eqToIso_whisker _ _
  | tensor f g hf hg =>
    simp only [substituteIso, hf, hg]
    exact eqToIso_tensor _ _
  | _ => rfl

/-- The value of a coloured pasting is that of the pasting of cusps under it. -/
theorem eval₂_colourValues {a b : Word Point} {f g : Sentence (ColouredElbow ι) a b}
    (π : (colouredCusps ι).Paragraph f g) :
    (colourValues kind I).eval₂ π = eqToHom (evalHom_colourValues kind I f) ≫
      I.eval₂ (forgetParagraph kind π) ≫ eqToHom (evalHom_colourValues kind I g).symm := by
  have h := eval₂_substituteParagraph (H := ColouredElbow ι) (C := ColouredCusp ι)
    (C' := (restrictComputad cusps).Hom₂) (forgetElbow kind) (hom := colourHom kind I)
    (hom' := fun e => I.hom e) (fun _ => Iso.refl _) (hom₂ := (colourValues kind I).hom₂)
    (hom₂' := fun η => I.hom₂ η) (fun η => .of (η.forget kind))
    (fun η => by
      rw [substituteIso_colourValues, substituteIso_colourValues]
      cases η <;> exact (Category.comp_id _).trans (Category.id_comp _).symm) π
  rw [substituteIso_colourValues, substituteIso_colourValues] at h
  exact ((comp_eqToHom_iff (evalHom_colourValues kind I g) _ _).1 h).trans (Category.assoc _ _ _)

end Values

end CobordismLow.FreeFramed
