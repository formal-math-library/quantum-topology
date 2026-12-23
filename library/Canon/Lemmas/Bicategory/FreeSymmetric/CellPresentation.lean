/-
Presentations of a symmetric monoidal bicategory by families of its own cells.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.FreeSymmetric.Eval
import Canon.Lemmas.Bicategory.ParagraphWeight

/-!
# Presentations by cells

Objects, 1-cells and 2-cells of a symmetric monoidal bicategory `M`, chosen as the values of
generators, give a presentation whose relations are all the equations between paragraphs that
hold in `M`, and a model of it in `M`. Two paragraphs have the same value under this model
exactly when they have the same value under every model of the presentation.

* `SymMonBicat.cellPresentation`, `SymMonBicat.cellModel`: the presentation and its model.
* `SymMonBicat.fullPresentation`, `SymMonBicat.noHomPresentation`,
  `SymMonBicat.noHom₂Presentation`: all cells over given objects; the same without generating
  1-morphisms; the same without generating 2-morphisms.
* `SymMonBicat.loosePresentation`: all cells over given objects, and no relation.
* In the symmetric monoidal bicategory of integers: the objects reached by words, the degrees of
  the values of sentences without generators, the values of paragraphs without generators, and a
  second model of the presentation without relations.
-/

universe u

open CategoryTheory Bicategory

namespace CategoryTheory.Bicategory

namespace SymMonBicat

variable (M : SymMonBicat.{u, u, u}) {S : Type u} (o : S → M.carrier)

section Cells

variable {G₁ : FreeMonoidalCategory S → FreeMonoidalCategory S → Type u}
  (m : ∀ {a b : FreeMonoidalCategory S}, G₁ a b → (M.evalWord o a ⟶ M.evalWord o b))
  {G₂ : ∀ {a b : FreeMonoidalCategory S}, BinarySentence G₁ a b → BinarySentence G₁ a b → Type u}
  (t : ∀ {a b : FreeMonoidalCategory S} {f g : BinarySentence G₁ a b}, G₂ f g →
    (M.evalSentence o m f ⟶ M.evalSentence o m g))

/-- The presentation of `M` by cells: generating objects, 1-morphisms and 2-morphisms with given
values `o`, `m`, `t` in `M`, and for relations all pairs of parallel paragraphs with the same
value in `M`. -/
def cellPresentation : SymmetricMonoidalPresentation.{u} where
  gen₀ := S
  gen₁ := G₁
  gen₂ := G₂
  rel := fun p q =>
    M.evalParagraph o m t p =
      M.evalParagraph o m t q

/-- The model of the presentation by cells in `M`: every generator has its given value. -/
def cellModel : (M.cellPresentation o m t).Model M where
  obj := o
  hom := m
  hom₂ := t
  rel_eq := fun _ _ h => h

/-- Two paragraphs of the presentation by cells have the same value in `M` exactly when they
have the same value under every model of the presentation. -/
theorem cellModel_paragraph_eq_iff {a b : FreeMonoidalCategory S} {f g : BinarySentence G₁ a b}
    (p q : Paragraph G₂ f g) :
    (M.cellModel o m t).paragraph p = (M.cellModel o m t).paragraph q ↔
      ∀ (N : SymMonBicat.{u, u, u}) (ψ : (M.cellPresentation o m t).Model N),
        ψ.paragraph p = ψ.paragraph q :=
  ⟨fun h _ ψ => ψ.rel_eq p q h, fun h => h M (M.cellModel o m t)⟩

end Cells

/-- The presentation of `M` by all 1-cells and all 2-cells over the objects `o`: a generating
1-morphism between two binary words is a 1-cell between their values, a generating 2-morphism
between two binary sentences is a 2-cell between their values, and the relations are the
equations that hold in `M`. -/
def fullPresentation : SymmetricMonoidalPresentation.{u} :=
  M.cellPresentation o (G₁ := fun a b => M.evalWord o a ⟶ M.evalWord o b) (fun h => h)
    (G₂ := fun f g => M.evalSentence o (fun h => h) f ⟶
      M.evalSentence o (fun h => h) g) (fun θ => θ)

/-- The model in `M` of its presentation by all cells over the objects `o`. -/
def fullModel : (M.fullPresentation o).Model M :=
  M.cellModel o _ _

/-- Every object of `M` is the value of a binary word under the model of the presentation of `M`
by all its cells. -/
theorem fullModel_word_of (c : M.carrier) : (M.fullModel id).word (.of c) = c :=
  rfl

/-- Every 1-cell of `M` between the values of two binary words is the value of a binary sentence
under the model of the presentation by all cells. -/
theorem fullModel_sentence_gen {a b : FreeMonoidalCategory S}
    (h : M.evalWord o a ⟶ M.evalWord o b) :
    (M.fullModel o).sentence (.word (.gen h)) = h :=
  rfl

/-- Every 2-cell of `M` between the values of two binary sentences is the value of a paragraph
under the model of the presentation by all cells. -/
theorem fullModel_paragraph_gen {a b : FreeMonoidalCategory S}
    {f g : BinarySentence (M.fullPresentation o).gen₁ a b}
    (θ : (M.fullModel o).sentence f ⟶ (M.fullModel o).sentence g) :
    (M.fullModel o).paragraph (.single (.word (.gen θ))) = θ :=
  rfl

/-- The presentation of `M` by all 2-cells over the objects `o`, without generating
1-morphisms: the binary sentences are those in the structure symbols alone. -/
def noHomPresentation : SymmetricMonoidalPresentation.{u} :=
  M.cellPresentation o (G₁ := fun _ _ => PEmpty) (fun h => h.elim)
    (G₂ := fun f g => M.evalSentence o (fun h => h.elim) f ⟶
      M.evalSentence o (fun h => h.elim) g) (fun θ => θ)

/-- The model in `M` of its presentation without generating 1-morphisms. -/
def noHomModel : (M.noHomPresentation o).Model M :=
  M.cellModel o _ _

/-- The presentation of `M` by all 1-cells over the objects `o`, without generating
2-morphisms: the paragraphs are those in the structure symbols alone. -/
def noHom₂Presentation : SymmetricMonoidalPresentation.{u} :=
  M.cellPresentation o (G₁ := fun a b => M.evalWord o a ⟶ M.evalWord o b) (fun h => h)
    (G₂ := fun _ _ => PEmpty) (fun e => e.elim)

/-- The model in `M` of its presentation without generating 2-morphisms. -/
def noHom₂Model : (M.noHom₂Presentation o).Model M :=
  M.cellModel o _ _

/-- The generators of the presentation of `M` by all cells over the objects `o`, with no
relation between them. -/
def loosePresentation : SymmetricMonoidalPresentation.{u} where
  gen₀ := S
  gen₁ := fun a b => M.evalWord o a ⟶ M.evalWord o b
  gen₂ := fun f g => M.evalSentence o (fun h => h) f ⟶
    M.evalSentence o (fun h => h) g
  rel := fun _ _ => False

/-- The model in `M` of the generators by all cells, without relations. -/
def looseModel : (M.loosePresentation o).Model M where
  obj := o
  hom := fun h => h
  hom₂ := fun θ => θ
  rel_eq := fun _ _ h => h.elim

end SymMonBicat

namespace Paragraph

variable {G₀ : Type u} {G₁ : FreeMonoidalCategory G₀ → FreeMonoidalCategory G₀ → Type u}
  {G₂ : ∀ {a b : FreeMonoidalCategory G₀}, BinarySentence G₁ a b → BinarySentence G₁ a b → Type u}

/-- A paragraph all of whose generating 2-morphisms have weight `0` has weight `0`. -/
theorem weight_eq_zero
    (w : ∀ {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b}, G₂ f g → ℤ)
    (hw : ∀ {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b} (e : G₂ f g), w e = 0)
    {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b} (p : Paragraph G₂ f g) :
    p.weight w = 0 :=
  Paragraph.rec (motive_1 := fun _ _ x => x.weight w = 0) (motive_2 := fun _ _ p => p.weight w = 0)
    (fun e => by
      cases e with
      | gen e => exact hw e
      | sym x => rfl
      | symInv x => rfl)
    (fun p p' ihp ihp' => by
      simp only [Paragraph.Atom.weight, ihp, ihp', add_zero])
    (fun p p' ihp ihp' => by
      simp only [Paragraph.Atom.weight, ihp, ihp', add_zero])
    (fun x ih => by simpa only [Paragraph.weight] using ih)
    (fun x p ihx ihp => by simp only [Paragraph.weight, ihx, ihp, add_zero]) p

end Paragraph

namespace IntegerModel

/-- Equivalent objects of the symmetric monoidal bicategory of integers are the same integer. -/
theorem n_eq_of_equivalence {a b : GModel.{u}} (e : Bicategory.Equivalence a b) : a.n = b.n :=
  GCell₁.eq e.hom

/-- Isomorphic 1-cells of the symmetric monoidal bicategory of integers have the same degree. -/
theorem deg_eq_of_iso {a b : GModel.{u}} {f g : a ⟶ b} (e : f ≅ g) : deg f = deg g :=
  GCell₂.eq e.hom

/-- Without generating objects every binary word has the integer `0` for value. -/
theorem evalWord_n_of_isEmpty {S : Type u} [IsEmpty S] (o : S → GModel.{u}) :
    ∀ a : FreeMonoidalCategory S, (intSym.{u}.evalWord o a).n = 0
  | .of x => isEmptyElim x
  | .unit => rfl
  | .tensor a b =>
    (congrArg₂ (· + ·) (evalWord_n_of_isEmpty o a) (evalWord_n_of_isEmpty o b)).trans
      (add_zero 0)

/-- Without generating 1-morphisms every binary sentence has a value of degree `0`. -/
theorem deg_evalSentence_of_isEmpty {S : Type u} (o : S → GModel.{u})
    {G₁ : FreeMonoidalCategory S → FreeMonoidalCategory S → Type u} [∀ a b, IsEmpty (G₁ a b)]
    (m : ∀ {a b : FreeMonoidalCategory S}, G₁ a b →
      (intSym.{u}.evalWord o a ⟶ intSym.{u}.evalWord o b)) :
    ∀ {a b : FreeMonoidalCategory S} (f : BinarySentence G₁ a b),
      deg (intSym.{u}.evalSentence o m f) = 0
  | _, _, .word (.gen f) => isEmptyElim f
  | _, _, .word (.sym x) => by cases x <;> rfl
  | _, _, .word (.symInv x) => by cases x <;> rfl
  | _, _, .comp f g =>
    (congrArg₂ (· + ·) (deg_evalSentence_of_isEmpty o m g)
      (deg_evalSentence_of_isEmpty o m f)).trans (add_zero 0)
  | _, _, .tensor f g =>
    (congrArg₂ (· + ·) (deg_evalSentence_of_isEmpty o m f)
      (deg_evalSentence_of_isEmpty o m g)).trans (add_zero 0)

/-- Under the model of the presentation of the integers without generating 1-morphisms every
binary sentence has a value of degree `0`. -/
theorem deg_noHomModel_sentence {S : Type u} (o : S → GModel.{u})
    {a b : FreeMonoidalCategory S} (f : BinarySentence (intSym.{u}.noHomPresentation o).gen₁ a b) :
    deg ((intSym.{u}.noHomModel o).sentence f) = 0 :=
  deg_evalSentence_of_isEmpty (G₁ := fun _ _ => PEmpty) o _ f

/-- Under the model of the presentation of the integers without generating 2-morphisms every
paragraph has a value equal to `0`. -/
theorem val_noHom₂Model_paragraph {S : Type u} (o : S → GModel.{u})
    {a b : FreeMonoidalCategory S} {f g : BinarySentence (intSym.{u}.noHom₂Presentation o).gen₁ a b}
    (p : Paragraph (intSym.{u}.noHom₂Presentation o).gen₂ f g) :
    val ((intSym.{u}.noHom₂Model o).paragraph p) = 0 :=
  (val_model_paragraph (intSym.{u}.noHom₂Model o) p).trans
    (Paragraph.weight_eq_zero _ (fun e => e.elim) p)

/-- In the symmetric monoidal bicategory of integers a paragraph all of whose generating
2-morphisms have values equal to `0` has a value equal to `0`, when the formal inverses of the
identity symbols are read as identities. -/
theorem val_evalParagraph_eq_zero {S : Type u} (o : S → GModel.{u})
    {G₁ : FreeMonoidalCategory S → FreeMonoidalCategory S → Type u}
    (m : ∀ {a b : FreeMonoidalCategory S}, G₁ a b →
      (intSym.{u}.evalWord o a ⟶ intSym.{u}.evalWord o b))
    {G₂ : ∀ {a b : FreeMonoidalCategory S}, BinarySentence G₁ a b → BinarySentence G₁ a b → Type u}
    (t : ∀ {a b : FreeMonoidalCategory S} {f g : BinarySentence G₁ a b}, G₂ f g →
      (intSym.{u}.evalSentence o m f ⟶ intSym.{u}.evalSentence o m g))
    (ht : ∀ {a b : FreeMonoidalCategory S} {f g : BinarySentence G₁ a b} (e : G₂ f g),
      val (t e) = 0)
    {a b : FreeMonoidalCategory S} {f g : BinarySentence G₁ a b} (p : Paragraph G₂ f g) :
    val (intSym.{u}.evalParagraph o m t p) = 0 :=
  (val_evalParagraph o (fun _ => 𝟙 _) (fun _ => Iso.refl _) (fun _ => rfl) m t p).trans
    (Paragraph.weight_eq_zero _ (fun e => ht e) p)

/-- The model of the presentation of the integers by all cells under which every generating
2-morphism has the value `0`. -/
def fullZeroModel {S : Type u} (o : S → GModel.{u}) :
    (intSym.{u}.fullPresentation o).Model intSym.{u} where
  obj := o
  hom := fun h => h
  hom₂ := fun θ => cell (GCell₂.eq θ) 0
  rel_eq := fun p q _ => hom₂_ext
    ((val_evalParagraph_eq_zero o (fun h => h) (fun θ => cell (GCell₂.eq θ) 0) (fun _ => rfl)
      p).trans
      (val_evalParagraph_eq_zero o (fun h => h) (fun θ => cell (GCell₂.eq θ) 0) (fun _ => rfl)
        q).symm)

/-- Under the model giving every generating 2-morphism the value `0`, any two parallel
paragraphs have the same value. -/
theorem fullZeroModel_paragraph_eq {S : Type u} (o : S → GModel.{u})
    {a b : FreeMonoidalCategory S} {f g : BinarySentence (intSym.{u}.fullPresentation o).gen₁ a b}
    (p q : Paragraph (intSym.{u}.fullPresentation o).gen₂ f g) :
    (fullZeroModel o).paragraph p = (fullZeroModel o).paragraph q :=
  hom₂_ext
    ((val_evalParagraph_eq_zero o (fun h => h) (fun θ => cell (GCell₂.eq θ) 0) (fun _ => rfl)
      p).trans
      (val_evalParagraph_eq_zero o (fun h => h) (fun θ => cell (GCell₂.eq θ) 0) (fun _ => rfl)
        q).symm)

/-- The model of the generators of the integers by all cells, without relations, under which
every generating 2-morphism has its value raised by `1`. -/
def looseShiftModel {S : Type u} (o : S → GModel.{u}) :
    (intSym.{u}.loosePresentation o).Model intSym.{u} where
  obj := o
  hom := fun h => h
  hom₂ := fun θ => cell (GCell₂.eq θ) (val θ + 1)
  rel_eq := fun _ _ h => h.elim

/-- The generating 2-morphism given by an identity 2-cell and the identity paragraph have the
same value under the model by all cells, and different values under the model raising the
values of the generators. -/
theorem looseModel_paragraph_gen_id {S : Type u} (o : S → GModel.{u})
    {a b : FreeMonoidalCategory S} (f : BinarySentence (intSym.{u}.loosePresentation o).gen₁ a b) :
    (intSym.{u}.looseModel o).paragraph (.single (.word (.gen (𝟙 _)))) =
        (intSym.{u}.looseModel o).paragraph (.single (.word (.sym (.id f)))) ∧
      (looseShiftModel o).paragraph (.single (.word (.gen (𝟙 _)))) ≠
        (looseShiftModel o).paragraph (.single (.word (.sym (.id f)))) :=
  ⟨rfl, fun h => absurd (show (0 : ℤ) + 1 = 0 from congrArg val h) (by decide)⟩

end IntegerModel

end CategoryTheory.Bicategory
