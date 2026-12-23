/-
Adapted from Mathlib, with changes (Apache License 2.0, see third_party/mathlib/LICENSE):
Mathlib/CategoryTheory/Bicategory/Basic.lean
  Copyright (c) 2021 Yuma Mizuno. Authors: Yuma Mizuno
-/
import Canon.CategoryTheory.Bicategory.Basic
import Canon.CategoryTheory.Bicategory.StrictHigher
import Canon.CategoryTheory.Bicategory.Pivotal
import Canon.CategoryTheory.Enriched.Functor
import Mathlib.CategoryTheory.Bicategory.Free
import Mathlib.CategoryTheory.Bicategory.Opposites
import Mathlib.CategoryTheory.Bicategory.Functor.StrictPseudofunctor
import Mathlib.Combinatorics.Quiver.Symmetric
import Mathlib.Topology.UnitInterval

universe w v u

open CategoryTheory Bicategory Opposite

namespace CategoryTheory

/-- A *computad* (2-quiver): a quiver together with a type of 2-generators `c : u ⇒ v` for every
pair of parallel paths `u v` (possibly empty, CMS's `K₁^(0) = K₂`).
See more: Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs and their tricategories,
  p. 16, prose.
See more: Rouquier, 2-Kac–Moody algebras, §2.2.3, unnumbered.
Catalogue: qt-def-2-quiver. -/
structure Computad.{u₁, v₁, w₁} where
  /-- Objects (CMS's `K₂`, Rouquier's vertices `I₀`). -/
  Obj : Type u₁
  /-- The 1-generators (CMS's `K₁` with `σ₁, τ₁`). -/
  [quiver : Quiver.{v₁ + 1} Obj]
  /-- The 2-generators with given source and target path (CMS's `K₀` with `σ₀, τ₀`). -/
  Cell : ∀ {a b : Obj}, Quiver.Path a b → Quiver.Path a b → Type w₁

attribute [instance] Computad.quiver

namespace Computad

variable {K : Computad.{u, v, w}}

/-- A diagram for a 1-morphism: the unit square with the lines of the word at strictly increasing
heights in `(0, 1)`, the first letter lowest.
See more: Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs and their tricategories,
  p. 16, prose.
Catalogue: qt-def-linear-isotopy. -/
structure LineDiagram (a b : K.Obj) where
  /-- The word `(X₁, …, X_m)`, read bottom to top. -/
  word : Quiver.Path a b
  /-- The height of the `i`-th line. -/
  height : Fin word.length → ℝ
  /-- The lines are in the order of the word, the first letter lowest. -/
  strictMono : StrictMono height
  /-- Every line lies strictly inside the square. -/
  mem_Ioo : ∀ i, height i ∈ Set.Ioo (0 : ℝ) 1

/-- Two line diagrams are *linearly isotopic* if they carry the same word and are joined by a
continuous family of straight horizontal lines in `(0, 1)` that keeps their order throughout.
See more: Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs and their tricategories,
  p. 16, prose.
Catalogue: qt-def-linear-isotopy. -/
def LineDiagram.LinearIsotopic {a b : K.Obj} (D E : LineDiagram a b) : Prop :=
  ∃ h : D.word = E.word, ∃ H : unitInterval → Fin D.word.length → ℝ, Continuous H ∧
    (∀ t, StrictMono (H t)) ∧ (∀ t i, H t i ∈ Set.Ioo (0 : ℝ) 1) ∧ H 0 = D.height ∧
    H 1 = fun i => E.height (Fin.cast (congrArg Quiver.Path.length h) i)

variable (K) in
/-- The 1-cells `a ⟶ b` of the free 2-category: a path, encoded as precomposition on paths.
See more: Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs and their tricategories,
  p. 16-18, prose.
See more: Rouquier, 2-Kac–Moody algebras, §2.2.3, unnumbered.
Catalogue: qt-con-free-2-category-on-a-2-quiver. -/
def Hom1 (a b : K.Obj) : Type (max u (v + 1)) :=
  {F : ∀ ⦃c : K.Obj⦄, Quiver.Path b c → Quiver.Path a c //
    ∃ p : Quiver.Path a b, ∀ ⦃c⦄ (q : Quiver.Path b c), F q = p.comp q}

/-- The empty word. Catalogue: qt-con-free-2-category-on-a-2-quiver.
See more: Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs and their tricategories,
  p. 16-18, prose.
See more: Rouquier, 2-Kac–Moody algebras, §2.2.3, unnumbered. -/
def Hom1.id (a : K.Obj) : K.Hom1 a a := ⟨fun _ q => q, .nil, fun _ q => (q.nil_comp).symm⟩

/-- Concatenation of words, `f` first. Catalogue: qt-con-free-2-category-on-a-2-quiver.
See more: Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs and their tricategories,
  p. 16-18, prose.
See more: Rouquier, 2-Kac–Moody algebras, §2.2.3, unnumbered. -/
def Hom1.comp {a b c : K.Obj} (f : K.Hom1 a b) (g : K.Hom1 b c) : K.Hom1 a c :=
  ⟨fun _ q => f.1 (g.1 q), by
    obtain ⟨p, hp⟩ := f.2
    obtain ⟨r, hr⟩ := g.2
    exact ⟨p.comp r, fun _ q => by show f.1 (g.1 q) = _; rw [hr, hp, Quiver.Path.comp_assoc]⟩⟩

/-- The one-letter word. Catalogue: qt-con-free-2-category-on-a-2-quiver.
See more: Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs and their tricategories,
  p. 16-18, prose.
See more: Rouquier, 2-Kac–Moody algebras, §2.2.3, unnumbered. -/
def ofEdge {a b : K.Obj} (e : a ⟶ b) : K.Hom1 a b :=
  ⟨fun _ q => e.toPath.comp q, e.toPath, fun _ _ => rfl⟩

/-- The word of a path. Catalogue: qt-con-free-2-category-on-a-2-quiver.
See more: Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs and their tricategories,
  p. 16-18, prose.
See more: Rouquier, 2-Kac–Moody algebras, §2.2.3, unnumbered. -/
def ofPath {a : K.Obj} : ∀ {b : K.Obj}, Quiver.Path a b → K.Hom1 a b
  | _, .nil => Hom1.id a
  | _, .cons p e => (ofPath p).comp (ofEdge e)

/-- Formal 2-cells: generators, identities, vertical composites, whiskerings.
See more: Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs and their tricategories,
  p. 16-18, prose.
See more: Rouquier, 2-Kac–Moody algebras, §2.2.3, unnumbered.
Catalogue: qt-con-free-2-category-on-a-2-quiver. -/
inductive Term : ∀ {a b : K.Obj}, K.Hom1 a b → K.Hom1 a b → Type (max u (v + 1) w)
  | gen {a b : K.Obj} {u v : Quiver.Path a b} (c : K.Cell u v) : Term (ofPath u) (ofPath v)
  | id {a b : K.Obj} (f : K.Hom1 a b) : Term f f
  | comp {a b : K.Obj} {f g h : K.Hom1 a b} : Term f g → Term g h → Term f h
  | whiskerLeft {a b c : K.Obj} (f : K.Hom1 a b) {g h : K.Hom1 b c} :
      Term g h → Term (f.comp g) (f.comp h)
  | whiskerRight {a b c : K.Obj} {f g : K.Hom1 a b} (h : K.Hom1 b c) :
      Term f g → Term (f.comp h) (g.comp h)

variable (K) in
/-- A family of relations between parallel formal 2-cells (the 3-cells of a presentation).
Catalogue: qt-con-free-2-category-on-a-2-quiver.
See more: Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs and their tricategories,
  p. 16-18, prose.
See more: Rouquier, 2-Kac–Moody algebras, §2.2.3, unnumbered. -/
abbrev TermRel : Type _ := ∀ ⦃a b : K.Obj⦄ ⦃f g : K.Hom1 a b⦄, Term f g → Term f g → Prop

variable (R : K.TermRel) (ic : Bool)

/-- The laws of a strict 2-category without interchange, interchange when `ic = true`, and `R`.
See more: Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs and their tricategories,
  p. 16-18, prose.
See more: Rouquier, 2-Kac–Moody algebras, §2.2.3, unnumbered.
Catalogue: qt-con-free-2-category-on-a-2-quiver. -/
inductive Rel : ∀ {a b : K.Obj} {f g : K.Hom1 a b}, Term f g → Term f g → Prop
  | rel {a b : K.Obj} {f g : K.Hom1 a b} (s t : Term f g) : R s t → Rel s t
  | comp_right {a b : K.Obj} {f g h : K.Hom1 a b} (η : Term f g) (θ₁ θ₂ : Term g h) :
      Rel θ₁ θ₂ → Rel (.comp η θ₁) (.comp η θ₂)
  | comp_left {a b : K.Obj} {f g h : K.Hom1 a b} (η₁ η₂ : Term f g) (θ : Term g h) :
      Rel η₁ η₂ → Rel (.comp η₁ θ) (.comp η₂ θ)
  | whiskerLeft {a b c : K.Obj} (f : K.Hom1 a b) {g h : K.Hom1 b c} (η η' : Term g h) :
      Rel η η' → Rel (.whiskerLeft f η) (.whiskerLeft f η')
  | whiskerRight {a b c : K.Obj} {f g : K.Hom1 a b} (h : K.Hom1 b c) (η η' : Term f g) :
      Rel η η' → Rel (.whiskerRight h η) (.whiskerRight h η')
  | id_comp {a b : K.Obj} {f g : K.Hom1 a b} (η : Term f g) : Rel (.comp (.id f) η) η
  | comp_id {a b : K.Obj} {f g : K.Hom1 a b} (η : Term f g) : Rel (.comp η (.id g)) η
  | assoc {a b : K.Obj} {f g h i : K.Hom1 a b} (η : Term f g) (θ : Term g h) (ι : Term h i) :
      Rel (.comp (.comp η θ) ι) (.comp η (.comp θ ι))
  | whiskerLeft_id {a b c : K.Obj} (f : K.Hom1 a b) (g : K.Hom1 b c) :
      Rel (.whiskerLeft f (.id g)) (.id (f.comp g))
  | whiskerLeft_comp {a b c : K.Obj} (f : K.Hom1 a b) {g h i : K.Hom1 b c} (η : Term g h)
      (θ : Term h i) :
      Rel (.whiskerLeft f (.comp η θ)) (.comp (.whiskerLeft f η) (.whiskerLeft f θ))
  | id_whiskerLeft {a b : K.Obj} {f g : K.Hom1 a b} (η : Term f g) :
      Rel (.whiskerLeft (Hom1.id a) η) η
  | comp_whiskerLeft {a b c d : K.Obj} (f : K.Hom1 a b) (g : K.Hom1 b c) {h h' : K.Hom1 c d}
      (η : Term h h') : Rel (.whiskerLeft (f.comp g) η) (.whiskerLeft f (.whiskerLeft g η))
  | id_whiskerRight {a b c : K.Obj} (f : K.Hom1 a b) (g : K.Hom1 b c) :
      Rel (.whiskerRight g (.id f)) (.id (f.comp g))
  | comp_whiskerRight {a b c : K.Obj} {f g h : K.Hom1 a b} (η : Term f g) (θ : Term g h)
      (i : K.Hom1 b c) :
      Rel (.whiskerRight i (.comp η θ)) (.comp (.whiskerRight i η) (.whiskerRight i θ))
  | whiskerRight_id {a b : K.Obj} {f g : K.Hom1 a b} (η : Term f g) :
      Rel (.whiskerRight (Hom1.id b) η) η
  | whiskerRight_comp {a b c d : K.Obj} {f f' : K.Hom1 a b} (η : Term f f') (g : K.Hom1 b c)
      (h : K.Hom1 c d) : Rel (.whiskerRight (g.comp h) η) (.whiskerRight h (.whiskerRight g η))
  | whisker_assoc {a b c d : K.Obj} (f : K.Hom1 a b) {g g' : K.Hom1 b c} (η : Term g g')
      (h : K.Hom1 c d) :
      Rel (.whiskerRight h (.whiskerLeft f η)) (.whiskerLeft f (.whiskerRight h η))
  | whisker_exchange {a b c : K.Obj} {f g : K.Hom1 a b} {h i : K.Hom1 b c} (hic : ic = true)
      (η : Term f g) (θ : Term h i) :
      Rel (.comp (.whiskerLeft f θ) (.whiskerRight i η))
        (.comp (.whiskerRight h η) (.whiskerLeft g θ))

variable (K) in
/-- The object type of the 2-category (`ic = true`) or pre-2-category (`ic = false`) presented by
`K` and the relations `R`.
See more: Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs and their tricategories,
  p. 16-18, prose.
See more: Rouquier, 2-Kac–Moody algebras, §2.2.3, unnumbered.
Catalogue: qt-con-free-2-category-on-a-2-quiver. -/
def Free (_R : K.TermRel) (_ic : Bool) : Type u := K.Obj

end Computad

/-- A *pre-2-category*: the data and laws of a strict 2-category — strictly associative and unital
composition of 1-cells, hom-categories, whiskering functors `f ≫ -` and `- ≫ h` strictly
compatible with composition — without the interchange law (a sesquicategory).
See more: Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs and their tricategories,
  p. 15, prose.
Catalogue: qt-def-pre-2-category. -/
class PreTwoCategory (B : Type u) extends CategoryStruct.{v} B where
  /-- The hom-categories: 2-cells between parallel 1-cells. -/
  homCategory : ∀ a b : B, Category.{w} (a ⟶ b) := by infer_instance
  /-- Left whiskering `f ◁ η`. -/
  whiskerLeft {a b c : B} (f : a ⟶ b) {g h : b ⟶ c} (η : g ⟶ h) : f ≫ g ⟶ f ≫ h
  /-- Right whiskering `η ▷ h`. -/
  whiskerRight {a b c : B} {f g : a ⟶ b} (η : f ⟶ g) (h : b ⟶ c) : f ≫ h ⟶ g ≫ h
  /-- Composition of 1-cells is strictly left unital. -/
  id_comp {a b : B} (f : a ⟶ b) : 𝟙 a ≫ f = f
  /-- Composition of 1-cells is strictly right unital. -/
  comp_id {a b : B} (f : a ⟶ b) : f ≫ 𝟙 b = f
  /-- Composition of 1-cells is strictly associative. -/
  assoc {a b c d : B} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) : (f ≫ g) ≫ h = f ≫ g ≫ h
  /-- Left whiskering preserves identities. -/
  whiskerLeft_id {a b c : B} (f : a ⟶ b) (g : b ⟶ c) : whiskerLeft f (𝟙 g) = 𝟙 (f ≫ g)
  /-- Left whiskering preserves vertical composition. -/
  whiskerLeft_comp {a b c : B} (f : a ⟶ b) {g h i : b ⟶ c} (η : g ⟶ h) (θ : h ⟶ i) :
    whiskerLeft f (η ≫ θ) = whiskerLeft f η ≫ whiskerLeft f θ
  /-- Whiskering by an identity 1-cell on the left is the identity. -/
  id_whiskerLeft {a b : B} {f g : a ⟶ b} (η : f ⟶ g) :
    whiskerLeft (𝟙 a) η = eqToHom (id_comp f) ≫ η ≫ eqToHom (id_comp g).symm
  /-- Left whiskering by a composite is iterated left whiskering. -/
  comp_whiskerLeft {a b c d : B} (f : a ⟶ b) (g : b ⟶ c) {h h' : c ⟶ d} (η : h ⟶ h') :
    whiskerLeft (f ≫ g) η =
      eqToHom (assoc f g h) ≫ whiskerLeft f (whiskerLeft g η) ≫ eqToHom (assoc f g h').symm
  /-- Right whiskering preserves identities. -/
  id_whiskerRight {a b c : B} (f : a ⟶ b) (g : b ⟶ c) : whiskerRight (𝟙 f) g = 𝟙 (f ≫ g)
  /-- Right whiskering preserves vertical composition. -/
  comp_whiskerRight {a b c : B} {f g h : a ⟶ b} (η : f ⟶ g) (θ : g ⟶ h) (i : b ⟶ c) :
    whiskerRight (η ≫ θ) i = whiskerRight η i ≫ whiskerRight θ i
  /-- Whiskering by an identity 1-cell on the right is the identity. -/
  whiskerRight_id {a b : B} {f g : a ⟶ b} (η : f ⟶ g) :
    whiskerRight η (𝟙 b) = eqToHom (comp_id f) ≫ η ≫ eqToHom (comp_id g).symm
  /-- Right whiskering by a composite is iterated right whiskering. -/
  whiskerRight_comp {a b c d : B} {f f' : a ⟶ b} (η : f ⟶ f') (g : b ⟶ c) (h : c ⟶ d) :
    whiskerRight η (g ≫ h) =
      eqToHom (assoc f g h).symm ≫ whiskerRight (whiskerRight η g) h ≫ eqToHom (assoc f' g h)
  /-- Left and right whiskering commute. -/
  whisker_assoc {a b c d : B} (f : a ⟶ b) {g g' : b ⟶ c} (η : g ⟶ g') (h : c ⟶ d) :
    whiskerRight (whiskerLeft f η) h =
      eqToHom (assoc f g h) ≫ whiskerLeft f (whiskerRight η h) ≫ eqToHom (assoc f g' h).symm

attribute [instance] PreTwoCategory.homCategory

namespace PreTwoCategory

/-- Left whiskering of an `eqToHom` is an `eqToHom`.
See more: Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs and their tricategories,
  p. 15, prose.
Catalogue: qt-def-pre-2-category. -/
theorem whiskerLeft_eqToHom {B : Type u} [PreTwoCategory.{w, v} B] {a b c : B} (f : a ⟶ b)
    {g h : b ⟶ c} (p : g = h) :
    whiskerLeft f (eqToHom p) = eqToHom (congrArg (f ≫ ·) p) := by
  subst p; simp only [eqToHom_refl, whiskerLeft_id]

/-- Right whiskering of an `eqToHom` is an `eqToHom`.
See more: Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs and their tricategories,
  p. 15, prose.
Catalogue: qt-def-pre-2-category. -/
theorem eqToHom_whiskerRight {B : Type u} [PreTwoCategory.{w, v} B] {a b c : B} {f g : a ⟶ b}
    (p : f = g) (h : b ⟶ c) :
    whiskerRight (eqToHom p) h = eqToHom (congrArg (· ≫ h) p) := by
  subst p; simp only [eqToHom_refl, id_whiskerRight]

/-- A pre-2-category satisfying the interchange law is a strict 2-category (constraints `eqToIso`).
See more: Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs and their tricategories,
  p. 15, prose.
Catalogue: qt-def-pre-2-category. -/
abbrev toBicategory (B : Type u) [PreTwoCategory.{w, v} B]
    (exchange : ∀ {a b c : B} {f g : a ⟶ b} {h i : b ⟶ c} (η : f ⟶ g) (θ : h ⟶ i),
      whiskerLeft f θ ≫ whiskerRight η i = whiskerRight η h ≫ whiskerLeft g θ) :
    Bicategory.{w, v} B where
  whiskerLeft := whiskerLeft
  whiskerRight := whiskerRight
  associator f g h := eqToIso (assoc f g h)
  leftUnitor f := eqToIso (id_comp f)
  rightUnitor f := eqToIso (comp_id f)
  whiskerLeft_id := whiskerLeft_id
  whiskerLeft_comp := whiskerLeft_comp
  id_whiskerLeft := id_whiskerLeft
  comp_whiskerLeft := comp_whiskerLeft
  id_whiskerRight := id_whiskerRight
  comp_whiskerRight := comp_whiskerRight
  whiskerRight_id := whiskerRight_id
  whiskerRight_comp := whiskerRight_comp
  whisker_assoc := whisker_assoc
  whisker_exchange := exchange
  pentagon f g h i := by
    simp only [eqToIso.hom, whiskerLeft_eqToHom, eqToHom_whiskerRight, eqToHom_trans]
  triangle f g := by
    simp only [eqToIso.hom, whiskerLeft_eqToHom, eqToHom_whiskerRight, eqToHom_trans]

end PreTwoCategory

namespace Computad

variable {K : Computad.{u, v, w}} (R : K.TermRel) (ic : Bool)

/-- The 2-category (`ic = true`) or pre-2-category (`ic = false`) presented by `K` and `R`.
See more: Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs and their tricategories,
  p. 15-18, prose.
Catalogue: qt-def-free-pre-2-category-f-p-k. -/
instance : PreTwoCategory.{max u (v + 1) w, max u (v + 1)} (K.Free R ic) where
  Hom := K.Hom1
  id := Hom1.id
  comp := Hom1.comp
  homCategory a b :=
    { Hom := fun f g => Quot (@Rel K R ic a b f g)
      id := fun f => Quot.mk _ (.id f)
      comp := Quot.map₂ Term.comp (Rel.comp_right) (Rel.comp_left)
      id_comp := by rintro f g ⟨η⟩; exact Quot.sound (Rel.id_comp η)
      comp_id := by rintro f g ⟨η⟩; exact Quot.sound (Rel.comp_id η)
      assoc := by rintro f g h i ⟨η⟩ ⟨θ⟩ ⟨ι⟩; exact Quot.sound (Rel.assoc η θ ι) }
  whiskerLeft f _ _ η := Quot.map (Term.whiskerLeft f) (fun _ _ h => Rel.whiskerLeft f _ _ h) η
  whiskerRight η h := Quot.map (Term.whiskerRight h) (fun _ _ h' => Rel.whiskerRight h _ _ h') η
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl
  whiskerLeft_id f g := Quot.sound (Rel.whiskerLeft_id f g)
  whiskerLeft_comp := by
    rintro a b c f g h i ⟨η⟩ ⟨θ⟩; exact Quot.sound (Rel.whiskerLeft_comp f η θ)
  id_whiskerLeft := by
    rintro a b f g ⟨η⟩
    exact (Quot.sound (Rel.id_whiskerLeft η)).trans
      ((Quot.sound (Rel.id_comp (Term.comp (η) (Term.id _)))).trans
        (Quot.sound (Rel.comp_id (η)))).symm
  comp_whiskerLeft := by
    rintro a b c d f g h h' ⟨η⟩
    exact (Quot.sound (Rel.comp_whiskerLeft f g η)).trans
      ((Quot.sound (Rel.id_comp
        (Term.comp (Term.whiskerLeft f (Term.whiskerLeft g η)) (Term.id _)))).trans
        (Quot.sound (Rel.comp_id (Term.whiskerLeft f (Term.whiskerLeft g η))))).symm
  id_whiskerRight f g := Quot.sound (Rel.id_whiskerRight f g)
  comp_whiskerRight := by
    rintro a b c f g h ⟨η⟩ ⟨θ⟩ i; exact Quot.sound (Rel.comp_whiskerRight η θ i)
  whiskerRight_id := by
    rintro a b f g ⟨η⟩
    exact (Quot.sound (Rel.whiskerRight_id η)).trans
      ((Quot.sound (Rel.id_comp (Term.comp (η) (Term.id _)))).trans
        (Quot.sound (Rel.comp_id (η)))).symm
  whiskerRight_comp := by
    rintro a b c d f f' ⟨η⟩ g h
    exact (Quot.sound (Rel.whiskerRight_comp η g h)).trans
      ((Quot.sound (Rel.id_comp
        (Term.comp (Term.whiskerRight h (Term.whiskerRight g η)) (Term.id _)))).trans
        (Quot.sound (Rel.comp_id (Term.whiskerRight h (Term.whiskerRight g η))))).symm
  whisker_assoc := by
    rintro a b c d f g g' ⟨η⟩ h
    exact (Quot.sound (Rel.whisker_assoc f η h)).trans
      ((Quot.sound (Rel.id_comp
        (Term.comp (Term.whiskerLeft f (Term.whiskerRight h η)) (Term.id _)))).trans
        (Quot.sound (Rel.comp_id (Term.whiskerLeft f (Term.whiskerRight h η))))).symm

/-- With interchange, the presented pre-2-category is a strict 2-category: the 2-category presented
by `K` modulo `R` (Rouquier's `C(I)/∼`), whose 2-cells are formal terms modulo the equivalence
generated by `Rel R true`; CMS's `F K` is the case `R = noRel` (`FreeTwoCategory`).
See more: Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs and their tricategories,
  p. 16-18, prose.
See more: Rouquier, 2-Kac–Moody algebras, §2.2.3, unnumbered.
Catalogue: qt-con-free-2-category-on-a-2-quiver. -/
instance : Bicategory.{max u (v + 1) w, max u (v + 1)} (K.Free R true) :=
  PreTwoCategory.toBicategory _ (by
    rintro a b c f g h i ⟨η⟩ ⟨θ⟩; exact Quot.sound (Rel.whisker_exchange rfl η θ))

/-- The presented 2-category is strict. Catalogue: qt-con-free-2-category-on-a-2-quiver.
See more: Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs and their tricategories,
  p. 16-18, prose.
See more: Rouquier, 2-Kac–Moody algebras, §2.2.3, unnumbered. -/
instance : Bicategory.Strict (K.Free R true) where
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

namespace Free

variable {R ic}

/-- An object of `K` as an object of the 2-category (`ic = true`) or pre-2-category
(`ic = false`) presented by `K` and `R`.
See more: Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs and their tricategories,
  p. 16-18, prose.
See more: Rouquier, 2-Kac–Moody algebras, §2.2.3, unnumbered.
Catalogue: qt-con-free-2-category-on-a-2-quiver. -/
def of (a : K.Obj) : K.Free R ic := a

/-- A word `f : K.Hom1 a b` as a 1-cell `of a ⟶ of b` of the (pre-)2-category presented by `K`
and `R`.
See more: Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs and their tricategories,
  p. 16-18, prose.
See more: Rouquier, 2-Kac–Moody algebras, §2.2.3, unnumbered.
Catalogue: qt-con-free-2-category-on-a-2-quiver. -/
def ofHom1 {a b : K.Obj} (f : K.Hom1 a b) : of (R := R) (ic := ic) a ⟶ of b := f

/-- The 2-cell `ofHom1 f ⟶ ofHom1 g` of a formal 2-cell `t : Term f g` (its class modulo the
laws, interchange when `ic = true`, and `R`).
See more: Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs and their tricategories,
  p. 16-18, prose.
See more: Rouquier, 2-Kac–Moody algebras, §2.2.3, unnumbered.
Catalogue: qt-con-free-2-category-on-a-2-quiver. -/
def homMk {a b : K.Obj} {f g : K.Hom1 a b} (t : Term f g) :
    ofHom1 (R := R) (ic := ic) f ⟶ ofHom1 g :=
  Quot.mk _ t

/-- The 2-cell `ofHom1 (ofPath u) ⟶ ofHom1 (ofPath v)` of a 2-generator `c : u ⇒ v` of `K`.
See more: Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs and their tricategories,
  p. 16-18, prose.
See more: Rouquier, 2-Kac–Moody algebras, §2.2.3, unnumbered.
Catalogue: qt-con-free-2-category-on-a-2-quiver. -/
def gen {a b : K.Obj} {u v : Quiver.Path a b} (c : K.Cell u v) :
    ofHom1 (R := R) (ic := ic) (ofPath u) ⟶ ofHom1 (ofPath v) :=
  homMk (.gen c)

end Free

variable (K)

/-- No relations. Catalogue: qt-con-free-2-category-on-a-2-quiver.
See more: Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs and their tricategories,
  p. 16-18, prose.
See more: Rouquier, 2-Kac–Moody algebras, §2.2.3, unnumbered. -/
def noRel : K.TermRel := fun _ _ _ _ _ _ => False

/-- The free 2-category `F K` (Rouquier's `C(I)`): paths as 1-cells, 2-cells generated by `K` up
to the strict 2-category laws, interchange included.
See more: Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs and their tricategories,
  p. 16-18, prose.
See more: Rouquier, 2-Kac–Moody algebras, §2.2.3, unnumbered.
Catalogue: qt-con-free-2-category-on-a-2-quiver. -/
abbrev FreeTwoCategory : Type u := K.Free K.noRel true

/-- The free pre-2-category `F^p K`: as `F K` without the interchange law.
See more: Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs and their tricategories,
  p. 18, prose.
Catalogue: qt-def-free-pre-2-category-f-p-k. -/
abbrev FreePreTwoCategory : Type u := K.Free K.noRel false

section FreeBicategory

/-- The object type of the free bicategory `F^b K`: the objects of `K`. Its 1-cells `a ⟶ b` are
the line diagrams `LineDiagram a b` themselves (a word with heights, not taken modulo linear
isotopy), the unit is the diagram with no lines, and composition is vertical alignment followed
by the fixed rescaling of heights into `(0, 1/2)` and `(1/2, 1)`; its 2-cells `D ⟶ E` are the
2-cells of `F K` between the words of `D` and `E`, and its constraints are identities of `F K`
transported by `eqToHom` along the equalities of words.
See more: Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs and their tricategories,
  p. 18, prose.
Catalogue: qt-def-free-bicategory-on-a-computad. -/
def FreeBicategory : Type u := K.Obj

variable {K}

/-- An object of `K` as an object of `F^b K`.
See more: Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs and their tricategories,
  p. 18, prose.
Catalogue: qt-def-free-bicategory-on-a-computad. -/
def FreeBicategory.of (a : K.Obj) : K.FreeBicategory := a

/-- The diagram with no lines on the empty word at `a`: the unit 1-morphism of `F^b K`.
See more: Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs and their tricategories,
  p. 18, prose.
Catalogue: qt-def-free-bicategory-on-a-computad. -/
def LineDiagram.empty (a : K.Obj) : LineDiagram a a where
  word := .nil
  height := Fin.elim0
  strictMono := by intro i; exact Fin.elim0 i
  mem_Ioo i := Fin.elim0 i

/-- The diagram of one line at height `1/2` on the one-letter word of an edge `e : a ⟶ b`.
See more: Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs and their tricategories,
  p. 18, prose.
Catalogue: qt-def-free-bicategory-on-a-computad. -/
noncomputable def LineDiagram.single {a b : K.Obj} (e : a ⟶ b) : LineDiagram a b where
  word := e.toPath
  height _ := 1 / 2
  strictMono := by
    intro i j hij
    exfalso
    have hi := i.isLt
    have hj := j.isLt
    change _ < 1 at hi hj
    rw [Fin.lt_def] at hij
    omega
  mem_Ioo _ := by norm_num

/-- Vertical alignment of `D` below `E` followed by a fixed rescaling: the word is that of `D`
followed by that of `E`; the lines of `D` go to the heights `t / 2 ∈ (0, 1/2)` and those of `E`
to `(1 + t) / 2 ∈ (1/2, 1)`. The rescaling is ours; CMS fix none.
See more: Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs and their tricategories,
  p. 18, prose.
Catalogue: qt-def-free-bicategory-on-a-computad. -/
noncomputable def LineDiagram.vcomp {a b c : K.Obj} (D : LineDiagram a b) (E : LineDiagram b c) :
    LineDiagram a c where
  word := D.word.comp E.word
  height i := Fin.append (fun j => D.height j / 2) (fun j => (1 + E.height j) / 2)
    (Fin.cast (Quiver.Path.length_comp D.word E.word) i)
  strictMono := by
    have key : StrictMono
        (Fin.append (fun j => D.height j / 2) (fun j => (1 + E.height j) / 2)) := by
      intro x y hxy
      induction x using Fin.addCases with
      | left x =>
        induction y using Fin.addCases with
        | left y =>
          rw [Fin.append_left, Fin.append_left]
          have hlt : x < y := by
            rw [Fin.lt_def] at hxy ⊢
            simpa only [Fin.val_castAdd] using hxy
          have := D.strictMono hlt
          linarith
        | right y =>
          rw [Fin.append_left, Fin.append_right]
          have h1 := (D.mem_Ioo x).2
          have h2 := (E.mem_Ioo y).1
          linarith
      | right x =>
        induction y using Fin.addCases with
        | left y =>
          exfalso
          rw [Fin.lt_def, Fin.val_natAdd, Fin.val_castAdd] at hxy
          have := y.isLt
          omega
        | right y =>
          rw [Fin.append_right, Fin.append_right]
          have hlt : x < y := by
            rw [Fin.lt_def] at hxy ⊢
            rw [Fin.val_natAdd, Fin.val_natAdd] at hxy
            omega
          have := E.strictMono hlt
          linarith
    intro i j hij
    apply key
    rw [Fin.lt_def] at hij ⊢
    simpa only [Fin.val_cast] using hij
  mem_Ioo i := by
    generalize Fin.cast (Quiver.Path.length_comp D.word E.word) i = k
    induction k using Fin.addCases with
    | left k =>
      rw [Fin.append_left]
      have h := D.mem_Ioo k
      rw [Set.mem_Ioo] at h ⊢
      constructor <;> linarith [h.1, h.2]
    | right k =>
      rw [Fin.append_right]
      have h := E.mem_Ioo k
      rw [Set.mem_Ioo] at h ⊢
      constructor <;> linarith [h.1, h.2]

/-- The 1-cells of `F^b K`: after CMS, 1-morphisms are the diagrams themselves: `a ⟶ b` is
`LineDiagram a b` (not identified up to linear isotopy), the unit is the diagram with no lines
(`LineDiagram.empty`), and `D ≫ E` is vertical alignment followed by the fixed rescaling
(`LineDiagram.vcomp`).
See more: Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs and their tricategories,
  p. 18, prose.
Catalogue: qt-def-free-bicategory-on-a-computad. -/
noncomputable instance : CategoryStruct.{max u (v + 1)} K.FreeBicategory where
  Hom a b := LineDiagram (K := K) a b
  id a := LineDiagram.empty a
  comp D E := D.vcomp E

/-- The word of a 1-cell of `F^b K`: the word of the diagram.
See more: Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs and their tricategories,
  p. 18, prose.
Catalogue: qt-def-free-bicategory-on-a-computad. -/
def FreeBicategory.word {a b : K.FreeBicategory} (D : a ⟶ b) :
    Quiver.Path (show K.Obj from a) (show K.Obj from b) :=
  LineDiagram.word (K := K) D

/-- The one-line diagram of an edge `e : a ⟶ b` of `K` (its line at height `1/2`), a 1-cell of
`F^b K`.
See more: Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs and their tricategories,
  p. 18, prose.
Catalogue: qt-def-free-bicategory-on-a-computad. -/
noncomputable def FreeBicategory.ofEdge {a b : K.Obj} (e : a ⟶ b) :
    FreeBicategory.of a ⟶ FreeBicategory.of b :=
  LineDiagram.single e

/-- The word of the unit 1-cell of `F^b K` is empty.
See more: Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs and their tricategories,
  p. 18, prose.
Catalogue: qt-def-free-bicategory-on-a-computad. -/
theorem FreeBicategory.word_id (a : K.FreeBicategory) : FreeBicategory.word (𝟙 a) = .nil :=
  rfl

/-- The word of a composite in `F^b K` is the concatenation of the words.
See more: Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs and their tricategories,
  p. 18, prose.
Catalogue: qt-def-free-bicategory-on-a-computad. -/
theorem FreeBicategory.word_comp {a b c : K.FreeBicategory} (D : a ⟶ b) (E : b ⟶ c) :
    FreeBicategory.word (D ≫ E) = (FreeBicategory.word D).comp (FreeBicategory.word E) :=
  rfl

/-- The flattening of a bracketed word: the word of `F K` obtained by forgetting the brackets
and the empty words (`of e ↦ ofEdge e`, `id ↦ Hom1.id`, `comp ↦ Hom1.comp`).
See more: Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs and their tricategories,
  p. 18, prose.
Catalogue: qt-def-free-bicategory-on-a-computad. -/
def FreeBicategory.flat {a b : K.Obj} :
    CategoryTheory.FreeBicategory.Hom (B := K.Obj) a b → K.Hom1 a b
  | .of e => Computad.ofEdge e
  | .id a => Hom1.id a
  | .comp f g => (flat f).comp (flat g)

/-- The flattening of a bracketed word as a 1-cell of `F K`.
See more: Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs and their tricategories,
  p. 18, prose.
Catalogue: qt-def-free-bicategory-on-a-computad. -/
abbrev FreeBicategory.flatHom {a b : K.Obj}
    (f : CategoryTheory.FreeBicategory.Hom (B := K.Obj) a b) :
    Free.of (R := K.noRel) (ic := true) a ⟶ Free.of b :=
  Free.ofHom1 (FreeBicategory.flat f)

/-- The word of a concatenation of paths is the composite of the words.
See more: Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs and their tricategories,
  p. 18, prose.
Catalogue: qt-def-free-bicategory-on-a-computad. -/
theorem ofPath_comp {a b : K.Obj} (p : Quiver.Path a b) :
    ∀ {c : K.Obj} (q : Quiver.Path b c), ofPath (p.comp q) = (ofPath p).comp (ofPath q)
  | _, .nil => rfl
  | _, .cons q e => congrArg (fun f => Hom1.comp f (ofEdge e)) (ofPath_comp p q)

/-- The word of a 1-cell `D` of `F^b K` as a 1-cell of `F K`: `ofPath` of the word of `D`.
See more: Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs and their tricategories,
  p. 18, prose.
Catalogue: qt-def-free-bicategory-on-a-computad. -/
abbrev FreeBicategory.wordHom {a b : K.FreeBicategory} (D : a ⟶ b) :
    Free.of (R := K.noRel) (ic := true) (show K.Obj from a) ⟶ Free.of (show K.Obj from b) :=
  Free.ofHom1 (ofPath (FreeBicategory.word D))

/-- The word of a composite in `F^b K` is the composite in `F K` of the words.
See more: Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs and their tricategories,
  p. 18, prose.
Catalogue: qt-def-free-bicategory-on-a-computad. -/
theorem FreeBicategory.wordHom_comp {a b c : K.FreeBicategory} (D : a ⟶ b) (E : b ⟶ c) :
    FreeBicategory.wordHom (D ≫ E) = FreeBicategory.wordHom D ≫ FreeBicategory.wordHom E := by
  rw [FreeBicategory.wordHom, FreeBicategory.word_comp, ofPath_comp]; rfl

/-- The hom-categories of `F^b K`: the 2-cells `D ⟶ E` are the 2-cells `wordHom D ⟶ wordHom E`
of `F K` between the words, composed as in `F K`.
See more: Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs and their tricategories,
  p. 18, prose.
Catalogue: qt-def-free-bicategory-on-a-computad. -/
instance FreeBicategory.homCategory (a b : K.FreeBicategory) : Category (a ⟶ b) where
  Hom D E := FreeBicategory.wordHom D ⟶ FreeBicategory.wordHom E
  id D := 𝟙 (FreeBicategory.wordHom D)
  comp η θ := CategoryStruct.comp (obj := Free.of a ⟶ Free.of b) η θ
  id_comp η := Category.id_comp (obj := Free.of a ⟶ Free.of b) η
  comp_id η := Category.comp_id (obj := Free.of a ⟶ Free.of b) η
  assoc η θ ι := Category.assoc (obj := Free.of a ⟶ Free.of b) η θ ι

/-- Vertical composition of 2-cells of `F^b K` is that of `F K`.
See more: Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs and their tricategories,
  p. 18, prose.
Catalogue: qt-def-free-bicategory-on-a-computad. -/
theorem FreeBicategory.comp₂_def {a b : K.FreeBicategory} {D E F : a ⟶ b} (η : D ⟶ E)
    (θ : E ⟶ F) :
    η ≫ θ = CategoryStruct.comp (obj := Free.of (R := K.noRel) (ic := true)
      (show K.Obj from a) ⟶ Free.of (show K.Obj from b)) (X := FreeBicategory.wordHom D)
      (Y := FreeBicategory.wordHom E) (Z := FreeBicategory.wordHom F) η θ :=
  rfl

/-- The identity 2-cell of `F^b K` is that of `F K`.
See more: Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs and their tricategories,
  p. 18, prose.
Catalogue: qt-def-free-bicategory-on-a-computad. -/
theorem FreeBicategory.id₂_def {a b : K.FreeBicategory} (D : a ⟶ b) :
    𝟙 D = 𝟙 (FreeBicategory.wordHom D) :=
  rfl

/-- The free bicategory `F^b K`: 1-cells are diagrams (`LineDiagram`), 2-cells `D ⟶ E` are the
2-cells `wordHom D ⟶ wordHom E` of `F K` between the words, whiskering is that of `F K`
transported by `eqToHom` along `wordHom_comp`, and the associator and unitors are the `eqToHom`
of the equalities of words (`(D ≫ E) ≫ F` and `D ≫ (E ≫ F)` carry the same word, but are
different diagrams: the fixed rescaling is not associative). Not claimed: the biequivalence of
`F^b K` with `F K` (CMS's strictification), nor the comparison with isotopy classes of string
diagrams (cited [Str] by CMS).
See more: Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs and their tricategories,
  p. 18, prose.
Catalogue: qt-def-free-bicategory-on-a-computad. -/
noncomputable instance : Bicategory K.FreeBicategory where
  whiskerLeft D E F η := (eqToHom (FreeBicategory.wordHom_comp D E) ≫
    (FreeBicategory.wordHom D ◁ η) ≫ eqToHom (FreeBicategory.wordHom_comp D F).symm :
      FreeBicategory.wordHom (D ≫ E) ⟶ FreeBicategory.wordHom (D ≫ F))
  whiskerRight {_ _ _ D E} η F := (eqToHom (FreeBicategory.wordHom_comp D F) ≫
    (η ▷ FreeBicategory.wordHom F) ≫ eqToHom (FreeBicategory.wordHom_comp E F).symm :
      FreeBicategory.wordHom (D ≫ F) ⟶ FreeBicategory.wordHom (E ≫ F))
  associator D E F :=
    { hom := (eqToHom (by simp only [FreeBicategory.wordHom_comp, Category.assoc]) :
        FreeBicategory.wordHom ((D ≫ E) ≫ F) ⟶ FreeBicategory.wordHom (D ≫ E ≫ F))
      inv := (eqToHom (by simp only [FreeBicategory.wordHom_comp, Category.assoc]) :
        FreeBicategory.wordHom (D ≫ E ≫ F) ⟶ FreeBicategory.wordHom ((D ≫ E) ≫ F))
      hom_inv_id := by
        simp only [FreeBicategory.comp₂_def, FreeBicategory.id₂_def, eqToHom_trans, eqToHom_refl]
      inv_hom_id := by
        simp only [FreeBicategory.comp₂_def, FreeBicategory.id₂_def, eqToHom_trans, eqToHom_refl] }
  leftUnitor D :=
    { hom := (eqToHom (by simp only [FreeBicategory.wordHom_comp]; rfl) :
        FreeBicategory.wordHom (𝟙 _ ≫ D) ⟶ FreeBicategory.wordHom D)
      inv := (eqToHom (by simp only [FreeBicategory.wordHom_comp]; rfl) :
        FreeBicategory.wordHom D ⟶ FreeBicategory.wordHom (𝟙 _ ≫ D))
      hom_inv_id := by
        simp only [FreeBicategory.comp₂_def, FreeBicategory.id₂_def, eqToHom_trans, eqToHom_refl]
      inv_hom_id := by
        simp only [FreeBicategory.comp₂_def, FreeBicategory.id₂_def, eqToHom_trans, eqToHom_refl] }
  rightUnitor D :=
    { hom := (eqToHom (by simp only [FreeBicategory.wordHom_comp]; rfl) :
        FreeBicategory.wordHom (D ≫ 𝟙 _) ⟶ FreeBicategory.wordHom D)
      inv := (eqToHom (by simp only [FreeBicategory.wordHom_comp]; rfl) :
        FreeBicategory.wordHom D ⟶ FreeBicategory.wordHom (D ≫ 𝟙 _))
      hom_inv_id := by
        simp only [FreeBicategory.comp₂_def, FreeBicategory.id₂_def, eqToHom_trans, eqToHom_refl]
      inv_hom_id := by
        simp only [FreeBicategory.comp₂_def, FreeBicategory.id₂_def, eqToHom_trans, eqToHom_refl] }
  whiskerLeft_id := by
    intros
    simp only [FreeBicategory.id₂_def]
    simp only [whiskerLeft_id, Category.id_comp, eqToHom_trans, eqToHom_refl]
  whiskerLeft_comp := by
    intros
    simp only [FreeBicategory.comp₂_def]
    simp only [whiskerLeft_comp, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
      Category.id_comp]
  id_whiskerLeft := by
    intro a b f g η
    simp only [FreeBicategory.comp₂_def]
    have key : ∀ {x y : Free.of (R := K.noRel) (ic := true) (show K.Obj from a) ⟶
        Free.of (show K.Obj from a)} (e : x = y),
        x ◁ η = eqToHom (congrArg (· ≫ _) e) ≫ y ◁ η ≫ eqToHom (congrArg (· ≫ _) e).symm := by
      intro x y e; subst e; simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    rw [key (show FreeBicategory.wordHom (𝟙 a) = 𝟙 _ from rfl)]
    simp only [id_whiskerLeft, Strict.leftUnitor_eqToIso, eqToIso.hom, eqToIso.inv,
      Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
  comp_whiskerLeft := by
    intro a b c d f g h h' η
    simp only [FreeBicategory.comp₂_def]
    have key : ∀ {x y : Free.of (R := K.noRel) (ic := true) (show K.Obj from a) ⟶
        Free.of (show K.Obj from c)} (e : x = y),
        x ◁ η = eqToHom (congrArg (· ≫ _) e) ≫ y ◁ η ≫ eqToHom (congrArg (· ≫ _) e).symm := by
      intro x y e; subst e; simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    rw [key (FreeBicategory.wordHom_comp f g)]
    simp only [comp_whiskerLeft, Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv,
      whiskerLeft_comp, whiskerLeft_eqToHom, Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
  id_whiskerRight := by
    intros
    simp only [FreeBicategory.id₂_def]
    simp only [id_whiskerRight, Category.id_comp, eqToHom_trans, eqToHom_refl]
  comp_whiskerRight := by
    intros
    simp only [FreeBicategory.comp₂_def]
    simp only [comp_whiskerRight, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
      Category.id_comp]
  whiskerRight_id := by
    intro a b f g η
    simp only [FreeBicategory.comp₂_def]
    have key : ∀ {x y : Free.of (R := K.noRel) (ic := true) (show K.Obj from b) ⟶
        Free.of (show K.Obj from b)} (e : x = y),
        η ▷ x = eqToHom (congrArg (_ ≫ ·) e) ≫ η ▷ y ≫ eqToHom (congrArg (_ ≫ ·) e).symm := by
      intro x y e; subst e; simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    rw [key (show FreeBicategory.wordHom (𝟙 b) = 𝟙 _ from rfl)]
    simp only [whiskerRight_id, Strict.rightUnitor_eqToIso, eqToIso.hom, eqToIso.inv,
      Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
  whiskerRight_comp := by
    intro a b c d f f' η g h
    simp only [FreeBicategory.comp₂_def]
    have key : ∀ {x y : Free.of (R := K.noRel) (ic := true) (show K.Obj from b) ⟶
        Free.of (show K.Obj from d)} (e : x = y),
        η ▷ x = eqToHom (congrArg (_ ≫ ·) e) ≫ η ▷ y ≫ eqToHom (congrArg (_ ≫ ·) e).symm := by
      intro x y e; subst e; simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    rw [key (FreeBicategory.wordHom_comp g h)]
    simp only [whiskerRight_comp, Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv,
      comp_whiskerRight, eqToHom_whiskerRight, Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
  whisker_assoc := by
    intros
    simp only [FreeBicategory.comp₂_def]
    simp only [comp_whiskerRight, eqToHom_whiskerRight, whisker_assoc, Category.assoc,
      eqToHom_trans, eqToHom_trans_assoc, whiskerLeft_comp, whiskerLeft_eqToHom,
      Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv]
  whisker_exchange := by
    intros
    simp only [FreeBicategory.comp₂_def]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
      whisker_exchange_assoc]
  pentagon := by
    intros
    simp only [FreeBicategory.comp₂_def]
    simp only [eqToHom_whiskerRight, eqToHom_trans, whiskerLeft_eqToHom]
  triangle := by
    intros
    simp only [FreeBicategory.comp₂_def]
    simp only [whiskerLeft_eqToHom, eqToHom_trans, eqToHom_whiskerRight]

end FreeBicategory

/-- The cells of the doubled computad `K_d`: those of `K` and, for every edge `e : a ⟶ b` with
reverse `ē`, the adjunction maps `coev : 𝟙 ⇒ ē ≫ e`, `ev : e ≫ ē ⇒ 𝟙` (`ē ⊣ e`) and
`coev' : 𝟙 ⇒ e ≫ ē`, `ev' : ē ≫ e ⇒ 𝟙` (`e ⊣ ē`).
See more: Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs and their tricategories,
  §3.2.1, unnumbered, p. 25, prose.
Catalogue: qt-con-pivotalisation-f-d-k-of-the-free-2-category-f-k. -/
inductive DoubleCell : ∀ {a b : Quiver.Symmetrify K.Obj}, Quiver.Path a b → Quiver.Path a b →
    Type (max u (v + 1) w)
  | cell {a b : K.Obj} {u v : Quiver.Path a b} (c : K.Cell u v) :
      DoubleCell (Quiver.Symmetrify.of.mapPath u) (Quiver.Symmetrify.of.mapPath v)
  | coev {a b : K.Obj} (e : a ⟶ b) :
      DoubleCell (a := b) .nil (.cons (.cons .nil (Sum.inr e)) (Sum.inl e))
  | ev {a b : K.Obj} (e : a ⟶ b) :
      DoubleCell (a := a) (.cons (.cons .nil (Sum.inl e)) (Sum.inr e)) .nil
  | coev' {a b : K.Obj} (e : a ⟶ b) :
      DoubleCell (a := a) .nil (.cons (.cons .nil (Sum.inl e)) (Sum.inr e))
  | ev' {a b : K.Obj} (e : a ⟶ b) :
      DoubleCell (a := b) (.cons (.cons .nil (Sum.inr e)) (Sum.inl e)) .nil

/-- The doubled computad `K_d`: edges of either orientation (`Quiver.Symmetrify`), 2-cells
`DoubleCell`. Catalogue: qt-con-pivotalisation-f-d-k-of-the-free-2-category-f-k.
See more: Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs and their tricategories,
  §3.2.1, unnumbered, p. 25, prose. -/
def double : Computad.{u, v, max u (v + 1) w} where
  Obj := Quiver.Symmetrify K.Obj
  Cell := DoubleCell K

variable {K}

/-- The word of a path of `K`, with positive orientation, in `K_d`.
See more: Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs and their tricategories,
  §3.2.1, unnumbered, p. 25, prose.
Catalogue: qt-con-pivotalisation-f-d-k-of-the-free-2-category-f-k. -/
abbrev up {a b : K.Obj} (p : Quiver.Path a b) : K.double.Hom1 a b :=
  ofPath (K := K.double) (Quiver.Symmetrify.of.mapPath p)

/-- The one-letter words `e` and `ē` and the generating adjunction maps `coev_e`, `ev_e`,
`coev'_e`, `ev'_e` as formal 2-cells of `K_d`.
See more: Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs and their tricategories,
  §3.2.1, unnumbered, p. 25, prose.
Catalogue: qt-con-pivotalisation-f-d-k-of-the-free-2-category-f-k. -/
abbrev fw {a b : K.Obj} (e : a ⟶ b) : K.double.Hom1 a b := ofEdge (K := K.double) (Sum.inl e)

@[inherit_doc fw]
abbrev bw {a b : K.Obj} (e : a ⟶ b) : K.double.Hom1 b a := ofEdge (K := K.double) (Sum.inr e)

@[inherit_doc fw]
def coevT {a b : K.Obj} (e : a ⟶ b) : Term (Hom1.id (K := K.double) b) ((bw e).comp (fw e)) :=
  Term.gen (K := K.double) (a := b) (b := b) (u := .nil)
    (v := .cons (.cons .nil (Sum.inr e)) (Sum.inl e)) (DoubleCell.coev e)

@[inherit_doc fw]
def evT {a b : K.Obj} (e : a ⟶ b) : Term ((fw e).comp (bw e)) (Hom1.id (K := K.double) a) :=
  Term.gen (K := K.double) (a := a) (b := a) (u := .cons (.cons .nil (Sum.inl e)) (Sum.inr e))
    (v := .nil) (DoubleCell.ev e)

@[inherit_doc fw]
def coevT' {a b : K.Obj} (e : a ⟶ b) : Term (Hom1.id (K := K.double) a) ((fw e).comp (bw e)) :=
  Term.gen (K := K.double) (a := a) (b := a) (u := .nil)
    (v := .cons (.cons .nil (Sum.inl e)) (Sum.inr e)) (DoubleCell.coev' e)

@[inherit_doc fw]
def evT' {a b : K.Obj} (e : a ⟶ b) : Term ((bw e).comp (fw e)) (Hom1.id (K := K.double) b) :=
  Term.gen (K := K.double) (a := b) (b := b) (u := .cons (.cons .nil (Sum.inr e)) (Sum.inl e))
    (v := .nil) (DoubleCell.ev' e)

@[inherit_doc fw]
def cellT {a b : K.Obj} {u v : Quiver.Path a b} (c : K.Cell u v) : Term (up u) (up v) :=
  .gen (DoubleCell.cell c)

/-- The dual `x#` of a letter of `K_d` (orientation reversed): `e# = ē` and `ē# = e`.
See more: Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs and their tricategories,
  §3.2.1, unnumbered, p. 25, prose.
Catalogue: qt-con-pivotalisation-f-d-k-of-the-free-2-category-f-k. -/
def letterDual {a b : K.double.Obj} : (a ⟶ b) → K.double.Hom1 b a
  | .inl e => bw e
  | .inr e => fw e

/-- The cap and cup of a letter `x` of `K_d`: `coev_x : 𝟙 ⇒ x# ≫ x`, `ev_x : x ≫ x# ⇒ 𝟙`
(`x# ⊣ x`) and the primed `coev'_x : 𝟙 ⇒ x ≫ x#`, `ev'_x : x# ≫ x ⇒ 𝟙` (`x ⊣ x#`). For `x = e`
these are `coevT e`, `evT e`, `coevT' e`, `evT' e`; for `x = ē` the primed and unprimed maps of
`e` swap.
See more: Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs and their tricategories,
  §3.2.1, unnumbered, p. 25, prose.
Catalogue: qt-con-pivotalisation-f-d-k-of-the-free-2-category-f-k. -/
def letterCoev {a b : K.double.Obj} :
    ∀ x : a ⟶ b, Term (Hom1.id (K := K.double) b) ((letterDual x).comp (ofEdge x))
  | .inl e => coevT e
  | .inr e => coevT' e

@[inherit_doc letterCoev]
def letterEv {a b : K.double.Obj} :
    ∀ x : a ⟶ b, Term ((ofEdge x).comp (letterDual x)) (Hom1.id (K := K.double) a)
  | .inl e => evT e
  | .inr e => evT' e

@[inherit_doc letterCoev]
def letterCoev' {a b : K.double.Obj} :
    ∀ x : a ⟶ b, Term (Hom1.id (K := K.double) a) ((ofEdge x).comp (letterDual x))
  | .inl e => coevT' e
  | .inr e => coevT e

@[inherit_doc letterCoev]
def letterEv' {a b : K.double.Obj} :
    ∀ x : a ⟶ b, Term ((letterDual x).comp (ofEdge x)) (Hom1.id (K := K.double) b)
  | .inl e => evT' e
  | .inr e => evT e

/-- The dual `X#` of a 1-morphism `X` of `F_d K`, a word in `K_d` with an orientation on each
letter: order and orientations reversed.
See more: Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs and their tricategories,
  §3.2.1, unnumbered, p. 25, prose.
Catalogue: qt-con-pivotalisation-f-d-k-of-the-free-2-category-f-k. -/
def wordDual {a : K.double.Obj} : ∀ {b : K.double.Obj}, Quiver.Path a b → K.double.Hom1 b a
  | _, .nil => Hom1.id (K := K.double) a
  | _, .cons p x => (letterDual x).comp (wordDual p)

/-- Nested `coev_X : 𝟙 ⇒ X# ≫ X`, `ev_X : X ≫ X# ⇒ 𝟙` (`X# ⊣ X`) and the primed `coev'_X : 𝟙 ⇒
X ≫ X#`, `ev'_X : X# ≫ X ⇒ 𝟙` (`X ⊣ X#`) of a word of `K_d` of any orientations, display (3.10).
See more: Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs and their tricategories,
  §3.2.1, unnumbered, p. 25, prose.
Catalogue: qt-con-pivotalisation-f-d-k-of-the-free-2-category-f-k. -/
def wordCoev {a : K.double.Obj} : ∀ {b : K.double.Obj} (p : Quiver.Path a b),
    Term (Hom1.id (K := K.double) b) ((wordDual p).comp (ofPath p))
  | _, .nil => .id _
  | _, .cons p x =>
    .comp (letterCoev x) (.whiskerLeft (letterDual x) (.whiskerRight (ofEdge x) (wordCoev p)))

@[inherit_doc wordCoev]
def wordEv {a : K.double.Obj} : ∀ {b : K.double.Obj} (p : Quiver.Path a b),
    Term ((ofPath p).comp (wordDual p)) (Hom1.id (K := K.double) a)
  | _, .nil => .id _
  | _, .cons p x =>
    .comp (.whiskerLeft (ofPath p) (.whiskerRight (wordDual p) (letterEv x))) (wordEv p)

@[inherit_doc wordCoev]
def wordCoev' {a : K.double.Obj} : ∀ {b : K.double.Obj} (p : Quiver.Path a b),
    Term (Hom1.id (K := K.double) a) ((ofPath p).comp (wordDual p))
  | _, .nil => .id _
  | _, .cons p x =>
    .comp (wordCoev' p) (.whiskerLeft (ofPath p) (.whiskerRight (wordDual p) (letterCoev' x)))

@[inherit_doc wordCoev]
def wordEv' {a : K.double.Obj} : ∀ {b : K.double.Obj} (p : Quiver.Path a b),
    Term ((wordDual p).comp (ofPath p)) (Hom1.id (K := K.double) b)
  | _, .nil => .id _
  | _, .cons p x =>
    .comp (.whiskerLeft (letterDual x) (.whiskerRight (ofEdge x) (wordEv' p))) (letterEv' x)

/-- The dual `X#` of a positively oriented word `X = up p` (the positive case of `wordDual`).
See more: Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs and their tricategories,
  §3.2.1, unnumbered, p. 25, prose.
Catalogue: qt-con-pivotalisation-f-d-k-of-the-free-2-category-f-k. -/
abbrev dn {a b : K.Obj} (p : Quiver.Path a b) : K.double.Hom1 b a :=
  wordDual (Quiver.Symmetrify.of.mapPath p)

/-- The maps (3.10) of a positively oriented word `up p` (the positive case of `wordCoev`,
`wordEv`, `wordCoev'`, `wordEv'`).
See more: Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs and their tricategories,
  §3.2.1, unnumbered, p. 25, prose.
Catalogue: qt-con-pivotalisation-f-d-k-of-the-free-2-category-f-k. -/
abbrev coevP {a b : K.Obj} (p : Quiver.Path a b) :
    Term (Hom1.id (K := K.double) b) ((dn p).comp (up p)) :=
  wordCoev (K := K) ((Quiver.Symmetrify.of (V := K.Obj)).mapPath p)

@[inherit_doc coevP]
abbrev evP {a b : K.Obj} (p : Quiver.Path a b) :
    Term ((up p).comp (dn p)) (Hom1.id (K := K.double) a) :=
  wordEv (K := K) ((Quiver.Symmetrify.of (V := K.Obj)).mapPath p)

@[inherit_doc coevP]
abbrev coevP' {a b : K.Obj} (p : Quiver.Path a b) :
    Term (Hom1.id (K := K.double) a) ((up p).comp (dn p)) :=
  wordCoev' (K := K) ((Quiver.Symmetrify.of (V := K.Obj)).mapPath p)

@[inherit_doc coevP]
abbrev evP' {a b : K.Obj} (p : Quiver.Path a b) :
    Term ((dn p).comp (up p)) (Hom1.id (K := K.double) b) :=
  wordEv' (K := K) ((Quiver.Symmetrify.of (V := K.Obj)).mapPath p)

/-- The relations of `F_d K`: the Zorro moves for `ē ⊣ e` and `e ⊣ ē`, and for every generator
`c : u ⇒ v` equality of its two mates `v# ⇒ u#` (a 360° rotation of the vertex is an isotopy).
See more: Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs and their tricategories,
  §3.2.1, unnumbered, p. 25, prose.
Catalogue: qt-con-pivotalisation-f-d-k-of-the-free-2-category-f-k. -/
inductive PivotalRel : K.double.TermRel
  | zorro₁ {a b : K.Obj} (e : a ⟶ b) : PivotalRel
      (.comp (.whiskerRight (bw e) (coevT e))
        (.whiskerLeft (bw e) (evT e))) (.id (bw e))
  | zorro₂ {a b : K.Obj} (e : a ⟶ b) : PivotalRel
      (.comp (.whiskerLeft (fw e) (coevT e))
        (.whiskerRight (fw e) (evT e))) (.id (fw e))
  | zorro₃ {a b : K.Obj} (e : a ⟶ b) : PivotalRel
      (.comp (.whiskerRight (fw e) (coevT' e))
        (.whiskerLeft (fw e) (evT' e))) (.id (fw e))
  | zorro₄ {a b : K.Obj} (e : a ⟶ b) : PivotalRel
      (.comp (.whiskerLeft (bw e) (coevT' e))
        (.whiskerRight (bw e) (evT' e))) (.id (bw e))
  | rotation {a b : K.Obj} {u v : Quiver.Path a b} (c : K.Cell u v) : PivotalRel
      (.comp (.whiskerRight (dn v) (coevP u)) (.comp (.whiskerLeft (dn u)
        (.whiskerRight (dn v) (cellT c))) (.whiskerLeft (dn u) (evP v))))
      (.comp (.whiskerLeft (dn v) (coevP' u)) (.comp (.whiskerLeft (dn v)
        (.whiskerRight (dn u) (cellT c))) (.whiskerRight (dn u) (evP' v))))

variable (K)

/-- The pivotalisation `F_d K`: oriented words as 1-cells, 2-cells generated by `K` and the
adjunction maps modulo the strict 2-category laws, the Zorro moves and vertex rotation.
See more: Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs and their tricategories,
  §3.2.1, unnumbered, p. 25, prose.
Catalogue: qt-con-pivotalisation-f-d-k-of-the-free-2-category-f-k. -/
abbrev Pivotalisation : Type u := K.double.Free PivotalRel true

/-- The free strictly pivotal pre-2-category `F_d^p K`: adjunction maps (cusps are vertices) but
no Zorro moves and no interchange, over any computad.
See more: Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs and their tricategories,
  p. 25, unnumbered, prose (following Corollary 3.7).
Catalogue: qt-con-free-strictly-pivotal-pre-2-category-f-d-p-k-d. -/
abbrev FreePivotalPreTwoCategory : Type u := K.double.Free K.double.noRel false

end Computad

namespace Bicategory

/-- The opposite `B^op` of CMS: 1-cells and 2-cells reversed, `B^op(a, b) = B(b, a)ᵒᵖ`,
`X ⊗_{op} Y = Y ⊗ X` (Mathlib's `Bᵒᵖ` reverses only 1-cells).
See more: Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs and their tricategories,
  p. 24, unnumbered, prose.
Catalogue: qt-def-opposite-bicategory. -/
def Coop (B : Type u) : Type u := B

variable {B : Type u} [Bicategory.{w, v} B]

/-- Composition in `B^op`: `f ≫ g` is `g ≫ f` in `B`. Catalogue: qt-def-opposite-bicategory.
See more: Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs and their tricategories,
  p. 24, unnumbered, prose. -/
instance : CategoryStruct.{v} (Coop B) where
  Hom := fun a b => (@Quiver.Hom B _ (@id B b) (@id B a))ᵒᵖ
  id := fun a => op (𝟙 (show B from a))
  comp := fun f g => op (unop g ≫ unop f)

/-- The bicategory `B^op`. Catalogue: qt-def-opposite-bicategory.
See more: Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs and their tricategories,
  p. 24, unnumbered, prose. -/
instance : Bicategory.{w, v} (Coop B) where
  homCategory a b := @CategoryTheory.Category.opposite _ (Bicategory.homCategory (B := B) b a)
  whiskerLeft f _ _ η := (η.unop ▷ f.unop).op
  whiskerRight η h := (h.unop ◁ η.unop).op
  associator f g h := (α_ h.unop g.unop f.unop).op
  leftUnitor f := (ρ_ f.unop).symm.op
  rightUnitor f := (λ_ f.unop).symm.op
  whiskerLeft_id := by
    intros; exact Quiver.Hom.unop_inj (id_whiskerRight _ _)
  whiskerLeft_comp := by
    intros; exact Quiver.Hom.unop_inj (comp_whiskerRight _ _ _)
  id_whiskerLeft := by
    intros; exact Quiver.Hom.unop_inj ((whiskerRight_id _).trans (Category.assoc _ _ _).symm)
  comp_whiskerLeft := by
    intros; exact Quiver.Hom.unop_inj ((whiskerRight_comp _ _ _).trans (Category.assoc _ _ _).symm)
  id_whiskerRight := by
    intros; exact Quiver.Hom.unop_inj (whiskerLeft_id _ _)
  comp_whiskerRight := by
    intros; exact Quiver.Hom.unop_inj (whiskerLeft_comp _ _ _)
  whiskerRight_id := by
    intros; exact Quiver.Hom.unop_inj ((id_whiskerLeft _).trans (Category.assoc _ _ _).symm)
  whiskerRight_comp := by
    intros; exact Quiver.Hom.unop_inj ((comp_whiskerLeft _ _ _).trans (Category.assoc _ _ _).symm)
  whisker_assoc := by
    intros; exact Quiver.Hom.unop_inj ((whisker_assoc_symm _ _ _).trans (Category.assoc _ _ _).symm)
  whisker_exchange := by
    intros; exact Quiver.Hom.unop_inj (whisker_exchange _ _)
  pentagon := by
    intros; exact Quiver.Hom.unop_inj ((Category.assoc _ _ _).trans (pentagon _ _ _ _))
  triangle := by
    intros; exact Quiver.Hom.unop_inj (triangle_assoc_comp_right_inv _ _)

/-- An object of `B` as an object of `B^op`.
See more: Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs and their tricategories,
  p. 24, unnumbered, prose.
Catalogue: qt-def-opposite-bicategory. -/
def toCoop (a : B) : Coop B := a

/-- An object of `B^op` as an object of `B`.
See more: Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs and their tricategories,
  p. 24, unnumbered, prose.
Catalogue: qt-def-opposite-bicategory. -/
def unCoop (a : Coop B) : B := a

/-- A 1-cell `f : a ⟶ b` of `B` as the 1-cell `toCoop b ⟶ toCoop a` of `B^op`.
See more: Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs and their tricategories,
  p. 24, unnumbered, prose.
Catalogue: qt-def-opposite-bicategory. -/
def _root_.Quiver.Hom.toCoop {a b : B} (f : a ⟶ b) : toCoop b ⟶ toCoop a := op f

/-- A 1-cell `f : a ⟶ b` of `B^op` as the 1-cell `unCoop b ⟶ unCoop a` of `B`.
See more: Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs and their tricategories,
  p. 24, unnumbered, prose.
Catalogue: qt-def-opposite-bicategory. -/
def _root_.Quiver.Hom.unCoop {a b : Coop B} (f : a ⟶ b) : unCoop b ⟶ unCoop a := unop f

/-- A 2-cell `η : f ⟶ g` of `B` as the 2-cell `g.toCoop ⟶ f.toCoop` of `B^op` (2-cells are
reversed).
See more: Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs and their tricategories,
  p. 24, unnumbered, prose.
Catalogue: qt-def-opposite-bicategory. -/
def toCoop₂ {a b : B} {f g : a ⟶ b} (η : f ⟶ g) : g.toCoop ⟶ f.toCoop := η.op

/-- A 2-cell `η : f ⟶ g` of `B^op` as the 2-cell `g.unCoop ⟶ f.unCoop` of `B`.
See more: Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs and their tricategories,
  p. 24, unnumbered, prose.
Catalogue: qt-def-opposite-bicategory. -/
def unCoop₂ {a b : Coop B} {f g : a ⟶ b} (η : f ⟶ g) :
    g.unCoop ⟶ f.unCoop :=
  η.unop

namespace RightDuals

variable {dual : ∀ {a b : B}, (a ⟶ b) → (b ⟶ a)} (adj : ∀ {a b : B} (f : a ⟶ b), dual f ⊣ f)

/-- The duality 2-functor `(-)† : B → B^op` of a right dual `X† = dual X`, with its adjunction
`adj X`, chosen for every 1-cell `X`: the identity on objects, `X ↦ X†` on 1-cells, and on a 2-cell
`φ : X ⟶ Y` the mate `φ† : Y† ⟶ X†`, composed from `coev_X`, `φ` and `ev_Y`.

Convention: `B^op` reverses 1-cells and 2-cells (`Coop B`); the 2-functor is a pseudofunctor, with comparison cells the canonical isomorphisms between adjoints of the same 1-cell.

See more: standard textbooks
See more: carqueville-meusburger-schaumann-3d-defect-tqft p.24
Catalogue: qt-con-dualization-functor. -/
def dualizationOf : Pseudofunctor B (Coop B) where
  obj a := a
  map f := op (dual f)
  map₂ η := ((conjugateEquiv (adj _) (adj _)).symm η).op
  map₂_id f := congrArg Quiver.Hom.op (conjugateEquiv_symm_id (adj f))
  map₂_comp η θ := congrArg Quiver.Hom.op (conjugateEquiv_symm_comp _ _ _ η θ).symm
  mapId a := ((conjugateIsoEquiv (adj (𝟙 a)) (Adjunction.id a)).symm (Iso.refl _)).op
  mapComp f g := ((conjugateIsoEquiv (adj (f ≫ g)) ((adj g).comp (adj f))).symm (Iso.refl _)).op
  map₂_whisker_left f g h η := by
    apply Quiver.Hom.unop_inj
    change (conjugateEquiv (adj _) (adj _)).symm (f ◁ η) =
      (((conjugateIsoEquiv (adj (f ≫ h)) ((adj h).comp (adj f))).symm (Iso.refl _)).inv ≫
        (conjugateEquiv (adj _) (adj _)).symm η ▷ dual f) ≫
      ((conjugateIsoEquiv (adj (f ≫ g)) ((adj g).comp (adj f))).symm (Iso.refl _)).hom
    rw [Equiv.symm_apply_eq, Category.assoc,
      ← conjugateEquiv_comp _ ((adj h).comp (adj f)) _,
      ← conjugateEquiv_comp _ ((adj g).comp (adj f)) _, conjugateEquiv_whiskerRight]
    simp only [conjugateIsoEquiv_symm_apply_hom, Iso.refl_hom, Equiv.apply_symm_apply,
      Category.id_comp, conjugateIsoEquiv_symm_apply_inv, Iso.refl_inv, Category.comp_id]
  map₂_whisker_right η h := by
    apply Quiver.Hom.unop_inj
    change (conjugateEquiv (adj _) (adj _)).symm (η ▷ h) =
      (((conjugateIsoEquiv (adj (_ ≫ h)) ((adj h).comp (adj _))).symm (Iso.refl _)).inv ≫
        dual h ◁ (conjugateEquiv (adj _) (adj _)).symm η) ≫
      ((conjugateIsoEquiv (adj (_ ≫ h)) ((adj h).comp (adj _))).symm (Iso.refl _)).hom
    rw [Equiv.symm_apply_eq, Category.assoc,
      ← conjugateEquiv_comp _ ((adj h).comp (adj _)) _,
      ← conjugateEquiv_comp _ ((adj h).comp (adj _)) _, conjugateEquiv_whiskerLeft]
    simp only [conjugateIsoEquiv_symm_apply_hom, Iso.refl_hom, Equiv.apply_symm_apply,
      Category.id_comp, conjugateIsoEquiv_symm_apply_inv, Iso.refl_inv, Category.comp_id]
  map₂_associator f g h := by
    apply Quiver.Hom.unop_inj
    change (conjugateEquiv (adj _) (adj _)).symm (α_ f g h).hom =
      ((((((conjugateIsoEquiv (adj (f ≫ g ≫ h)) ((adj (g ≫ h)).comp (adj f))).symm
          (Iso.refl _)).inv ≫
        ((conjugateIsoEquiv (adj (g ≫ h)) ((adj h).comp (adj g))).symm (Iso.refl _)).inv ▷ dual f) ≫
        (α_ (dual h) (dual g) (dual f)).hom) ≫
        dual h ◁ ((conjugateIsoEquiv (adj (f ≫ g)) ((adj g).comp (adj f))).symm
          (Iso.refl _)).hom) ≫
        ((conjugateIsoEquiv (adj ((f ≫ g) ≫ h)) ((adj h).comp (adj (f ≫ g)))).symm
          (Iso.refl _)).hom)
    rw [Equiv.symm_apply_eq]
    simp only [Category.assoc]
    rw [← conjugateEquiv_comp _ ((adj (g ≫ h)).comp (adj f)) _,
      ← conjugateEquiv_comp _ (((adj h).comp (adj g)).comp (adj f)) _,
      ← conjugateEquiv_comp _ ((adj h).comp ((adj g).comp (adj f))) _,
      ← conjugateEquiv_comp _ ((adj h).comp (adj (f ≫ g))) _,
      conjugateEquiv_whiskerRight, conjugateEquiv_associator_hom, conjugateEquiv_whiskerLeft]
    simp only [conjugateIsoEquiv_symm_apply_hom, Iso.refl_hom, Equiv.apply_symm_apply,
      id_whiskerRight, Category.comp_id, Category.id_comp, conjugateIsoEquiv_symm_apply_inv,
      Iso.refl_inv, whiskerLeft_id]
  map₂_left_unitor f := by
    apply Quiver.Hom.unop_inj
    change (conjugateEquiv (adj _) (adj _)).symm (λ_ f).hom = ((ρ_ (dual f)).inv ≫
        dual f ◁ ((conjugateIsoEquiv (adj (𝟙 _)) (Adjunction.id _)).symm (Iso.refl _)).hom) ≫
      ((conjugateIsoEquiv (adj (𝟙 _ ≫ f)) ((adj f).comp (adj (𝟙 _)))).symm (Iso.refl _)).hom
    rw [Equiv.symm_apply_eq, Category.assoc,
      ← conjugateEquiv_comp _ ((adj f).comp (Adjunction.id _)) _,
      ← conjugateEquiv_comp _ ((adj f).comp (adj (𝟙 _))) _, conjugateEquiv_whiskerLeft]
    have h := conjugateEquiv_comp_id_right_apply (adj f) (adj f) (𝟙 _)
    simp only [Category.comp_id, conjugateEquiv_id, Category.id_comp] at h
    have h' : conjugateEquiv ((adj f).comp (Adjunction.id _)) (adj f) (ρ_ _).inv =
        (λ_ f).hom := by
      rw [← cancel_mono (λ_ f).inv, ← h, conjugateEquiv_comp]
      simp only [Iso.hom_inv_id, conjugateEquiv_id, h]
    simp only [conjugateIsoEquiv_symm_apply_hom, Iso.refl_hom, Equiv.apply_symm_apply,
      id_whiskerRight, Category.comp_id, h', Category.id_comp]
  map₂_right_unitor f := by
    apply Quiver.Hom.unop_inj
    change (conjugateEquiv (adj _) (adj _)).symm (ρ_ f).hom = ((λ_ (dual f)).inv ≫
        ((conjugateIsoEquiv (adj (𝟙 _)) (Adjunction.id _)).symm (Iso.refl _)).hom ▷ dual f) ≫
      ((conjugateIsoEquiv (adj (f ≫ 𝟙 _)) ((adj (𝟙 _)).comp (adj f))).symm (Iso.refl _)).hom
    rw [Equiv.symm_apply_eq, Category.assoc,
      ← conjugateEquiv_comp _ ((Adjunction.id _).comp (adj f)) _,
      ← conjugateEquiv_comp _ ((adj (𝟙 _)).comp (adj f)) _, conjugateEquiv_whiskerRight]
    have h := conjugateEquiv_id_comp_right_apply (adj f) (adj f) (𝟙 _)
    simp only [Category.comp_id, conjugateEquiv_id, Category.id_comp] at h
    have h' : conjugateEquiv ((Adjunction.id _).comp (adj f)) (adj f) (λ_ _).inv =
        (ρ_ f).hom := by
      rw [← cancel_mono (ρ_ f).inv, ← h, conjugateEquiv_comp]
      simp only [Iso.hom_inv_id, conjugateEquiv_id, h]
    simp only [conjugateIsoEquiv_symm_apply_hom, Iso.refl_hom, Equiv.apply_symm_apply,
      whiskerLeft_id, Category.comp_id, h', Category.id_comp]

end RightDuals

variable (B) in
/-- A prescribed choice of right duals, as for a 2-category that has duals: for every 1-cell
`X : a ⟶ b` a right dual `X† : b ⟶ a`, which is to say a 2-cell `coev_X : 𝟙 b ⟶ X† ≫ X` and a
2-cell `ev_X : X ≫ X† ⟶ 𝟙 a` satisfying the two Zorro moves; together with the duality 2-functor
`(-)† : B → B^op` into which the choice makes the assignment `X ↦ X†`. That 2-functor is not free:
it is `RightDuals.dualizationOf adj`, and constructors supply it by default.

Convention: composites are written in diagrammatic order, so the book's `X ⊗ X†` is `X† ≫ X`; with this order a right dual of `X` is a left adjoint of `X` in Mathlib's sense, with unit `coev_X` and counit `ev_X`.

See more: carqueville-meusburger-schaumann-3d-defect-tqft p.24
Catalogue: qt-con-dualization-functor. -/
structure RightDuals where
  /-- The chosen dual `X†`. -/
  dual {a b : B} : (a ⟶ b) → (b ⟶ a)
  /-- `X† ⊣ X`: unit `coev_X`, counit `ev_X`. -/
  adj {a b : B} (f : a ⟶ b) : dual f ⊣ f
  /-- The duality 2-functor `(-)† : B → B^op`. -/
  dualization : Pseudofunctor B (Coop B) := RightDuals.dualizationOf adj
  /-- `(-)†` fixes objects and sends `X` to `X†` and `φ` to its mate. -/
  dualization_eq : dualization = RightDuals.dualizationOf adj := by rfl

namespace RightDuals

variable (D : RightDuals B)

/-- The dual `φ† = (ev_Y ⊗ 1) ∘ (1 ⊗ φ ⊗ 1) ∘ (1 ⊗ coev_X) : Y† ⟶ X†` of `φ : X ⟶ Y` (the mate).
See more: Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs and their tricategories,
  p. 24, unnumbered, prose.
Catalogue: qt-con-dualization-functor. -/
def mate {a b : B} {f g : a ⟶ b} (η : f ⟶ g) : D.dual g ⟶ D.dual f :=
  (conjugateEquiv (D.adj f) (D.adj g)).symm η

/-- The comparison `g† ≫ f† ≅ (f ≫ g)†`: both are left adjoints of `f ≫ g` (uniqueness of
adjoints, Mathlib's `conjugateIsoEquiv`).
See more: Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs and their tricategories,
  p. 24, unnumbered, prose.
Catalogue: qt-con-dualization-functor. -/
def dualCompIso {a b c : B} (f : a ⟶ b) (g : b ⟶ c) : D.dual g ≫ D.dual f ≅ D.dual (f ≫ g) :=
  (conjugateIsoEquiv (D.adj (f ≫ g)) ((D.adj g).comp (D.adj f))).symm (Iso.refl _)

/-- The comparison `𝟙 ≅ 𝟙†`: both are left adjoints of `𝟙` (`Adjunction.id`).
See more: Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs and their tricategories,
  p. 24, unnumbered, prose.
Catalogue: qt-con-dualization-functor. -/
def dualIdIso (a : B) : 𝟙 a ≅ D.dual (𝟙 a) :=
  (conjugateIsoEquiv (D.adj (𝟙 a)) (Adjunction.id a)).symm (Iso.refl _)

end RightDuals

variable (B) in
/-- A *strictly pivotal 2-category*: a strict 2-category with chosen right duals whose duality
2-functor `(-)† : B → B^op` (`RightDuals.dualization`) is strict, and with `(-)†† = 1_B` on
1-cells and 2-cells. Strictness of `(-)†` is `𝟙† = 𝟙` and `(f ≫ g)† = g† ≫ f†` as 1-cells, and
comparison cells `dualIdIso`, `dualCompIso` (the canonical isomorphisms from uniqueness of
adjoints) that are identities. Equivalently `coev_{f ≫ g}` is the nested coevaluation, CMS
(3.8), third line.

Convention: the 2-functor is strict when it carries composites and identities to composites and identities and its canonical comparison cells are those identities.

See more: standard textbooks
See more: carqueville-meusburger-schaumann-3d-defect-tqft p.24
Catalogue: qt-def-pivotal-bicategory-strict-case. -/
structure StrictPivotal [Bicategory.Strict B] extends RightDuals B where
  /-- `𝟙† = 𝟙`. -/
  dual_id (a : B) : dual (𝟙 a) = 𝟙 a
  /-- `(f ≫ g)† = g† ≫ f†`. -/
  dual_comp {a b c : B} (f : a ⟶ b) (g : b ⟶ c) : dual (f ≫ g) = dual g ≫ dual f
  /-- The comparison cell `g† ≫ f† ≅ (f ≫ g)†` of `(-)†` is the identity. -/
  dualCompIso_eq {a b c : B} (f : a ⟶ b) (g : b ⟶ c) :
    toRightDuals.dualCompIso f g = eqToIso (dual_comp f g).symm
  /-- The comparison cell `𝟙 ≅ 𝟙†` of `(-)†` is the identity. -/
  dualIdIso_eq (a : B) : toRightDuals.dualIdIso a = eqToIso (dual_id a).symm
  /-- `X†† = X` on 1-cells. -/
  dual_dual {a b : B} (f : a ⟶ b) : dual (dual f) = f
  /-- `φ†† = φ` on 2-cells. -/
  mate_mate {a b : B} {f g : a ⟶ b} (η : f ⟶ g) :
    toRightDuals.mate (toRightDuals.mate η) =
      eqToHom (dual_dual f) ≫ η ≫ eqToHom (dual_dual g).symm

end Bicategory

/-- A 2-functor (pseudofunctor, not necessarily strict) between strictly pivotal 2-categories is
*strictly pivotal* if `F(X†) = F(X)†` for every 1-morphism `X`. This is all that the source asks:
`F` need not carry the evaluation and coevaluation of `X` to the chosen ones of `F(X)`. A strict
2-functor enters through `StrictPseudofunctor.toPseudofunctor`.
See more: Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs and their tricategories,
  Definition 3.6(ii).
Catalogue: qt-def-pivotal-2-functor-strict-case.
See more: standard textbooks
See more: carqueville-meusburger-schaumann-3d-defect-tqft p.24 -/
def Pseudofunctor.IsStrictPivotal {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B]
    {C : Type*} [Bicategory C] [Bicategory.Strict C] (F : Pseudofunctor B C)
    (P : Bicategory.StrictPivotal B) (Q : Bicategory.StrictPivotal C) : Prop :=
  ∀ {a b : B} (f : a ⟶ b), F.map (P.dual f) = Q.dual (F.map f)

end CategoryTheory
