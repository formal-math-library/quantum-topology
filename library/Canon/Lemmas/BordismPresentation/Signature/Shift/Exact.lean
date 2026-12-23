/-
Exactness of the fibres of a comparison of two models.
-/
import Canon.Lemmas.BordismPresentation.Signature.Shift.Paragraph

/-!
# Exact shifts

Let a model `φ` in `N` compare with a model `ψ` in `B` of the same presentation: the values of
`φ` map to those of `ψ`.  Let `Over` relate the 2-cells of `B` over one class and `Tame` be a
property of classes.  The shifts are exact when every cell of `B` over the class of a composite or
of a word is the composite of cells over those of the factors, or a shift of the word, and, over
tame classes, only by shifts of the seam in different ways.

* `BordismPresentation.Signature.ModelComparison`: a map of the values.
* `BordismPresentation.Signature.IsShiftExact`: exactness.
-/

universe w v u₁ w' v' u₁' u

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace BordismPresentation.Signature

open Planar

variable {P : SymmetricMonoidalPresentation.{u}} {N : SymMonBicat.{w, v, u₁}}
  {B : SymMonBicat.{w', v', u₁'}}

/-- A map from the 2-cells between values of `φ` to those between values of `ψ` which takes the
value of a paragraph to its value. -/
structure ModelComparison (φ : P.Model N) (ψ : P.Model B) where
  /-- The map. -/
  map : ∀ {a b : FreeMonoidalCategory P.gen₀} {f g : BinarySentence P.gen₁ a b},
    (φ.sentence f ⟶ φ.sentence g) → (ψ.sentence f ⟶ ψ.sentence g)
  map_paragraph : ∀ {a b : FreeMonoidalCategory P.gen₀} {f g : BinarySentence P.gen₁ a b}
    (p : Paragraph P.gen₂ f g), map (φ.paragraph p) = ψ.paragraph p

variable {φ : P.Model N} {ψ : P.Model B}

/-- A relation between parallel 2-cells of the values of `ψ`. -/
abbrev CellRel (ψ : P.Model B) :=
  ∀ ⦃a b : FreeMonoidalCategory P.gen₀⦄ ⦃f g : BinarySentence P.gen₁ a b⦄,
    (ψ.sentence f ⟶ ψ.sentence g) → (ψ.sentence f ⟶ ψ.sentence g) → Prop

/-- A property of the 2-cells of the values of `ψ`. -/
abbrev CellPred (ψ : P.Model B) :=
  ∀ ⦃a b : FreeMonoidalCategory P.gen₀⦄ ⦃f g : BinarySentence P.gen₁ a b⦄,
    (ψ.sentence f ⟶ ψ.sentence g) → Prop

/-- Relative to a comparison `π`, loops `L`, a relation `Over` and a property `Tame`, the shifts
of the loops are exact. -/
structure IsShiftExact (π : ModelComparison φ ψ)
    (L : ∀ x : P.gen₀, Set (𝟙 (φ.obj x) ⟶ 𝟙 (φ.obj x))) (Over : CellRel ψ) (Tame : CellPred ψ) :
    Prop where
  over_equivalence : ∀ ⦃a b : FreeMonoidalCategory P.gen₀⦄ ⦃f g : BinarySentence P.gen₁ a b⦄,
    Equivalence (@Over a b f g)
  over_comp : ∀ ⦃a b : FreeMonoidalCategory P.gen₀⦄ ⦃f g h : BinarySentence P.gen₁ a b⦄
    {α α' : ψ.sentence f ⟶ ψ.sentence g} {β β' : ψ.sentence g ⟶ ψ.sentence h},
    Over α α' → Over β β' → Over (α ≫ β) (α' ≫ β')
  over_hcomp : ∀ ⦃a b c : FreeMonoidalCategory P.gen₀⦄ ⦃f g : BinarySentence P.gen₁ b c⦄
    ⦃f' g' : BinarySentence P.gen₁ a b⦄ {α α' : ψ.sentence f' ⟶ ψ.sentence g'}
    {β β' : ψ.sentence f ⟶ ψ.sentence g}, Over α α' → Over β β' →
    @Over a c (f.comp f') (g.comp g') (α ▷ ψ.sentence f ≫ ψ.sentence g' ◁ β)
      (α' ▷ ψ.sentence f ≫ ψ.sentence g' ◁ β')
  over_tensor : ∀ ⦃a b a' b' : FreeMonoidalCategory P.gen₀⦄ ⦃f g : BinarySentence P.gen₁ a b⦄
    ⦃f' g' : BinarySentence P.gen₁ a' b'⦄ {α α' : ψ.sentence f ⟶ ψ.sentence g}
    {β β' : ψ.sentence f' ⟶ ψ.sentence g'}, Over α α' → Over β β' →
    @Over _ _ (f.tensor f') (g.tensor g') (tensorMap₂ B.monoidal.tensor α β)
      (tensorMap₂ B.monoidal.tensor α' β')
  /-- A shift does not change the class. -/
  over_shift : ∀ ⦃a b : FreeMonoidalCategory P.gen₀⦄ (f : BinarySentence P.gen₁ a b),
    ∀ l ∈ sentenceShifts φ L f, Over (π.map l) (𝟙 _)
  comp_split : ∀ ⦃a b : FreeMonoidalCategory P.gen₀⦄ ⦃f g h : BinarySentence P.gen₁ a b⦄
    (α : ψ.sentence f ⟶ ψ.sentence g) (β : ψ.sentence g ⟶ ψ.sentence h)
    (γ : ψ.sentence f ⟶ ψ.sentence h), Over (α ≫ β) γ →
    ∃ α' β', Over α α' ∧ Over β β' ∧ α' ≫ β' = γ
  hcomp_split : ∀ ⦃a b c : FreeMonoidalCategory P.gen₀⦄ ⦃f g : BinarySentence P.gen₁ b c⦄
    ⦃f' g' : BinarySentence P.gen₁ a b⦄ (α : ψ.sentence f' ⟶ ψ.sentence g')
    (β : ψ.sentence f ⟶ ψ.sentence g) (γ : ψ.sentence (f.comp f') ⟶ ψ.sentence (g.comp g')),
    @Over a c (f.comp f') (g.comp g') (α ▷ ψ.sentence f ≫ ψ.sentence g' ◁ β) γ →
    ∃ α' β', Over α α' ∧ Over β β' ∧ α' ▷ ψ.sentence f ≫ ψ.sentence g' ◁ β' = γ
  tensor_split : ∀ ⦃a b a' b' : FreeMonoidalCategory P.gen₀⦄ ⦃f g : BinarySentence P.gen₁ a b⦄
    ⦃f' g' : BinarySentence P.gen₁ a' b'⦄ (α : ψ.sentence f ⟶ ψ.sentence g)
    (β : ψ.sentence f' ⟶ ψ.sentence g')
    (γ : ψ.sentence (f.tensor f') ⟶ ψ.sentence (g.tensor g')),
    @Over _ _ (f.tensor f') (g.tensor g') (tensorMap₂ B.monoidal.tensor α β) γ →
    ∃ α' β', Over α α' ∧ Over β β' ∧ tensorMap₂ B.monoidal.tensor α' β' = γ
  /-- Every cell over the class of a word is a shift of its value. -/
  word_fibre : ∀ ⦃a b : FreeMonoidalCategory P.gen₀⦄ ⦃f g : BinarySentence P.gen₁ a b⦄
    (e : BinaryWord₂ P.gen₂ f g) (γ : ψ.sentence f ⟶ ψ.sentence g),
    Over (ψ.paragraph (.single (.word e))) γ →
    ∃ v ∈ atomShifts φ L (.word e), π.map v = γ
  tame_of_comp : ∀ ⦃a b : FreeMonoidalCategory P.gen₀⦄ ⦃f g h : BinarySentence P.gen₁ a b⦄
    (α : ψ.sentence f ⟶ ψ.sentence g) (β : ψ.sentence g ⟶ ψ.sentence h),
    Tame (α ≫ β) → Tame α ∧ Tame β
  tame_of_hcomp : ∀ ⦃a b c : FreeMonoidalCategory P.gen₀⦄ ⦃f g : BinarySentence P.gen₁ b c⦄
    ⦃f' g' : BinarySentence P.gen₁ a b⦄ (α : ψ.sentence f' ⟶ ψ.sentence g')
    (β : ψ.sentence f ⟶ ψ.sentence g),
    @Tame a c (f.comp f') (g.comp g') (α ▷ ψ.sentence f ≫ ψ.sentence g' ◁ β) → Tame α ∧ Tame β
  tame_of_tensor : ∀ ⦃a b a' b' : FreeMonoidalCategory P.gen₀⦄
    ⦃f g : BinarySentence P.gen₁ a b⦄ ⦃f' g' : BinarySentence P.gen₁ a' b'⦄
    (α : ψ.sentence f ⟶ ψ.sentence g) (β : ψ.sentence f' ⟶ ψ.sentence g'),
    @Tame _ _ (f.tensor f') (g.tensor g') (tensorMap₂ B.monoidal.tensor α β) → Tame α ∧ Tame β
  tame_over : ∀ ⦃a b : FreeMonoidalCategory P.gen₀⦄ ⦃f g : BinarySentence P.gen₁ a b⦄
    {α α' : ψ.sentence f ⟶ ψ.sentence g}, Over α α' → Tame α → Tame α'
  /-- An invertible class is tame. -/
  tame_iso : ∀ ⦃a b : FreeMonoidalCategory P.gen₀⦄ ⦃f g : BinarySentence P.gen₁ a b⦄
    (α : ψ.sentence f ⟶ ψ.sentence g), IsIso α → Tame α
  /-- Over a tame class two factorisations differ by a shift of the seam. -/
  comp_unique : ∀ ⦃a b : FreeMonoidalCategory P.gen₀⦄ ⦃f g h : BinarySentence P.gen₁ a b⦄
    (α α' : ψ.sentence f ⟶ ψ.sentence g) (β β' : ψ.sentence g ⟶ ψ.sentence h),
    Tame (α ≫ β) → Over α α' → Over β β' → α ≫ β = α' ≫ β' →
    ∃ K ∈ sentenceShifts φ L g, α' = α ≫ π.map K ∧ β = π.map K ≫ β'
  /-- Over a tame class two horizontal factorisations differ by a loop of the seam. -/
  hcomp_unique : ∀ ⦃a b c : FreeMonoidalCategory P.gen₀⦄ ⦃f g : BinarySentence P.gen₁ b c⦄
    ⦃f' g' : BinarySentence P.gen₁ a b⦄ (α α' : ψ.sentence f' ⟶ ψ.sentence g')
    (β β' : ψ.sentence f ⟶ ψ.sentence g),
    @Tame a c (f.comp f') (g.comp g') (α ▷ ψ.sentence f ≫ ψ.sentence g' ◁ β) →
    Over α α' → Over β β' →
    α ▷ ψ.sentence f ≫ ψ.sentence g' ◁ β = α' ▷ ψ.sentence f ≫ ψ.sentence g' ◁ β' →
    ∃ z ∈ wordShifts φ L b, α' = α ≫ π.map (outLoop (φ.sentence g') z) ∧
      β = π.map (inLoop z (φ.sentence f)) ≫ β'
  tensor_unique : ∀ ⦃a b a' b' : FreeMonoidalCategory P.gen₀⦄ ⦃f g : BinarySentence P.gen₁ a b⦄
    ⦃f' g' : BinarySentence P.gen₁ a' b'⦄ (α α' : ψ.sentence f ⟶ ψ.sentence g)
    (β β' : ψ.sentence f' ⟶ ψ.sentence g'),
    @Tame _ _ (f.tensor f') (g.tensor g') (tensorMap₂ B.monoidal.tensor α β) →
    Over α α' → Over β β' →
    tensorMap₂ B.monoidal.tensor α β = tensorMap₂ B.monoidal.tensor α' β' → α = α' ∧ β = β'
  /-- The shifts of a word with one value in `B` have one value. -/
  word_unique : ∀ ⦃a b : FreeMonoidalCategory P.gen₀⦄ ⦃f g : BinarySentence P.gen₁ a b⦄
    (e : BinaryWord₂ P.gen₂ f g), ∀ v ∈ atomShifts φ L (.word e),
    ∀ v' ∈ atomShifts φ L (.word e), π.map v = π.map v' → v = v'

end BordismPresentation.Signature
