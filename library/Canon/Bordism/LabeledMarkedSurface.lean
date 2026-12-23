/-
The category of labelled marked surfaces.
-/
import Canon.Bordism.MarkedMorphismComp
import Canon.Lemmas.Bordism.MarkedMorphismLaws
import Mathlib.CategoryTheory.Category.Basic

/-!
# The category of labelled marked surfaces

A modular functor, in the sense of Walker and of Andersen and Ueno, is a functor on a category of
marked surfaces whose marked points carry labels.  The objects of this category are the marked
surfaces with a label at each marked point.  Its morphisms are the morphisms of marked surfaces,
isotopy classes of diffeomorphisms of marked surfaces together with an integer, which carry each
marked point to a marked point with the same label, and they are composed as morphisms of marked
surfaces are: the integers add up to Wall's correction term.

## Main definitions

* `BordismB.MarkedSurface.Labeled Λ`: the marked surfaces with labels in `Λ`, with
  `Labeled.toMarkedSurface` and `Labeled.label`.
* `BordismB.MarkedSurface.Morphism.PreservesLabels f l₁ l₂`: the morphism `f` of marked surfaces
  carries the labelling `l₁` to the labelling `l₂`.
* `BordismB.MarkedSurface.Labeled.Hom X Y`: the morphisms of labelled marked surfaces, with
  `Labeled.Hom.id` and `Labeled.Hom.comp`.
* `BordismB.MarkedSurface.Labeled.category`: the category of labelled marked surfaces.
-/

open CategoryTheory

open scoped Manifold ContDiff

noncomputable section

namespace BordismB

namespace MarkedSurface

/-- The *labelled marked surfaces* `(Σ, λ)` with labels in `Λ`: the pairs of a marked surface
`Σ` and a labelling `λ`, which attaches an element of `Λ` to each marked point of `Σ`. -/
def Labeled (Λ : Type*) : Type _ :=
  Σ S : MarkedSurface, S.points → Λ

variable {Λ : Type*} {S₁ S₂ S₃ : MarkedSurface}

/-- The morphism `(f, s)` of marked surfaces from `S₁` to `S₂` *preserves the labellings* `l₁`
of `S₁` and `l₂` of `S₂`: for every diffeomorphism `φ` of the isotopy class `f` and every marked
point `p` of `S₁`, the label of the marked point `φ p` of `S₂` is the label of `p`. -/
def Morphism.PreservesLabels (f : Morphism S₁ S₂) (l₁ : S₁.points → Λ) (l₂ : S₂.points → Λ) :
    Prop :=
  ∀ φ : Morphism.MarkedDiffeo S₁ S₂, Quot.mk _ φ = f.isotopyClass →
    ∀ p : S₁.points, l₂ ⟨φ.1 p, (φ.2.apply_mem_points_iff p).2 p.2⟩ = l₁ p

/-- A morphism of marked surfaces whose isotopy class is the class of the diffeomorphism `φ`
preserves two labellings as soon as `φ` carries each marked point to a marked point with the same
label: isotopic diffeomorphisms of marked surfaces agree on the marked points. -/
theorem Morphism.preservesLabels_of_mk {f : Morphism S₁ S₂} {l₁ : S₁.points → Λ}
    {l₂ : S₂.points → Λ} (φ : Morphism.MarkedDiffeo S₁ S₂) (hφ : Quot.mk _ φ = f.isotopyClass)
    (h : ∀ p : S₁.points, l₂ ⟨φ.1 p, (φ.2.apply_mem_points_iff p).2 p.2⟩ = l₁ p) :
    f.PreservesLabels l₁ l₂ := by
  intro ψ hψ p
  have e : ψ.1 p = φ.1 p := (Morphism.mk_eq_mk_iff.1 (hψ.trans hφ.symm)).apply_eq p.2
  rw [← h p]
  exact congrArg l₂ (Subtype.ext e)

/-- The identity morphism of a marked surface preserves every labelling. -/
theorem Morphism.preservesLabels_id (S : MarkedSurface) (l : S.points → Λ) :
    (Morphism.id S).PreservesLabels l l :=
  Morphism.preservesLabels_of_mk
    ⟨Diffeomorph.refl (𝓡 2) S.surface.carrier ∞, Morphism.isMarkedDiffeo_refl S⟩ rfl fun _ => rfl

/-- The composite of two morphisms of marked surfaces which preserve labellings preserves
them. -/
theorem Morphism.PreservesLabels.comp {g : Morphism S₂ S₃} {f : Morphism S₁ S₂}
    {l₁ : S₁.points → Λ} {l₂ : S₂.points → Λ} {l₃ : S₃.points → Λ}
    (hg : g.PreservesLabels l₂ l₃) (hf : f.PreservesLabels l₁ l₂) :
    (g.comp f).PreservesLabels l₁ l₃ := by
  obtain ⟨c, s⟩ := f
  obtain ⟨d, t⟩ := g
  induction c using Quot.ind with | mk φ => ?_
  induction d using Quot.ind with | mk ψ => ?_
  refine Morphism.preservesLabels_of_mk (φ.trans ψ) rfl fun p => ?_
  rw [← hf φ rfl p, ← hg ψ rfl ⟨φ.1 p, (φ.2.apply_mem_points_iff p).2 p.2⟩]
  rfl

/-- The marked surface `Σ` of a labelled marked surface `(Σ, λ)`. -/
def Labeled.toMarkedSurface (X : Labeled Λ) : MarkedSurface :=
  X.1

/-- The labelling `λ` of a labelled marked surface `(Σ, λ)`: the label of each marked point. -/
def Labeled.label (X : Labeled Λ) : X.toMarkedSurface.points → Λ :=
  X.2

/-- The *morphisms of labelled marked surfaces* from `(Σ₁, λ₁)` to `(Σ₂, λ₂)`: the morphisms
`(f, s)` of marked surfaces from `Σ₁` to `Σ₂` which preserve the labellings, `λ₂ (f p) = λ₁ p`
for every marked point `p` of `Σ₁`. -/
def Labeled.Hom (X Y : Labeled Λ) : Type :=
  {f : Morphism X.toMarkedSurface Y.toMarkedSurface // f.PreservesLabels X.label Y.label}

/-- The morphism `(f, s)` of marked surfaces of a morphism of labelled marked surfaces. -/
def Labeled.Hom.toMorphism {X Y : Labeled Λ} (f : Labeled.Hom X Y) :
    Morphism X.toMarkedSurface Y.toMarkedSurface :=
  f.1

/-- A morphism of labelled marked surfaces preserves the labellings. -/
theorem Labeled.Hom.preservesLabels {X Y : Labeled Λ} (f : Labeled.Hom X Y) :
    f.toMorphism.PreservesLabels X.label Y.label :=
  f.2

/-- Two morphisms of labelled marked surfaces with the same morphism of marked surfaces are
equal. -/
theorem Labeled.Hom.ext {X Y : Labeled Λ} {f g : Labeled.Hom X Y}
    (h : f.toMorphism = g.toMorphism) : f = g :=
  Subtype.ext h

/-- The identity morphism of a labelled marked surface: the identity `(id, 0)` of its marked
surface. -/
def Labeled.Hom.id (X : Labeled Λ) : Labeled.Hom X X :=
  ⟨Morphism.id X.toMarkedSurface, Morphism.preservesLabels_id X.toMarkedSurface X.label⟩

/-- The composite `g f` of two morphisms of labelled marked surfaces `f` from `X` to `Y` and `g`
from `Y` to `Z`: their composite as morphisms of marked surfaces. -/
def Labeled.Hom.comp {X Y Z : Labeled Λ} (g : Labeled.Hom Y Z) (f : Labeled.Hom X Y) :
    Labeled.Hom X Z :=
  ⟨g.toMorphism.comp f.toMorphism, g.preservesLabels.comp f.preservesLabels⟩

/-- The **category of `Λ`-labelled marked surfaces**.  Its objects are the labelled marked
surfaces `(Σ, λ)`: a marked surface `Σ = (Σ, P, V, L)` with a labelling `λ : P → Λ` of its marked
points.  A morphism from `(Σ₁, λ₁)` to `(Σ₂, λ₂)` is a morphism `(f, s)` of marked surfaces from
`Σ₁` to `Σ₂`, an isotopy class `f` of diffeomorphisms of marked surfaces with an integer `s`,
which is compatible with the labels: `λ₂ (f p) = λ₁ p` for every marked point `p` of `Σ₁`.
Composition is that of morphisms of marked surfaces,

`(f₂, s₂) (f₁, s₁) = (f₂ ∘ f₁, s₂ + s₁ - σ((f₂ ∘ f₁)_* L₁, (f₂)_* L₂, L₃))`

with Wall's triple index `σ`, and the identity of `(Σ, λ)` is `(id, 0)`.

See more: andersen-ueno-rt-from-cft p.6
See more: andersen-ueno-rt-from-cft p.4
See more: andersen-ueno-rt-from-cft p.5
See more: andersen-ueno-rt-from-cft p.6
Convention: `Λ` is any type of labels, the involution and the trivial label of a label set playing no part here; `f ≫ g` is the source's composite `g f`; a class is compatible with the labels when every diffeomorphism of it is, and since isotopic ones agree on the marked points it is enough that one is. -/
instance Labeled.category : Category (Labeled Λ) where
  Hom := Labeled.Hom
  id := Labeled.Hom.id
  comp f g := g.comp f
  id_comp f := Labeled.Hom.ext (Morphism.comp_id f.toMorphism)
  comp_id f := Labeled.Hom.ext (Morphism.id_comp f.toMorphism)
  assoc f g h := Labeled.Hom.ext (Morphism.comp_assoc h.toMorphism g.toMorphism f.toMorphism).symm

end MarkedSurface

end BordismB
