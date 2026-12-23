import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.CategoryTheory.Abelian.RightDerived
import Mathlib.CategoryTheory.GradedObject
import Mathlib.CategoryTheory.Monoidal.Category
import Mathlib.CategoryTheory.Monoidal.Preadditive

open CategoryTheory Limits MonoidalCategory Abelian

universe w u v

namespace CategoryTheory.MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- An O-module `P` is flat if `P ⊗ -` preserves monomorphisms.
See more: Beilinson–Drinfeld, *Quantization of Hitchin's integrable system and Hecke
eigensheaves*, Definition 7.3.7.
Catalogue: rt-def-loose-o-module-smooth-stack. -/
def IsFlat (P : C) : Prop :=
  (tensorLeft P).PreservesMonomorphisms

variable [Abelian C] [MonoidalPreadditive C] [HasExt.{v} C]

/-- An O-module `F` on `Y` is loose if `H^a(Y, P ⊗ F) = Ext^a(O_Y, P ⊗ F) = 0` for every flat
O-module `P` and every `a > 0`; the tensor product `⊗ = ⊗_{O_Y}` is biadditive.
See more: Beilinson–Drinfeld, *Quantization of Hitchin's integrable system and Hecke
eigensheaves*, Definition 7.3.7.
Catalogue: rt-def-loose-o-module-smooth-stack. -/
def IsLoose (F : C) : Prop :=
  ∀ P : C, IsFlat P → ∀ a : ℕ, 0 < a → Subsingleton (Ext.{v} (𝟙_ C) (P ⊗ F) a)

/-- An O- or Ω-complex is loose if each of its terms `F^i` is a loose O-module (the tensor
product `⊗ = ⊗_{O_Y}` being biadditive).
See more: Beilinson–Drinfeld, *Quantization of Hitchin's integrable system and Hecke
eigensheaves*, Definition 7.3.7.
Catalogue: rt-def-loose-o-module-smooth-stack. -/
def IsLooseComplex (F : GradedObject ℤ C) : Prop :=
  ∀ i, IsLoose (F i)

end CategoryTheory.MonoidalCategory

namespace AlgebraicGeometry

/-- Closed subschemes `Y ⊂ X` of an ind-scheme `X` (a nonempty family, directed under inclusion
since `Y₁ ∪ Y₂` is closed) and the additive restriction of `O^!`-modules (objects of `C`) to the
open complements `X ∖ Y`; vanishing off `Y` persists for larger `Y`.
See more: Beilinson–Drinfeld, *Quantization of Hitchin's integrable system and Hecke
eigensheaves*, §7.11.14.
Catalogue: rt-def-quasi-compact-support-o-d-complexes. -/
structure SupportDatum (C : Type u) [Category.{v} C] [Preadditive C] where
  /-- The closed subschemes `Y ⊂ X`, ordered by inclusion. -/
  ClosedSubscheme : Type w
  /-- Inclusion of closed subschemes. -/
  [preorder : Preorder ClosedSubscheme]
  /-- Any two closed subschemes lie in a third (their union `Y₁ ∪ Y₂`). -/
  [directed : IsDirected ClosedSubscheme (· ≤ ·)]
  /-- There is a closed subscheme (the empty one). -/
  [nonempty : Nonempty ClosedSubscheme]
  /-- The `O^!`-modules on `X ∖ Y`. -/
  Compl : ClosedSubscheme → Type u
  /-- Morphisms of `O^!`-modules on `X ∖ Y`. -/
  [category : ∀ Y, Category.{v} (Compl Y)]
  /-- The `O^!`-modules on `X ∖ Y` form a preadditive category. -/
  [preadditiveCompl : ∀ Y, Preadditive (Compl Y)]
  /-- Restriction `F ↦ F|_{X ∖ Y}`. -/
  restrictCompl : ∀ Y, C ⥤ Compl Y
  /-- Restriction to the open `X ∖ Y` is additive (it is exact). -/
  [restrictCompl_additive : ∀ Y, (restrictCompl Y).Additive]
  /-- A module vanishing off `Y` vanishes off every `Y' ⊇ Y`. -/
  vanish_mono : ∀ {Y Y' : ClosedSubscheme} (F : C), Y ≤ Y' →
    IsZero ((restrictCompl Y).obj F) → IsZero ((restrictCompl Y').obj F)

attribute [instance] SupportDatum.preorder SupportDatum.directed SupportDatum.nonempty
  SupportDatum.category SupportDatum.preadditiveCompl SupportDatum.restrictCompl_additive

namespace SupportDatum

variable {C : Type u} [Category.{v} C] [Preadditive C] (S : SupportDatum.{w} C)

/-- An `O^!`-module has quasi-compact support if it vanishes off some closed subscheme.
See more: Beilinson–Drinfeld, *Quantization of Hitchin's integrable system and Hecke eigensheaves*,
§7.11.14.
Catalogue: rt-def-quasi-compact-support-o-d-complexes. -/
def HasQuasiCompactSupport (F : C) : Prop :=
  ∃ Y, IsZero ((S.restrictCompl Y).obj F)

/-- An `O^!`-, D- or Ω-complex (through its graded terms) has quasi-compact support if one closed
subscheme `Y` carries the support of every term.
See more: Beilinson–Drinfeld, *Quantization of Hitchin's integrable system and Hecke eigensheaves*,
§7.11.14.
Catalogue: rt-def-quasi-compact-support-o-d-complexes. -/
def HasQuasiCompactSupportGraded (F : GradedObject ℤ C) : Prop :=
  ∃ Y, ∀ i, IsZero ((S.restrictCompl Y).obj (F i))

/-- The full subcategory `C_c ⊂ 𝒦` of complexes with quasi-compact support, for a category `𝒦`
of `O^!`-, D- or Ω-complexes with its functor to the underlying graded `O^!`-module
(`C_c(X, Ω) ⊂ C(X, Ω)`, `C_c(X, D) ⊂ C(X, D)`).
See more: Beilinson–Drinfeld, *Quantization of Hitchin's integrable system and Hecke eigensheaves*,
§7.11.14.
Catalogue: rt-def-quasi-compact-support-o-d-complexes. -/
def compactSupport {𝒦 : Type*} [Category 𝒦] (U : 𝒦 ⥤ GradedObject ℤ C) : ObjectProperty 𝒦 :=
  fun K => S.HasQuasiCompactSupportGraded (U.obj K)

end SupportDatum

/-- The `O^!`-setting of an ind-scheme `X`: supports, the `O^p`-modules on each formal
completion `Y^∧`, their additive action `P ⊗ -` on `O^!`-modules, and global sections `Γ(X, -)`.
See more: Beilinson–Drinfeld, *Quantization of Hitchin's integrable system and Hecke eigensheaves*,
§7.11.14.
Catalogue: rt-def-loose-o-module-loose-complex. -/
structure LooseDatum (C : Type u) [Category.{v} C] [Preadditive C] extends SupportDatum.{w} C where
  /-- The `O^p`-modules on `Y^∧`. -/
  OP : ClosedSubscheme → Type u
  /-- Morphisms of `O^p`-modules on `Y^∧`. -/
  [categoryOP : ∀ Y, Category.{v} (OP Y)]
  /-- `P ⊗ F` for an `O^p`-module `P` on `Y^∧` and an `O^!`-module `F`. -/
  tensor : ∀ Y, OP Y ⥤ C ⥤ C
  /-- The action `P ⊗ -` of an `O^p`-module is additive. -/
  [tensor_additive : ∀ Y (P : OP Y), ((tensor Y).obj P).Additive]
  /-- Global sections `Γ(X, -)`. -/
  sections : C ⥤ AddCommGrpCat.{v}
  /-- `Γ(X, -)` is additive. -/
  [additive : sections.Additive]

attribute [instance] LooseDatum.categoryOP LooseDatum.tensor_additive LooseDatum.additive

namespace LooseDatum

variable {C : Type u} [Category.{v} C] [Abelian C] (L : LooseDatum.{w} C)

/-- An `O^p`-module `P` on `Y^∧` is flat if `P ⊗ -` preserves monomorphisms.
See more: Beilinson–Drinfeld, *Quantization of Hitchin's integrable system and Hecke eigensheaves*,
§7.11.14.
Catalogue: rt-def-loose-o-module-loose-complex. -/
def IsFlat {Y : L.ClosedSubscheme} (P : L.OP Y) : Prop :=
  ((L.tensor Y).obj P).PreservesMonomorphisms

variable [HasInjectiveResolutions C]

/-- An `O^!`-module `F` is loose if it has quasi-compact support and `H^a(X, P ⊗ F) = 0` for
`a > 0`, every closed `Y` off which `F` vanishes and every flat `O^p`-module `P` on `Y^∧`.
See more: Beilinson–Drinfeld, *Quantization of Hitchin's integrable system and Hecke eigensheaves*,
§7.11.14, before Lemma 7.11.15.
Catalogue: rt-def-loose-o-module-loose-complex. -/
def IsLoose (F : C) : Prop :=
  L.HasQuasiCompactSupport F ∧ ∀ Y, IsZero ((L.restrictCompl Y).obj F) →
    ∀ P : L.OP Y, L.IsFlat P → ∀ a : ℕ, 0 < a →
      IsZero ((L.sections.rightDerived a).obj (((L.tensor Y).obj P).obj F))

/-- An `O^!`-, D- or Ω-complex (through its graded terms) is loose if each term is loose.
See more: Beilinson–Drinfeld, *Quantization of Hitchin's integrable system and Hecke eigensheaves*,
§7.11.14, before Lemma 7.11.15.
Catalogue: rt-def-loose-o-module-loose-complex. -/
def IsLooseGraded (F : GradedObject ℤ C) : Prop :=
  ∀ i, L.IsLoose (F i)

end LooseDatum

end AlgebraicGeometry
