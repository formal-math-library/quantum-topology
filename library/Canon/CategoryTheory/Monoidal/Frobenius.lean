import Canon.CategoryTheory.Monoidal.Comon
import Mathlib.CategoryTheory.Category.Cat

open CategoryTheory MonoidalCategory MonObj ComonObj

open scoped CategoryTheory.Obj

attribute [local instance] Functor.obj.instComonObj

namespace CategoryTheory

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A Frobenius object: a monoid `(X, μ, η)` and a comonoid `(X, Δ, ε)` on the same object that
satisfy the two Frobenius equations, `μ ≫ Δ = (Δ ▷ X) ≫ α ≫ (X ◁ μ)` and
`μ ≫ Δ = (X ◁ Δ) ≫ α⁻¹ ≫ (μ ▷ X)`. No bialgebra condition is assumed and no braiding is needed.
See more: Müger, From subfactors to categories and topology I, Definition 3.1.
See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, §2.6.3, unnumbered
(p. 53–54).
See more: Kock, Frobenius algebras and 2D topological quantum field theories (notes), 3.4.4.
See more: Müger, From subfactors to categories and topology I, §1.1, prose.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, Definition 7.20.3.
See more: Lauda–Pfeiffer, Open-closed strings: Two-dimensional extended TQFTs and Frobenius
algebras, Definition 2.2(1).
See more: Müger, From subfactors to categories and topology II, Definition 2.1.
See more: Elias–Williamson, Soergel calculus, §1.4.1, unnumbered.
Catalogue: qt-def-frobenius-object-in-a-monoidal-category. -/
class FrobeniusObj (X : C) extends MonObj X, ComonObj X where
  mul_comul (X) : μ[X] ≫ Δ[X] = Δ[X] ▷ X ≫ (α_ X X X).hom ≫ X ◁ μ[X]
  mul_comul' (X) : μ[X] ≫ Δ[X] = X ◁ Δ[X] ≫ (α_ X X X).inv ≫ μ[X] ▷ X

/-- A Frobenius homomorphism: a morphism of Frobenius objects that is both a monoid
homomorphism and a comonoid homomorphism, so it preserves `η`, `μ`, `Δ` and `ε`.
See more: Kock, Frobenius algebras and 2D topological quantum field theories (notes), 3.4.7.
See more: Lauda–Pfeiffer, Open-closed strings: Two-dimensional extended TQFTs and Frobenius
algebras, Definition 2.2(3).
Catalogue: qt-def-homomorphism-of-frobenius-algebras. -/
class IsFrobeniusHom {M N : C} [FrobeniusObj M] [FrobeniusObj N] (f : M ⟶ N) : Prop extends
    IsMonHom f, IsComonHom f

namespace IsFrobeniusHom

variable {M N O : C} [FrobeniusObj M] [FrobeniusObj N] [FrobeniusObj O]

/-- The identity is a Frobenius homomorphism.
See more: Kock, Frobenius algebras and 2D topological quantum field theories (notes), 3.4.7.
See more: Lauda–Pfeiffer, Open-closed strings: Two-dimensional extended TQFTs and Frobenius
algebras, Definition 2.2(3).
Catalogue: qt-def-homomorphism-of-frobenius-algebras. -/
instance id : IsFrobeniusHom (𝟙 M) := by constructor

/-- A composite of Frobenius homomorphisms is a Frobenius homomorphism.
See more: Kock, Frobenius algebras and 2D topological quantum field theories (notes), 3.4.7.
See more: Lauda–Pfeiffer, Open-closed strings: Two-dimensional extended TQFTs and Frobenius
algebras, Definition 2.2(3).
Catalogue: qt-def-homomorphism-of-frobenius-algebras. -/
instance comp (f : M ⟶ N) (g : N ⟶ O) [IsFrobeniusHom f] [IsFrobeniusHom g] :
    IsFrobeniusHom (f ≫ g) := by
  constructor

end IsFrobeniusHom

variable (C) in
/-- An object of `Frob(C)`: an object of `C` bundled with a Frobenius structure.

See more: kock-frobenius-algebras-2d-tqft-notes p.44 -/
structure Frob.Obj where
  /-- The underlying object. -/
  X : C
  [frob : FrobeniusObj X]

instance Frob.Obj.instFrobeniusObj (A : Frob.Obj C) : FrobeniusObj A.X := A.frob

namespace Frob

/-- A morphism of `Frob(C)`: a Frobenius homomorphism.
See more: Kock, Frobenius algebras and 2D topological quantum field theories (notes), 3.4.7.
Catalogue: qt-con-category-of-frobenius-objects.

See more: kock-frobenius-algebras-2d-tqft-notes p.45 -/
@[ext]
structure Hom (A B : Frob.Obj C) where
  /-- The underlying morphism. -/
  hom : A.X ⟶ B.X
  [isFrobeniusHom : IsFrobeniusHom hom]

instance Hom.instIsFrobeniusHom {A B : Frob.Obj C} (f : Hom A B) : IsFrobeniusHom f.hom := f.isFrobeniusHom

/-- The category `Frob(C)`: identities and composites are those of `C`.
See more: Kock, Frobenius algebras and 2D topological quantum field theories (notes), 3.4.7.
Catalogue: qt-con-category-of-frobenius-objects.

See more: kock-frobenius-algebras-2d-tqft-notes p.45 -/
instance category : Category (Frob.Obj C) where
  Hom := Hom
  id A := ⟨𝟙 A.X⟩
  comp f g := ⟨f.hom ≫ g.hom⟩
  id_comp f := Hom.ext (Category.id_comp f.hom)
  comp_id f := Hom.ext (Category.comp_id f.hom)
  assoc f g h := Hom.ext (Category.assoc f.hom g.hom h.hom)

end Frob

/-- The unit object as a Frobenius object `(𝟙, λ, 𝟙, λ⁻¹, 𝟙)`: Mathlib's monoid `𝟙_ C` and
its comonoid `ComonObj.instTensorUnit`. Not an instance, as for the comonoid in Mathlib.
See more: Lauda–Pfeiffer, Open-closed strings: Two-dimensional extended TQFTs and Frobenius
algebras, p. 7, prose (unnumbered).
Catalogue: qt-con-unit-object-as-a-commutative-frobenius-algebra. -/
abbrev FrobeniusObj.instTensorUnit : FrobeniusObj (𝟙_ C) where
  toMonObj := inferInstance
  toComonObj := ComonObj.instTensorUnit C
  mul_comul := by dsimp only [mul_def, instTensorUnit_comul]; monoidal_coherence
  mul_comul' := by dsimp only [mul_def, instTensorUnit_comul]; monoidal_coherence

section Braided

variable [BraidedCategory C]

variable (C) in
/-- An object of `cFrob(C)`: an object of `C` bundled with a Frobenius structure whose
multiplication is commutative.

See more: kock-frobenius-algebras-2d-tqft-notes p.45 -/
structure CommFrob.Obj extends Frob.Obj C where
  /-- The multiplication is commutative. -/
  [comm : IsCommMonObj X]

/-- The category `cFrob(C)` of commutative Frobenius objects in a braided, for example symmetric,
monoidal category `C`: the full subcategory of `Frob(C)` on the Frobenius objects whose
multiplication `μ` satisfies `β ≫ μ = μ`.

Convention: any braiding `β` is allowed, a symmetry being the special case.
See more: Kock, Frobenius algebras and 2D topological quantum field theories (notes), 3.4.9.
Catalogue: qt-con-category-of-commutative-frobenius-objects.

See more: kock-frobenius-algebras-2d-tqft-notes p.44
See more: kock-frobenius-algebras-2d-tqft-notes p.45 -/
instance CommFrob.category : Category (CommFrob.Obj C) :=
  inferInstanceAs (Category (InducedCategory _ CommFrob.Obj.toObj))

variable (C) in
/-- The unit object `(𝟙, λ, 𝟙, λ⁻¹, 𝟙)` as an object of `cFrob(C)`.
See more: Lauda–Pfeiffer, Open-closed strings: Two-dimensional extended TQFTs and Frobenius
algebras, p. 7, prose (unnumbered).
Catalogue: qt-con-unit-object-as-a-commutative-frobenius-algebra. -/
def CommFrob.unit : CommFrob.Obj C :=
  letI := FrobeniusObj.instTensorUnit (C := C)
  ⟨⟨𝟙_ C⟩⟩

end Braided

/-- A Frobenius object in a symmetric monoidal category is symmetric if its pairing `μ ≫ ε` is
invariant under the symmetry: `(β_ X X).hom ≫ μ ≫ ε = μ ≫ ε` (Lauda–Pfeiffer's
`ε ∘ μ = ε ∘ μ ∘ τ`).
See more: Lauda–Pfeiffer, Open-closed strings: Two-dimensional extended TQFTs and Frobenius
algebras, Definition 2.2(2), symmetric part.
Catalogue: qt-def-symmetric-frobenius-algebra-2. -/
class IsSymmetricFrobeniusObj [SymmetricCategory C] (X : C) [FrobeniusObj X] : Prop where
  braiding_mul_counit (X) : (β_ X X).hom ≫ μ[X] ≫ ε[X] = μ[X] ≫ ε[X]

end CategoryTheory
