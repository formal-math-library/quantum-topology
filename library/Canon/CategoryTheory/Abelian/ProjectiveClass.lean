import Canon.CategoryTheory.Basic
import Canon.CategoryTheory.Limits.Basic
import Mathlib.CategoryTheory.MorphismProperty.Basic
import Mathlib.CategoryTheory.Retract
import Mathlib.CategoryTheory.Adjunction.Evaluation
import Mathlib.Algebra.Homology.Augment
import Mathlib.Algebra.Homology.Additive
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Algebra.Homology.ShortComplex.Abelian

namespace CategoryTheory

open Limits

universe v₁ v₂ u₁ u₂

variable (C : Type u₁) [Category.{v₁} C]

/-- A *projective class* in `C` is a pair `(P, E)` of a class `P` of objects and a class `E` of
morphisms such that `U ∈ P` iff `C(U, X) → C(U, Y)` is surjective for every `X ⟶ Y` in `E`, a
morphism `X ⟶ Y` is in `E` iff `C(U, X) → C(U, Y)` is surjective for every `U ∈ P`, and every
object `X` receives a morphism in `E` from an object of `P`.
See more: Dugger, *A primer on homotopy colimits*, Definition 17.2.
Catalogue: ht-def-projective-class. -/
structure ProjectiveClass where
  /-- The `P`-projectives (relative projectives). -/
  P : ObjectProperty C
  /-- The `P`-epimorphisms (relative epimorphisms). -/
  E : MorphismProperty C
  /-- Axiom (1): the `P`-projectives are the objects lifting against every `P`-epimorphism. -/
  mem_P_iff (U : C) :
    P U ↔ ∀ ⦃X Y : C⦄ (p : X ⟶ Y), E p → ∀ g : U ⟶ Y, ∃ h : U ⟶ X, h ≫ p = g
  /-- Axiom (2): the `P`-epimorphisms are the morphisms every `P`-projective lifts against. -/
  mem_E_iff ⦃X Y : C⦄ (p : X ⟶ Y) :
    E p ↔ ∀ U, P U → ∀ g : U ⟶ Y, ∃ h : U ⟶ X, h ≫ p = g
  /-- Axiom (3): every object is the target of a `P`-epimorphism from a `P`-projective. -/
  exists_mem (X : C) : ∃ (U : C) (p : U ⟶ X), P U ∧ E p

/-- An *injective class* in `C` is the dual of a projective class: a pair `(I, M)` of a class
`I` of objects and a class `M` of morphisms such that `J ∈ I` iff `C(Y, J) → C(X, J)` is
surjective for every `X ⟶ Y` in `M`, a morphism is in `M` iff that restriction is surjective
for every `J ∈ I`, and every object `X` admits a morphism in `M` into an object of `I`.
See more: Dugger, *A primer on homotopy colimits*, §17.1, unnumbered.
Catalogue: ht-def-injective-class. -/
structure InjectiveClass where
  /-- The `I`-injectives (relative injectives). -/
  I : ObjectProperty C
  /-- The `I`-monomorphisms (relative monomorphisms). -/
  M : MorphismProperty C
  /-- The `I`-injectives are the objects extending along every `I`-monomorphism. -/
  mem_I_iff (J : C) :
    I J ↔ ∀ ⦃X Y : C⦄ (m : X ⟶ Y), M m → ∀ g : X ⟶ J, ∃ h : Y ⟶ J, m ≫ h = g
  /-- The `I`-monomorphisms are the morphisms along which every `I`-injective extends. -/
  mem_M_iff ⦃X Y : C⦄ (m : X ⟶ Y) :
    M m ↔ ∀ J, I J → ∀ g : X ⟶ J, ∃ h : Y ⟶ J, m ≫ h = g
  /-- Every object is the source of an `I`-monomorphism into an `I`-injective. -/
  exists_mem (X : C) : ∃ (J : C) (m : X ⟶ J), I J ∧ M m

namespace ProjectiveClass

variable {C}

section ZeroMorphisms

variable [HasZeroMorphisms C] (pc : ProjectiveClass C)

/-- A sequence `A → B → C` with zero composite (a short complex `S`) is *`P`-exact* if for every
`U ∈ P` the sequence `C(U, A) → C(U, B) → C(U, C)` is exact: every `U ⟶ B` whose composite to
`C` is zero factors through `A ⟶ B`.
See more: Dugger, *A primer on homotopy colimits*, §17.1, unnumbered.
Catalogue: ht-def-p-exact-sequence. -/
def IsPExact (S : ShortComplex C) : Prop :=
  ∀ U, pc.P U → ∀ g : U ⟶ S.X₂, g ≫ S.g = 0 → ∃ h : U ⟶ S.X₁, h ≫ S.f = g

/-- A *`P`-projective resolution* of `X`: a chain complex `Ω` of `P`-projectives with an
augmentation `Ω₀ ⟶ X` such that `⋯ → Ω₁ → Ω₀ → X → 0` is `P`-exact at every spot.
See more: Dugger, *A primer on homotopy colimits*, §17.1, unnumbered.
Catalogue: ht-def-relative-derived-functor. -/
structure Resolution (X : C) where
  /-- The complex `Ω`, indexed homologically by `ℕ`. -/
  complex : ChainComplex C ℕ
  /-- Every term of `Ω` is a `P`-projective. -/
  mem (n : ℕ) : pc.P (complex.X n)
  /-- The augmentation `Ω₀ ⟶ X`. -/
  π : complex.X 0 ⟶ X
  /-- The augmentation kills the boundaries. -/
  d_comp_π : complex.d 1 0 ≫ π = 0
  /-- The augmented complex is `P`-exact at `Ω_n` for every `n` (the spot `X` is `E_π`). -/
  isPExact (n : ℕ) : pc.IsPExact ((complex.augment π d_comp_π).sc' (n + 2) (n + 1) n)
  /-- `P`-exactness at `X`: the augmentation is a `P`-epimorphism. -/
  E_π : pc.E π

end ZeroMorphisms

variable [Preadditive C] (pc : ProjectiveClass C) {D : Type u₂} [Category.{v₂} D] [Abelian D]
  (F : C ⥤ D) [F.Additive] (k : ℕ)

/-- The *`k`-th relative left derived functor* `L^rel_k F` of an additive functor `F` with
respect to `pc`: a functor whose value at `X` is identified with `H_k(F(Ω))` for a chosen
`P`-projective resolution `Ω → X`, and whose value on `f : X ⟶ Y` is the map induced on `H_k`
by any chain map `Ω_X ⟶ Ω_Y` lying over `f`.
See more: Dugger, *A primer on homotopy colimits*, §17.1, unnumbered.
Catalogue: ht-def-relative-derived-functor. -/
structure LeftDerivedFunctor where
  /-- The functor `L^rel_k F`. -/
  functor : C ⥤ D
  /-- The chosen `P`-projective resolution of each object. -/
  resolution (X : C) : pc.Resolution X
  /-- `(L^rel_k F)(X) ≅ H_k(F(Ω))`. -/
  iso (X : C) :
    functor.obj X ≅ ((F.mapHomologicalComplex _).obj (resolution X).complex).homology k
  /-- On morphisms, `L^rel_k F` is induced by any chain map over the morphism. -/
  map_eq ⦃X Y : C⦄ (f : X ⟶ Y) (φ : (resolution X).complex ⟶ (resolution Y).complex)
    (hφ : φ.f 0 ≫ (resolution Y).π = (resolution X).π ≫ f) :
    functor.map f = (iso X).hom ≫
      HomologicalComplex.homologyMap ((F.mapHomologicalComplex _).map φ) k ≫ (iso Y).inv

end ProjectiveClass

section Diagrams

variable (I : Type u₁) [Category.{v₁} I] (A : Type u₂) [Category.{v₂} A]
  [∀ i j : I, HasCoproductsOfShape (i ⟶ j) A]

/-- The `P`-class of the *standard projective class* on the diagram category `I ⥤ A`: the
retracts of coproducts (indexed by a `v₂`-small set) of free diagrams `F_i(a)`, where
`F_i(a) = (evaluationLeftAdjoint A i).obj a` has `[F_i(a)]_j = ∐_{i ⟶ j} a`.
See more: Dugger, *A primer on homotopy colimits*, Example 17.3(c).
Catalogue: ht-def-standard-relative-projective-class-on-a-diagram-category. -/
def standardRelativeProjectives : ObjectProperty (I ⥤ A) := fun X =>
  ∃ (ι : Type v₂) (i : ι → I) (a : ι → A)
    (c : Cofan fun t => (evaluationLeftAdjoint A (i t)).obj (a t)),
    Nonempty (IsColimit c) ∧ Nonempty (Retract X c.pt)

/-- The `E`-class of the *standard projective class* on `I ⥤ A`: the objectwise split
epimorphisms, the natural transformations `X ⟶ Y` with `X(i) ⟶ Y(i)` split epi for every `i`.
See more: Dugger, *A primer on homotopy colimits*, Example 17.3(c).
Catalogue: ht-def-standard-relative-projective-class-on-a-diagram-category. -/
def objectwiseSplitEpi : MorphismProperty (I ⥤ A) := fun _ _ f => ∀ i, IsSplitEpi (f.app i)

end Diagrams

end CategoryTheory
