import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.CategoryTheory.Subfunctor.Image
import Mathlib.CategoryTheory.Sites.IsSheafFor
import Mathlib.RingTheory.Localization.Away.Basic

universe v u

open CategoryTheory Opposite

namespace AlgebraicGeometry.FunctorOfPoints

variable {R : Type u} [CommRing R]

/-- The open subfunctor `U_I ⊆ Spec B` of an ideal `I ⊆ B`: `U_I(A)` is the set of `R`-algebra maps
`f : B → A` with `f(I)A = A`. The `U_I`, as `I` ranges over the ideals of `B`, are the opens of the
Zariski topology on `Spec B`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, p. 9, prose.
Catalogue: ht-def-zariski-topology-functor-of-points-description. -/
def zariskiOpen {B : CommAlgCat.{v} R} (I : Ideal B) : Subfunctor (coyoneda.obj (op B)) where
  obj A := {f | Ideal.map f.hom I = ⊤}
  map {_ _} g f hf := by
    have hf' : Ideal.map f.hom I = ⊤ := hf
    change Ideal.map (f ≫ g).hom I = ⊤
    rw [CommAlgCat.hom_comp, ← Ideal.map_mapₐ, hf', Ideal.map_top]

/-- The closed subfunctor `Z_I ⊆ Spec B` of an ideal `I ⊆ B`: `Z_I(A)` is the set of `R`-algebra
maps `f : B → A` with `f(I) = 0`, so that `Z_I = Spec (B/I)`. It is disjoint from `U_I` on nonzero
`A`, and `U_I(A) ∪ Z_I(A) = Spec B (A)` when `A` is a field.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, p. 9, prose.
Catalogue: ht-def-closed-subscheme-functor-of-points-description. -/
def zariskiClosed {B : CommAlgCat.{v} R} (I : Ideal B) : Subfunctor (coyoneda.obj (op B)) where
  obj A := {f | ∀ i ∈ I, f.hom i = 0}
  map {_ _} g f hf := by
    have hf' : ∀ i ∈ I, f.hom i = 0 := hf
    change ∀ i ∈ I, (f ≫ g).hom i = 0
    intro i hi
    rw [CommAlgCat.hom_comp, AlgHom.comp_apply, hf' i hi, map_zero]

/-- A subfunctor `U` of an `R`-functor `X` is open if for every `R`-algebra `B` and every map
`x : Spec B → X` (by Yoneda, every element of `X(B)`) the pullback `U ×_X Spec B ⊆ Spec B` is one of
the opens `U_I` of `Spec B`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, p. 9, prose.
Catalogue: ht-def-open-subfunctor-of-a-general-r-functor. -/
def IsOpenSubfunctor {X : CommAlgCat.{v} R ⥤ Type v} (U : Subfunctor X) : Prop :=
  ∀ (B : CommAlgCat.{v} R) (x : coyoneda.obj (op B) ⟶ X),
    ∃ I : Ideal B, U.preimage x = zariskiOpen I

/-- A family `{U_i ⊆ X}` of subfunctors of an `R`-functor `X` is a cover of `X` if for every field
`F` (an `R`-algebra that is a field) the map `⊔ᵢ U_i(F) → X(F)` is surjective: every point of
`X(F)` lies in some `U_i(F)`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, p. 9, prose.
Catalogue: ht-def-cover-of-an-r-functor-by-subfunctors. -/
def IsCover {X : CommAlgCat.{v} R ⥤ Type v} {ι : Type*} (U : ι → Subfunctor X) : Prop :=
  ∀ F : CommAlgCat.{v} R, IsField F → ∀ x : X.obj F, ∃ i, x ∈ (U i).obj F

/-- An `R`-functor `X` is a sheaf in the Zariski topology if for every `R`-algebra `A` and all
`a₁, …, aₙ ∈ A` with `a₁ + ⋯ + aₙ = 1` the diagram
`X(A) → ∏ᵢ X(A[aᵢ⁻¹]) ⇉ ∏ᵢⱼ X(A[(aᵢaⱼ)⁻¹])` is an equalizer. It is stated as Mathlib's sheaf
condition for the family `A → A[aᵢ⁻¹]`, read as arrows of `(CommAlgCat R)ᵒᵖ`; `n = 0` is allowed.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, Definition 1.1.
Catalogue: ht-def-scheme-2. -/
def IsZariskiSheaf (X : CommAlgCat.{v} R ⥤ Type v) : Prop :=
  ∀ (A : CommAlgCat.{v} R) (n : ℕ) (a : Fin n → A), ∑ i, a i = 1 →
    Presieve.IsSheafFor (unopUnop _ ⋙ X)
      (Presieve.ofArrows (fun i => op (CommAlgCat.of R (Localization.Away (a i))))
        (fun i => (CommAlgCat.ofHom (IsScalarTower.toAlgHom R A (Localization.Away (a i)))).op))

/-- An `R`-functor `X` is a scheme over `R` if (1) it is a sheaf in the Zariski topology and (2) it
has an open cover by affine schemes: a set of open subfunctors, each isomorphic to some `Spec B`,
covering `X`. Morphisms of schemes over `R` are natural transformations.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, Definition 1.1.
Catalogue: ht-def-scheme-2. -/
structure IsScheme (X : CommAlgCat.{v} R ⥤ Type v) : Prop where
  /-- Condition (1): `X` is a Zariski sheaf. -/
  isZariskiSheaf : IsZariskiSheaf X
  /-- Condition (2): `X` is covered by open subfunctors, each isomorphic to `Spec B` for some
`R`-algebra `B`. -/
  exists_affine_open_cover : ∃ 𝒰 : Set (Subfunctor X),
    (∀ U ∈ 𝒰, IsOpenSubfunctor U ∧
      ∃ B : CommAlgCat.{v} R, Nonempty (U.toFunctor ≅ coyoneda.obj (op B))) ∧
    IsCover (fun U : 𝒰 => U.1)

end AlgebraicGeometry.FunctorOfPoints
