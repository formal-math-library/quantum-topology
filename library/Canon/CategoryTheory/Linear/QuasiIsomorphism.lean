import Canon.CategoryTheory.Linear.DGSymmetricMonoidal
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.CategoryTheory.Enriched.Basic
import Mathlib.CategoryTheory.Monoidal.Functor


namespace CategoryTheory

universe v₁ v₂ u₁ u₂ u

section Functors

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]

def Functor.IsHomotopical (W₁ : MorphismProperty C) (W₂ : MorphismProperty D) (F : C ⥤ D) : Prop :=
  W₁ ≤ W₂.inverseImage F

def Functor.QuasiIsomorphic (W₁ : MorphismProperty C) (W₂ : MorphismProperty D)
    (F G : C ⥤ D) : Prop :=
  Relation.EqvGen (fun H K : C ⥤ D ↦ H.IsHomotopical W₁ W₂ ∧ K.IsHomotopical W₁ W₂ ∧
    ∃ α : H ⟶ K, W₂.functorCategory C α) F G

def Functor.IsQuasiEquivalence (W₁ : MorphismProperty C) (W₂ : MorphismProperty D)
    (F : C ⥤ D) (G : D ⥤ C) : Prop :=
  F.IsHomotopical W₁ W₂ ∧ G.IsHomotopical W₂ W₁ ∧
    Functor.QuasiIsomorphic W₂ W₂ (G ⋙ F) (𝟭 D) ∧
    Functor.QuasiIsomorphic W₁ W₁ (F ⋙ G) (𝟭 C)

end Functors

section Monoidal

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]

namespace Functor.LaxMonoidal




def IsHSplit (W : MorphismProperty D) (F : C ⥤ D) [F.LaxMonoidal] : Prop :=
  ∀ X Y : C, W (μ F X Y)

end Functor.LaxMonoidal

end Monoidal

section DGSymmetricMonoidal

open ChainDGCategory DGSymmetricMonoidalCategory

variable (R : Type u) [CommRing R]
  (A : Type u₁) [Category.{v₁} A] [Preadditive A] [Linear R A] [ChainDGCategory R A]
  [DGSymmetricMonoidalCategory R A]
  (B : Type u₂) [Category.{v₂} B] [Preadditive B] [Linear R B] [ChainDGCategory R B]
  [DGSymmetricMonoidalCategory R B]

/-- A monoidal functor between dg symmetric monoidal categories in Costello's sense: an
`R`-linear functor that keeps degrees and commutes with the differentials, with comparison maps
`μ : F a ⊗ F a' ⟶ F (a ⊗ a')`, not necessarily invertible, that are cycles of degree `0`, natural in
both arguments, associative and compatible with the symmetries.

Convention: nothing is asked at a unit, as the categories need have none; `R` is any commutative ring, and associators of `A` and `B` may be non-trivial.

See more: costello-tcft-calabi-yau p.20
See more: costello-tcft-calabi-yau p.21 -/
structure DGSymmetricMonoidalFunctor extends A ⥤ B where
  map_add : ∀ {X Y : A} (f g : X ⟶ Y), map (f + g) = map f + map g
  map_smul : ∀ {X Y : A} (r : R) (f : X ⟶ Y), map (r • f) = r • map f
  map_mem : ∀ {X Y : A} {n : ℤ} {f : X ⟶ Y}, f ∈ homDeg X Y n →
    map f ∈ homDeg (obj X) (obj Y) n
  map_d : ∀ {X Y : A} (f : X ⟶ Y), map (d X Y f) = d (obj X) (obj Y) (map f)
  μ : ∀ X Y : A, tensorObj (obj X) (obj Y) ⟶ obj (tensorObj X Y)
  μ_mem : ∀ X Y : A, closedDegZero B (μ X Y)
  μ_natural : ∀ {X X' Y Y' : A} (f : X ⟶ X') (g : Y ⟶ Y'),
    tensorHom (map f) (map g) ≫ μ X' Y' = μ X Y ≫ map (tensorHom f g)
  associativity : ∀ X Y Z : A,
    tensorHom (μ X Y) (𝟙 (obj Z)) ≫ μ (tensorObj X Y) Z ≫ map (associator X Y Z).hom =
      (associator (obj X) (obj Y) (obj Z)).hom ≫ tensorHom (𝟙 (obj X)) (μ Y Z) ≫
        μ X (tensorObj Y Z)
  symmetry : ∀ X Y : A,
    (braiding (obj X) (obj Y)).hom ≫ μ Y X = μ X Y ≫ map (braiding X Y).hom

namespace DGSymmetricMonoidalFunctor

variable {R A B}




/-- `F` is *h-split*, or homologically split: every comparison map `μ` becomes invertible in
homology. As `μ` is a cycle of degree `0`, it is enough that it be invertible in `H₀ B`, that is a
quasi-isomorphism of `B`.

Convention: no condition at a unit, since `DGSymmetricMonoidalFunctor` has no unit map (Costello does not assume one).

See more: costello-tcft-calabi-yau p.27
See more: costello-tcft-calabi-yau p.4 -/
def IsHSplit (F : DGSymmetricMonoidalFunctor R A B) : Prop :=
  ∀ X Y : A, quasiIso B (⟨F.μ X Y, F.μ_mem X Y⟩ :
    (⟨tensorObj (F.obj X) (F.obj Y)⟩ : ZeroCycleCategory B) ⟶ ⟨F.obj (tensorObj X Y)⟩)

def mapClosed (F : DGSymmetricMonoidalFunctor R A B) :
    WideSubcategory (closed A) ⥤ WideSubcategory (closed B) where
  obj X := ⟨F.obj X.obj⟩
  map {X Y} f := ⟨F.map f.hom, by
    change d (F.obj X.obj) (F.obj Y.obj) (F.map f.hom) = 0
    rw [← F.map_d, show d X.obj Y.obj f.hom = 0 from f.property]
    simpa only [zero_smul] using F.map_smul (0 : R) (0 : X.obj ⟶ Y.obj)⟩
  map_id X := WideSubcategory.hom_ext _ (F.map_id X.obj)
  map_comp f g := WideSubcategory.hom_ext _ (F.map_comp f.hom g.hom)

end DGSymmetricMonoidalFunctor

end DGSymmetricMonoidal

section DG

variable {R : Type u} [CommRing R] [MonoidalCategory (ChainComplex (ModuleCat.{u} R) ℤ)]
  {A : Type u₁} [EnrichedCategory (ChainComplex (ModuleCat.{u} R) ℤ) A]
  {B : Type u₂} [EnrichedCategory (ChainComplex (ModuleCat.{u} R) ℤ) B]

def EnrichedFunctor.IsQuasiIsomorphism
    (f : EnrichedFunctor (ChainComplex (ModuleCat.{u} R) ℤ) A B) : Prop :=
  Function.Bijective f.obj ∧ ∀ X Y : A, QuasiIso (f.map X Y)

end DG

end CategoryTheory
