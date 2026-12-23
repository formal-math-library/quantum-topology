import Canon.CategoryTheory.Linear.AInfinity
import Canon.CategoryTheory.Linear.DGSymmetricMonoidal.Module
import Canon.Geometry.Manifold.RiemannSurface.Moduli

/-!
# Topological conformal field theories

Open, closed and open–closed theories as h-split symmetric monoidal dg functors, with the maps
between them, the inclusions of the open and of the closed boundaries in the open–closed ones, and
the symmetry isomorphisms of a symmetric monoidal dg category.
-/

universe w w' v₁ v₂ v₃ u₁ u₂ u₃

namespace OpenClosedBoundary

variable {Λ : Type*}

/-- The disjoint union of two boundary types. -/
def union (α β : OpenClosedBoundary Λ) : OpenClosedBoundary Λ :=
  ⟨α.numClosed + β.numClosed, α.numOpen + β.numOpen, Fin.append α.src β.src,
    Fin.append α.tgt β.tgt⟩

/-- The boundary type of one interval, from the brane `l₁` to the brane `l₂`. -/
def interval (l₁ l₂ : Λ) : OpenClosedBoundary Λ := ⟨0, 1, fun _ => l₁, fun _ => l₂⟩

end OpenClosedBoundary

namespace CategoryTheory

open ChainDGCategory DGSymmetricMonoidalCategory

section Functors

variable {R : Type w} [CommRing R] {A : Type u₁} [Category.{v₁} A] [Preadditive A] [Linear R A]
  [ChainDGCategory R A] [DGSymmetricMonoidalCategory R A] {A' : Type u₃} [Category.{v₃} A']
  [Preadditive A'] [Linear R A'] [ChainDGCategory R A'] [DGSymmetricMonoidalCategory R A']
  {B : Type u₂} [Category.{v₂} B] [Preadditive B] [Linear R B] [ChainDGCategory R B]
  [DGSymmetricMonoidalCategory R B]

/-- Two morphisms are homologous if their difference is a boundary, that is, the differential of
some morphism. -/
def ChainDGCategory.Homologous {X Y : B} (f g : X ⟶ Y) : Prop :=
  ∃ h, d X Y h = f - g

variable (R A) in
/-- The identity as a symmetric monoidal dg functor. -/
def DGSymmetricMonoidalFunctor.id : DGSymmetricMonoidalFunctor R A A where
  toFunctor := 𝟭 A
  map_add _ _ := rfl
  map_smul _ _ := rfl
  map_mem h := h
  map_d _ := rfl
  μ X Y := 𝟙 (tensorObj X Y)
  μ_mem _ _ := (closedDegZero A).id_mem _
  μ_natural f g := by simp only [Functor.id_map, Functor.id_obj, Category.comp_id, Category.id_comp]
  associativity X Y Z := by
    show tensorHom (𝟙 (tensorObj X Y)) (𝟙 Z) ≫ 𝟙 _ ≫ (associator X Y Z).hom =
      (associator X Y Z).hom ≫ tensorHom (𝟙 X) (𝟙 (tensorObj Y Z)) ≫ 𝟙 _
    rw [tensorHom_id, tensorHom_id]
    simp only [Category.id_comp, Category.comp_id]
  symmetry _ _ := by simp only [Functor.id_obj, Functor.id_map, Category.comp_id, Category.id_comp]

/-- The composite of two symmetric monoidal dg functors. -/
def DGSymmetricMonoidalFunctor.comp (f : DGSymmetricMonoidalFunctor R A A')
    (Ψ : DGSymmetricMonoidalFunctor R A' B) : DGSymmetricMonoidalFunctor R A B where
  toFunctor := f.toFunctor ⋙ Ψ.toFunctor
  map_add g g' := by simp only [Functor.comp_map, f.map_add, Ψ.map_add]
  map_smul r g := by simp only [Functor.comp_map, f.map_smul, Ψ.map_smul]
  map_mem h := Ψ.map_mem (f.map_mem h)
  map_d g := by simp only [Functor.comp_map, Functor.comp_obj, f.map_d, Ψ.map_d]
  μ X Y := Ψ.μ (f.obj X) (f.obj Y) ≫ Ψ.map (f.μ X Y)
  μ_mem X Y := by
    refine (closedDegZero B).comp_mem _ _ (Ψ.μ_mem _ _) ⟨Ψ.map_mem (f.μ_mem X Y).1, ?_⟩
    show d (Ψ.obj _) (Ψ.obj _) (Ψ.map (f.μ X Y)) = 0
    rw [← Ψ.map_d, (f.μ_mem X Y).2,
      ← zero_smul R (0 : tensorObj (f.obj X) (f.obj Y) ⟶ f.obj (tensorObj X Y)), Ψ.map_smul,
      zero_smul]
  μ_natural g g' := by
    simp only [Functor.comp_map, Functor.comp_obj]
    rw [← Category.assoc, Ψ.μ_natural, Category.assoc, ← Ψ.map_comp, f.μ_natural, Ψ.map_comp,
      Category.assoc]
  associativity X Y Z := by
    have split : ∀ {P Q S : B} (a : P ⟶ Q) (b : Q ⟶ S) (T : B), a ∈ homDeg P Q 0 →
        tensorHom (a ≫ b) (𝟙 T) = tensorHom a (𝟙 T) ≫ tensorHom b (𝟙 T) := fun a b T ha => by
      rw [tensorHom_comp b (𝟙 T) ha ((closedDegZero B).id_mem T).1, mul_zero,
        Int.negOnePow_zero, one_smul, Category.id_comp]
    have split' : ∀ {P Q S : B} (a : P ⟶ Q) (b : Q ⟶ S) (T : B), b ∈ homDeg Q S 0 →
        tensorHom (𝟙 T) (a ≫ b) = tensorHom (𝟙 T) a ≫ tensorHom (𝟙 T) b := fun a b T hb => by
      rw [tensorHom_comp (𝟙 T) a ((closedDegZero B).id_mem T).1 hb, zero_mul,
        Int.negOnePow_zero, one_smul, Category.id_comp]
    simp only [Functor.comp_map, Functor.comp_obj]
    have n₁ : ∀ {P Q : A'} (a : P ⟶ Q) (T : A') {W : B} (h : Ψ.obj (tensorObj Q T) ⟶ W),
        tensorHom (Ψ.map a) (𝟙 (Ψ.obj T)) ≫ Ψ.μ Q T ≫ h =
          Ψ.μ P T ≫ Ψ.map (tensorHom a (𝟙 T)) ≫ h := by
      intro _ _ a T _ h
      rw [← Category.assoc, ← Ψ.map_id, Ψ.μ_natural, Category.assoc]
    have n₂ : ∀ {P Q : A'} (a : P ⟶ Q) (T : A') {W : B} (h : Ψ.obj (tensorObj T Q) ⟶ W),
        tensorHom (𝟙 (Ψ.obj T)) (Ψ.map a) ≫ Ψ.μ T Q ≫ h =
          Ψ.μ T P ≫ Ψ.map (tensorHom (𝟙 T) a) ≫ h := by
      intro _ _ a T _ h
      rw [← Category.assoc, ← Ψ.map_id, Ψ.μ_natural, Category.assoc]
    rw [split _ _ _ (Ψ.μ_mem _ _).1, split' _ _ _ (Ψ.map_mem (f.μ_mem _ _).1)]
    simp only [Category.assoc]
    rw [n₁, n₂]
    simp only [← Ψ.map_comp]
    rw [f.associativity, Ψ.map_comp (DGSymmetricMonoidalCategory.associator _ _ _).hom,
      reassoc_of% (Ψ.associativity (f.obj X) (f.obj Y) (f.obj Z))]
  symmetry X Y := by
    simp only [Functor.comp_map, Functor.comp_obj]
    rw [← Category.assoc, Ψ.symmetry, Category.assoc, ← Ψ.map_comp, f.symmetry, Ψ.map_comp,
      Category.assoc]

variable (R A B) in
/-- An h-split symmetric monoidal dg functor `A ⥤ B`.  It is a closed TCFT of dimension `d` when
`A` is `C^d`, the twisted chains on the moduli of closed Riemann surfaces, and `B` is the category
of complexes over the field; both categories are inputs here, and nothing asserts they are these. -/
structure ClosedTCFT extends DGSymmetricMonoidalFunctor R A B where
  /-- The functor is h-split. -/
  isHSplit : toDGSymmetricMonoidalFunctor.IsHSplit

/-- The maps between two closed theories: the monoidal natural transformations of their functors. -/
abbrev ClosedTCFT.Hom (Φ Ψ : ClosedTCFT R A B) :=
  DGSymmetricMonoidalNatTrans Φ.toDGSymmetricMonoidalFunctor Ψ.toDGSymmetricMonoidalFunctor

end Functors

section Families

variable (R : Type w) [CommRing R] (B : Type u₂) [Category.{v₂} B] [Preadditive B] [Linear R B]
  [ChainDGCategory R B] [DGSymmetricMonoidalCategory R B]

variable (O : Type w' → Type u₁) [∀ Λ, Category.{v₁} (O Λ)] [∀ Λ, Preadditive (O Λ)]
  [∀ Λ, Linear R (O Λ)] [∀ Λ, ChainDGCategory R (O Λ)] [∀ Λ, DGSymmetricMonoidalCategory R (O Λ)]

/-- A set `Λ` of D-branes with an h-split symmetric monoidal dg functor `O Λ ⥤ B`.  It is an open
TCFT of dimension `d` when `O Λ` is the twisted chain category `O^d_Λ` and `B` is the category of
complexes over the field; the family `O` and the target `B` are inputs. -/
structure OpenTCFT where
  /-- The set of branes. -/
  Λ : Type w'
  /-- The functor. -/
  toDGSymmetricMonoidalFunctor : DGSymmetricMonoidalFunctor R (O Λ) B
  /-- The functor is h-split. -/
  isHSplit : toDGSymmetricMonoidalFunctor.IsHSplit

variable {R B O} in
/-- A map `f` of branes with a natural transformation `Φ ⟶ (ind f)^*Ψ`. The functor `ind f` is an
input, and nothing here ties it to `f`. -/
structure OpenTCFT.Hom
    (ind : ∀ {Λ Λ' : Type w'}, (Λ → Λ') → DGSymmetricMonoidalFunctor R (O Λ) (O Λ'))
    (Φ Ψ : OpenTCFT R B O) where
  /-- The map of branes. -/
  toFun : Φ.Λ → Ψ.Λ
  /-- The natural transformation. -/
  hom : DGSymmetricMonoidalNatTrans Φ.toDGSymmetricMonoidalFunctor
    ((ind toFun).comp Ψ.toDGSymmetricMonoidalFunctor)

variable (OC : Type w' → Type u₃) [∀ Λ, Category.{v₃} (OC Λ)] [∀ Λ, Preadditive (OC Λ)]
  [∀ Λ, Linear R (OC Λ)] [∀ Λ, ChainDGCategory R (OC Λ)]
  [∀ Λ, DGSymmetricMonoidalCategory R (OC Λ)]

/-- A set `Λ` of D-branes with an h-split symmetric monoidal dg functor `OC Λ ⥤ B`.  It is an
open-closed TCFT of dimension `d` when `OC Λ` is the twisted chain category `OC^d_Λ` and `B` is the
category of complexes over the field; the family `OC` and the target `B` are inputs, so with other
inputs this is only such a pair.  The open–closed TCFTs themselves, with these two categories and a
fixed set of branes, are `ChainFactorization.OpenClosedTCFT`. -/
structure OpenClosedTCFT where
  /-- The set of branes. -/
  Λ : Type w'
  /-- The functor. -/
  toDGSymmetricMonoidalFunctor : DGSymmetricMonoidalFunctor R (OC Λ) B
  /-- The functor is h-split. -/
  isHSplit : toDGSymmetricMonoidalFunctor.IsHSplit

variable {R B OC} in
/-- A map `f` of D-branes with a natural transformation `Φ ⟶ (ind f)^*Φ'`.  The functor `ind f` is
an input: it is `OC^d_Λ ⥤ OC^d_Λ'` relabelling free boundaries by `f` in the case of TCFTs.  Nothing
here ties it to `f` or makes it functorial in `f`, so for other inputs these morphisms need not
compose. -/
structure OpenClosedTCFT.Hom
    (ind : ∀ {Λ Λ' : Type w'}, (Λ → Λ') → DGSymmetricMonoidalFunctor R (OC Λ) (OC Λ'))
    (Φ Ψ : OpenClosedTCFT R B OC) where
  /-- The map of branes. -/
  toFun : Φ.Λ → Ψ.Λ
  /-- The natural transformation. -/
  hom : DGSymmetricMonoidalNatTrans Φ.toDGSymmetricMonoidalFunctor
    ((ind toFun).comp Ψ.toDGSymmetricMonoidalFunctor)

end Families

variable (R : Type w) [CommRing R] (Λ : Type w')
  (O : Type u₁) [Category.{v₁} O] [Preadditive O] [Linear R O] [ChainDGCategory R O]
  [DGSymmetricMonoidalCategory R O]
  (C : Type u₂) [Category.{v₂} C] [Preadditive C] [Linear R C] [ChainDGCategory R C]
  [DGSymmetricMonoidalCategory R C]
  (OC : Type u₃) [Category.{v₃} OC] [Preadditive OC] [Linear R OC] [ChainDGCategory R OC]
  [DGSymmetricMonoidalCategory R OC]

/-- Two symmetric monoidal dg functors `i : O ⥤ OC` and `j : C ⥤ OC` into a category whose objects
carry boundary types with branes in `Λ`, additively under the tensor product.  The objects of `O`
are those without circles, with all their morphisms, and the objects of `C` are those without
intervals, with some of their morphisms.  This leaves out that the objects of `OC` are the boundary
types: one may carry no object or several, so the identities of a category whose objects all carry
the empty boundary type are such functors.  `BoundaryTypeInclusions` adds it. -/
structure OpenClosedInclusions where
  /-- The boundary type of an object. -/
  boundary : OC → OpenClosedBoundary Λ
  boundary_tensorObj : ∀ x y, boundary (tensorObj x y) = (boundary x).union (boundary y)
  /-- The functor from the open category. -/
  i : DGSymmetricMonoidalFunctor R O OC
  /-- The functor from the closed category. -/
  j : DGSymmetricMonoidalFunctor R C OC
  i_μ : ∀ X Y, ∃ h : tensorObj (i.obj X) (i.obj Y) = i.obj (tensorObj X Y), i.μ X Y = eqToHom h
  j_μ : ∀ X Y, ∃ h : tensorObj (j.obj X) (j.obj Y) = j.obj (tensorObj X Y), j.μ X Y = eqToHom h
  i_injective : Function.Injective i.obj
  j_injective : Function.Injective j.obj
  range_i : Set.range i.obj = {x | (boundary x).numClosed = 0}
  range_j : Set.range j.obj = {x | (boundary x).numOpen = 0}
  i_map_bijective : ∀ X Y : O, Function.Bijective (i.map : (X ⟶ Y) → (i.obj X ⟶ i.obj Y))
  j_map_injective : ∀ X Y : C, Function.Injective (j.map : (X ⟶ Y) → (j.obj X ⟶ j.obj Y))

/-- The inclusions of the open and of the closed boundaries in the open–closed ones with branes in
`Λ`: the objects of `OC` are the boundary types, each of them once.  They are `O^d_Λ ⥤ OC^d_Λ` and
`C^d ⥤ OC^d_Λ` when the three categories are the twisted chains on the moduli spaces of surfaces;
the categories are inputs here, and nothing asserts that they are these. -/
structure BoundaryTypeInclusions extends OpenClosedInclusions R Λ O C OC where
  boundary_bijective : Function.Bijective boundary

namespace DGSymmetricMonoidalCategory

variable {R OC}

/-- The morphisms made from identities, braidings and associators by tensor products and
composition. -/
inductive IsSymmetryIso : ∀ {X Y : OC}, (X ⟶ Y) → Prop
  /-- An identity. -/
  | id (X : OC) : IsSymmetryIso (𝟙 X)
  /-- A braiding. -/
  | braiding_hom (X Y : OC) : IsSymmetryIso (braiding X Y).hom
  /-- An associator. -/
  | associator_hom (X Y Z : OC) : IsSymmetryIso (associator X Y Z).hom
  /-- The inverse of an associator. -/
  | associator_inv (X Y Z : OC) : IsSymmetryIso (associator X Y Z).inv
  /-- A tensor product of two of them. -/
  | tensor {X X' Y Y' : OC} {f : X ⟶ X'} {g : Y ⟶ Y'} :
      IsSymmetryIso f → IsSymmetryIso g → IsSymmetryIso (tensorHom f g)
  /-- A composite of two of them. -/
  | comp {X Y Z : OC} {f : X ⟶ Y} {g : Y ⟶ Z} :
      IsSymmetryIso f → IsSymmetryIso g → IsSymmetryIso (f ≫ g)

variable (R OC)

/-- The property of being such a symmetry isomorphism. -/
def symmetryIsos : MorphismProperty OC := fun _ _ f => IsSymmetryIso f

/-- The property of being a linear combination of symmetry isomorphisms. -/
def symmetrySpan : MorphismProperty OC := fun X Y f =>
  f ∈ Submodule.span R {g : X ⟶ Y | IsSymmetryIso g}

instance : (symmetryIsos R OC).IsMultiplicative where
  id_mem X := .id X
  comp_mem _ _ hf hg := .comp hf hg

instance : (symmetrySpan R OC).IsMultiplicative where
  id_mem X := Submodule.subset_span (IsSymmetryIso.id X)
  comp_mem {X Y Z} f g hf hg := by
    have h := Submodule.apply_mem_map₂ (Linear.comp X Y Z) hf hg
    rw [Submodule.map₂_span_span] at h
    refine Submodule.span_mono ?_ h
    rintro _ ⟨a, ha, b, hb, rfl⟩
    exact IsSymmetryIso.comp ha hb

/-- The category with all the objects and, as morphisms, the symmetry isomorphisms. -/
abbrev SymOb := WideSubcategory (symmetryIsos R OC)

/-- The category with all the objects and, as morphisms, the linear combinations of symmetry
isomorphisms. -/
abbrev SymObK := WideSubcategory (symmetrySpan R OC)

end DGSymmetricMonoidalCategory

end CategoryTheory
