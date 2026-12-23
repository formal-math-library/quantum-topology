import Canon.AlgebraicTopology.DoldKan.Monoidal
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Homology.Embedding.Extend
import Mathlib.Algebra.Homology.Embedding.TruncLE
import Mathlib.AlgebraicTopology.DoldKan.EquivalencePseudoabelian
import Mathlib.AlgebraicTopology.SimplicialCategory.SimplicialObject
import Mathlib.CategoryTheory.Category.Cat
import Mathlib.CategoryTheory.Quotient


universe v u w u₁ u₂

open CategoryTheory Limits MonoidalCategory

namespace CategoryTheory

class EnrichedDGCategory (k : Type w) [CommRing k] (C : Type u) where
  hom : C → C → ChainComplex (ModuleCat.{v} k) ℤ
  comp {X Y Z : C} (p q n : ℤ) (h : p + q = n) :
    (hom Y Z).X p →ₗ[k] (hom X Y).X q →ₗ[k] (hom X Z).X n
  id (X : C) : (hom X X).X 0
  leibniz {X Y Z : C} (p q n p' q' n' : ℤ) (h : p + q = n) (hp : p' + 1 = p) (hq : q' + 1 = q)
      (hn : n' + 1 = n) (g : (hom Y Z).X p) (f : (hom X Y).X q) :
    ((hom X Z).d n n').hom (comp p q n h g f) =
      comp p' q n' (by omega) (((hom Y Z).d p p').hom g) f +
        p.negOnePow • comp p q' n' (by omega) g (((hom X Y).d q q').hom f)
  id_comp {X Y : C} (q : ℤ) (f : (hom X Y).X q) : comp 0 q q (zero_add q) (id Y) f = f
  comp_id {X Y : C} (p : ℤ) (g : (hom X Y).X p) : comp p 0 p (add_zero p) g (id X) = g
  assoc {W X Y Z : C} (p q r pq qr n : ℤ) (h₁ : p + q = pq) (h₂ : pq + r = n)
      (h₃ : q + r = qr) (h₄ : p + qr = n) (h : (hom Y Z).X p) (g : (hom X Y).X q)
      (f : (hom W X).X r) :
    comp pq r n h₂ (comp p q pq h₁ h g) f = comp p qr n h₄ h (comp q r qr h₃ g f)

variable (k : Type w) [CommRing k]

structure EnrichedDGFunctor (C : Type u₁) (D : Type u₂) [EnrichedDGCategory.{v} k C]
    [EnrichedDGCategory.{v} k D] where
  obj : C → D
  map (X Y : C) :
    EnrichedDGCategory.hom (k := k) X Y ⟶ EnrichedDGCategory.hom (k := k) (obj X) (obj Y)
  map_id (X : C) :
    ((map X X).f 0).hom (EnrichedDGCategory.id (k := k) X) = EnrichedDGCategory.id (k := k) (obj X)
  map_comp {X Y Z : C} (p q n : ℤ) (h : p + q = n)
      (g : (EnrichedDGCategory.hom (k := k) Y Z).X p)
      (f : (EnrichedDGCategory.hom (k := k) X Y).X q) :
    ((map X Z).f n).hom (EnrichedDGCategory.comp p q n h g f) =
      EnrichedDGCategory.comp p q n h (((map Y Z).f p).hom g) (((map X Y).f q).hom f)

namespace EnrichedDGFunctor

variable {k} (C : Type u) [EnrichedDGCategory.{v} k C]

def id : EnrichedDGFunctor k C C where
  obj X := X
  map _ _ := 𝟙 _
  map_id _ := rfl
  map_comp _ _ _ _ _ _ := rfl

variable {C} {D : Type u₁} {E : Type u₂} [EnrichedDGCategory.{v} k D]
  [EnrichedDGCategory.{v} k E]

def comp (F : EnrichedDGFunctor k C D) (G : EnrichedDGFunctor k D E) :
    EnrichedDGFunctor k C E where
  obj X := G.obj (F.obj X)
  map X Y := F.map X Y ≫ G.map _ _
  map_id X := by
    simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply, F.map_id,
      G.map_id]
  map_comp p q n h g f := by
    simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply, F.map_comp,
      G.map_comp]

end EnrichedDGFunctor

structure DGCat where
  α : Type u
  [str : EnrichedDGCategory.{u} k α]

attribute [instance] DGCat.str

instance DGCat.category : Category (DGCat.{u} k) where
  Hom C D := EnrichedDGFunctor k C.α D.α
  id C := EnrichedDGFunctor.id C.α
  comp F G := F.comp G
  id_comp F := by
    cases F; simp only [EnrichedDGFunctor.comp, EnrichedDGFunctor.id, Category.id_comp]
  comp_id F := by
    cases F; simp only [EnrichedDGFunctor.comp, EnrichedDGFunctor.id, Category.comp_id]
  assoc F G H := by simp only [EnrichedDGFunctor.comp, Category.assoc]

namespace EnrichedDGCategory

variable (C : Type u) [EnrichedDGCategory.{v} k C]

/-- The objects of a differential graded category `C`, as a type of their own, to carry the
category whose morphisms are the cycles of degree `0`. -/
def ZeroCycles (_k : Type w) (C : Type u) : Type u :=
  C

/-- The object of `ZeroCycles k C` given by an object of `C`. -/
abbrev ZeroCycles.mk {k : Type w} {C : Type u} (X : C) : ZeroCycles k C :=
  X

/-- The object of `C` under an object of `ZeroCycles k C`. -/
abbrev ZeroCycles.as {k : Type w} {C : Type u} (X : ZeroCycles k C) : C :=
  X

instance ZeroCycles.category : Category (ZeroCycles k C) where
  Hom X Y := LinearMap.ker ((hom (k := k) X.as Y.as).d 0 (-1)).hom
  id X := ⟨EnrichedDGCategory.id (k := k) X.as, by
    have h := leibniz (k := k) (X := X.as) (Y := X.as) (Z := X.as) 0 0 0 (-1) (-1) (-1) rfl
      (by norm_num) (by norm_num) (by norm_num) (EnrichedDGCategory.id (k := k) X.as)
      (EnrichedDGCategory.id (k := k) X.as)
    simp only [EnrichedDGCategory.id_comp, EnrichedDGCategory.comp_id, Int.negOnePow_zero,
      one_smul] at h
    exact LinearMap.mem_ker.2 (add_left_cancel (h.symm.trans (add_zero _).symm))⟩
  comp f g := ⟨EnrichedDGCategory.comp (k := k) 0 0 0 rfl g.1 f.1, by
    rw [LinearMap.mem_ker, leibniz (k := k) 0 0 0 (-1) (-1) (-1) rfl (by norm_num) (by norm_num)
      (by norm_num)]
    simp only [LinearMap.mem_ker.1 g.2, LinearMap.mem_ker.1 f.2, map_zero, LinearMap.zero_apply,
      smul_zero, add_zero]⟩
  id_comp f := Subtype.ext (EnrichedDGCategory.comp_id (k := k) 0 f.1)
  comp_id f := Subtype.ext (EnrichedDGCategory.id_comp (k := k) 0 f.1)
  assoc f g h := Subtype.ext
    (EnrichedDGCategory.assoc (k := k) 0 0 0 0 0 0 rfl rfl rfl rfl h.1 g.1 f.1).symm

/-- The underlying ordinary category `C₀` of a differential graded category `C` over a commutative
ring `k`: its objects are those of `C`, its morphisms from `X` to `Y` are the cycles of degree `0`
in the complex `Hom_C (X, Y)`, and they compose as in `C`, with the same identities.

See more: standard textbooks -/
def zeroCycleCategory : Cat.{v, u} :=
  Cat.of (ZeroCycles k C)

def homotopyRel : HomRel (ZeroCycles k C) := fun X Y f g ↦
  ∃ z : (hom (k := k) X.as Y.as).X 1,
    ((hom (k := k) X.as Y.as).d 1 0).hom z = Subtype.val f - Subtype.val g

abbrev HomotopyCategory : Type u := CategoryTheory.Quotient (homotopyRel k C)

end EnrichedDGCategory

end CategoryTheory

namespace ChainComplex

variable (V : Type u) [Category.{v} V] [Abelian V]

noncomputable def truncGEZero : ChainComplex V ℤ ⥤ ChainComplex V ℕ :=
  (cochainComplexEquivalence V).functor ⋙ (ComplexShape.embeddingUpIntLE 0).truncLE'Functor V

noncomputable def dkNerve : ChainComplex AddCommGrpCat.{v} ℤ ⥤ SSet.{v} :=
  truncGEZero AddCommGrpCat.{v} ⋙ Idempotents.DoldKan.Γ ⋙
    (SimplicialObject.whiskering AddCommGrpCat.{v} (Type v)).obj (forget AddCommGrpCat.{v})

end ChainComplex

namespace ChainComplex

variable {A : Type u} [Category.{v} A] [Preadditive A] [HasZeroObject A]

noncomputable def homComplexNat (M N : ChainComplex A ℕ) : ChainComplex AddCommGrpCat.{v} ℤ :=
  homComplex
    ((cochainComplexEquivalence A).inverse.obj (M.extend (ComplexShape.embeddingUpIntLE 0)))
    ((cochainComplexEquivalence A).inverse.obj (N.extend (ComplexShape.embeddingUpIntLE 0)))

end ChainComplex
