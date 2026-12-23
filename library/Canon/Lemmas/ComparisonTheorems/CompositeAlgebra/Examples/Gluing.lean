/-
Finite ordinals glued end to end.
-/
import Canon.Lemmas.ComparisonTheorems.CompositeAlgebra.Examples.ActiveCones

/-!
# Gluing finite ordinals end to end

The ordinals `[m]` and `[k]`, glued along the end of the first and the start of the second, give `[m
+ k]`.  This is a functor of pairs of active morphisms, and the inclusions of the initial interval
`[m]` and of the final interval `[k]` are natural.

## Main definitions

* `ComparisonTheorems.CompositeAlgebra.glue`: the functor, on the opposite categories.
* `ComparisonTheorems.CompositeAlgebra.glueFront`, `ComparisonTheorems.CompositeAlgebra.glueBack`: the
  inclusions.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat

namespace ComparisonTheorems.CompositeAlgebra

/-- Two monotone maps side by side, on glued ordinals. -/
def glueMap {m' k' m k : ℕ} (f : Fin (m' + 1) →o Fin (m + 1)) (g : Fin (k' + 1) →o Fin (k + 1)) :
    Fin (m' + k' + 1) →o Fin (m + k + 1) where
  toFun i := ⟨f ⟨min i m', by omega⟩ + g ⟨i - m', by omega⟩, by omega⟩
  monotone' i j h := by
    have h' : (i : ℕ) ≤ j := h
    exact Nat.add_le_add (f.monotone (Fin.mk_le_mk.2 (by omega)))
      (g.monotone (Fin.mk_le_mk.2 (by omega)))

/-- The inclusion of the first of two glued ordinals. -/
def frontMap (m k : ℕ) : Fin (m + 1) →o Fin (m + k + 1) where
  toFun i := ⟨i, by omega⟩
  monotone' _ _ h := h

/-- The inclusion of the second of two glued ordinals. -/
def backMap (m k : ℕ) : Fin (k + 1) →o Fin (m + k + 1) where
  toFun i := ⟨m + i, by omega⟩
  monotone' _ _ h := Nat.add_le_add_left h m

section

variable {m' k' m k : ℕ} {f : Fin (m' + 1) →o Fin (m + 1)} {g : Fin (k' + 1) →o Fin (k + 1)}

/-- On the first ordinal glued maps are the first map. -/
theorem glueMap_front (hg : g 0 = 0) (i : Fin (m' + 1)) :
    glueMap f g (frontMap m' k' i) = frontMap m k (f i) := by
  refine Fin.ext ?_
  have h₁ : (⟨min (i : ℕ) m', by omega⟩ : Fin (m' + 1)) = i := Fin.ext (by simp; omega)
  have h₂ : (⟨(i : ℕ) - m', by omega⟩ : Fin (k' + 1)) = 0 := Fin.ext (by simp; omega)
  change (f ⟨min (i : ℕ) m', _⟩ : ℕ) + g ⟨(i : ℕ) - m', _⟩ = f i
  rw [h₁, h₂, hg]
  rfl

/-- On the second ordinal glued maps are the second map. -/
theorem glueMap_back (hf : f (Fin.last m') = Fin.last m) (i : Fin (k' + 1)) :
    glueMap f g (backMap m' k' i) = backMap m k (g i) := by
  refine Fin.ext ?_
  have h₁ : (⟨min (m' + i : ℕ) m', by omega⟩ : Fin (m' + 1)) = Fin.last m' := Fin.ext (by simp)
  have h₂ : (⟨(m' + i : ℕ) - m', by omega⟩ : Fin (k' + 1)) = i := Fin.ext (by simp)
  change (f ⟨min (m' + i : ℕ) m', _⟩ : ℕ) + g ⟨(m' + i : ℕ) - m', _⟩ = m + g i
  rw [h₁, h₂, hf]
  rfl

/-- Every element of two glued ordinals lies in one of them. -/
theorem glue_cases (i : Fin (m + k + 1)) :
    (∃ j, frontMap m k j = i) ∨ ∃ j, backMap m k j = i := by
  rcases le_total (i : ℕ) m with h | h
  · exact Or.inl ⟨⟨i, by omega⟩, rfl⟩
  · exact Or.inr ⟨⟨i - m, by omega⟩, Fin.ext (Nat.add_sub_cancel' h)⟩

end

variable {n : ℕ}

variable (n) in
/-- Gluing ordinals end to end in each coordinate, as a functor of pairs of active morphisms. -/
def glue : WideSubcategory (active.{u} n) × WideSubcategory (active.{u} n) ⥤ (DeltaN.{u} n)ᵒᵖ where
  obj X := op (DeltaN.of fun k =>
    ⦋(X.1.obj.unop.shape k).len + (X.2.obj.unop.shape k).len⦌)
  map f := Quiver.Hom.op fun k => SimplexCategory.Hom.mk
    (glueMap (f.1.hom.unop k).toOrderHom (f.2.hom.unop k).toOrderHom)
  map_id X := by
    refine Quiver.Hom.unop_inj (funext fun k => SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
      (funext fun i => ?_)))
    rcases glue_cases i with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · exact glueMap_front rfl j
    · exact glueMap_back rfl j
  map_comp {X Y Z} f g := by
    refine Quiver.Hom.unop_inj (funext fun k => SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
      (funext fun i => ?_)))
    rcases glue_cases i with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · refine (glueMap_front ?_ j).trans ?_
      · exact ((f ≫ g).2.property k).1
      · exact ((congrArg (glueMap _ _) (glueMap_front (g.2.property k).1 j)).trans
          (glueMap_front (f.2.property k).1 _)).symm
    · refine (glueMap_back ?_ j).trans ?_
      · exact ((f ≫ g).1.property k).2
      · exact ((congrArg (glueMap _ _) (glueMap_back (g.1.property k).2 j)).trans
          (glueMap_back (f.1.property k).2 _)).symm

/-- Glued active morphisms are active. -/
theorem active_glue_map {X Y : WideSubcategory (active.{u} n) × WideSubcategory (active.{u} n)}
    (f : X ⟶ Y) : active n ((glue n).map f) := fun k =>
  ⟨(glueMap_front (f.2.property k).1 0).trans (congrArg (frontMap _ _) (f.1.property k).1),
    (glueMap_back (f.1.property k).2 (Fin.last _)).trans
      (congrArg (backMap _ _) (f.2.property k).2)⟩

variable (n) in
/-- The inclusion of the first of two glued ordinals is natural. -/
def glueFront : glue.{u} n ⟶ CategoryTheory.Prod.fst _ _ ⋙ wideSubcategoryInclusion _ where
  app X := Quiver.Hom.op fun k => SimplexCategory.Hom.mk
    (frontMap (X.1.obj.unop.shape k).len (X.2.obj.unop.shape k).len)
  naturality _ _ f := Quiver.Hom.unop_inj (funext fun k => SimplexCategory.Hom.ext _ _
    (OrderHom.ext _ _ (funext fun i => glueMap_front (f.2.property k).1 i)))

variable (n) in
/-- The inclusion of the second of two glued ordinals is natural. -/
def glueBack : glue.{u} n ⟶ CategoryTheory.Prod.snd _ _ ⋙ wideSubcategoryInclusion _ where
  app X := Quiver.Hom.op fun k => SimplexCategory.Hom.mk
    (backMap (X.1.obj.unop.shape k).len (X.2.obj.unop.shape k).len)
  naturality _ _ f := Quiver.Hom.unop_inj (funext fun k => SimplexCategory.Hom.ext _ _
    (OrderHom.ext _ _ (funext fun i => glueMap_back (f.1.property k).2 i)))

end ComparisonTheorems.CompositeAlgebra
