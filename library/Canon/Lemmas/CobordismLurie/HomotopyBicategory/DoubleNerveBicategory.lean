import Canon.CobordismLurie.HomotopyBicategory
import Canon.Lemmas.CobordismLurie.HomotopyBicategory.DoubleNerve
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic

/-!
# The homotopy 2-category of the double nerve of a preordered monoid

Its 1-morphisms are the elements, composed by the product, and there is a 2-morphism from one
element to another, then exactly one, when the first is below the second.

## Main results

* `CobordismLurie.nerveElement_comp`, `nerveElement_id`: composition and identities.
* `CobordismLurie.nonempty_adjunction_iff`: the adjunctions.
-/

universe u

namespace CobordismLurie

open CategoryTheory HigherCat NUpleSimplicialSpace

section Cells

variable {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 2)} {hX : IsNFoldSegal X}
  {a b : HomotopyBicategory X hX} {f g : a ⟶ b}

/-- Every 2-morphism of the homotopy 2-category is the class of an arrow of the space of arrows
from the source object to the target object. -/
theorem nonempty_cell_of_hom (φ : f ⟶ g) :
    Nonempty ((X.homSpace a.obj b.obj).homSpace (HomotopyBicategory.Hom.arrow f)
      (HomotopyBicategory.Hom.arrow g)).Obj := by
  obtain ⟨x, -⟩ := SSet.π₀.mk_surjective φ
  exact ⟨x⟩

/-- An arrow of a space of arrows gives a 2-morphism of the homotopy 2-category. -/
theorem nonempty_hom_of_cell (x : ((X.homSpace a.obj b.obj).homSpace
    (HomotopyBicategory.Hom.arrow f) (HomotopyBicategory.Hom.arrow g)).Obj) :
    Nonempty (f ⟶ g) :=
  ⟨SSet.π₀.mk x⟩

/-- When there is at most one arrow of a space of arrows, there is at most one 2-morphism. -/
theorem subsingleton_hom_of_cell (h : Subsingleton ((X.homSpace a.obj b.obj).homSpace
    (HomotopyBicategory.Hom.arrow f) (HomotopyBicategory.Hom.arrow g)).Obj) :
    Subsingleton (f ⟶ g) :=
  ⟨fun x y => by
    obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective x
    obtain ⟨y, rfl⟩ := SSet.π₀.mk_surjective y
    exact congrArg SSet.π₀.mk (h.elim x y)⟩

/-- The functor of an edge applies the simplicial operator to objects. -/
theorem obj_pr {s t : LabelledSimplex X.Obj} (e : s ⟶ t)
    (w : level (simplexDiagram hX).toFunctor t) :
    FirstHoCat.obj ((pr (simplexDiagram hX).toFunctor e).obj w) = objMap (simplexMap X e) w.obj :=
  rfl

end Cells

section MonoidNerve

variable {M : Type u} [Monoid M] [Preorder M]

/-- The element of a 1-morphism is the entry of its chain of length one. -/
theorem nerveElement_arrow {hX : IsNFoldSegal (doubleNerveSpace M)}
    {a b : HomotopyBicategory (doubleNerveSpace M) hX} (f : HomotopyBicategory.Hom a b) :
    nerveElement (HomotopyBicategory.Hom.arrow f) = nerveEntry (FirstHoCat.obj f) 0 1 := rfl

/-- An edge of an object of the diagram has the entry between its end points as element. -/
theorem nerveElement_arrow_pr {hX : IsNFoldSegal (doubleNerveSpace M)}
    {x y : HomotopyBicategory (doubleNerveSpace M) hX}
    {t : LabelledSimplex (doubleNerveSpace M).Obj} (d : LabelledSimplex.pair x.obj y.obj ⟶ t)
    (w : level (simplexDiagram hX).toFunctor t) :
    nerveElement (HomotopyBicategory.Hom.arrow (a := x) (b := y)
      ((pr (simplexDiagram hX).toFunctor d).obj w)) =
      nerveEntry w.obj (LabelledSimplex.pos d 0) (LabelledSimplex.pos d 1) :=
  (nerveElement_arrow _).trans ((congrArg (fun z => nerveEntry z 0 1) (obj_pr d w)).trans
    (nerveEntry_simplexMap d w.obj 0 1))

section Adjoints

variable {hX : IsNFoldSegal (doubleNerveSpace M)}
  {a b c : HomotopyBicategory (doubleNerveSpace M) hX}

/-- A 2-morphism of the homotopy 2-category of the double nerve gives an inequality. -/
theorem nerveElement_le_of_hom {f g : a ⟶ b} (φ : f ⟶ g) :
    nerveElement (HomotopyBicategory.Hom.arrow f) ≤
      nerveElement (HomotopyBicategory.Hom.arrow g) :=
  (nonempty_cell_of_hom φ).elim fun x => nerveElement_le_of_homSpace x

/-- An inequality of elements gives a 2-morphism of the homotopy 2-category. -/
theorem nonempty_hom_of_nerveElement_le {f g : a ⟶ b}
    (h : nerveElement (HomotopyBicategory.Hom.arrow f) ≤
      nerveElement (HomotopyBicategory.Hom.arrow g)) : Nonempty (f ⟶ g) :=
  (nonempty_homSpace_of_nerveElement_le h).elim fun x => nonempty_hom_of_cell x

/-- Parallel 2-morphisms of the double nerve are equal. -/
theorem subsingleton_hom_doubleNerveSpace (f g : a ⟶ b) : Subsingleton (f ⟶ g) :=
  subsingleton_hom_of_cell (subsingleton_homSpace_homSpace_doubleNerveSpace _ _)

/-- For an antisymmetric order the element of a composite is the product of the elements. -/
theorem nerveElement_comp (hanti : ∀ x y : M, x ≤ y → y ≤ x → x = y) (f : a ⟶ b) (g : b ⟶ c) :
    nerveElement (HomotopyBicategory.Hom.arrow (f ≫ g)) =
      nerveElement (HomotopyBicategory.Hom.arrow f) *
        nerveElement (HomotopyBicategory.Hom.arrow g) := by
  have := (isSegalDiagram_simplexDiagram hX).isEquivalence_pairFunctor a.obj b.obj c.obj
  let E :=
    (IsSegalDiagram.pairFunctor (simplexDiagram hX).toFunctor a.obj b.obj c.obj).asEquivalence
  let t := E.inverse.obj (f, g)
  let e := E.counitIso.app (f, g)
  have hf := (nerveElement_arrow_pr (edge₀₁ a.obj b.obj c.obj) t).symm.trans
    (hanti _ (nerveElement (HomotopyBicategory.Hom.arrow f))
      (nerveElement_le_of_hom e.hom.1) (nerveElement_le_of_hom e.inv.1))
  have hg := (nerveElement_arrow_pr (edge₁₂ a.obj b.obj c.obj) t).symm.trans
    (hanti _ (nerveElement (HomotopyBicategory.Hom.arrow g))
      (nerveElement_le_of_hom e.hom.2) (nerveElement_le_of_hom e.inv.2))
  rw [← hf, ← hg]
  refine (nerveElement_arrow_pr (edge₀₂ a.obj b.obj c.obj) t).trans ?_
  exact (MonoidChain.apply_mul_apply _ (Fin.zero_le 1) (Fin.le_last _)).symm

/-- The element of an identity is the unit. -/
theorem nerveElement_id (a : HomotopyBicategory (doubleNerveSpace M) hX) :
    nerveElement (HomotopyBicategory.Hom.arrow (𝟙 a)) = 1 := by
  rw [HomotopyBicategory.arrow_id]
  exact nerveElement_idHom a.obj

/-- Adjunctions in the double nerve are the pairs `1 ≤ x * y`, `y * x ≤ 1`. -/
theorem nonempty_adjunction_iff (hanti : ∀ x y : M, x ≤ y → y ≤ x → x = y) (l : a ⟶ b)
    (r : b ⟶ a) : Nonempty (Bicategory.Adjunction l r) ↔
      1 ≤ nerveElement (HomotopyBicategory.Hom.arrow l) *
          nerveElement (HomotopyBicategory.Hom.arrow r) ∧
        nerveElement (HomotopyBicategory.Hom.arrow r) *
          nerveElement (HomotopyBicategory.Hom.arrow l) ≤ 1 := by
  constructor
  · rintro ⟨A⟩
    have h₁ := nerveElement_le_of_hom A.unit
    have h₂ := nerveElement_le_of_hom A.counit
    rw [nerveElement_id, nerveElement_comp hanti] at h₁ h₂
    exact ⟨h₁, h₂⟩
  · rintro ⟨h₁, h₂⟩
    rw [← nerveElement_comp hanti, ← nerveElement_id a] at h₁
    rw [← nerveElement_comp hanti, ← nerveElement_id b] at h₂
    obtain ⟨η⟩ := nonempty_hom_of_nerveElement_le h₁
    obtain ⟨ε⟩ := nonempty_hom_of_nerveElement_le h₂
    exact ⟨{ unit := η
             counit := ε
             left_triangle := (subsingleton_hom_doubleNerveSpace _ _).elim _ _
             right_triangle := (subsingleton_hom_doubleNerveSpace _ _).elim _ _ }⟩

end Adjoints

end MonoidNerve

end CobordismLurie
