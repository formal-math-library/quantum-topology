import Canon.Bridge.Proofs.InfinityCat.PresentableTensor.MemberSimplices
import Canon.Lemmas.InfinityCat.CoherentNerveMap
import Canon.Lemmas.InfinityCat.CoherentSubcategory

/-!
# The operations in which one presentable quasicategory is fixed

For a presentable quasicategory `V` the pairs `(A, V)` and the one-member families form a
simplicial subcategory of the families of presentable quasicategories: between pairs it has the
simplices that are constant at the identity of `V` in the second member, from a pair to a
one-member family the operations of two variables, and none from a one-member family to a pair.
Its coherent nerve lies over the interval and is a correspondence that records the tensor product
with `V` (compare Lurie, *Higher topos theory*, Section 5.2.1).

## Main definitions

* `FieldTheoryResults.SurfaceTFT.PairCategory.subcategory V`: the simplicial subcategory.
-/

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SimplicialCategory Simplicial
  Opposite SSet InfinityCat InfinityCat.PresentableFamily

noncomputable section

namespace FieldTheoryResults.SurfaceTFT.PairCategory

variable (V : PresentableObj.{w, u})

/-- The pair of a variable presentable quasicategory and the fixed one. -/
abbrev pair (A : PresentableObj.{w, u}) : PresentableFamily.subcategory.{w, u}.Obj :=
  ofFn ![A, V]

/-- The morphism from a pair to the fixed member. -/
def tail (A : PresentableObj.{w, u}) : pair V A ⟶ single V :=
  memberHom (pair V A) (1 : Fin 2)

/-- The family of an object: a pair on the left, one member on the right. -/
def familyOf : PresentableObj.{w, u} ⊕ PresentableObj.{w, u} →
    PresentableFamily.subcategory.{w, u}.Obj :=
  Sum.elim (pair V) single

/-- The simplices that are members of the subcategory. -/
def IsMember (x y : PresentableObj.{w, u} ⊕ PresentableObj.{w, u}) (d : SimplexCategoryᵒᵖ)
    (v : (sHom (familyOf V x) (familyOf V y)).obj d) : Prop :=
  match x, y, d, v with
  | .inl A, .inl A', d, v => v.1.1 (0 : Fin 2) = some (0 : Fin 2) ∧
      CoherentNerve.sComp v (CoherentNerve.constSimplex (tail V A') d) =
        CoherentNerve.constSimplex (tail V A) d
  | .inl _, .inr _, _, v => ∀ i : Fin 2, v.1.1 i = some (0 : Fin 1)
  | .inr _, .inl _, _, _ => False
  | .inr _, .inr _, _, v => v.1.1 (0 : Fin 1) = some (0 : Fin 1)

/-- The members of a mapping object form a subcomplex. -/
def hom (x y : PresentableObj.{w, u} ⊕ PresentableObj.{w, u}) :
    (sHom (familyOf V x) (familyOf V y)).Subcomplex where
  obj d := {v | IsMember V x y d v}
  map := by
    intro d d' θ v hv
    rcases x with A | A <;> rcases y with A' | A'
    · refine ⟨hv.1, ?_⟩
      exact (congrArg (CoherentNerve.sComp _)
          (CoherentNerve.map_constSimplex (tail V A') θ)).symm.trans
        ((CoherentNerve.sComp_map θ v _).symm.trans
          ((congrArg ((sHom (pair V A) (single V)).map θ) hv.2).trans
            (CoherentNerve.map_constSimplex (tail V A) θ)))
    · exact hv
    · exact hv
    · exact hv

/-- The identities are members. -/
theorem isMember_id : ∀ x : PresentableObj.{w, u} ⊕ PresentableObj.{w, u},
    IsMember V x x (op ⦋0⦌) (homEquiv' (familyOf V x) (familyOf V x) (𝟙 _)) := by
  rintro (A | A)
  · refine ⟨rfl, ?_⟩
    rw [← CoherentNerve.constSimplex_zero]
    exact (CoherentNerve.sComp_constSimplex _ _ _).trans
      (congrArg (CoherentNerve.constSimplex · _) (Category.id_comp _))
  · rfl

/-- Composites of members are members. -/
theorem isMember_comp : ∀ {x y z : PresentableObj.{w, u} ⊕ PresentableObj.{w, u}}
    {d : SimplexCategoryᵒᵖ} {a : (sHom (familyOf V x) (familyOf V y)).obj d}
    {b : (sHom (familyOf V y) (familyOf V z)).obj d},
    IsMember V x y d a → IsMember V y z d b →
      IsMember V x z d (CoherentNerve.sComp a b) := by
  intro x y z d a b ha hb
  rcases x with A | A <;> rcases y with B | B <;> rcases z with C | C
  · refine ⟨(congrArg (Option.bind · b.1.1) ha.1).trans hb.1, ?_⟩
    exact (CoherentNerve.sComp_assoc a b _).trans
      ((congrArg (CoherentNerve.sComp a) hb.2).trans ha.2)
  · intro i
    have htail : a.1.1 (1 : Fin 2) = some (1 : Fin 2) := by
      refine (bind_keepIndex_eq_some_iff (a.1.1 (1 : Fin 2)) (1 : Fin 2) (0 : Fin 1)).1 ?_
      exact congrFun (congrArg (fun t => t.1.1) ha.2) (1 : Fin 2)
    fin_cases i
    · exact (congrArg (Option.bind · b.1.1) ha.1).trans (hb 0)
    · exact (congrArg (Option.bind · b.1.1) htail).trans (hb 1)
  · exact hb.elim
  · exact fun i => (congrArg (Option.bind · b.1.1) (ha i)).trans hb
  · exact ha.elim
  · exact ha.elim
  · exact hb.elim
  · exact (congrArg (Option.bind · b.1.1) ha).trans hb

/-- The simplicial subcategory of pairs with the fixed member and of one-member families. -/
def subcategory : SimplicialSubcategory PresentableFamily.subcategory.{w, u}.Obj
    (PresentableObj.{w, u} ⊕ PresentableObj.{w, u}) where
  obj := familyOf V
  hom := hom V
  id_mem := isMember_id V
  comp_mem ha hb := isMember_comp V ha hb

end FieldTheoryResults.SurfaceTFT.PairCategory
