import Canon.CobordismLurie.HomotopyBicategory.Diagram.Bicategory
import Canon.CobordismLurie.AdjointCells
import Canon.HigherCat.NFold
import Mathlib.CategoryTheory.Bicategory.Basic

/-!
# The homotopy 2-category of an n-fold Segal space

For an n-fold Segal space `X` with `n ≥ 2` the homotopy 2-category `h₂ X` is a bicategory. Its
objects are those of `X`, its 1-morphisms from `a` to `b` are the objects of the mapping object
`X(a, b)`, and its 2-morphisms are the path components of the spaces of 1-morphisms of `X(a, b)`
between two such objects.

## Main definitions and results

* `CobordismLurie.HomotopyBicategory X hX`: the homotopy 2-category, with its `Bicategory`
  instance.
* `CobordismLurie.HomotopyBicategory.edge f`: the 1-morphism of `X` underlying a 1-morphism of
  `h₂ X`.
* `CobordismLurie.HomotopyBicategory.arrow_id`: the identities are the identity arrows.
-/

universe u

open CategoryTheory CategoryTheory.Prod Simplicial Opposite HigherCat MonoidalCategory
  CartesianMonoidalCategory

namespace CobordismLurie

/-- A complete n-fold Segal space is an n-fold Segal space. -/
theorem isNFoldSegal_of_complete {N : ℕ} {X : NUpleSimplicialSpace.{u} N}
    (hX : IsCompleteNFoldSegal X) : IsNFoldSegal X :=
  hX.1

variable {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 2)}

/-- The homotopy 2-category `h₂ X` of an n-fold Segal space `X`, `n ≥ 2`. Its objects are the
objects of `X`. Its 1-morphisms from `a` to `b` are the objects of the (n-1)-fold Segal space
`X(a, b)`, the homotopy fibre over `(a, b)` of the first direction of `X`. Its 2-morphisms from
`f` to `g` are the path components of the homotopy fibre over `(f, g)` of the space of
1-morphisms of `X(a, b)`, composed vertically by the composition witnesses there. Horizontal
composition is the inverse of the Segal equivalence of the composition witnesses over three
objects followed by their composite; the associator compares the two readings of a 3-simplex and
the unitors are read off the degeneracies. The bicategory is the instance
`CobordismLurie.HomotopyBicategory.bicategory`.

See more: lurie-classification-tft-cobordism-hypothesis p.41
See more: calaque-scheimbauer-infinity-n-cobordisms p.14
Convention: 2-morphisms are path components, which in a complete n-fold Segal space are the isomorphism classes of the source; stated for every n-fold Segal space, complete or not; one quasi-inverse of each Segal equivalence is chosen, others give isomorphic composites. -/
structure HomotopyBicategory (X : NUpleSimplicialSpace.{u} (n + 2)) (hX : IsNFoldSegal X) :
    Type u where
  /-- The object of `X`. -/
  obj : X.Obj

namespace HomotopyBicategory

variable {hX : IsNFoldSegal X}

/-- The 1-morphisms from `a` to `b`: the category of the objects of the mapping object `X(a, b)`
and the path components of its spaces of 1-morphisms. It is the value of the diagram of homotopy
categories at the 1-simplex from `a` to `b`, whose space of simplices is `X.homSpace a b`. -/
abbrev Hom (a b : HomotopyBicategory X hX) : Type u :=
  level (simplexDiagram hX).toFunctor (LabelledSimplex.pair a.obj b.obj)

/-- A 1-morphism as an object of the mapping object `X(a, b)`. -/
noncomputable def Hom.arrow {a b : HomotopyBicategory X hX} (f : Hom a b) :
    (X.homSpace a.obj b.obj).Obj :=
  FirstHoCat.obj f

/-- The 1-morphism given by an object of the mapping object `X(a, b)`. -/
noncomputable def homMk {a b : HomotopyBicategory X hX} (f : (X.homSpace a.obj b.obj).Obj) :
    Hom a b :=
  (⟨f⟩ : FirstHoCat (simplexSpace X ![a.obj, b.obj]) (isSegalSpace_simplexSpace hX _))

variable {a b : HomotopyBicategory X hX}

/-- The homotopy 2-category of an n-fold Segal space is a bicategory: composition of 1-morphisms
is the chosen quasi-inverse of the Segal equivalence followed by the composite of a composition
witness, the identity of an object is its degenerate arrow, the associator comes from the
3-simplices over four objects and the unitors from the degeneracies.

See more: lurie-classification-tft-cobordism-hypothesis p.41
See more: calaque-scheimbauer-infinity-n-cobordisms p.14
Convention: for every n-fold Segal space, complete or not, 2-morphisms are path components; `f ≫ g` is `f` followed by `g`, the source's `g ∘ f`; one quasi-inverse of each Segal equivalence is chosen, others give isomorphic composites. -/
noncomputable instance bicategory : Bicategory.{u, u} (HomotopyBicategory X hX) :=
  let hP := isSegalDiagram_simplexDiagram hX
  let base := basePoint hX
  let B := IsSegalDiagram.bicategory hX
  { Hom := Hom
    id := fun a => IsSegalDiagram.unitObj base a.obj
    comp := fun {a b c} f g => (hP.compFunctor a.obj b.obj c.obj).obj (f, g)
    homCategory := fun _ _ => inferInstanceAs (Category (level (simplexDiagram hX).toFunctor _))
    whiskerLeft := fun {a b c} f _ _ ψ => (hP.compFunctor a.obj b.obj c.obj).map (𝟙 f ×ₘ ψ)
    whiskerRight := fun {a b c} _ _ φ g => (hP.compFunctor a.obj b.obj c.obj).map (φ ×ₘ 𝟙 g)
    associator := fun f g k => hP.assocIso f g k
    leftUnitor := fun f => hP.leftIso base f
    rightUnitor := fun f => hP.rightIso base f
    whiskerLeft_id := fun f g => B.whiskerLeft_id f g
    whiskerLeft_comp := fun f _ _ _ ψ ψ' => B.whiskerLeft_comp f ψ ψ'
    id_whiskerLeft := fun ψ => B.id_whiskerLeft ψ
    comp_whiskerLeft := fun f g _ _ χ => B.comp_whiskerLeft f g χ
    id_whiskerRight := fun f g => B.id_whiskerRight f g
    comp_whiskerRight := fun φ φ' g => B.comp_whiskerRight φ φ' g
    whiskerRight_id := fun φ => B.whiskerRight_id φ
    whiskerRight_comp := fun φ g k => B.whiskerRight_comp φ g k
    whisker_assoc := fun f _ _ ψ k => B.whisker_assoc f ψ k
    whisker_exchange := fun φ ψ => B.whisker_exchange φ ψ
    pentagon := fun f g k l => B.pentagon f g k l
    triangle := fun f g => B.triangle f g }

/-- The identity 1-morphism is the identity arrow of the mapping object. -/
theorem arrow_id (a : HomotopyBicategory X hX) : Hom.arrow (𝟙 a) = X.idHom a.obj := by
  obtain ⟨h, hh⟩ := obj_basePoint hX a.obj
  show ((simplexMap X (LabelledSimplex.degen a.obj)).app (op (zeroIndex (n + 1)))).app (op ⦋0⦌)
    (FirstHoCat.obj (basePoint hX a.obj)) = SSet.yonedaEquiv (hoPullback.lift _)
  rw [hh]
  refine (SSet.yonedaEquiv_comp (hoPullback.lift _) _).symm.trans ?_
  congr 1
  dsimp only [simplexMap, hoPullbackFunctor.map]
  erw [hoPullback.lift_map]
  apply hoPullback.lift_congr
  · rw [show (LabelledSimplex.degen a.obj).1 = SimplexCategory.σ 0 from Subsingleton.elim _ _]
    rfl
  · exact Category.comp_id _

/-- The index of the 1-morphisms in the bisimplicial space of 1- and 2-morphisms is the index of
the arrows of the first direction. -/
theorem cellIndexFunctor_one_obj (m : ℕ) :
    (cellIndexFunctor 1 (m + 2)).obj (⦋1⦌, ⦋0⦌) =
      (consFunctor (m + 1)).obj (⦋1⦌, zeroIndex (m + 1)) := by
  funext i
  refine Fin.cases rfl (fun j => ?_) i
  refine Fin.cases rfl (fun k => ?_) j
  simp [cellIndexFunctor, consFunctor]

/-- The 1-morphism of `X` underlying a 1-morphism `f` of `h₂ X` from `a` to `b`. As an object of
the homotopy fibre `X(a, b)`, `f` is a point of the space of arrows of the first direction with a
path from its source to `a` and a path from its target to `b`; this is the point, read in the
space of 1-morphisms of the bisimplicial space of 1- and 2-morphisms of `X`.

See more: lurie-classification-tft-cobordism-hypothesis p.41
Convention: the 1-morphisms of `h₂ X` carry paths from their end points to the two objects; forgetting the paths gives the 1-morphism of `X`. -/
noncomputable def edge {a b : HomotopyBicategory X hX} (f : a ⟶ b) : OneMorphism X :=
  (X.map (eqToHom (cellIndexFunctor_one_obj n)).op).app (op ⦋0⦌)
    ((hoPullback.fst _ _).app (op ⦋0⦌) (Hom.arrow f))

end HomotopyBicategory

end CobordismLurie
