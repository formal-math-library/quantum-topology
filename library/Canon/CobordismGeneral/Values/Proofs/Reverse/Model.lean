import Canon.CobordismGeneral.Values.Proofs.Reverse.Duals

/-!
# Diagrams with one direction read backwards

Reading a diagram backwards in one direction reads its curried target backwards.  So a complete
diagram stays complete.

## Main results

* `CobordismGeneral.Values.curry_revIndex`: the curried target of a diagram read backwards.
* `CobordismGeneral.Values.isSymmetricMonoidalComplete_curry_revIndex`
-/

open CategoryTheory Opposite HigherCat CobordismLow

noncomputable section

namespace CobordismGeneral.Values

variable {n : ℕ} (i : Fin n)

/-- Reading a diagram backwards is reading its curried target backwards. -/
theorem curry_revIndex (Z : Local.Diagram n) :
    Functor.curry.obj (revIndex i ⋙ Z) = (revTarget i).obj (Functor.curry.obj Z) :=
  CategoryTheory.Functor.hext (fun _ ↦ rfl) fun a b f ↦ heq_of_eq <| by
    ext k : 2
    change Z.map ((revIndex i).map ((f, 𝟙 k) : (a, k) ⟶ (b, k))) = Z.map (f, 𝟙 k)
    exact congrArg Z.map (Prod.ext rfl ((revDirections i).op.map_id k))

variable {Z : Local.Diagram n}

/-- A complete diagram read backwards is complete. -/
theorem isSymmetricMonoidalComplete_curry_revIndex
    (hZ : IsSymmetricMonoidalComplete (Functor.curry.obj Z)) :
    IsSymmetricMonoidalComplete (Functor.curry.obj (revIndex i ⋙ Z)) :=
  (curry_revIndex i Z).symm ▸ isSymmetricMonoidalComplete_revTarget i hZ

end CobordismGeneral.Values
