import Canon.HigherCat.DeloopingObjects
import Canon.HigherCat.KMonoidal.Sanity
import Canon.HigherCat.Looping
import Canon.HigherCat.PointedEvaluation.Sanity
import Canon.Tangle.Higher.Point.Sanity

/-!
# Tests for the objects of a category given by a delooping

With no delooping direction the objects are those of the space itself, and in general those
of the `k`-fold looping; below the delooping
degree there is essentially one; the bar construction of a monoid has the monoid as objects; the
framed point is an object of the tangles; evaluation takes a map to its value.
-/

namespace HigherCat.DeloopingObjectsSanity

universe u

open CategoryTheory Simplicial Opposite CartesianMonoidalCategory
open PointedSanity PointedEvaluationSanity HigherTangle

/-- With no delooping direction the objects are those of the space. -/
theorem deloopingObjects_zero : ∀ (N : ℕ) (X : NUpleSimplicialSpace.{0} N),
    deloopingObjects 0 X = X.obj (op (zeroIndex N)) := fun N X => by
  have h : cellIndex N 0 = zeroIndex N := funext fun i => if_neg (Nat.not_lt_zero i)
  exact congrArg (fun m => X.obj (op m)) h

/-- With one delooping direction of two, the objects are the level `(1, 0)`. -/
theorem deloopingObjects_one_two : ∀ X : NUpleSimplicialSpace.{0} 2,
    deloopingObjects 1 X = X.obj (op ![⦋1⦌, ⦋0⦌]) := fun X => by
  have h : cellIndex 2 1 = ![⦋1⦌, ⦋0⦌] := funext fun i => by fin_cases i <;> rfl
  exact congrArg (fun m => X.obj (op m)) h

/-- The objects of the monoidal set delooped by the bar construction of a monoid form that
monoid: the space is contractible only for the trivial monoid. -/
theorem deloopingObjects_bar : ∀ (k : ℕ) (A : Type) [AddCommMonoid A],
    IsWeakEquivalence (toUnit (deloopingObjects k (bar k A))) ↔ Subsingleton A := fun k A _ => by
  have h : cellIndex k k = fun _ => ⦋1⦌ := funext fun i => if_pos i.isLt
  rw [show deloopingObjects k (bar k A) = (bar k A).obj (op fun _ => ⦋1⦌) from
    congrArg (fun m => (bar k A).obj (op m)) h]
  exact isWeakEquivalence_toUnit_bar_cube_iff A

/-- The multi-index of the objects of a `k`-fold looping, seen in the looped space. -/
theorem loopIndex_zeroIndex : ∀ (k n : ℕ),
    NUpleSimplicialSpace.loopIndex k (zeroIndex n) = cellIndex (n + k) k
  | 0, n => funext fun i => (if_neg (Nat.not_lt_zero i)).symm
  | k + 1, n => by
    funext i
    change ((consFunctor _).obj (⦋1⦌, NUpleSimplicialSpace.loopIndex k (zeroIndex n))) i = _
    rw [loopIndex_zeroIndex k n]
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · show cellIndex (n + k) k j = cellIndex (n + k + 1) (k + 1) j.succ
      simp [cellIndex, Fin.val_succ]

/-- The delooped category is the `k`-fold looping: for a `k`-monoidal Segal space `X` and any
object `x`, forgetting the paths is a weak equivalence from the space of objects of the looping
`Ω^k_x X` onto the objects of the category that `X` deloops. -/
theorem exists_isWeakEquivalence_iteratedLooping : ∀ (k n m : ℕ)
    (X : NUpleSimplicialSpace.{u} (n + k)), IsKMonoidal k m X → ∀ x : X.Obj,
    ∃ f : (NUpleSimplicialSpace.iteratedLooping k X x).obj (op (zeroIndex n)) ⟶
      deloopingObjects k X, IsWeakEquivalence f := fun k n m X h x => by
  have h2 : X.obj (op (NUpleSimplicialSpace.loopIndex k (zeroIndex n))) = deloopingObjects k X :=
    congrArg (fun M => X.obj (op M)) (loopIndex_zeroIndex k n)
  refine ⟨NUpleSimplicialSpace.iteratedLooping.toCell k X x (zeroIndex n) ≫ eqToHom h2, ?_⟩
  have := IsKMonoidal.isWeakEquivalence_toCell h x (zeroIndex n)
  revert this
  generalize NUpleSimplicialSpace.iteratedLooping.toCell k X x (zeroIndex n) = g
  intro this
  clear h
  generalize deloopingObjects k X = Y at h2 ⊢
  subst h2
  simpa using this

/-- A `(k+1)`-monoidal category has essentially one `k`-morphism: read as `k`-monoidal, its
delooping has a contractible space of objects. -/
theorem deloopingObjects_contractible {n : ℕ} {k m : ℕ} (hk : k < n)
    {X : NUpleSimplicialSpace.{u} n} (h : IsKMonoidal (k + 1) m X) :
    IsWeakEquivalence (toUnit (deloopingObjects k X)) := by
  refine (isJConnected_iff k X).1 (h.2 k rfl) ⟨k, hk⟩ rfl (cellIndex n k) ?_ fun a ha => ?_
  · exact if_neg (lt_irrefl k)
  · exact if_pos ha

/-- The framed point is an object of the monoidal category of tangles. -/
noncomputable def pointObject (k n : ℕ) : (deloopingObjects k (Tang 0 k n)) _⦋0⦌ :=
  Tang.point 0 k n

/-- The framed point is not an empty tangle. -/
theorem pointObject_notMem_range_empty (k n : ℕ) :
    pointObject k n ∉ Set.range (((Tang.empty 0 k n).app (op (cellIndex (k + n) k))).app
      (op ⦋0⦌)) :=
  Tang.PointSanity.point_notMem_range_empty 0 k n

/-- A map that is constant at `x` on the base is a monoidal functor, and its value at an object
`a` is the image of `a`. -/
theorem evalObject_strict : ∀ (N k : ℕ) (A₀ A : NUpleSimplicialSpace.{0} N) (j : A₀ ⟶ A)
    (X : NUpleSimplicialSpace.{0} N) (x : X.Obj) (f : A ⟶ X) (_ : j ≫ f = A₀.constAt x)
    (a : (deloopingObjects k A) _⦋0⦌),
    ∃ v : Δ[0] ⟶ pointedMapSpace j X x,
      v ≫ pointedMapSpace.forget j X x = SSet.const (coherentNat.ofNatTrans f) ∧
        v ≫ pointedMapSpace.evalObject k j X x a =
          SSet.const ((f.app (op (cellIndex N k))).app (op ⦋0⦌) a) :=
  fun _ _ _ _ j X x f hf a => exists_point_evalAt_of_strict j X x f hf _ a

/-- Evaluation at the generating object of the `k`-cell is a weak equivalence onto the objects
for the bar construction of a monoid. -/
theorem isWeakEquivalence_evalObject_bar (k : ℕ) (A : Type u) [AddCommMonoid A]
    (x : (bar k A).Obj) :
    IsWeakEquivalence (pointedMapSpace.evalObject k (representableBoundaryι.{u} (cellIndex k k))
      (bar k A) x (ULift.up (𝟙 (cellIndex k k)))) :=
  isWeakEquivalence_evalAt_bar k A x

/-- Evaluation is not constant: the identity of the monoid `(ℕ, ·)` takes `2` elsewhere than to
the unit. -/
theorem exists_evalObject_nat_ne :
    ∃ v : Δ[0] ⟶ pointedMapSpace ((NUpleSimplicialSpace.const 1 Δ[0]).constAt
        (nerveObj (SingleObj.star ℕ))) (nerveSpace (SingleObj ℕ)) (nerveObj (SingleObj.star ℕ)),
      v ≫ pointedMapSpace.evalObject 1 _ (nerveSpace (SingleObj ℕ))
          (nerveObj (SingleObj.star ℕ))
          (nerveHom (a := SingleObj.star ℕ) (b := SingleObj.star ℕ) (2 : ℕ)) ≠
        SSet.const (nerveHom (𝟙 (SingleObj.star ℕ))) :=
  exists_point_evalAt_nat_ne

end HigherCat.DeloopingObjectsSanity
