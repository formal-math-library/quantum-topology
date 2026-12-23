/-
Maps of graded spaces given by components, as linear maps.
-/
import Canon.FieldTheory.BVBFV.GradedLinearMap
import Canon.Lemmas.FieldTheory.BVBFV.Closure

/-!
# Maps of graded spaces given by components

A map of graded spaces given by finitely many components on each homogeneous part is a linear map
of graded spaces, whose value is the sum of the components.  On formal functions both give the same
composition and the same derivation.  For a function without constant term the exponential is that
of its part without constant term.

## Main definitions

* `BVBFV.GradedMap.linear`: the linear map with the given components.

## Main results

* `BVBFV.GradedMap.comap_linear`, `BVBFV.GradedMap.derivation_linear`: the two actions agree.
* `BVBFV.exponential_eq_exp`: the two exponentials agree.
-/

universe u w u'

open scoped DirectSum

noncomputable section

namespace BVBFV

variable {W : GradedSpace.{u}} {W' : GradedSpace.{u'}} {R : Type w} [CommRing R] {s : ℤ}

/-- The linear map with the given components. -/
def GradedMap.linear (L : GradedMap W' W s) : GradedLinearMap W' W s where
  toFun i :=
    ((L.components i).attach.map fun c => toDegreePart c.1.1 (L.degree_eq i c.1 c.2) c.1.2).sum

/-- An additive function summed over the components of an image. -/
theorem GradedMap.sumImage_linear (L : GradedMap W' W s) (x : W'.Point) {g : W.Point → R}
    (hg : ∀ i v v', g ⟨i, v + v'⟩ = g ⟨i, v⟩ + g ⟨i, v'⟩) :
    L.linear.sumImage x g = ((L.apply x).map g).sum := by
  classical
  let G : ∀ i : {i // W.degree i = W'.degree x.1 + s}, W.space i →+ R := fun i =>
    AddMonoidHom.mk' (fun v => g ⟨i, v⟩) (hg i)
  have h1 : L.linear.sumImage x g = DFinsupp.sumAddHom G (L.linear.toFun x.1 x.2) := by
    rw [DFinsupp.sumAddHom_apply]
    rfl
  have h2 (cs : List {c // c ∈ L.components x.1}) : DFinsupp.sumAddHom G
      ((cs.map fun c => toDegreePart c.1.1 (L.degree_eq x.1 c.1 c.2) c.1.2).sum x.2) =
        (cs.map fun c => g ⟨c.1.1, c.1.2 x.2⟩).sum := by
    induction cs with
    | nil => simp
    | cons c cs ih =>
      rw [List.map_cons, List.sum_cons, LinearMap.add_apply, map_add, ih, List.map_cons,
        List.sum_cons]
      congr 1
      exact DFinsupp.sumAddHom_single G ⟨c.1.1, L.degree_eq x.1 c.1 c.2⟩ (c.1.2 x.2)
  rw [h1]
  refine (h2 _).trans ?_
  rw [GradedMap.apply, List.map_map]
  exact congrArg List.sum (List.attach_map_val (l := L.components x.1)
    (f := fun c => g ⟨c.1, c.2 x.2⟩))

variable [Algebra ℝ R]

/-- **The composite of a formal function with a map given by components.** -/
theorem GradedMap.comap_linear (L : GradedMap W' W 0) {F : List W.Point → R}
    (hF : F ∈ formalFunctions W R) : L.linear.comap F = comap L F := by
  funext l
  induction l generalizing F with
  | nil => exact (comap_nil L F).symm
  | cons x l ih =>
    have h : (fun y => L.linear.comap (insertion y F) l) = fun y => comap L (insertion y F) l :=
      funext fun y => ih (insertion_mem hF y)
    show L.linear.sumImage x (fun y => L.linear.comap (insertion y F) l) = _
    rw [h, L.sumImage_linear x fun i v v' => ?_, comap_cons]
    rw [show insertion ⟨i, v + v'⟩ F = insertion ⟨i, v⟩ F + insertion ⟨i, v'⟩ F from
      funext fun k => hF.1 [] k i v v', comap_add, Pi.add_apply]

/-- **The derivation of formal functions by a map given by components.** -/
theorem GradedMap.derivation_linear (L : GradedMap W W s) {F : List W.Point → R}
    (hF : F ∈ formalFunctions W R) : L.linear.derivation F = derivation L F := by
  funext l
  induction l generalizing F with
  | nil => exact (derivation_nil L F).symm
  | cons x l ih =>
    rw [derivation_cons, ← ih (insertion_mem hF x),
      ← L.sumImage_linear x (g := fun y => F (y :: l)) fun i v v' => hF.1 [] l i v v']
    rfl

/-- **The exponential of a function without constant term.** -/
theorem exponential_eq_exp {f : List W.Point → R} (h : f [] = 0) : exponential f h = exp f := by
  funext l
  rw [exp, show (fun k : List W.Point => if k.length = 0 then 0 else f k) = f from
    funext fun k => by cases k <;> simp [h]]
  rfl

end BVBFV
