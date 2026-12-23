/-
The tensor product, the unit and the selections between powers, as functors of tuples.
-/
import Canon.Bridge.Proofs.FactorizationHomology.BraidedAlgebra.ProjectionReadings
import Canon.Bridge.Proofs.FactorizationHomology.IntervalModule.PlanesInput

/-!
# Morphisms of powers as functors of tuples

The tensor product, the unit and the selections, moved to powers, have as functors the operations
of tuples that read the values at splittings, forgettings and renumberings.

## Main definitions

* `FactorizationHomology.Bridge.castFun`, `castFunBack`: tuples at equal categories.

## Main results

* `functor_castPower`, `index_castPower`: the functor and index map of a moved morphism.
* `HalfPlane.functor_tensorHom`, `functor_unitHom`, `functor_swap` and the others.
-/

universe w

open CategoryTheory MonoidalCategory InfinityCat OperadicNerve Canon

noncomputable section

namespace FactorizationHomology.Bridge

open PrTensor PrTensor.PrOp.Fam

variable {k : Type w} [CommRing k] {A : Pr.{w, w, w+1} k} {m n : ℕ}
  {c : Fin m → Pr.{w, w, w+1} k} {d : Fin n → Pr.{w, w, w+1} k}

/-- Tuples in a category as tuples in categories equal to it. -/
def castFun (hc : c = fun _ => A) : (planesPower A m).total ⥤ (PrOp.Fam.of c).total :=
  Functor.pi' fun i => Pi.eval (fun i => (planesPower A m).cat i) i ⋙
    castCat (congrFun hc i).symm

/-- Tuples in categories equal to one as tuples in it. -/
def castFunBack (hd : d = fun _ => A) : (PrOp.Fam.of d).total ⥤ (planesPower A n).total :=
  Functor.pi' fun j => Pi.eval (fun j => (PrOp.Fam.of d).cat j) j ⋙ castCat (congrFun hd j)

theorem functor_castPower (hc : c = fun _ => A) (hd : d = fun _ => A)
    (R : PrOp.Fam.of c ⟶ PrOp.Fam.of d) :
    Hom.functor (castPower hc hd R) = castFun hc ⋙ Hom.functor R ⋙ castFunBack hd := by
  subst hc hd
  rfl

theorem index_castPower (hc : c = fun _ => A) (hd : d = fun _ => A)
    (R : PrOp.Fam.of c ⟶ PrOp.Fam.of d) : Hom.index (castPower hc hd R) = Hom.index R := by
  subst hc hd
  rfl

/-- Functors of tuples agree when their entries do. -/
theorem functor_ext_entries {C : Type*} [Category C] {L M : (Fin m → C) ⥤ (Fin n → C)}
    (h : ∀ x j, L.obj x j = M.obj x j)
    (h' : ∀ {x y : Fin m → C} (f : x ⟶ y) (j : Fin n), HEq (L.map f j) (M.map f j)) : L = M := by
  refine Functor.hext (fun x => funext (h x)) fun x y f => ?_
  have key : ∀ {a a' b b' : Fin n → C} (ha : a = a') (hb : b = b') {g : a ⟶ b} {g' : a' ⟶ b'},
      (∀ j, HEq (g j) (g' j)) → HEq g g' := by
    intro a a' b b' ha hb g g' hg
    subst ha hb
    exact heq_of_eq (funext fun j => eq_of_heq (hg j))
  exact key (funext (h x)) (funext (h y)) (h' f)

namespace HalfPlane

open Disk2Op

/-- The labels after a renumbering with given sources. -/
theorem inertLabel_eq_comap {C : Type*} [Category C] (q : Fin m → Option (Fin n))
    (h : Mor.IsInert q) (σ : Fin n → Fin m) (hσ : ∀ j, q (σ j) = some j) :
    inertLabel (A := C) q h = Pi.comap (fun _ : Fin m => C) σ :=
  congrArg (Pi.comap fun _ : Fin m => C) (funext fun j => source_eq q h (hσ j))

variable [MonoidalCategory A.carrier]

theorem functor_tensorHom (hA : IsCocontinuousMultilinear k (uncurry₂ (curriedTensor A.carrier))) :
    DiscTuple.merge A.carrier 0 =
      Hom.functor (castPower planesTwo_cats rfl (tensorHom A hA)) := by
  rw [functor_castPower]
  exact functor_ext_entries (fun x j => by fin_cases j; rfl)
    fun f j => by fin_cases j; exact heq_of_eq (tensorHom_def _ _)

theorem functor_unitHom :
    DiscTuple.addUnit A.carrier 0 = Hom.functor (castPower planesZero_cats rfl (unitHom A)) := by
  rw [functor_castPower]
  exact functor_ext_entries (fun x j => by fin_cases j; rfl) fun f j => by fin_cases j; rfl

omit [MonoidalCategory A.carrier] in
theorem functor_firstTwo (q : Fin 3 → Option (Fin 2)) (h : Mor.IsInert q) (h₀ : q 0 = some 0)
    (h₁ : q 1 = some 1) :
    inertLabel (A := A.carrier) q h =
      Hom.functor (castPower planesThree_cats planesTwo_cats (firstTwoCats A)) := by
  rw [functor_castPower, inertLabel_eq_comap q h ![0, 1]
    (fun j => by fin_cases j <;> first | exact h₀ | exact h₁)]
  exact functor_ext_entries (fun x j => by fin_cases j <;> rfl)
    fun f j => by fin_cases j <;> rfl

omit [MonoidalCategory A.carrier] in
theorem functor_lastTwo (q : Fin 3 → Option (Fin 2)) (h : Mor.IsInert q) (h₁ : q 1 = some 0)
    (h₂ : q 2 = some 1) :
    inertLabel (A := A.carrier) q h =
      Hom.functor (castPower planesThree_cats planesTwo_cats (lastTwoCats A)) := by
  rw [functor_castPower, inertLabel_eq_comap q h ![1, 2]
    (fun j => by fin_cases j <;> first | exact h₁ | exact h₂)]
  exact functor_ext_entries (fun x j => by fin_cases j <;> rfl)
    fun f j => by fin_cases j <;> rfl

omit [MonoidalCategory A.carrier] in
theorem functor_dropCats (q : Fin 1 → Option (Fin 0)) (h : Mor.IsInert q) :
    inertLabel (A := A.carrier) q h =
      Hom.functor (castPower rfl planesZero_cats (dropCats A)) :=
  functor_ext_entries (fun _ j => j.elim0) fun _ j => j.elim0

theorem functor_tensorLeft (hA : IsCocontinuousMultilinear k (uncurry₂ (curriedTensor A.carrier))) :
    DiscTuple.merge A.carrier 1 =
      Hom.functor (castPower planesThree_cats planesTwo_cats (tensorLeftHom A hA)) := by
  rw [functor_castPower]
  exact functor_ext_entries (fun x j => by fin_cases j <;> rfl)
    fun f j => by
      fin_cases j
      · exact heq_of_eq (tensorHom_def _ _)
      · rfl

theorem functor_tensorRight
    (hA : IsCocontinuousMultilinear k (uncurry₂ (curriedTensor A.carrier))) :
    inertLabel (A := A.carrier) _ (Mor.isInert_equiv (rotateThree 0)) ⋙
        DiscTuple.merge A.carrier 1 ⋙ inertLabel _ (Mor.isInert_equiv (swapFirst 0)) =
      Hom.functor (castPower planesThree_cats planesTwo_cats (tensorRightHom A hA)) := by
  rw [functor_castPower,
    inertLabel_eq_comap _ (Mor.isInert_equiv (rotateThree 0)) ![1, 2, 0]
      (fun j => by fin_cases j <;> rfl),
    inertLabel_eq_comap _ (Mor.isInert_equiv (swapFirst 0)) ![1, 0]
      (fun j => by fin_cases j <;> rfl)]
  exact functor_ext_entries (fun x j => by fin_cases j <;> rfl)
    fun f j => by
      fin_cases j
      · rfl
      · exact heq_of_eq (tensorHom_def _ _)

theorem functor_unitLeft :
    DiscTuple.addUnit A.carrier 1 =
      Hom.functor (castPower rfl planesTwo_cats (unitLeftHom A)) := by
  rw [functor_castPower]
  exact functor_ext_entries (fun x j => by fin_cases j <;> rfl)
    fun f j => by fin_cases j <;> rfl

theorem functor_unitRight :
    DiscTuple.addUnit A.carrier 1 ⋙
        inertLabel (A := A.carrier) _ (Mor.isInert_equiv (swapFirst 0)) =
      Hom.functor (castPower rfl planesTwo_cats (unitRightHom A)) := by
  rw [functor_castPower, inertLabel_eq_comap _ (Mor.isInert_equiv (swapFirst 0)) ![1, 0]
    (fun j => by fin_cases j <;> rfl)]
  exact functor_ext_entries (fun x j => by fin_cases j <;> rfl)
    fun f j => by fin_cases j <;> rfl

omit [MonoidalCategory A.carrier] in
theorem functor_swap :
    inertLabel (A := A.carrier) _ (Mor.isInert_equiv (swapFirst 0)) =
      Hom.functor (castPower planesTwo_cats planesTwo_cats (Hom.swap A A)) := by
  rw [functor_castPower, inertLabel_eq_comap _ (Mor.isInert_equiv (swapFirst 0)) ![1, 0]
    (fun j => by fin_cases j <;> rfl)]
  exact functor_ext_entries (fun x j => by fin_cases j <;> rfl)
    fun f j => by fin_cases j <;> rfl

omit [MonoidalCategory A.carrier] in
theorem functor_proj (j : Fin n) (q : Fin n → Option (Fin 1)) (h : Mor.IsInert q)
    (hq : q j = some 0) :
    inertLabel (A := A.carrier) q h = Hom.functor (Hom.proj (planesPower A n) j) := by
  rw [inertLabel_eq_comap q h (fun _ => j) (fun i => by rw [Subsingleton.elim i 0]; exact hq)]
  exact functor_ext_entries (fun x i => by fin_cases i; rfl) fun f i => by fin_cases i; rfl

end HalfPlane

end FactorizationHomology.Bridge

end
