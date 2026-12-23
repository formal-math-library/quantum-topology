import Canon.CobordismProgram.OneMorphisms
import Canon.CobordismProgram.UnitSourceArrows
import Canon.HigherCat.Core
import Canon.HigherCat.MonoidalFun
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Tests for the space of all 1-morphisms

* It is the space of objects of the simplicial space of arrows in the first direction.
* It is the level that `arrowIndex` names, whose part over the unit `unitSourceArrows` forms.
* For a constant diagram it is the constant value: only identities.
* In the free 1-morphism between two objects there are three 1-morphisms, the generator and the
  two identities, and the generator is no identity of an object.
* In the walking 2-cell between two parallel arrows there are four 1-morphisms; 2-cells are not
  counted.
-/

namespace CobordismProgram.OneMorphismsSanity

open CategoryTheory Simplicial Opposite HigherCat

/-- The first direction: it is the space of objects of the level `1` in that direction. -/
theorem eq_curry_core {n : ℕ} (X : NUpleSimplicialSpace.{0} (n + 1)) :
    oneMorphisms X = ((NUpleSimplicialSpace.curry X).obj (op ⦋1⦌)).core :=
  rfl

/-- It is the level of the multi-index of the 1-morphisms. -/
theorem eq_level_arrowIndex {n : ℕ} (X : NUpleSimplicialSpace.{0} (n + 1)) :
    oneMorphisms X = X.obj (op (arrowIndex n)) :=
  rfl

/-- A constant diagram has only identities as 1-morphisms. -/
theorem const_eq {n : ℕ} (S : SSet.{0}) :
    oneMorphisms (NUpleSimplicialSpace.const (n + 1) S) = S :=
  rfl

/-- The multi-index of the free 1-morphism. -/
abbrev firstArrow (n : ℕ) : Fin (n + 1) → SimplexCategory :=
  (consFunctor n).obj (⦋1⦌, zeroIndex n)

/-- The component in the first direction of a cell of a walking cell. -/
def firstComponent {n : ℕ} {l k : Fin (n + 1) → SimplexCategory} :
    Quot (NUpleSimplicialSpace.CellRel (l := l) (k := k)) → (l 0 ⟶ k 0) :=
  Quot.lift (fun f => f 0) fun _ _ h => h.choose_spec.1 0 (Fin.zero_le _)

/-- The free 1-morphism is not the identity of an object. -/
theorem generator_ne_identity (n : ℕ)
    (x : ((NUpleSimplicialSpace.cell.{0} (n + 1)).obj (firstArrow n)).core _⦋0⦌) :
    (((NUpleSimplicialSpace.cell.{0} (n + 1)).obj (firstArrow n)).map
      (toZero (firstArrow n)).op).app (op ⦋0⦌) x ≠
        (ULift.up (Quot.mk _ (𝟙 (firstArrow n))) :
          (oneMorphisms ((NUpleSimplicialSpace.cell.{0} (n + 1)).obj (firstArrow n))) _⦋0⦌) := by
  obtain ⟨x⟩ := x
  induction x using Quot.inductionOn with
  | h f =>
    intro h
    have h1 : toZero (firstArrow n) 0 ≫ f 0 = 𝟙 _ :=
      congrArg (fun c => firstComponent (ULift.down c)) h
    have h2 := DFunLike.congr_fun (congrArg SimplexCategory.Hom.toOrderHom h1)
    have e : (toZero (firstArrow n) 0).toOrderHom (0 : Fin 2) =
        (toZero (firstArrow n) 0).toOrderHom (1 : Fin 2) := Subsingleton.elim (α := Fin 1) _ _
    have h3 : (0 : Fin 2) = 1 :=
      (h2 (0 : Fin 2)).symm.trans ((congrArg (f 0).toOrderHom e).trans (h2 (1 : Fin 2)))
    exact absurd h3 (by decide)

/-- The free 1-morphism between two objects has three 1-morphisms. -/
theorem card_free_arrow :
    Nat.card ((oneMorphisms ((NUpleSimplicialSpace.cell.{0} 1).obj
      ((consFunctor 0).obj (⦋1⦌, zeroIndex 0)))) _⦋0⦌) = 3 := by
  let e : Quot (NUpleSimplicialSpace.CellRel (l := firstArrow 0) (k := firstArrow 0)) ≃
      (Fin 2 →o Fin 2) :=
    { toFun := fun q => (firstComponent q).toOrderHom
      invFun := fun g => Quot.mk _ fun i => Fin.cases (SimplexCategory.Hom.mk g) (·.elim0) i
      left_inv := fun q => by
        induction q using Quot.inductionOn with
        | h f => exact congrArg (Quot.mk _) (funext fun i => by fin_cases i; rfl)
      right_inv := fun g => rfl }
  refine (Nat.card_congr (Equiv.ulift.trans (e.trans ?_))).trans (Nat.card_fin 3)
  exact
    { toFun := fun g => if g 0 = 1 then 2 else if g 1 = 1 then 1 else 0
      invFun := ![⟨![0, 0], by decide⟩, ⟨![0, 1], by decide⟩, ⟨![1, 1], by decide⟩]
      left_inv := fun g => by
        have hm : g 0 ≤ g 1 := g.monotone (by decide)
        ext i : 2
        revert hm
        generalize h0 : g 0 = a
        generalize h1 : g 1 = b
        fin_cases i <;> fin_cases a <;> fin_cases b <;> simp_all
      right_inv := by decide }

/-- In two directions the free 1-morphism between two objects still has three 1-morphisms: they
are those of the first direction. -/
theorem card_free_arrow_two :
    Nat.card ((oneMorphisms ((NUpleSimplicialSpace.cell.{0} 2).obj
      ((consFunctor 1).obj (⦋1⦌, zeroIndex 1)))) _⦋0⦌) = 3 := by
  let e : Quot (NUpleSimplicialSpace.CellRel (l := firstArrow 1) (k := firstArrow 1)) ≃
      (Fin 2 →o Fin 2) :=
    { toFun := fun q => (firstComponent q).toOrderHom
      invFun := fun g => Quot.mk _ fun i =>
        Fin.cases (SimplexCategory.Hom.mk g) (fun j => 𝟙 _) i
      left_inv := fun q => by
        induction q using Quot.inductionOn with
        | h f =>
          refine congrArg (Quot.mk _) (funext fun i => ?_)
          cases i using Fin.cases with
          | zero => rfl
          | succ j => exact @Subsingleton.elim _ (inferInstanceAs (Subsingleton (⦋0⦌ ⟶ ⦋0⦌))) _ _
      right_inv := fun g => rfl }
  refine (Nat.card_congr (Equiv.ulift.trans (e.trans ?_))).trans (Nat.card_fin 3)
  exact
    { toFun := fun g => if g 0 = 1 then 2 else if g 1 = 1 then 1 else 0
      invFun := ![⟨![0, 0], by decide⟩, ⟨![0, 1], by decide⟩, ⟨![1, 1], by decide⟩]
      left_inv := fun g => by
        have hm : g 0 ≤ g 1 := g.monotone (by decide)
        ext i : 2
        revert hm
        generalize h0 : g 0 = a
        generalize h1 : g 1 = b
        fin_cases i <;> fin_cases a <;> fin_cases b <;> simp_all
      right_inv := by decide }

/-- A map from the index of the 1-morphisms to the index of a 2-cell by its values. -/
def twoCellMap (a b c : Fin 2) (h : a ≤ b) :
    ((consFunctor 1).obj (⦋1⦌, zeroIndex 1) : Fin 2 → SimplexCategory) ⟶ fun _ => ⦋1⦌ :=
  Fin.cases (SimplexCategory.Hom.mk ⟨![a, b], Fin.monotone_iff_le_succ.2 fun i => by
      fin_cases i; exact h⟩)
    fun _ => SimplexCategory.const ⦋0⦌ ⦋1⦌ c

/-- Every such map is given by its values. -/
theorem exists_twoCellMap
    (f : ((consFunctor 1).obj (⦋1⦌, zeroIndex 1) : Fin 2 → SimplexCategory) ⟶ fun _ => ⦋1⦌) :
    ∃ a b c h, f = twoCellMap a b c h := by
  refine ⟨(f 0).toOrderHom (0 : Fin 2), (f 0).toOrderHom (1 : Fin 2),
    (f 1).toOrderHom (0 : Fin 1), (f 0).toOrderHom.monotone (Fin.zero_le _), funext fun i => ?_⟩
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x => ?_))
  cases i using Fin.cases with
  | zero =>
    change Fin 2 at x
    fin_cases x <;> rfl
  | succ j =>
    obtain rfl : j = 0 := Subsingleton.elim _ _
    exact congrArg _ (Subsingleton.elim (α := Fin 1) x 0)

/-- In the walking 2-cell between two parallel arrows there are four 1-morphisms: the two arrows
and the identities of the two objects. -/
theorem card_walking_two_cell :
    Nat.card ((oneMorphisms ((NUpleSimplicialSpace.cell.{0} 2).obj
      fun _ => ⦋1⦌)) _⦋0⦌) = 4 := by
  let val : Fin 2 → Fin 2 → Fin 2 → Fin 4 := fun a b c =>
    if b = 0 then 0 else if a = 1 then 3 else if c = 0 then 1 else 2
  let code : Quot (NUpleSimplicialSpace.CellRel (l := (consFunctor 1).obj (⦋1⦌, zeroIndex 1))
      (k := fun _ : Fin 2 => ⦋1⦌)) → Fin 4 :=
    Quot.lift (fun f => val ((f 0).toOrderHom (0 : Fin 2)) ((f 0).toOrderHom (1 : Fin 2))
      ((f 1).toOrderHom (0 : Fin 1))) (by
      intro f g h
      obtain ⟨a, b, c, hab, rfl⟩ := exists_twoCellMap f
      obtain ⟨a', b', c', hab', rfl⟩ := exists_twoCellMap g
      obtain ⟨i, hi, d, hd⟩ := h
      have h0 := congrArg SimplexCategory.Hom.toOrderHom (hi 0 (Fin.zero_le i))
      obtain rfl : a = a' := DFunLike.congr_fun h0 (0 : Fin 2)
      obtain rfl : b = b' := DFunLike.congr_fun h0 (1 : Fin 2)
      show val a b c = val a b c'
      cases i using Fin.cases with
      | zero =>
        have hd' := congrArg SimplexCategory.Hom.toOrderHom hd
        obtain rfl : a = d := DFunLike.congr_fun hd' (0 : Fin 2)
        obtain rfl : b = a := DFunLike.congr_fun hd' (1 : Fin 2)
        fin_cases b <;> rfl
      | succ j =>
        obtain rfl : j = 0 := Subsingleton.elim _ _
        obtain rfl : c = c' :=
          DFunLike.congr_fun (congrArg SimplexCategory.Hom.toOrderHom (hi 1 le_rfl)) (0 : Fin 1)
        rfl)
  refine (Nat.card_congr (Equiv.ulift.trans ?_)).trans (Nat.card_fin 4)
  refine
    { toFun := code
      invFun := ![Quot.mk _ (twoCellMap 0 0 0 le_rfl), Quot.mk _ (twoCellMap 0 1 0 (by decide)),
        Quot.mk _ (twoCellMap 0 1 1 (by decide)), Quot.mk _ (twoCellMap 1 1 0 le_rfl)]
      left_inv := fun q => ?_
      right_inv := fun a => by fin_cases a <;> rfl }
  induction q using Quot.inductionOn with
  | h f =>
    obtain ⟨a, b, c, hab, rfl⟩ := exists_twoCellMap f
    fin_cases a <;> fin_cases b
    · refine Quot.sound ⟨0, fun j hj => ?_, 0, ?_⟩
      · obtain rfl : j = 0 := le_antisymm hj (Fin.zero_le j)
        rfl
      · exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x => by
          change Fin 2 at x
          fin_cases x <;> rfl))
    · fin_cases c <;> rfl
    · exact absurd hab (by decide)
    · refine Quot.sound ⟨0, fun j hj => ?_, 1, ?_⟩
      · obtain rfl : j = 0 := le_antisymm hj (Fin.zero_le j)
        rfl
      · exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x => by
          change Fin 2 at x
          fin_cases x <;> rfl))

end CobordismProgram.OneMorphismsSanity
