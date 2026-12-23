/-
The map from the split Grothendieck category of shifted 1-morphisms to that of the underlying
bicategory that forgets the shifts.
-/
import Canon.Lemmas.Algebra.LaurentAtOne
import Canon.Lemmas.Bicategory.GradedDecategorification
import Canon.Lemmas.Bicategory.NilHecke
import Mathlib.Algebra.Polynomial.Laurent

/-!
# Forgetting the grading shifts

For a graded bicategory `B`, forgetting the grading shifts is a map from the morphism groups of
the split Grothendieck category of `Shifted B` to those of the split Grothendieck category of
`B`. It is multiplicative, it sends `[f{t}, e]` to `[f, e]`, and it kills the multiples of
`T - 1`.

* `CategoryTheory.Bicategory.Shifted.forgetHom`, `Shifted.forgetCompleted`: the functors.
* `CategoryTheory.Bicategory.SplitGrothendieck.forgetShifts`: the map on classes.
* `CategoryTheory.Bicategory.SplitGrothendieck.forgetShifts_T_smul`: it sends `T ^ n • x` and
  `x` to the same class.
* `CategoryTheory.Bicategory.SplitGrothendieck.mkQ_classOfShiftedIdem_eq`: modulo `T - 1` the
  class `[f{t}, e]` does not depend on `t`.
-/

universe w v u

open CategoryTheory.Idempotents KTheory

namespace CategoryTheory.Bicategory

variable {B : Type u} [Bicategory.{w, v} B] [∀ a b : B, Preadditive (a ⟶ b)] [Grading B]

namespace Shifted

/-- The functor from the shifted 1-morphisms to the 1-morphisms that forgets the shift. -/
def forgetHom (a b : Shifted B) : (a ⟶ b) ⥤ (a.as ⟶ b.as) where
  obj f := f.1
  map η := η.1

instance forgetHom_additive (a b : Shifted B) : (forgetHom a b).Additive where
  map_add := rfl

/-- Forgetting the shifts entry by entry, on formal sums and their idempotent completions. -/
noncomputable def forgetCompleted (a b : Shifted B) :
    Karoubi (Mat_ (a ⟶ b)) ⥤ Karoubi (Mat_ (a.as ⟶ b.as)) where
  obj P :=
    { X := (forgetHom a b).mapMat_.obj P.X
      p := (forgetHom a b).mapMat_.map P.p
      idem := ((forgetHom a b).mapMat_.map_comp P.p P.p).symm.trans
        (congrArg (forgetHom a b).mapMat_.map P.idem) }
  map {P Q} f :=
    { f := (forgetHom a b).mapMat_.map f.f
      comm := by
        refine Eq.trans ?_ (congrArg (forgetHom a b).mapMat_.map f.comm)
        exact (((forgetHom a b).mapMat_.map_comp _ _).trans
          (congrArg _ ((forgetHom a b).mapMat_.map_comp _ _))).symm }
  map_id _ := rfl
  map_comp f g := Karoubi.hom_ext _ _ ((forgetHom a b).mapMat_.map_comp f.f g.f)

instance forgetCompleted_additive (a b : Shifted B) : (forgetCompleted a b).Additive where
  map_add {_ _ f g} := Karoubi.hom_ext _ _ (show (forgetHom a b).mapMat_.map (f.f + g.f) =
      (forgetHom a b).mapMat_.map f.f + (forgetHom a b).mapMat_.map g.f from rfl)

/-- Forgetting the shifts commutes with horizontal composition. -/
theorem forgetCompleted_karComp {a b c : Shifted B} (P : Karoubi (Mat_ (a ⟶ b)))
    (Q : Karoubi (Mat_ (b ⟶ c))) :
    (forgetCompleted a c).obj (karComp P Q) =
      karComp ((forgetCompleted a b).obj P) ((forgetCompleted b c).obj Q) :=
  rfl

end Shifted

namespace SplitGrothendieck

/-- The map on classes that forgets the grading shifts. -/
noncomputable def forgetShifts (a b : SplitGrothendieck (Shifted B)) :
    (a ⟶ b) →+ ((mk a.as.as : SplitGrothendieck B) ⟶ mk b.as.as) :=
  SplitK0.map (Shifted.forgetCompleted a.as b.as)

theorem forgetShifts_of (a b : SplitGrothendieck (Shifted B))
    (P : Karoubi (Mat_ (a.as ⟶ b.as))) :
    forgetShifts a b (SplitK0.of P) = SplitK0.of ((Shifted.forgetCompleted a.as b.as).obj P) :=
  SplitK0.map_of _ P

/-- Forgetting the shifts is multiplicative. -/
theorem forgetShifts_comp {a b c : SplitGrothendieck (Shifted B)} (x : a ⟶ b) (y : b ⟶ c) :
    forgetShifts a c (x ≫ y) = forgetShifts a b x ≫ forgetShifts b c y := by
  show forgetShifts a c (splitK0Comp _ _ _ x y) =
    splitK0Comp _ _ _ (forgetShifts a b x) (forgetShifts b c y)
  induction x using SplitK0.induction_on with
  | h0 => simp
  | hneg x hx => simp [hx]
  | hadd x x' hx hx' => simp [hx, hx']
  | hof P =>
    induction y using SplitK0.induction_on with
    | h0 => simp
    | hneg y hy => simp [hy]
    | hadd y y' hy hy' => simp [hy, hy']
    | hof Q =>
      rw [splitK0Comp_of_of, forgetShifts_of, forgetShifts_of, forgetShifts_of,
        splitK0Comp_of_of, Shifted.forgetCompleted_karComp]

/-- Forgetting the shift sends `[f{t}, e]` to `[f, e]`. -/
theorem forgetShifts_classOfShiftedIdem {a b : B} (f : a ⟶ b) (t : ℤ) (e : f ⟶ f)
    (he : e ≫ e = e) (hd : e ∈ Grading.deg f f 0) :
    forgetShifts _ _ (classOfShiftedIdem f t e he hd) = classOfIdem f e he := by
  unfold classOfShiftedIdem
  rw [classOfIdem_eq, forgetShifts_of, classOfIdem_eq]
  rfl

/-- Forgetting the shifts sends `T ^ n • x` to the image of `x`. -/
theorem forgetShifts_T_smul {a b : SplitGrothendieck (Shifted B)} (n : ℤ) (x : a ⟶ b) :
    forgetShifts a b ((LaurentPolynomial.T n : LaurentPolynomial ℤ) • x) =
      forgetShifts a b x := by
  show forgetShifts a b ((laurentToCenter B (LaurentPolynomial.T n)).app _ ≫ x) = _
  rw [forgetShifts_comp]
  refine (congrArg (· ≫ forgetShifts a b x) ?_).trans (Category.id_comp _)
  rw [laurentToCenter_T]
  refine (forgetShifts_of _ _ _).trans (Eq.trans ?_ (classOf_id a.as.as))
  rfl

/-- Forgetting the shifts kills the multiples of `T - 1`. -/
theorem forgetShifts_eq_of_sub_mem_range {a b : SplitGrothendieck (Shifted B)} {x y : a ⟶ b}
    (hxy : x - y ∈ LaurentPolynomial.kerAtOne (a ⟶ b)) :
    forgetShifts a b x = forgetShifts a b y := by
  obtain ⟨z, hz⟩ := hxy
  rw [← sub_eq_zero, ← map_sub, ← hz, LinearMap.lsmul_apply, sub_smul, one_smul, map_sub,
    forgetShifts_T_smul, sub_self]

/-- Modulo `T - 1` the class `[f{t}, e]` does not depend on the shift. -/
theorem mkQ_classOfShiftedIdem_eq {a b : B} (f : a ⟶ b) (t t' : ℤ) (e : f ⟶ f) (he : e ≫ e = e)
    (hd : e ∈ Grading.deg f f 0) :
    (LaurentPolynomial.kerAtOne _).mkQ (classOfShiftedIdem f t e he hd) =
      (LaurentPolynomial.kerAtOne _).mkQ (classOfShiftedIdem f t' e he hd) := by
  rw [classOfShiftedIdem_congr f (show t = t' + (t - t') by ring) rfl he hd he hd,
    ← T_smul_classOfShiftedIdem, LaurentPolynomial.mkQ_smul]
  simp

end SplitGrothendieck

end CategoryTheory.Bicategory
