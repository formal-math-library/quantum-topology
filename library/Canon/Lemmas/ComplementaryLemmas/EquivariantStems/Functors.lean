import Canon.Lemmas.ComplementaryLemmas.EquivariantStems.FixedPoints
import Canon.Lemmas.ComplementaryLemmas.EquivariantStems.PullbackShift
import Canon.Lemmas.ComplementaryLemmas.EquivariantStems.Restriction
import Canon.Lemmas.ComplementaryLemmas.EquivariantStems.Shift
import Mathlib.CategoryTheory.Monoidal.Functor
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# The forgetful functor and the geometric fixed points

Both are additive monoidal functors from the equivariant representation spheres to the ordinary
spheres, and they commute with the shifts: the forgetful functor takes the shift by `a + b σ` to the
shift by `a + b`, and the geometric fixed points take it to the shift by `a`.
-/

open CategoryTheory MonoidalCategory

namespace ComplementaryLemmas.EquivariantStems

namespace Sphere

/-- The functor that forgets the involution. -/
@[reducible] def forgetFunctor : Sphere true ⥤ Sphere false where
  obj X := ⟨X.dim⟩
  map f := Stem.forget f
  map_id _ := rfl
  map_comp f k := Stem.forget_comp _ k f

/-- The geometric fixed points. -/
@[reducible] def fixedFunctor : Sphere true ⥤ Sphere false where
  obj X := ⟨(X.dim.1, 0)⟩
  map f := Stem.cast (by simp) (Stem.fixed f)
  map_id X := by simp [id_def, Stem.fixed_one]
  map_comp f k := by
    simp only [comp_def]
    rw [Stem.fixed_comp _ (by simp)]
    simp

instance : forgetFunctor.Additive where
  map_add := Stem.forget_add _ _

instance : fixedFunctor.Additive where
  map_add {X Y f k} := by
    have h : (((X.dim - Y.dim).1, 0) : ℤ × ℤ) = (X.dim.1, 0) - (Y.dim.1, 0) := by simp
    exact (congrArg (Stem.cast h) (Stem.fixed_add f k)).trans (Stem.cast_add h _ _)

lemma forget_tensor (X Y : Sphere true) :
    (forgetFunctor.obj X ⊗ forgetFunctor.obj Y).dim = (forgetFunctor.obj (X ⊗ Y)).dim := rfl

lemma forget_unit : (𝟙_ (Sphere false)).dim = (forgetFunctor.obj (𝟙_ (Sphere true))).dim := rfl

instance : forgetFunctor.Monoidal := Functor.CoreMonoidal.toMonoidal
  { εIso := isoOfEq forget_unit
    μIso X Y := isoOfEq (forget_tensor X Y)
    μIso_hom_natural_left f _ := by
      simp only [comp_def, whiskerRight_def, isoOfEq_hom]
      simp [Stem.forget_cast]
    μIso_hom_natural_right X f := by
      simp only [comp_def, whiskerLeft_def, isoOfEq_hom]
      simp [Stem.forget_cast, Stem.forget_twist]
    associativity X Y Z := by
      simp only [comp_def, whiskerLeft_def, whiskerRight_def, isoOfEq_hom, associator_def]
      simp [Stem.forget_one, tensorObj_dim]
    left_unitality X := by
      simp only [comp_def, whiskerRight_def, isoOfEq_hom, leftUnitor_def]
      simp [Stem.forget_one]
    right_unitality X := by
      simp only [comp_def, whiskerLeft_def, isoOfEq_hom, rightUnitor_def]
      simp [Stem.forget_one, tensorUnit_dim] }

lemma fixed_tensor (X Y : Sphere true) :
    (fixedFunctor.obj X ⊗ fixedFunctor.obj Y).dim = (fixedFunctor.obj (X ⊗ Y)).dim := by
  simp [tensorObj_dim]

lemma fixed_unit : (𝟙_ (Sphere false)).dim = (fixedFunctor.obj (𝟙_ (Sphere true))).dim := rfl

instance : fixedFunctor.Monoidal := Functor.CoreMonoidal.toMonoidal
  { εIso := isoOfEq fixed_unit
    μIso X Y := isoOfEq (fixed_tensor X Y)
    μIso_hom_natural_left f _ := by
      simp only [comp_def, whiskerRight_def, isoOfEq_hom]
      simp [Stem.fixed_cast]
    μIso_hom_natural_right X f := by
      simp only [comp_def, whiskerLeft_def, isoOfEq_hom]
      simp [Stem.fixed_cast, Stem.fixed_twist]
    associativity X Y Z := by
      simp only [comp_def, whiskerLeft_def, whiskerRight_def, isoOfEq_hom, associator_def]
      simp [Stem.fixed_one, tensorObj_dim]
    left_unitality X := by
      simp only [comp_def, whiskerRight_def, isoOfEq_hom, leftUnitor_def]
      simp [Stem.fixed_one]
    right_unitality X := by
      simp only [comp_def, whiskerLeft_def, isoOfEq_hom, rightUnitor_def]
      simp [Stem.fixed_one, tensorUnit_dim] }

lemma shiftZero'_inv (a : ℤ) (h : a = 0) (X : Sphere false) :
    (shiftFunctorZero' (Sphere false) a h).inv.app X = Stem.one false
      (by subst h; change X.dim - (X.dim + AddMonoidHom.inl ℤ ℤ 0) = 0; simp) := by
  subst h
  simp [shiftFunctorZero']
  rfl

lemma shiftAdd'_inv (a b c : ℤ) (h : a + b = c) (X : Sphere false) :
    (shiftFunctorAdd' (Sphere false) a b c h).inv.app X = Stem.one false (by
      subst h
      change X.dim + AddMonoidHom.inl ℤ ℤ a + AddMonoidHom.inl ℤ ℤ b -
        (X.dim + AddMonoidHom.inl ℤ ℤ (a + b)) = 0
      rw [map_add, add_assoc, sub_self]) := by
  subst h
  rw [shiftFunctorAdd'_eq_shiftFunctorAdd]
  exact Stem.twist_zero (Stem.one false (by
    change X.dim + AddMonoidHom.inl ℤ ℤ a + AddMonoidHom.inl ℤ ℤ b -
      (X.dim + AddMonoidHom.inl ℤ ℤ (a + b)) = 0
    rw [map_add, add_assoc, sub_self]))

/-- The geometric fixed points take the shift by `a + b σ` to the shift by `a`. -/
noncomputable def fixedShift (τ : ℤ × ℤ) : shiftFunctor (Sphere true) τ ⋙ fixedFunctor ≅
    fixedFunctor ⋙ shiftFunctor (Sphere false) (AddMonoidHom.fst ℤ ℤ τ) :=
  NatIso.ofComponents (fun X => isoOfEq (by
    change ((X.dim + τ).1, (0 : ℤ)) = (X.dim.1, 0) + AddMonoidHom.inl ℤ ℤ τ.1
    simp)) fun {X Y} f => by
    induction f using Stem.ind with | h F hF => ?_
    exact Stem.mk_congr (F := 1 * fixed F) (G := fixed F * 1) ((one_mul _).trans (mul_one _).symm)

noncomputable instance : (toPullback fixedFunctor (AddMonoidHom.fst ℤ ℤ)).CommShift (ℤ × ℤ) :=
  commShiftOfPullback _ _ fixedShift (fun X => by
    rw [shiftZero'_inv]
    exact Stem.mk_congr (F := 1) (G := 1 * fixed 1) (by rw [fixed_one, one_mul])) fun a b X => by
    rw [shiftAdd'_inv]
    refine Stem.mk_congr (F := 1) (G := 1 * 1 * 1 * fixed (1 * signs (shiftTwist a b))) ?_
    rw [one_mul, one_mul, one_mul, one_mul, fixed_signs]
    simp [shiftTwist, signs, sgn_of_even]

lemma isStable_move_of_eq {n : ℤ} {d : ℤ × ℤ} (h : d = (-n, n)) : IsStableMap false d
    ((move ^ n : (BasedMap Coordinates Coordinates)ˣ) : BasedMap Coordinates Coordinates) :=
  h ▸ isStable_move_zpow n

/-- The sphere of `a + b σ` is the sphere of dimension `a + b`. -/
def moveIso (τ : ℤ × ℤ) : (⟨τ⟩ : Sphere false) ≅ ⟨(τ.1 + τ.2, 0)⟩ where
  hom := Stem.mk _ (isStable_move_of_eq (n := τ.2) (by
    change τ - (τ.1 + τ.2, 0) = _
    refine Prod.ext ?_ ?_ <;> simp))
  inv := Stem.mk _ (isStable_move_of_eq (n := -τ.2) (by
    change (τ.1 + τ.2, 0) - τ = _
    refine Prod.ext ?_ ?_ <;> simp))
  hom_inv_id := Stem.mk_congr (by rw [← Units.val_mul, ← zpow_add, neg_add_cancel]; rfl)
  inv_hom_id := Stem.mk_congr (by rw [← Units.val_mul, ← zpow_add, add_neg_cancel]; rfl)

/-- The forgetful functor takes the shift by `a + b σ` to the shift by `a + b`. -/
noncomputable def forgetShift (τ : ℤ × ℤ) : shiftFunctor (Sphere true) τ ⋙ forgetFunctor ≅
    forgetFunctor ⋙ shiftFunctor (Sphere false) ((AddMonoidHom.fst ℤ ℤ + AddMonoidHom.snd ℤ ℤ) τ) :=
  NatIso.ofComponents (fun X => whiskerLeftIso (forgetFunctor.obj X) (moveIso τ)) fun {X Y} f => by
    refine Eq.trans ?_ (whisker_exchange' (forgetFunctor.map f) (moveIso τ).hom).symm
    refine congrArg (· ≫ forgetFunctor.obj Y ◁ (moveIso τ).hom) ?_
    exact Stem.forget_cast _ f

lemma htp_signs {k l : ℤ × ℤ} (h : Even (k.1 + k.2 + (l.1 + l.2))) :
    Htp false 0 (signs k) (signs l) := by
  have h1 := Stem.twist_false h (Stem.one false rfl)
  have h2 := Stem.mk_eq_iff.1 h1
  simpa using h2

lemma htp_move_add {m n : ℤ} {d k l e f : ℤ × ℤ} (hd : d = (-(m + n), m + n))
    (h : Even (k.1 + k.2 + ((l + e + f).1 + (l + e + f).2))) :
    Htp false d (((move ^ (m + n) : (BasedMap Coordinates Coordinates)ˣ) :
        BasedMap Coordinates Coordinates) * signs k)
      (1 * (((move ^ m : (BasedMap Coordinates Coordinates)ˣ) :
        BasedMap Coordinates Coordinates) * signs l) *
        (((move ^ n : (BasedMap Coordinates Coordinates)ˣ) :
        BasedMap Coordinates Coordinates) * signs e) * (1 * signs f)) := by
  subst hd
  have h1 := (isStable_move_zpow (m + n)).refl.mul (add_zero _) (htp_signs h)
  refine h1.trans ?_
  rw [one_mul, one_mul, zpow_add, Units.val_mul, signs_add, signs_add, mul_assoc, mul_assoc,
    mul_assoc]
  have h2 := (isStable_move_zpow m).refl.mul (f := (-(m + n), m + n)) (by ext <;> simp; ring)
    ((htp_signs_comm l (isStable_move_zpow n)).mul (add_zero _)
      ((isStable_signs (g := false) e).mul (add_zero _) (isStable_signs f)).refl)
  simpa only [mul_assoc] using h2

noncomputable instance : (toPullback forgetFunctor
    (AddMonoidHom.fst ℤ ℤ + AddMonoidHom.snd ℤ ℤ)).CommShift (ℤ × ℤ) :=
  commShiftOfPullback _ _ forgetShift (fun X => by
    rw [shiftZero'_inv]
    refine Stem.mk_congr (F := ((move ^ (0 : ℤ) : (BasedMap Coordinates Coordinates)ˣ) :
      BasedMap Coordinates Coordinates) * signs (X.dim.1 * ((0 : ℤ × ℤ) - (0 + 0, 0)).1,
        X.dim.2 * ((0 : ℤ × ℤ) - (0 + 0, 0)).2)) (G := 1 * 1) ?_
    simp [signs, sgn_of_even]) fun a b X => by
    rw [shiftAdd'_inv]
    have H := htp_move_add (m := a.2) (n := b.2)
      (d := X.dim + (a + b) - (X.dim + ((a + b).1 + (a + b).2, 0)))
      (k := (X.dim.1 * ((a + b) - ((a + b).1 + (a + b).2, 0)).1,
        X.dim.2 * ((a + b) - ((a + b).1 + (a + b).2, 0)).2))
      (l := (X.dim.1 * (a - (a.1 + a.2, 0)).1, X.dim.2 * (a - (a.1 + a.2, 0)).2))
      (e := ((X.dim + a).1 * (b - (b.1 + b.2, 0)).1, (X.dim + a).2 * (b - (b.1 + b.2, 0)).2))
      (f := shiftTwist a b) (by refine Prod.ext ?_ ?_ <;> simp) ?_
    · exact (Stem.mk_eq_iff (hF := H.left) (hG := H.right)).2 H
    · refine ⟨(a.2 + b.2) * (X.dim.2 - X.dim.1) + a.2 * b.2, ?_⟩
      simp [shiftTwist]
      ring

end Sphere

end ComplementaryLemmas.EquivariantStems
