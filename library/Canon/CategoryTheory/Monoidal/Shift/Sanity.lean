import Canon.CategoryTheory.Monoidal.Shift
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.Tactic.Ring

namespace MonoidalShiftSanity

open CategoryTheory MonoidalCategory

universe u

/-- A graded line over `k`: `⟨d⟩` stands for `k` placed in degree `d`. -/
structure GradedLine (k : Type u) : Type where
  /-- The degree in which the line sits. -/
  deg : ℤ

variable {k : Type u} [CommRing k]

/-- A morphism of graded lines: a scalar, zero between different degrees. -/
@[ext]
structure Hom (X Y : MonoidalShiftSanity.GradedLine k) where
  /-- The scalar. -/
  c : k
  zero_of_ne : X.deg ≠ Y.deg → c = 0

instance : Category (MonoidalShiftSanity.GradedLine k) where
  Hom := MonoidalShiftSanity.Hom
  id _ := ⟨1, fun h => absurd rfl h⟩
  comp {X Y _} f g := ⟨MonoidalShiftSanity.Hom.c f * MonoidalShiftSanity.Hom.c g, fun h => by
    by_cases hXY : X.deg = Y.deg
    · rw [MonoidalShiftSanity.Hom.zero_of_ne g (fun e => h (hXY.trans e)), mul_zero]
    · rw [MonoidalShiftSanity.Hom.zero_of_ne f hXY, zero_mul]⟩
  id_comp f := MonoidalShiftSanity.Hom.ext (one_mul (MonoidalShiftSanity.Hom.c f))
  comp_id f := MonoidalShiftSanity.Hom.ext (mul_one (MonoidalShiftSanity.Hom.c f))
  assoc f g h := MonoidalShiftSanity.Hom.ext (mul_assoc (MonoidalShiftSanity.Hom.c f)
      (MonoidalShiftSanity.Hom.c g) (MonoidalShiftSanity.Hom.c h))

theorem hom_ext {X Y : MonoidalShiftSanity.GradedLine k} {f g : X ⟶ Y} (h :
    MonoidalShiftSanity.Hom.c f = MonoidalShiftSanity.Hom.c g) : f = g :=
    MonoidalShiftSanity.Hom.ext h

theorem id_c (X : MonoidalShiftSanity.GradedLine k) : MonoidalShiftSanity.Hom.c (𝟙 X) = 1 := rfl

theorem comp_c {X Y Z : MonoidalShiftSanity.GradedLine k} (f : X ⟶ Y) (g : Y ⟶ Z) :
    MonoidalShiftSanity.Hom.c (f ≫ g) = MonoidalShiftSanity.Hom.c f * MonoidalShiftSanity.Hom.c g :=
        rfl

theorem eqToHom_c {X Y : MonoidalShiftSanity.GradedLine k} (h : X = Y) : MonoidalShiftSanity.Hom.c
    (eqToHom h) = 1 := by
  subst h; rfl

/-- The isomorphism `X ≅ Y` given by a unit `u`, when `X` and `Y` sit in the same degree. -/
def unitIso {X Y : MonoidalShiftSanity.GradedLine k} (u : kˣ) (h : X.deg = Y.deg) : X ≅ Y where
  hom := ⟨u, fun h' => absurd h h'⟩
  inv := ⟨↑u⁻¹, fun h' => absurd h.symm h'⟩
  hom_inv_id := MonoidalShiftSanity.Hom.ext u.mul_inv
  inv_hom_id := MonoidalShiftSanity.Hom.ext u.inv_mul

theorem unitIso_hom_c {X Y : MonoidalShiftSanity.GradedLine k} (u : kˣ) (h : X.deg = Y.deg) :
    MonoidalShiftSanity.Hom.c (MonoidalShiftSanity.unitIso u h).hom = u := rfl

theorem unitIso_inv_c {X Y : MonoidalShiftSanity.GradedLine k} (u : kˣ) (h : X.deg = Y.deg) :
    MonoidalShiftSanity.Hom.c (MonoidalShiftSanity.unitIso u h).inv = ↑u⁻¹ := rfl

instance : MonoidalCategoryStruct (MonoidalShiftSanity.GradedLine k) where
  tensorObj X Y := ⟨X.deg + Y.deg⟩
  whiskerLeft X _ _ g := ⟨MonoidalShiftSanity.Hom.c g,
      fun h => MonoidalShiftSanity.Hom.zero_of_ne g (fun e => h (congrArg (X.deg + ·) e))⟩
  whiskerRight f Y := ⟨MonoidalShiftSanity.Hom.c f,
      fun h => MonoidalShiftSanity.Hom.zero_of_ne f (fun e => h (congrArg (· + Y.deg) e))⟩
  tensorHom {X₁ Y₁ X₂ Y₂} f g := ⟨MonoidalShiftSanity.Hom.c f * MonoidalShiftSanity.Hom.c g,
      fun h => by
    by_cases h₁ : X₁.deg = Y₁.deg
    · rw [MonoidalShiftSanity.Hom.zero_of_ne g (fun e => h (show X₁.deg + X₂.deg = Y₁.deg + Y₂.deg
        by rw [h₁, e])),
        mul_zero]
    · rw [MonoidalShiftSanity.Hom.zero_of_ne f h₁, zero_mul]⟩
  tensorUnit := ⟨0⟩
  associator X Y Z := MonoidalShiftSanity.unitIso 1 (add_assoc X.deg Y.deg Z.deg)
  leftUnitor X := MonoidalShiftSanity.unitIso 1 (zero_add X.deg)
  rightUnitor X := MonoidalShiftSanity.unitIso 1 (add_zero X.deg)

theorem tensorObj_deg (X Y : MonoidalShiftSanity.GradedLine k) : (X ⊗ Y).deg = X.deg + Y.deg := rfl

theorem whiskerLeft_c (X : MonoidalShiftSanity.GradedLine k) {Y Y' : MonoidalShiftSanity.GradedLine
    k} (g : Y ⟶ Y') :
    MonoidalShiftSanity.Hom.c (X ◁ g) = MonoidalShiftSanity.Hom.c g := rfl

theorem whiskerRight_c {X X' : MonoidalShiftSanity.GradedLine k} (f : X ⟶ X') (Y :
    MonoidalShiftSanity.GradedLine k) :
    MonoidalShiftSanity.Hom.c (f ▷ Y) = MonoidalShiftSanity.Hom.c f := rfl

theorem tensorHom_c {X₁ Y₁ X₂ Y₂ : MonoidalShiftSanity.GradedLine k} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    MonoidalShiftSanity.Hom.c (f ⊗ₘ g) = MonoidalShiftSanity.Hom.c f * MonoidalShiftSanity.Hom.c
        g := rfl

theorem associator_hom_c (X Y Z : MonoidalShiftSanity.GradedLine k) : MonoidalShiftSanity.Hom.c (α_
    X Y Z).hom = 1 := rfl
theorem associator_inv_c (X Y Z : MonoidalShiftSanity.GradedLine k) : MonoidalShiftSanity.Hom.c (α_
    X Y Z).inv = 1 := rfl
theorem leftUnitor_hom_c (X : MonoidalShiftSanity.GradedLine k) : MonoidalShiftSanity.Hom.c (λ_
    X).hom = 1 := rfl
theorem leftUnitor_inv_c (X : MonoidalShiftSanity.GradedLine k) : MonoidalShiftSanity.Hom.c (λ_
    X).inv = 1 := rfl
theorem rightUnitor_hom_c (X : MonoidalShiftSanity.GradedLine k) : MonoidalShiftSanity.Hom.c (ρ_
    X).hom = 1 := rfl
theorem rightUnitor_inv_c (X : MonoidalShiftSanity.GradedLine k) : MonoidalShiftSanity.Hom.c (ρ_
    X).inv = 1 := rfl

instance : MonoidalCategory (MonoidalShiftSanity.GradedLine k) where
  tensorHom_def _ _ := rfl
  id_tensorHom_id _ _ := MonoidalShiftSanity.hom_ext (mul_one 1)
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ := MonoidalShiftSanity.hom_ext (mul_mul_mul_comm _ _ _ _)
  whiskerLeft_id _ _ := rfl
  id_whiskerRight _ _ := rfl
  associator_naturality f₁ f₂ f₃ := MonoidalShiftSanity.hom_ext (by
    simp only [MonoidalShiftSanity.comp_c, MonoidalShiftSanity.tensorHom_c,
        MonoidalShiftSanity.associator_hom_c]; ring)
  leftUnitor_naturality f := MonoidalShiftSanity.hom_ext (by
    simp only [MonoidalShiftSanity.comp_c, MonoidalShiftSanity.whiskerLeft_c,
        MonoidalShiftSanity.leftUnitor_hom_c]; ring)
  rightUnitor_naturality f := MonoidalShiftSanity.hom_ext (by
    simp only [MonoidalShiftSanity.comp_c, MonoidalShiftSanity.whiskerRight_c,
        MonoidalShiftSanity.rightUnitor_hom_c]; ring)
  pentagon W X Y Z := MonoidalShiftSanity.hom_ext (by
    simp only [MonoidalShiftSanity.comp_c, MonoidalShiftSanity.whiskerLeft_c,
        MonoidalShiftSanity.whiskerRight_c, MonoidalShiftSanity.associator_hom_c]; ring)
  triangle X Y := MonoidalShiftSanity.hom_ext (by
    simp only [MonoidalShiftSanity.comp_c, MonoidalShiftSanity.whiskerLeft_c,
        MonoidalShiftSanity.whiskerRight_c, MonoidalShiftSanity.associator_hom_c,
        MonoidalShiftSanity.leftUnitor_hom_c,
      MonoidalShiftSanity.rightUnitor_hom_c]; ring)

/-- The shift by `a` on graded lines, `M(a)^i = M^{i+a}`: a line in degree `d` moves to degree
`d - a`. -/
def shiftF (a : ℤ) : MonoidalShiftSanity.GradedLine k ⥤ MonoidalShiftSanity.GradedLine k where
  obj X := ⟨X.deg - a⟩
  map f := ⟨MonoidalShiftSanity.Hom.c f,
      fun h => MonoidalShiftSanity.Hom.zero_of_ne f (fun e => h (congrArg (· - a) e))⟩
  map_id _ := rfl
  map_comp _ _ := rfl

theorem shiftF_map_c (a : ℤ) {X Y : MonoidalShiftSanity.GradedLine k} (f : X ⟶ Y) :
    MonoidalShiftSanity.Hom.c ((MonoidalShiftSanity.shiftF a).map f) = MonoidalShiftSanity.Hom.c
        f := rfl

/-- The data of the shift on graded lines: all comparison maps are the scalar `1`. -/
def shiftCore : ShiftMkCore (MonoidalShiftSanity.GradedLine k) ℤ where
  F := MonoidalShiftSanity.shiftF
  zero := NatIso.ofComponents (fun X => MonoidalShiftSanity.unitIso 1 (sub_zero X.deg)) (fun f =>
      MonoidalShiftSanity.hom_ext (by
    simp only [MonoidalShiftSanity.unitIso, MonoidalShiftSanity.comp_c,
        MonoidalShiftSanity.shiftF_map_c, Functor.id_map, Units.val_one]; ring))
  add a b := NatIso.ofComponents (fun X => MonoidalShiftSanity.unitIso 1 (sub_add_eq_sub_sub X.deg a
      b))
    (fun f => MonoidalShiftSanity.hom_ext (by
      simp only [MonoidalShiftSanity.unitIso, MonoidalShiftSanity.comp_c,
          MonoidalShiftSanity.shiftF_map_c, Functor.comp_map, Units.val_one]; ring))
  assoc_hom_app a b c X := MonoidalShiftSanity.hom_ext (by
    simp only [MonoidalShiftSanity.unitIso, MonoidalShiftSanity.comp_c,
        MonoidalShiftSanity.eqToHom_c, NatIso.ofComponents_hom_app,
        MonoidalShiftSanity.shiftF_map_c,
      Units.val_one]; ring)
  zero_add_hom_app a X := MonoidalShiftSanity.hom_ext (by
    simp only [MonoidalShiftSanity.unitIso, MonoidalShiftSanity.comp_c,
        MonoidalShiftSanity.eqToHom_c, NatIso.ofComponents_hom_app, NatIso.ofComponents_inv_app,
      MonoidalShiftSanity.shiftF_map_c, inv_one, Units.val_one, mul_one])
  add_zero_hom_app a X := MonoidalShiftSanity.hom_ext (by
    simp only [MonoidalShiftSanity.unitIso, MonoidalShiftSanity.comp_c,
        MonoidalShiftSanity.eqToHom_c, NatIso.ofComponents_hom_app, NatIso.ofComponents_inv_app,
      inv_one, Units.val_one, mul_one])

instance : HasShift (MonoidalShiftSanity.GradedLine k) ℤ := hasShiftMk _ _
    MonoidalShiftSanity.shiftCore

theorem shift_deg (X : MonoidalShiftSanity.GradedLine k) (a : ℤ) : (X⟦a⟧).deg = X.deg - a := rfl

theorem shift_map_c (a : ℤ) {X Y : MonoidalShiftSanity.GradedLine k} (f : X ⟶ Y) :
    MonoidalShiftSanity.Hom.c (f⟦a⟧') = MonoidalShiftSanity.Hom.c f := rfl

theorem shiftFunctorZero_hom_c (X : MonoidalShiftSanity.GradedLine k) :
    MonoidalShiftSanity.Hom.c ((shiftFunctorZero (MonoidalShiftSanity.GradedLine k) ℤ).hom.app X) =
        1 := rfl

theorem shiftFunctorZero_inv_c (X : MonoidalShiftSanity.GradedLine k) :
    MonoidalShiftSanity.Hom.c ((shiftFunctorZero (MonoidalShiftSanity.GradedLine k) ℤ).inv.app X) =
        1 := rfl

theorem shiftFunctorAdd_hom_c (a b : ℤ) (X : MonoidalShiftSanity.GradedLine k) :
    MonoidalShiftSanity.Hom.c ((shiftFunctorAdd (MonoidalShiftSanity.GradedLine k) a b).hom.app X) =
        1 := by
  rw [show shiftFunctorAdd (MonoidalShiftSanity.GradedLine k) a b =
      MonoidalShiftSanity.shiftCore.add a b from
    ShiftMkCore.shiftFunctorAdd_eq MonoidalShiftSanity.shiftCore a b]
  rfl

theorem shiftFunctorAdd_inv_c (a b : ℤ) (X : MonoidalShiftSanity.GradedLine k) :
    MonoidalShiftSanity.Hom.c ((shiftFunctorAdd (MonoidalShiftSanity.GradedLine k) a b).inv.app X) =
        1 := by
  rw [show shiftFunctorAdd (MonoidalShiftSanity.GradedLine k) a b =
      MonoidalShiftSanity.shiftCore.add a b from
    ShiftMkCore.shiftFunctorAdd_eq MonoidalShiftSanity.shiftCore a b]
  rfl

theorem shiftFunctorAdd'_hom_c (a b c : ℤ) (h : a + b = c) (X : MonoidalShiftSanity.GradedLine k) :
    MonoidalShiftSanity.Hom.c ((shiftFunctorAdd' (MonoidalShiftSanity.GradedLine k) a b c h).hom.app
        X) = 1 := by
  subst h; rw [shiftFunctorAdd'_eq_shiftFunctorAdd]; exact MonoidalShiftSanity.shiftFunctorAdd_hom_c
      a b X

theorem shiftFunctorAdd'_inv_c (a b c : ℤ) (h : a + b = c) (X : MonoidalShiftSanity.GradedLine k) :
    MonoidalShiftSanity.Hom.c ((shiftFunctorAdd' (MonoidalShiftSanity.GradedLine k) a b c h).inv.app
        X) = 1 := by
  subst h; rw [shiftFunctorAdd'_eq_shiftFunctorAdd]; exact MonoidalShiftSanity.shiftFunctorAdd_inv_c
      a b X

/-- A sign rule for the commutation of `X ⊗ -` with the shift: units `ε a d`, multiplicative in
the shift `a` and in the degree `d`. -/
structure SignRule (k : Type u) [CommRing k] where
  /-- The sign for the shift by `a` past a line in degree `d`. -/
  ε : ℤ → ℤ → kˣ
  add_left (a b d : ℤ) : ε (a + b) d = ε a d * ε b d
  add_right (a d e : ℤ) : ε a (d + e) = ε a d * ε a e

theorem SignRule.zero_left (S : MonoidalShiftSanity.SignRule k) (d : ℤ) : S.ε 0 d = 1 :=
  mul_left_cancel (a := S.ε 0 d) (by rw [mul_one, ← S.add_left, add_zero])

theorem SignRule.zero_right (S : MonoidalShiftSanity.SignRule k) (a : ℤ) : S.ε a 0 = 1 :=
  mul_left_cancel (a := S.ε a 0) (by rw [mul_one, ← S.add_right, add_zero])

/-- No sign: `ε = 1`. -/
def SignRule.plain : MonoidalShiftSanity.SignRule k where
  ε _ _ := 1
  add_left _ _ _ := (mul_one 1).symm
  add_right _ _ _ := (mul_one 1).symm

/-- The Koszul sign `ε a d = (-1)^{ad}`. -/
def SignRule.koszul : MonoidalShiftSanity.SignRule k where
  ε a d := Units.map (Int.castRingHom k).toMonoidHom (a * d).negOnePow
  add_left a b d := by rw [add_mul, Int.negOnePow_add, map_mul]
  add_right a d e := by rw [mul_add, Int.negOnePow_add, map_mul]

/-- `X ⊗ -` commutes with the shift by `a` through the scalar `ε a X.deg`. -/
@[instance_reducible]
def tensorLeftCommShift (S : MonoidalShiftSanity.SignRule k) (X : MonoidalShiftSanity.GradedLine
    k) : (tensorLeft X).CommShift ℤ where
  commShiftIso a := NatIso.ofComponents
    (fun Y => MonoidalShiftSanity.unitIso (S.ε a X.deg) (add_sub_assoc X.deg Y.deg a).symm)
    (fun g => MonoidalShiftSanity.hom_ext (by
      simp only [Functor.comp_obj, curriedTensor_obj_obj, Functor.comp_map,
        curriedTensor_obj_map, MonoidalShiftSanity.unitIso, MonoidalShiftSanity.comp_c,
            MonoidalShiftSanity.whiskerLeft_c, MonoidalShiftSanity.shift_map_c]
      ring))
  commShiftIso_zero := by
    ext Y; apply MonoidalShiftSanity.hom_ext
    simp only [Functor.comp_obj, curriedTensor_obj_obj, MonoidalShiftSanity.unitIso, S.zero_left,
        Units.val_one,
      inv_one, NatIso.ofComponents_hom_app, Functor.CommShift.isoZero_hom_app,
      curriedTensor_obj_map, MonoidalShiftSanity.comp_c, MonoidalShiftSanity.whiskerLeft_c,
          MonoidalShiftSanity.shiftFunctorZero_hom_c,
      MonoidalShiftSanity.shiftFunctorZero_inv_c, mul_one]
  commShiftIso_add a b := by
    ext Y; apply MonoidalShiftSanity.hom_ext
    simp only [Functor.comp_obj, curriedTensor_obj_obj, MonoidalShiftSanity.unitIso, S.add_left,
        Units.val_mul,
      mul_inv_rev, NatIso.ofComponents_hom_app, Functor.CommShift.isoAdd_hom_app,
      curriedTensor_obj_map, MonoidalShiftSanity.comp_c, MonoidalShiftSanity.whiskerLeft_c,
          MonoidalShiftSanity.shiftFunctorAdd_hom_c, MonoidalShiftSanity.shift_map_c,
      MonoidalShiftSanity.shiftFunctorAdd_inv_c, mul_one, one_mul]
    ring

/-- `- ⊗ Y` commutes with the shift through the scalar `1`. -/
@[instance_reducible]
def tensorRightCommShift (Y : MonoidalShiftSanity.GradedLine k) : (tensorRight Y).CommShift ℤ where
  commShiftIso a := NatIso.ofComponents
    (fun X => MonoidalShiftSanity.unitIso 1 (sub_add_eq_add_sub X.deg a Y.deg))
    (fun f => MonoidalShiftSanity.hom_ext (by
      simp only [Functor.comp_obj, Functor.flip_obj_obj, curriedTensor_obj_obj,
        Functor.comp_map, Functor.flip_obj_map, curriedTensor_map_app, MonoidalShiftSanity.unitIso,
            Units.val_one,
        inv_one, MonoidalShiftSanity.comp_c, MonoidalShiftSanity.whiskerRight_c,
            MonoidalShiftSanity.shift_map_c, mul_one, one_mul]))
  commShiftIso_zero := by
    ext X; apply MonoidalShiftSanity.hom_ext
    simp only [Functor.comp_obj, Functor.flip_obj_obj, curriedTensor_obj_obj,
        MonoidalShiftSanity.unitIso,
      Units.val_one, inv_one, NatIso.ofComponents_hom_app, Functor.CommShift.isoZero_hom_app,
      Functor.flip_obj_map, curriedTensor_map_app, MonoidalShiftSanity.comp_c,
          MonoidalShiftSanity.whiskerRight_c,
      MonoidalShiftSanity.shiftFunctorZero_hom_c, MonoidalShiftSanity.shiftFunctorZero_inv_c,
          mul_one]
  commShiftIso_add a b := by
    ext X; apply MonoidalShiftSanity.hom_ext
    simp only [Functor.comp_obj, Functor.flip_obj_obj, curriedTensor_obj_obj,
        MonoidalShiftSanity.unitIso,
      Units.val_one, inv_one, NatIso.ofComponents_hom_app, Functor.CommShift.isoAdd_hom_app,
      Functor.flip_obj_map, curriedTensor_map_app, MonoidalShiftSanity.comp_c,
          MonoidalShiftSanity.whiskerRight_c,
      MonoidalShiftSanity.shiftFunctorAdd_hom_c, MonoidalShiftSanity.shift_map_c,
          MonoidalShiftSanity.shiftFunctorAdd_inv_c, mul_one]

theorem tensorLeft_iso_c (S : MonoidalShiftSanity.SignRule k) (X Y : MonoidalShiftSanity.GradedLine
    k) (a : ℤ)
    [i : (tensorLeft X).CommShift ℤ] (h : i = MonoidalShiftSanity.tensorLeftCommShift S X) :
    MonoidalShiftSanity.Hom.c (((tensorLeft X).commShiftIso a).hom.app Y) = S.ε a X.deg := by
  subst h; rfl

theorem tensorRight_iso_c (Y X : MonoidalShiftSanity.GradedLine k) (a : ℤ)
    [i : (tensorRight Y).CommShift ℤ] (h : i = MonoidalShiftSanity.tensorRightCommShift Y) :
    MonoidalShiftSanity.Hom.c (((tensorRight Y).commShiftIso a).hom.app X) = 1 := by
  subst h; rfl

theorem tensorUnit_deg : (𝟙_ (MonoidalShiftSanity.GradedLine k)).deg = 0 := rfl

theorem tensorLeft_natural (S : MonoidalShiftSanity.SignRule k) {X X' :
    MonoidalShiftSanity.GradedLine k} (f : X ⟶ X') :
    letI := MonoidalShiftSanity.tensorLeftCommShift S X
    letI := MonoidalShiftSanity.tensorLeftCommShift S X'
    NatTrans.CommShift ((tensoringLeft (MonoidalShiftSanity.GradedLine k)).map f) ℤ := by
  let := MonoidalShiftSanity.tensorLeftCommShift S X
  let := MonoidalShiftSanity.tensorLeftCommShift S X'
  refine ⟨fun a => ?_⟩
  ext Y; apply MonoidalShiftSanity.hom_ext
  simp only [Functor.comp_obj, curriedTensor_obj_obj, NatTrans.comp_app,
    Functor.whiskerRight_app, curriedTensor_map_app, MonoidalShiftSanity.comp_c,
        MonoidalShiftSanity.shift_map_c, MonoidalShiftSanity.whiskerRight_c,
    Functor.whiskerLeft_app]
  erw [MonoidalShiftSanity.tensorLeft_iso_c S X Y a rfl,
      MonoidalShiftSanity.tensorLeft_iso_c S X' Y a rfl]
  by_cases h : X.deg = X'.deg
  · rw [h]; ring
  · rw [MonoidalShiftSanity.Hom.zero_of_ne f h]; ring

theorem tensorRight_natural {Y Y' : MonoidalShiftSanity.GradedLine k} (g : Y ⟶ Y') :
    letI := MonoidalShiftSanity.tensorRightCommShift Y
    letI := MonoidalShiftSanity.tensorRightCommShift Y'
    NatTrans.CommShift ((tensoringRight (MonoidalShiftSanity.GradedLine k)).map g) ℤ := by
  let := MonoidalShiftSanity.tensorRightCommShift Y
  let := MonoidalShiftSanity.tensorRightCommShift Y'
  refine ⟨fun a => ?_⟩
  ext X; apply MonoidalShiftSanity.hom_ext
  simp only [Functor.comp_obj, Functor.flip_obj_obj, curriedTensor_obj_obj, NatTrans.comp_app,
    Functor.whiskerRight_app, Functor.flip_map_app, curriedTensor_obj_map,
        MonoidalShiftSanity.comp_c, MonoidalShiftSanity.shift_map_c,
    MonoidalShiftSanity.whiskerLeft_c, Functor.whiskerLeft_app]
  erw [MonoidalShiftSanity.tensorRight_iso_c Y X a rfl]
  ring

theorem associator_left (S : MonoidalShiftSanity.SignRule k) (X Y : MonoidalShiftSanity.GradedLine
    k) :
    letI := fun Z => MonoidalShiftSanity.tensorLeftCommShift S Z
    NatTrans.CommShift (tensorLeftTensor X Y).hom ℤ := by
  let := fun Z => MonoidalShiftSanity.tensorLeftCommShift S Z
  refine ⟨fun a => ?_⟩
  ext Z; apply MonoidalShiftSanity.hom_ext
  simp only [Functor.comp_obj, curriedTensor_obj_obj, tensorLeftTensor, NatTrans.comp_app,
    Functor.whiskerRight_app, NatIso.ofComponents_hom_app, MonoidalShiftSanity.comp_c,
        MonoidalShiftSanity.shift_map_c,
    Functor.whiskerLeft_app, Functor.commShiftIso_comp_hom_app, curriedTensor_obj_map,
    MonoidalShiftSanity.whiskerLeft_c]
  erw [MonoidalShiftSanity.tensorLeft_iso_c S (X ⊗ Y) Z a rfl,
      MonoidalShiftSanity.tensorLeft_iso_c S Y Z a rfl,
    MonoidalShiftSanity.tensorLeft_iso_c S X (Y ⊗ Z) a rfl]
  rw [MonoidalShiftSanity.associator_hom_c, MonoidalShiftSanity.associator_hom_c,
      MonoidalShiftSanity.tensorObj_deg, S.add_right, Units.val_mul]
  ring

theorem associator_mid (S : MonoidalShiftSanity.SignRule k) (X Z : MonoidalShiftSanity.GradedLine
    k) :
    letI := fun W => MonoidalShiftSanity.tensorLeftCommShift S W
    letI := fun W => MonoidalShiftSanity.tensorRightCommShift (k := k) W
    NatTrans.CommShift (MonoidalShift.associatorMid (MonoidalShiftSanity.GradedLine k) X Z).hom ℤ :=
        by
  let := fun W => MonoidalShiftSanity.tensorLeftCommShift S W
  let := fun W => MonoidalShiftSanity.tensorRightCommShift (k := k) W
  refine ⟨fun a => ?_⟩
  ext Y; apply MonoidalShiftSanity.hom_ext
  simp only [Functor.comp_obj, curriedTensor_obj_obj, Functor.flip_obj_obj, NatTrans.comp_app,
    Functor.commShiftIso_comp_hom_app, Functor.flip_obj_map, curriedTensor_map_app,
    Functor.whiskerRight_app, MonoidalShift.associatorMid_hom_app, Category.assoc,
        MonoidalShiftSanity.comp_c,
    MonoidalShiftSanity.whiskerRight_c, MonoidalShiftSanity.shift_map_c, Functor.whiskerLeft_app,
        curriedTensor_obj_map, MonoidalShiftSanity.whiskerLeft_c]
  erw [MonoidalShiftSanity.tensorLeft_iso_c S X Y a rfl,
      MonoidalShiftSanity.tensorRight_iso_c Z (X ⊗ Y) a rfl]
  ring

theorem associator_right (X Y : MonoidalShiftSanity.GradedLine k) :
    letI := fun W => MonoidalShiftSanity.tensorRightCommShift (k := k) W
    NatTrans.CommShift (tensorRightTensor X Y).hom ℤ := by
  let := fun W => MonoidalShiftSanity.tensorRightCommShift (k := k) W
  refine ⟨fun a => ?_⟩
  ext Z; apply MonoidalShiftSanity.hom_ext
  simp only [Functor.comp_obj, Functor.flip_obj_obj, curriedTensor_obj_obj, tensorRightTensor,
    NatTrans.comp_app, Functor.whiskerRight_app, NatIso.ofComponents_hom_app, Iso.symm_hom,
    MonoidalShiftSanity.comp_c, MonoidalShiftSanity.shift_map_c, Functor.whiskerLeft_app,
        Functor.commShiftIso_comp_hom_app,
    Functor.flip_obj_map, curriedTensor_map_app, MonoidalShiftSanity.whiskerRight_c]
  erw [MonoidalShiftSanity.tensorRight_iso_c (X ⊗ Y) Z a rfl]
  ring

theorem leftUnitor (S : MonoidalShiftSanity.SignRule k) :
    letI := fun W => MonoidalShiftSanity.tensorLeftCommShift S W
    NatTrans.CommShift (leftUnitorNatIso (MonoidalShiftSanity.GradedLine k)).hom ℤ := by
  let := fun W => MonoidalShiftSanity.tensorLeftCommShift S W
  refine ⟨fun a => ?_⟩
  ext Y; apply MonoidalShiftSanity.hom_ext
  simp only [Functor.comp_obj, curriedTensor_obj_obj, Functor.id_obj, leftUnitorNatIso,
    NatTrans.comp_app, Functor.whiskerRight_app, NatIso.ofComponents_hom_app,
        MonoidalShiftSanity.comp_c,
    MonoidalShiftSanity.shift_map_c, Functor.whiskerLeft_app, Functor.commShiftIso_id_hom_app,
        Category.comp_id]
  erw [MonoidalShiftSanity.tensorLeft_iso_c S (𝟙_ (MonoidalShiftSanity.GradedLine k)) Y a rfl]
  rw [MonoidalShiftSanity.leftUnitor_hom_c, MonoidalShiftSanity.leftUnitor_hom_c,
      MonoidalShiftSanity.tensorUnit_deg, S.zero_right, Units.val_one, mul_one]

theorem rightUnitor :
    letI := fun W => MonoidalShiftSanity.tensorRightCommShift (k := k) W
    NatTrans.CommShift (rightUnitorNatIso (MonoidalShiftSanity.GradedLine k)).hom ℤ := by
  let := fun W => MonoidalShiftSanity.tensorRightCommShift (k := k) W
  refine ⟨fun a => ?_⟩
  ext Y; apply MonoidalShiftSanity.hom_ext
  simp only [Functor.comp_obj, Functor.flip_obj_obj, curriedTensor_obj_obj, Functor.id_obj,
    rightUnitorNatIso, NatTrans.comp_app, Functor.whiskerRight_app, NatIso.ofComponents_hom_app,
    MonoidalShiftSanity.comp_c, MonoidalShiftSanity.shift_map_c, Functor.whiskerLeft_app,
        Functor.commShiftIso_id_hom_app,
    Category.comp_id]
  erw [MonoidalShiftSanity.tensorRight_iso_c (𝟙_ (MonoidalShiftSanity.GradedLine k)) Y a rfl]
  rw [mul_one]

/-- The two routes `X⟦a⟧ ⊗ Y⟦b⟧ ⟶ (X ⊗ Y)⟦a + b⟧` are the scalars `ε b (X.deg - a)` and
`ε b X.deg`. -/
theorem interchange_c (S : MonoidalShiftSanity.SignRule k) (X Y : MonoidalShiftSanity.GradedLine k)
    (a b : ℤ) :
    letI := fun W => MonoidalShiftSanity.tensorLeftCommShift S W
    letI := fun W => MonoidalShiftSanity.tensorRightCommShift (k := k) W
    MonoidalShiftSanity.Hom.c (((tensorLeft (X⟦a⟧)).commShiftIso b).hom.app Y ≫
        (((tensorRight Y).commShiftIso a).hom.app X)⟦b⟧' ≫
          (shiftFunctorAdd (MonoidalShiftSanity.GradedLine k) a b).inv.app (X ⊗ Y)) = S.ε b (X.deg -
              a) ∧
    MonoidalShiftSanity.Hom.c (((tensorRight (Y⟦b⟧)).commShiftIso a).hom.app X ≫
        (((tensorLeft X).commShiftIso b).hom.app Y)⟦a⟧' ≫
          (shiftFunctorAdd' (MonoidalShiftSanity.GradedLine k) b a (a + b) (add_comm b a)).inv.app
              (X ⊗ Y)) =
      S.ε b X.deg := by
  let := fun W => MonoidalShiftSanity.tensorLeftCommShift S W
  let := fun W => MonoidalShiftSanity.tensorRightCommShift (k := k) W
  constructor
  · rw [MonoidalShiftSanity.comp_c, MonoidalShiftSanity.comp_c, MonoidalShiftSanity.shift_map_c,
      MonoidalShiftSanity.shiftFunctorAdd_inv_c, mul_one]
    erw [MonoidalShiftSanity.tensorLeft_iso_c S (X⟦a⟧) Y b rfl,
        MonoidalShiftSanity.tensorRight_iso_c Y X a rfl, mul_one]
    rfl
  · rw [MonoidalShiftSanity.comp_c, MonoidalShiftSanity.comp_c, MonoidalShiftSanity.shift_map_c,
      MonoidalShiftSanity.shiftFunctorAdd'_inv_c, mul_one]
    erw [MonoidalShiftSanity.tensorRight_iso_c (Y⟦b⟧) X a rfl,
        MonoidalShiftSanity.tensorLeft_iso_c S X Y b rfl, one_mul]

/-- Graded lines with the unsigned commutation form a monoidal shift. -/
instance monoidalShift : MonoidalShift (MonoidalShiftSanity.GradedLine k) where
  tensorLeftCommShift X := MonoidalShiftSanity.tensorLeftCommShift
      MonoidalShiftSanity.SignRule.plain X
  tensorRightCommShift Y := MonoidalShiftSanity.tensorRightCommShift Y
  tensorLeft_natural f := MonoidalShiftSanity.tensorLeft_natural MonoidalShiftSanity.SignRule.plain
      f
  tensorRight_natural g := MonoidalShiftSanity.tensorRight_natural g
  associator_left X Y := MonoidalShiftSanity.associator_left MonoidalShiftSanity.SignRule.plain X Y
  associator_mid X Z := MonoidalShiftSanity.associator_mid MonoidalShiftSanity.SignRule.plain X Z
  associator_right X Y := MonoidalShiftSanity.associator_right X Y
  leftUnitor := MonoidalShiftSanity.leftUnitor MonoidalShiftSanity.SignRule.plain
  rightUnitor := MonoidalShiftSanity.rightUnitor
  interchange X Y a b := MonoidalShiftSanity.hom_ext (by
    rw [(MonoidalShiftSanity.interchange_c MonoidalShiftSanity.SignRule.plain X Y a b).1,
        (MonoidalShiftSanity.interchange_c MonoidalShiftSanity.SignRule.plain X Y a b).2]
    rfl)

/-- The inhabitant: graded lines over `ℤ` with the unsigned commutation. -/
@[instance_reducible]
def monoidalShiftInt : MonoidalShift (MonoidalShiftSanity.GradedLine ℤ) :=
    MonoidalShiftSanity.monoidalShift

/-- There is a monoidal shift in which the shifted unit `𝟙⟦1⟧` is not isomorphic to `𝟙`:
graded lines over `ℤ`, where `𝟙⟦1⟧` sits in degree `-1` and `𝟙` in degree `0`. -/
theorem exists_monoidalShift_unit_shift_not_iso :
    ∃ (C : Type) (_ : Category.{0} C) (_ : MonoidalCategory C) (_ : HasShift C ℤ)
      (_ : MonoidalShift C), IsEmpty ((𝟙_ C)⟦(1 : ℤ)⟧ ≅ 𝟙_ C) :=
  ⟨MonoidalShiftSanity.GradedLine ℤ, inferInstance, inferInstance, inferInstance,
      MonoidalShiftSanity.monoidalShiftInt,
    ⟨fun e => by
      have h := congrArg MonoidalShiftSanity.Hom.c e.hom_inv_id
      rw [MonoidalShiftSanity.comp_c, MonoidalShiftSanity.Hom.zero_of_ne e.hom (by
        rw [MonoidalShiftSanity.shift_deg, MonoidalShiftSanity.tensorUnit_deg]; decide), zero_mul,
        MonoidalShiftSanity.id_c] at h
      exact zero_ne_one h⟩⟩

/-- The near miss: with the Koszul sign `(-1)^{ad}` on `X ⊗ -` (every other field holds, by
`tensorLeft_natural`, `associator_left`, `associator_mid` and
`leftUnitor` at `SignRule.koszul`), the two routes `𝟙⟦1⟧ ⊗ 𝟙⟦1⟧ ⟶ 𝟙⟦2⟧` over `ℤ`
are the scalars `-1` and `1`. -/
theorem koszul_interchange_ne :
    letI := fun W => MonoidalShiftSanity.tensorLeftCommShift (MonoidalShiftSanity.SignRule.koszul
        (k := ℤ)) W
    letI := fun W => MonoidalShiftSanity.tensorRightCommShift (k := ℤ) W
    MonoidalShiftSanity.Hom.c (((tensorLeft ((𝟙_ (MonoidalShiftSanity.GradedLine ℤ))⟦(1 :
        ℤ)⟧)).commShiftIso (1 : ℤ)).hom.app
          (𝟙_ (MonoidalShiftSanity.GradedLine ℤ)) ≫
        (((tensorRight (𝟙_ (MonoidalShiftSanity.GradedLine ℤ))).commShiftIso (1 : ℤ)).hom.app (𝟙_
            _))⟦(1 : ℤ)⟧' ≫
          (shiftFunctorAdd (MonoidalShiftSanity.GradedLine ℤ) (1 : ℤ) 1).inv.app (𝟙_ _ ⊗ 𝟙_ _)) = -1
              ∧
    MonoidalShiftSanity.Hom.c
      (((tensorRight ((𝟙_ (MonoidalShiftSanity.GradedLine ℤ))⟦(1 : ℤ)⟧)).commShiftIso (1 :
          ℤ)).hom.app (𝟙_ _) ≫
        (((tensorLeft (𝟙_ (MonoidalShiftSanity.GradedLine ℤ))).commShiftIso (1 : ℤ)).hom.app (𝟙_
            _))⟦(1 : ℤ)⟧' ≫
          (shiftFunctorAdd' (MonoidalShiftSanity.GradedLine ℤ) (1 : ℤ) 1 (1 + 1) (add_comm 1
              1)).inv.app
            (𝟙_ _ ⊗ 𝟙_ _)) = 1 := by
  refine ⟨(MonoidalShiftSanity.interchange_c MonoidalShiftSanity.SignRule.koszul _ _ 1 1).1.trans
      ?_,
    (MonoidalShiftSanity.interchange_c MonoidalShiftSanity.SignRule.koszul _ _ 1 1).2.trans ?_⟩
  · decide
  · decide

/-- In every monoidal shift the two routes `𝟙⟦1⟧ ⊗ 𝟙⟦1⟧ ⟶ (𝟙 ⊗ 𝟙)⟦1 + 1⟧` agree: no Koszul
sign appears at the unit. -/
theorem unit_routes_eq (C : Type) [Category.{0} C] [MonoidalCategory C] [HasShift C ℤ]
    [MonoidalShift C] :
    ((tensorLeft ((𝟙_ C)⟦(1 : ℤ)⟧)).commShiftIso (1 : ℤ)).hom.app (𝟙_ C) ≫
        (((tensorRight (𝟙_ C)).commShiftIso (1 : ℤ)).hom.app (𝟙_ C))⟦(1 : ℤ)⟧' ≫
          (shiftFunctorAdd C (1 : ℤ) 1).inv.app (𝟙_ C ⊗ 𝟙_ C) =
      ((tensorRight ((𝟙_ C)⟦(1 : ℤ)⟧)).commShiftIso (1 : ℤ)).hom.app (𝟙_ C) ≫
        (((tensorLeft (𝟙_ C)).commShiftIso (1 : ℤ)).hom.app (𝟙_ C))⟦(1 : ℤ)⟧' ≫
          (shiftFunctorAdd' C (1 : ℤ) 1 (1 + 1) (add_comm 1 1)).inv.app (𝟙_ C ⊗ 𝟙_ C) :=
  MonoidalShift.interchange _ _ _ _

end MonoidalShiftSanity
