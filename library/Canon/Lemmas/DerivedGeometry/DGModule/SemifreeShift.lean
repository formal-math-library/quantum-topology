import Canon.Lemmas.DerivedGeometry.DGModule.BaseChangeHom
import Canon.Lemmas.DerivedGeometry.DGModule.MappingHomotopy
import Canon.Lemmas.DerivedGeometry.DGModule.SemifreeCategory
import Canon.Lemmas.DerivedGeometry.DGModule.Shift
import Mathlib.CategoryTheory.Shift.CommShift

/-!
# The shifts of semifree modules

Semifree modules over a dg algebra have shifts by integers, on the same generators, and a cycle of
maps of degree `-m` is a map to the shift by `m`.  Base change commutes with the shifts.

## Main definitions

* `DerivedGeometry.SemifreeModule.toShiftHom`: the map to a shift given by a cycle of maps.
* `DerivedGeometry.SemifreeModuleCat.shiftCore`: the shifts of semifree modules.
* `DerivedGeometry.SemifreeModuleCat.baseChangeFunctor`: base change, a functor that commutes with
  the shifts.
-/

universe u v

open CategoryTheory DerivedGeometry.DGModule

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] {A B : DGAlgCat.{u} k}

/-- The map of modules of a cycle of degree zero. -/
def DGModule.homOfCycle {P Q : DGModule A} (c : homCycles P Q 0) : P ⟶ Q :=
  ⟨{ toFun := c.1
     map_add' := map_add c.1
     map_smul' := gradedHom_zero_smul c.2.1 },
    fun {n x} hx => by simpa using c.2.1.1 hx,
    fun x => by
      have h : homD P Q 0 c.1 x = 0 := DFunLike.congr_fun (show homD P Q 0 c.1 = 0 from c.2.2) x
      rw [homD_apply, Int.negOnePow_zero, Units.val_one, one_smul, sub_eq_zero] at h
      exact h.symm⟩

namespace SemifreeModule

variable (L : SemifreeModule A)

/-- Suspension is linear up to sign. -/
theorem suspend_smul_of_mem (n : ℤ) {e : ℤ} {a : A.carrier} (ha : a ∈ A.deg e)
    (x : L.basis →₀ A.carrier) :
    L.suspend n (a • x) = ((n * e).negOnePow : ℤ) • a • L.suspend n x := by
  rw [suspend_smul, Twist.twistPow_apply n ha, smul_assoc]

/-- The identification of a module with its shift, a cycle. -/
def toShift (n : ℤ) : homCycles L.toDGModule (L.shift n).toDGModule n :=
  ⟨L.suspend n, ⟨fun hx => L.suspend_mem n hx, fun ha x => L.suspend_smul_of_mem n ha x⟩,
    AddMonoidHom.ext fun x => sub_eq_zero.2 (L.extendD_suspend n x)⟩

/-- The identification of the shift of a module with the module, a cycle. -/
def ofShift {n m : ℤ} (h : n + m = 0) : homCycles (L.shift n).toDGModule L.toDGModule m :=
  ⟨L.suspend n, ⟨fun {l} (x : L.basis →₀ A.carrier) hx (i : L.basis) => by
      have hi := Twist.twistPow_mem n (hx i)
      rw [show l - (L.shift n).degree i = l + m - L.degree i by
        rw [show (L.shift n).degree i = L.degree i + n from rfl]; omega] at hi
      exact hi,
    fun {e a} ha x => by
      refine (L.suspend_smul_of_mem n ha x).trans ?_
      obtain rfl : m = -n := by omega
      rw [neg_mul, Int.negOnePow_neg]
      rfl⟩,
    AddMonoidHom.ext fun (x : L.basis →₀ A.carrier) => sub_eq_zero.2 (by
      obtain rfl : m = -n := by omega
      rw [Int.negOnePow_neg]
      have h₁ := L.extendD_suspend n (L.suspend n x)
      rw [suspend_suspend] at h₁
      refine Eq.trans ?_ (congrArg (fun y => (n.negOnePow : ℤ) • L.suspend n y) h₁).symm
      rw [map_zsmul, suspend_suspend, smul_smul, ← Units.val_mul, Int.units_mul_self,
        Units.val_one, one_smul]
      rfl)⟩

variable {L} {M N : SemifreeModule A}

/-- The map into the shift given by a cycle. -/
def toShiftHom {n m : ℤ} (h : m + n = 0) (c : homCycles M.toDGModule N.toDGModule n) :
    M.toDGModule ⟶ (N.shift m).toDGModule :=
  homOfCycle ⟨(N.toShift m).1.comp c.1, comp_mem_homCycles (by omega) (N.toShift m).2 c.2⟩

/-- The shift of a map. -/
def shiftHom (n : ℤ) (f : M.toDGModule ⟶ N.toDGModule) :
    (M.shift n).toDGModule ⟶ (N.shift n).toDGModule :=
  toShiftHom (add_neg_cancel n) ⟨f.toLinearMap.toAddMonoidHom.comp
    (M.ofShift (add_neg_cancel n)).1, comp_mem_homCycles (by omega) (homCycleOfHom f).2
      (M.ofShift (add_neg_cancel n)).2⟩

section

variable (M : SemifreeModule A)

/-- Modules on the same generators agree if their degrees and differentials do. -/
private theorem shift_eq {N : SemifreeModule A} {n : ℤ} {d : N.basis → ℤ}
    {δ : N.basis → (N.basis →₀ A.carrier)} {h₁ h₂ h₃} (hd : ∀ i, N.degree i + n = d i)
    (hδ : ∀ i, N.shiftDifferential n i = δ i) :
    N.shift n = ⟨N.basis, d, N.rank, δ, h₁, h₂, h₃⟩ := by
  obtain rfl := funext hδ
  obtain rfl := funext hd
  rfl

theorem suspend_zero (x : M.basis →₀ A.carrier) : M.suspend 0 x = x := by
  ext j
  simp [suspend, Twist.twistPow]

theorem suspend_suspend_add (n m : ℤ) (x : M.basis →₀ A.carrier) :
    M.suspend m (M.suspend n x) = M.suspend (n + m) x := by
  ext j
  simp [suspend, Twist.twistPow_twistPow, add_comm n]

theorem suspend_gen (n : ℤ) (i : M.basis) : M.suspend n (M.gen i).val = (M.gen i).val := by
  refine (M.suspend_single n i 1).trans ?_
  rw [Twist.twistPow_apply n (SetLike.one_mem_graded A.deg), mul_zero, Int.negOnePow_zero,
    Units.val_one, one_smul]
  rfl

theorem shift_zero : M.shift 0 = M :=
  shift_eq (fun _ => add_zero _) fun i => by
    rw [shiftDifferential, suspend_zero, Int.negOnePow_zero, Units.val_one, one_smul]

theorem shift_shift (n m : ℤ) : (M.shift n).shift m = M.shift (n + m) :=
  shift_eq (fun _ => add_assoc _ _ _) fun (i : M.basis) => by
    show (m.negOnePow : ℤ) • M.suspend m ((n.negOnePow : ℤ) • M.suspend n (M.differential i)) =
      ((n + m).negOnePow : ℤ) • M.suspend (n + m) (M.differential i)
    rw [map_zsmul, suspend_suspend_add, smul_smul, ← Units.val_mul, ← Int.negOnePow_add,
      add_comm m]

theorem toBaseChange_suspend (φ : A ⟶ B) (n : ℤ) (x : M.basis →₀ A.carrier) :
    M.toBaseChange φ (M.suspend n x) = (M.baseChange φ).suspend n (M.toBaseChange φ x) :=
  Finsupp.ext fun i => twistPow_map φ n (x i)

theorem baseChangeHom_shiftHom_gen (φ : A ⟶ B) (n : ℤ) {N : SemifreeModule A}
    (f : M.toDGModule ⟶ N.toDGModule) (i : M.basis) :
    (baseChangeHom φ (shiftHom n f)).toLinearMap (((M.shift n).baseChange φ).gen i).val =
      (shiftHom n (baseChangeHom φ f)).toLinearMap (((M.baseChange φ).shift n).gen i).val := by
  refine (baseChangeHom_gen φ (shiftHom n f) i).trans ?_
  refine (congrArg (fun y => N.toBaseChange φ (N.suspend n (f.toLinearMap y)))
    (M.suspend_gen n i)).trans ?_
  refine (N.toBaseChange_suspend φ n _).trans ?_
  refine congrArg ((N.baseChange φ).suspend n) ?_
  refine (baseChangeHom_gen φ f i).symm.trans ?_
  exact congrArg (baseChangeHom φ f).toLinearMap ((M.baseChange φ).suspend_gen n i).symm

theorem shift_baseChange (φ : A ⟶ B) (n : ℤ) :
    (M.baseChange φ).shift n = (M.shift n).baseChange φ :=
  shift_eq (fun _ => rfl) fun (i : M.basis) => by
    refine (congrArg ((n.negOnePow : ℤ) • ·) (M.toBaseChange_suspend φ n _).symm).trans ?_
    exact (map_zsmul (M.toBaseChange φ) _ _).symm

end

end SemifreeModule

namespace SemifreeModuleCat

open SemifreeModule

/-- An equality of modules keeps the elements. -/
theorem eqToHom_apply {M N : SemifreeModuleCat A} (h : M = N)
    (x : SemifreeModule.basis M →₀ A.carrier) : HEq ((eqToHom h).hom.toLinearMap x) x := by
  subst h
  rfl

variable (A) in
/-- The shift by `n` of semifree modules. -/
def shiftEndofunctor (n : ℤ) : SemifreeModuleCat A ⥤ SemifreeModuleCat A where
  obj M := SemifreeModule.shift M n
  map f := InducedCategory.homMk (shiftHom n f.hom)
  map_id M := InducedCategory.hom_ext (DGModule.hom_ext fun x =>
    SemifreeModule.suspend_suspend M n x)
  map_comp {_ N P} _ g := InducedCategory.hom_ext (DGModule.hom_ext fun _ =>
    congrArg (fun y => SemifreeModule.suspend P n (g.hom.toLinearMap y))
      (SemifreeModule.suspend_suspend N n _).symm)

theorem shiftEndofunctor_zero_obj (M : SemifreeModuleCat A) :
    (shiftEndofunctor A 0).obj M = M :=
  SemifreeModule.shift_zero M

theorem shiftEndofunctor_add_obj (n m : ℤ) (M : SemifreeModuleCat A) :
    (shiftEndofunctor A (n + m)).obj M =
      (shiftEndofunctor A m).obj ((shiftEndofunctor A n).obj M) :=
  (SemifreeModule.shift_shift M n m).symm

variable (A) in
/-- The shifts of semifree modules are coherent. -/
def shiftCore : ShiftMkCore (SemifreeModuleCat A) ℤ where
  F := shiftEndofunctor A
  zero := NatIso.ofComponents (fun M => eqToIso (shiftEndofunctor_zero_obj M)) fun {M N} f => by
    refine InducedCategory.hom_ext (DGModule.hom_ext fun (x : SemifreeModule.basis M →₀ _) => ?_)
    refine (eq_of_heq (eqToHom_apply (shiftEndofunctor_zero_obj N) _)).trans ?_
    refine (SemifreeModule.suspend_zero N _).trans ?_
    refine (congrArg f.hom.toLinearMap (SemifreeModule.suspend_zero M x)).trans ?_
    exact congrArg f.hom.toLinearMap
      (eq_of_heq (eqToHom_apply (shiftEndofunctor_zero_obj M) x)).symm
  add n m := NatIso.ofComponents (fun M => eqToIso (shiftEndofunctor_add_obj n m M))
    fun {M N} f => by
      refine InducedCategory.hom_ext (DGModule.hom_ext fun (x : SemifreeModule.basis M →₀ _) => ?_)
      refine (eq_of_heq (eqToHom_apply (shiftEndofunctor_add_obj n m N) _)).trans ?_
      refine (SemifreeModule.suspend_suspend_add N n m _).symm.trans ?_
      refine congrArg (fun y => SemifreeModule.suspend N m (SemifreeModule.suspend N n
        (f.hom.toLinearMap y))) ?_
      refine Eq.trans ?_ (congrArg (fun y => SemifreeModule.suspend M n
        (SemifreeModule.suspend M m y))
          (eq_of_heq (eqToHom_apply (shiftEndofunctor_add_obj n m M) x)).symm)
      exact (congrArg (fun l => SemifreeModule.suspend M l x) (add_comm n m)).trans
        (SemifreeModule.suspend_suspend_add M m n x).symm
  assoc_hom_app n m l M :=
    (congrArg (eqToHom (shiftEndofunctor_add_obj (n + m) l M) ≫ ·)
      (eqToHom_map (shiftEndofunctor A l) (shiftEndofunctor_add_obj n m M))).trans
        ((eqToHom_trans _ _).trans ((congrArg (_ ≫ ·) (eqToHom_trans
          (shiftEndofunctor_add_obj n (m + l) M)
          (shiftEndofunctor_add_obj m l ((shiftEndofunctor A n).obj M)))).trans
            (eqToHom_trans _ _)).symm)
  zero_add_hom_app n M := ((congrArg (_ ≫ ·) (eqToHom_map (shiftEndofunctor A n)
    (shiftEndofunctor_zero_obj M).symm)).trans (eqToHom_trans _ _)).symm
  add_zero_hom_app n M :=
    (eqToHom_trans _ (shiftEndofunctor_zero_obj ((shiftEndofunctor A n).obj M)).symm).symm

instance : HasShift (SemifreeModuleCat A) ℤ :=
  hasShiftMk _ _ (shiftCore A)

/-- The shift by zero, as an equality. -/
theorem obj_shift_zero (M : SemifreeModuleCat A) : M⟦(0 : ℤ)⟧ = M :=
  SemifreeModule.shift_zero M

/-- The shift by a sum, as an equality. -/
theorem obj_shift_add (M : SemifreeModuleCat A) (n m : ℤ) : M⟦n + m⟧ = M⟦n⟧⟦m⟧ :=
  (SemifreeModule.shift_shift M n m).symm

section BaseChange

variable (φ : A ⟶ B)

/-- Base change of semifree modules, a functor. -/
def baseChangeFunctor : SemifreeModuleCat A ⥤ SemifreeModuleCat B where
  obj M := SemifreeModule.baseChange M φ
  map f := InducedCategory.homMk (SemifreeModule.baseChangeHom φ f.hom)
  map_id _ := InducedCategory.hom_ext (SemifreeModule.baseChangeHom_id φ)
  map_comp f g := InducedCategory.hom_ext (SemifreeModule.baseChangeHom_comp φ f.hom g.hom)

theorem baseChangeFunctor_shift_obj (n : ℤ) (M : SemifreeModuleCat A) :
    (baseChangeFunctor φ).obj ((shiftFunctor _ n).obj M) =
      (shiftFunctor _ n).obj ((baseChangeFunctor φ).obj M) :=
  (SemifreeModule.shift_baseChange M φ n).symm

theorem eqToHom_baseChange_shift_apply (n : ℤ) (M : SemifreeModuleCat A)
    (x : SemifreeModule.basis M →₀ B.carrier) :
    (eqToHom (baseChangeFunctor_shift_obj φ n M)).hom.toLinearMap x = x :=
  eq_of_heq (eqToHom_apply (baseChangeFunctor_shift_obj φ n M) x)

/-- Base change commutes with the shift. -/
def baseChangeShiftIso (n : ℤ) :
    shiftFunctor (SemifreeModuleCat A) n ⋙ baseChangeFunctor φ ≅
      baseChangeFunctor φ ⋙ shiftFunctor (SemifreeModuleCat B) n :=
  NatIso.ofComponents (fun M => eqToIso (baseChangeFunctor_shift_obj φ n M)) fun {M N} f => by
    refine InducedCategory.hom_ext (SemifreeModule.hom_ext _ fun (i : SemifreeModule.basis M) => ?_)
    have h₁ := eqToHom_baseChange_shift_apply φ n N
      (((baseChangeFunctor φ).map ((shiftFunctor _ n).map f)).hom.toLinearMap
        (SemifreeModule.gen (SemifreeModule.baseChange (SemifreeModule.shift M n) φ) i).val)
    have h₂ := eqToHom_baseChange_shift_apply φ n M
      (SemifreeModule.gen (SemifreeModule.baseChange (SemifreeModule.shift M n) φ) i).val
    exact h₁.trans ((SemifreeModule.baseChangeHom_shiftHom_gen M φ n f.hom i).trans
      (congrArg (shiftHom n (SemifreeModule.baseChangeHom φ f.hom)).toLinearMap h₂).symm)

instance : (baseChangeFunctor φ).CommShift ℤ where
  commShiftIso := baseChangeShiftIso φ
  commShiftIso_zero := by
    ext M : 3
    rw [Functor.CommShift.isoZero_hom_app]
    exact ((congrArg (· ≫ eqToHom (shiftEndofunctor_zero_obj ((baseChangeFunctor φ).obj M)).symm)
      (eqToHom_map (baseChangeFunctor φ) (shiftEndofunctor_zero_obj M))).trans
        (eqToHom_trans _ _)).symm
  commShiftIso_add a b := by
    ext M : 3
    rw [Functor.CommShift.isoAdd_hom_app]
    let p := shiftEndofunctor_add_obj a b M
    let q := baseChangeFunctor_shift_obj φ b ((shiftFunctor _ a).obj M)
    let r := baseChangeFunctor_shift_obj φ a M
    let t := (shiftEndofunctor_add_obj a b ((baseChangeFunctor φ).obj M)).symm
    refine Eq.symm ((congrArg₂ (fun x y => x ≫ eqToHom q ≫ y ≫ eqToHom t)
      (eqToHom_map (baseChangeFunctor φ) p)
      (eqToHom_map (shiftFunctor (SemifreeModuleCat B) b) r)).trans ?_)
    exact (congrArg (_ ≫ ·) ((congrArg (_ ≫ ·) (eqToHom_trans _ _)).trans
      (eqToHom_trans _ _))).trans (eqToHom_trans _ _)

end BaseChange

end SemifreeModuleCat

end DerivedGeometry
