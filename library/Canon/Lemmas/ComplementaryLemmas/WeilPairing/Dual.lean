import Canon.AlgebraicGeometry.AbelianVariety.Isogeny
import Canon.Lemmas.ComplementaryLemmas.WeilPairing.Value
import Canon.Lemmas.ClassicalLanglands.Connection.GlobalFunctions
import Canon.Lemmas.ClassicalLanglands.Mukai.Biextension
import Canon.Lemmas.FurtherNotions.AbelianVariety.Properties
import Canon.NumberTheory.ClassFieldTheory.SplitPrime

/-!
# The Weil pairing of an abelian variety with its dual

Let `(B, P)` be the dual of an abelian variety `A` over a field `K`. A point `y` of `B` with
`y^n = 1` is a line bundle on `A` with trivial inverse image under multiplication by `n`, so it
pairs with the points `x` of `A` with `x^n = 1`. Its values are `n`-th roots of unity.

## Main definitions and results

* `ComplementaryLemmas.WeilPairing.hasBaseFunctions_geometricPoint`: functions on `A` are constants.
* `ComplementaryLemmas.WeilPairing.dualValue`: the Weil pairing `e_n(x, y)`.
* `ComplementaryLemmas.WeilPairing.tatePairing`: the Weil pairing of the adelic Tate modules.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj TopologicalSpace Opposite
  AlgebraicGeometry AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.Modules

noncomputable section

namespace ComplementaryLemmas.WeilPairing

variable {K : Type u} [Field K] {A B S : Over (Spec (CommRingCat.of K))} [GrpObj A]
  [IsAbelianVariety A] [GrpObj B]

/-- The functions of an abelian variety over the algebraic closure are constants. -/
theorem hasBaseFunctions_geometricPoint : HasBaseFunctions A (geometricPointOver K) := by
  have := FurtherNotions.AbelianVariety.geometricallyIntegral_of_isAbelianVariety A
  have h₁ : IsIntegral (A ⊗ geometricPointOver K).left :=
    inferInstanceAs (IsIntegral (Limits.pullback A.hom
      (Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))))))
  let f : (A ⊗ geometricPointOver K).left ⟶ Spec (CommRingCat.of (AlgebraicClosure K)) :=
    (snd A (geometricPointOver K)).left
  have h₂ : IsProper f := inferInstanceAs (IsProper (Limits.pullback.snd A.hom
      (Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))))))
  exact (bijective_appTop_of_universallyClosed f).2

section Points

variable {P : RigidifiedLineBundle η[A] B}

variable (P) in
/-- The class of the line bundle on `A × S` given by an `S`-point of the dual. -/
def pointClass (b : S ⟶ B) : (A ⊗ S).left.LineClass :=
  classAt P (fst A S) (snd A S ≫ b)

omit [IsAbelianVariety A] in
/-- The class of a product of points. -/
theorem pointClass_mul (hT : P.IsTensorLaw) (b b' : S ⟶ B) :
    pointClass P (b * b') = pointClass P b * pointClass P b' := by
  rw [pointClass, MonObj.comp_mul, hT.classAt_mul_right]
  rfl

omit [IsAbelianVariety A] in
theorem pointClass_pow (hT : P.IsTensorLaw) (b : S ⟶ B) (n : ℕ) :
    pointClass P (b ^ n) = pointClass P b ^ n := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero, pointClass, MonObj.comp_one]
    exact hT.classAt_one_right _
  | succ n ih => rw [pow_succ, pow_succ, pointClass_mul hT, ih]

theorem classAt_pow_left [IsAbelianVariety B] (hP : IsDualAbelianVariety A B P)
    (hT : P.IsTensorLaw) {T : Over (Spec (CommRingCat.of K))} (a : T ⟶ A) (b : T ⟶ B) (n : ℕ) :
    classAt P (a ^ n) b = classAt P a b ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, classAt_one_left]
  | succ n ih => rw [pow_succ, pow_succ, hP.classAt_mul_left hT, ih]

/-- A point of the dual of order dividing `n` is a line bundle with trivial inverse image under
multiplication by `n`. -/
theorem along_power_pointClass [IsAbelianVariety B] (hP : IsDualAbelianVariety A B P)
    (hT : P.IsTensorLaw) {b : S ⟶ B} {n : ℕ} (hb : b ^ n = 1) :
    LineClass.along (power A S n) (pointClass P b) = 1 := by
  rw [pointClass, along_classAt, power_fst, power_snd_assoc, classAt_pow_left hP hT]
  change pointClass P b ^ n = 1
  rw [← pointClass_pow hT, hb, pointClass, MonObj.comp_one]
  exact hT.classAt_one_right _

end Points

section Geometric

variable {P : RigidifiedLineBundle η[A] B} [IsAbelianVariety B] [IsCommMonObj A]
  (hP : IsDualAbelianVariety A B P) (hT : P.IsTensorLaw) {x x' : geometricPointOver K ⟶ A}
  {y y' : geometricPointOver K ⟶ B} {n : ℕ}

/-- **The Weil pairing** `e_n(x, y)` of points `x` of an abelian variety and `y` of its dual, over
the algebraic closure, with `x^n = 1` and `y^n = 1`. -/
def dualValue (hx : x ^ n = 1) (hy : y ^ n = 1) : (AlgebraicClosure K)ˣ :=
  Units.map (Scheme.ΓSpecIso (CommRingCat.of (AlgebraicClosure K))).hom.hom.toMonoidHom
    (value hx (along_power_pointClass hP hT hy))

theorem dualValue_mul_left (hx : x ^ n = 1) (hx' : x' ^ n = 1) (hxx' : (x * x') ^ n = 1)
    (hy : y ^ n = 1) :
    dualValue hP hT hxx' hy = dualValue hP hT hx hy * dualValue hP hT hx' hy := by
  rw [dualValue, value_mul_left hasBaseFunctions_geometricPoint hx hx', map_mul]
  rfl

theorem dualValue_congr {m : ℕ} (hxx' : x = x') (hyy' : y = y') (hmn : m = n) (hx : x ^ m = 1)
    (hx' : x' ^ n = 1) (hy : y ^ m = 1) (hy' : y' ^ n = 1) :
    dualValue hP hT hx hy = dualValue hP hT hx' hy' := by
  subst hxx' hyy' hmn
  rfl

theorem dualValue_mul_right (hx : x ^ n = 1) (hy : y ^ n = 1) (hy' : y' ^ n = 1)
    (hyy' : (y * y') ^ n = 1) :
    dualValue hP hT hx hyy' = dualValue hP hT hx hy * dualValue hP hT hx hy' := by
  have h := value_mul_right hasBaseFunctions_geometricPoint hx (along_power_pointClass hP hT hy)
    (along_power_pointClass hP hT hy')
    (by rw [LineClass.along_mul, along_power_pointClass hP hT hy,
      along_power_pointClass hP hT hy', _root_.mul_one])
  rw [dualValue, value_congr rfl rfl hx hx (pointClass_mul hT y y') _
    (by rw [LineClass.along_mul, along_power_pointClass hP hT hy,
      along_power_pointClass hP hT hy', _root_.mul_one]), h, map_mul]
  rfl

theorem dualValue_one_left (hx : (1 : geometricPointOver K ⟶ A) ^ n = 1) (hy : y ^ n = 1) :
    dualValue hP hT hx hy = 1 := by
  have h := dualValue_mul_left hP hT hx hx (by rw [_root_.one_mul, hx]) hy
  rw [dualValue_congr hP hT (_root_.one_mul 1) rfl rfl _ hx hy hy] at h
  exact mul_eq_left.1 h.symm

theorem dualValue_pow_left (hx : x ^ n = 1) (m : ℕ) (hxm : (x ^ m) ^ n = 1) (hy : y ^ n = 1) :
    dualValue hP hT hxm hy = dualValue hP hT hx hy ^ m := by
  induction m with
  | zero =>
    exact (dualValue_congr hP hT (pow_zero x) rfl rfl _ (one_pow n) hy hy).trans
      ((dualValue_one_left hP hT _ hy).trans (pow_zero _).symm)
  | succ m ih =>
    have hm : (x ^ m) ^ n = 1 := by rw [← pow_mul, mul_comm, pow_mul, hx, one_pow]
    rw [dualValue_congr hP hT (pow_succ x m) rfl rfl _ (by rw [← pow_succ, hxm]) hy hy,
      dualValue_mul_left hP hT hm hx, ih hm, pow_succ]

/-- The Weil pairing is a root of unity. -/
theorem dualValue_pow_eq_one (hx : x ^ n = 1) (hy : y ^ n = 1) : dualValue hP hT hx hy ^ n = 1 := by
  rw [← dualValue_pow_left hP hT hx n (by rw [hx, one_pow]) hy,
    dualValue_congr hP hT hx rfl rfl _ (one_pow n) hy hy]
  exact dualValue_one_left hP hT _ hy

theorem dualValue_one_right (hx : x ^ n = 1) (hy : (1 : geometricPointOver K ⟶ B) ^ n = 1) :
    dualValue hP hT hx hy = 1 := by
  have h := dualValue_mul_right hP hT hx hy hy (by rw [_root_.one_mul, hy])
  rw [dualValue_congr hP hT rfl (_root_.one_mul 1) rfl hx hx _ hy] at h
  exact mul_eq_left.1 h.symm

/-- **Compatibility of the levels**: `e_{nm}(x, y) = e_m(x^n, y)` if `y^m = 1`. -/
theorem dualValue_level {m : ℕ} (hx : x ^ (n * m) = 1) (hxn : (x ^ n) ^ m = 1) (hy : y ^ m = 1)
    (hy' : y ^ (n * m) = 1) : dualValue hP hT hx hy' = dualValue hP hT hxn hy := by
  rw [dualValue, value_mul_level hasBaseFunctions_geometricPoint hx hxn
    (along_power_pointClass hP hT hy)]
  rfl

variable [IsCommMonObj B]

theorem dualValue_pow_right (hx : x ^ n = 1) (hy : y ^ n = 1) (m : ℕ) (hym : (y ^ m) ^ n = 1) :
    dualValue hP hT hx hym = dualValue hP hT hx hy ^ m := by
  induction m with
  | zero =>
    exact (dualValue_congr hP hT rfl (pow_zero y) rfl hx hx _ (one_pow n)).trans
      ((dualValue_one_right hP hT hx _).trans (pow_zero _).symm)
  | succ m ih =>
    have hm : (y ^ m) ^ n = 1 := by rw [← pow_mul, mul_comm, pow_mul, hy, one_pow]
    rw [dualValue_congr hP hT rfl (pow_succ y m) rfl hx hx _ (by rw [← pow_succ, hym]),
      dualValue_mul_right hP hT hx hm hy, ih hm, pow_succ]

end Geometric

section Tate

omit [IsAbelianVariety A] in
/-- The members of a compatible system of points are torsion points. -/
theorem adelicTateModule_pow_eq_one [IsCommMonObj A] (x : adelicTateModule A) (n : ℕ+) :
    x.1 n ^ (n : ℕ) = 1 := by
  have h := x.2.2 1 n
  rwa [_root_.one_mul, x.2.1] at h

variable {P : RigidifiedLineBundle η[A] B} [IsAbelianVariety B] [IsCommMonObj A] [IsCommMonObj B]
  (hP : IsDualAbelianVariety A B P) (hT : P.IsTensorLaw)

/-- The Weil pairings of the members of two compatible systems form a compatible system of roots of
unity. -/
theorem mem_rootsOfUnityLimit (x : adelicTateModule A) (y : adelicTateModule B) :
    (fun n : ℕ+ => dualValue hP hT (adelicTateModule_pow_eq_one x n)
      (adelicTateModule_pow_eq_one y n)) ∈ rootsOfUnityLimit (AlgebraicClosure K) := by
  refine ⟨fun n => (mem_rootsOfUnity _ _).2 (dualValue_pow_eq_one hP hT _ _), fun n m => ?_⟩
  have hxm := x.2.2 n m
  have hym := y.2.2 n m
  have hx := adelicTateModule_pow_eq_one x (n * m)
  have hy := adelicTateModule_pow_eq_one y (n * m)
  have hy' : y.1 n ^ ((n * m : ℕ+) : ℕ) = 1 := by
    rw [PNat.mul_coe, pow_mul, adelicTateModule_pow_eq_one, one_pow]
  have hmn : ((n * m : ℕ+) : ℕ) = (m : ℕ) * (n : ℕ) := by rw [PNat.mul_coe, mul_comm]
  have hx' : x.1 (n * m) ^ ((m : ℕ) * (n : ℕ)) = 1 := by rw [← hmn, hx]
  have hy'' : y.1 n ^ ((m : ℕ) * (n : ℕ)) = 1 := by rw [← hmn, hy']
  have hxn : (x.1 (n * m) ^ (m : ℕ)) ^ (n : ℕ) = 1 := by rw [← pow_mul, hx']
  rw [← dualValue_pow_right hP hT hx hy m (by rw [hym, hy']),
    dualValue_congr hP hT rfl hym hmn hx hx' _ hy'',
    dualValue_level hP hT hx' hxn (adelicTateModule_pow_eq_one y n)]
  exact dualValue_congr hP hT hxm rfl rfl _ _ _ _

/-- **The Weil pairing of the adelic Tate modules** of an abelian variety and its dual, with values
in the limit of the groups of roots of unity. -/
def tatePairing :
    adelicTateModule A →* adelicTateModule B →* rootsOfUnityLimit (AlgebraicClosure K) :=
  MonoidHom.mk' (fun x => MonoidHom.mk' (fun y => ⟨_, mem_rootsOfUnityLimit hP hT x y⟩)
    fun y y' => Subtype.ext (funext fun n => dualValue_mul_right hP hT
      (adelicTateModule_pow_eq_one x n) (adelicTateModule_pow_eq_one y n)
      (adelicTateModule_pow_eq_one y' n) (adelicTateModule_pow_eq_one (y * y') n)))
    fun x x' => MonoidHom.ext fun y => Subtype.ext (funext fun n => dualValue_mul_left hP hT
      (adelicTateModule_pow_eq_one x n) (adelicTateModule_pow_eq_one x' n)
      (adelicTateModule_pow_eq_one (x * x') n) (adelicTateModule_pow_eq_one y n))

end Tate

end ComplementaryLemmas.WeilPairing
