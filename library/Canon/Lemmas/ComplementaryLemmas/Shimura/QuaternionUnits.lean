import Canon.Lemmas.ComplementaryLemmas.Shimura.Corepresentable
import Mathlib.Algebra.Category.CommAlgCat.Monoidal
import Mathlib.Algebra.Category.Grp.Adjunctions
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.QuaternionBasis

/-!
# The units of the Hamilton quaternions as a group scheme

The functor `A ↦ ℍ[A]ˣ` on algebras over a ring `k` is an affine group scheme, and over an ordered
field every cocharacter of it is central.
-/

noncomputable section

universe u

open CategoryTheory
open scoped Quaternion LaurentPolynomial

namespace ComplementaryLemmas.QuaternionGroup

section Map

variable {A B : Type*} [CommRing A] [CommRing B]

/-- The map of quaternions given by a map of their coordinates. -/
def mapFun (f : A → B) (x : ℍ[A]) : ℍ[B] := ⟨f x.re, f x.imI, f x.imJ, f x.imK⟩

section

variable (f : A → B) (x : ℍ[A])

@[simp] theorem re_mapFun : (mapFun f x).re = f x.re := rfl

@[simp] theorem imI_mapFun : (mapFun f x).imI = f x.imI := rfl

@[simp] theorem imJ_mapFun : (mapFun f x).imJ = f x.imJ := rfl

@[simp] theorem imK_mapFun : (mapFun f x).imK = f x.imK := rfl

end

variable (f : A →+* B) (x : ℍ[A])

/-- The map of quaternions given by a map of their coordinates, as a ring homomorphism. -/
def map : ℍ[A] →+* ℍ[B] where
  toFun := mapFun f
  map_one' := by ext <;> simp
  map_mul' x y := by ext <;> simp
  map_zero' := by ext <;> simp
  map_add' x y := by ext <;> simp

@[simp] theorem re_map : (map f x).re = f x.re := rfl

@[simp] theorem imI_map : (map f x).imI = f x.imI := rfl

@[simp] theorem imJ_map : (map f x).imJ = f x.imJ := rfl

@[simp] theorem imK_map : (map f x).imK = f x.imK := rfl

end Map

variable (k : Type u) [CommRing k]

/-- The group scheme `A ↦ ℍ[A]ˣ`. -/
def units : CommAlgCat.{u} k ⥤ GrpCat.{u} where
  obj A := GrpCat.of ℍ[A]ˣ
  map f := GrpCat.ofHom (Units.map (map f.hom.toRingHom))

section Corepresentable

/-- A quaternion whose norm is invertible is invertible. -/
def unitOfNormSq {A : Type*} [CommRing A] (q : ℍ[A]) (v : Aˣ) (h : Quaternion.normSq q = v) :
    ℍ[A]ˣ where
  val := q
  inv := (v⁻¹ : Aˣ).val • star q
  val_inv := by
    rw [mul_smul_comm, Quaternion.self_mul_star, h, Quaternion.smul_coe, Units.inv_mul,
      Quaternion.coe_one]
  inv_val := by
    rw [smul_mul_assoc, Quaternion.star_mul_self, h, Quaternion.smul_coe, Units.inv_mul,
      Quaternion.coe_one]

/-- The norm of the universal quaternion. -/
def universalNorm : MvPolynomial (Fin 4) k := .X 0 ^ 2 + .X 1 ^ 2 + .X 2 ^ 2 + .X 3 ^ 2

/-- The coordinate ring of the group scheme. -/
abbrev CoordRing : Type u := Localization.Away (universalNorm k)

/-- The universal unit. -/
def universalUnit : ℍ[CoordRing k]ˣ :=
  unitOfNormSq (map (algebraMap (MvPolynomial (Fin 4) k) (CoordRing k)) ⟨.X 0, .X 1, .X 2, .X 3⟩)
    (IsLocalization.Away.algebraMap_isUnit (universalNorm k)).unit (by
      simp only [Quaternion.normSq_def', universalNorm, IsUnit.unit_spec, map_add, map_pow]
      rfl)

instance : (units k ⋙ forget GrpCat).IsCorepresentable := by
  refine isCorepresentable_of_bijective (units k) (R := .of k (CoordRing k)) (universalUnit k)
    fun A => ⟨fun f g h => ?_, fun q => ?_⟩
  · have h' : map f.hom.toRingHom (universalUnit k).1 = map g.hom.toRingHom (universalUnit k).1 :=
      congrArg Units.val h
    refine CommAlgCat.hom_ext (IsLocalization.algHom_ext (.powers (universalNorm k))
      (MvPolynomial.algHom_ext fun i => ?_))
    fin_cases i
    · exact congrArg QuaternionAlgebra.re h'
    · exact congrArg QuaternionAlgebra.imI h'
    · exact congrArg QuaternionAlgebra.imJ h'
    · exact congrArg QuaternionAlgebra.imK h'
  · let q' : ℍ[A]ˣ := q
    let p := MvPolynomial.aeval (R := k) ![q'.1.re, q'.1.imI, q'.1.imJ, q'.1.imK]
    have hp : ∀ y : Submonoid.powers (universalNorm k), IsUnit (p y) := by
      rintro ⟨_, n, rfl⟩
      have : p (universalNorm k) = Quaternion.normSq q'.1 := by
        simp [p, universalNorm, Quaternion.normSq_def']
      simpa [this] using (q'.isUnit.map Quaternion.normSq).pow n
    have h (i : Fin 4) : IsLocalization.liftAlgHom (S := CoordRing k) hp
        (algebraMap (MvPolynomial (Fin 4) k) _ (.X i)) =
          ![q'.1.re, q'.1.imI, q'.1.imJ, q'.1.imK] i := by
      rw [IsLocalization.liftAlgHom_apply, IsLocalization.lift_eq]
      exact MvPolynomial.aeval_X _ i
    exact ⟨CommAlgCat.ofHom (IsLocalization.liftAlgHom hp),
      Units.ext (Quaternion.ext _ _ (h 0) (h 1) (h 2) (h 3))⟩

end Corepresentable

section Anisotropic

variable (K : Type u) [Field K]

/-- The map of Laurent polynomials that takes `T` to the unit `u`. -/
def laurentMap {A : Type*} [CommRing A] [Algebra K A] (u : Aˣ) : K[T;T⁻¹] →ₐ[K] A where
  __ := LaurentPolynomial.eval₂ (algebraMap K A) u
  commutes' r := by
    change LaurentPolynomial.eval₂ (algebraMap K A) u (algebraMap K K[T;T⁻¹] r) = _
    rw [← LaurentPolynomial.C_eq_algebraMap, LaurentPolynomial.eval₂_C]

theorem laurentMap_T {A : Type*} [CommRing A] [Algebra K A] (u : Aˣ) (n : ℤ) :
    laurentMap K u (.T n) = (u ^ n).val :=
  LaurentPolynomial.eval₂_T _ _ n

/-- The unit `T`. -/
def unitT : K[T;T⁻¹]ˣ := (AddMonoidAlgebra.of K ℤ).toHomUnits (.ofAdd 1)

theorem unitT_zpow (n : ℤ) : (unitT K ^ n).val = .T n := by
  rw [unitT, ← map_zpow, ← ofAdd_zsmul, smul_eq_mul, mul_one]
  rfl

theorem map_laurentMap_unitT {A : Type*} [CommRing A] [Algebra K A] (u : Aˣ) :
    Units.map (laurentMap K u) (unitT K) = u :=
  Units.ext ((laurentMap_T K u 1).trans (by simp))

variable {K}

/-- The substitution `T ↦ a T` multiplies the coefficient of `Tⁿ` by `aⁿ`. -/
theorem coeff_laurentMap (a : Kˣ) (f : K[T;T⁻¹]) (n : ℤ) :
    (laurentMap K (Units.map (algebraMap K K[T;T⁻¹]) a * unitT K) f).coeff n =
      (a ^ n).val * f.coeff n := by
  induction f using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp, hq, mul_add]
  | C_mul_T m b =>
    have h : ((Units.map (algebraMap K K[T;T⁻¹] : K →* K[T;T⁻¹]) a) ^ m).val =
        LaurentPolynomial.C (a ^ m).val := by
      rw [← map_zpow]
      rfl
    rw [map_mul, laurentMap_T, LaurentPolynomial.C_eq_algebraMap, AlgHom.commutes, mul_zpow,
      Units.val_mul, unitT_zpow, h, ← LaurentPolynomial.C_eq_algebraMap, ← mul_assoc, ← map_mul,
      ← LaurentPolynomial.single_eq_C_mul_T, ← LaurentPolynomial.single_eq_C_mul_T]
    rw [AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single, Finsupp.single_apply,
      Finsupp.single_apply]
    split_ifs with hmn
    · rw [hmn, mul_comm]
    · rw [mul_zero]

/-- A linear form commutes with the product by a constant quaternion. -/
theorem mapFun_map_mul {A : Type*} [CommRing A] [Algebra K A] (l : A →ₗ[K] K) (q : ℍ[K])
    (x : ℍ[A]) : mapFun l (map (algebraMap K A) q * x) = q * mapFun l x := by
  have h (a : K) (f : A) : l (algebraMap K A a * f) = a * l f := by
    rw [← Algebra.smul_def, map_smul, smul_eq_mul]
  ext <;> simp [h]

variable (K) in
/-- The multiplicative group `A ↦ Aˣ`. -/
abbrev unitGroup : CommAlgCat.{u} K ⥤ GrpCat.{u} :=
  forget₂ (CommAlgCat.{u} K) CommRingCat.{u} ⋙ forget₂ CommRingCat CommMonCat ⋙
    forget₂ CommMonCat MonCat ⋙ MonCat.units

/-- A cocharacter of the units of the quaternions, at a unit of an algebra. -/
def cocharacter (μ : unitGroup K ⟶ units K) (A : Type u) [CommRing A] [Algebra K A] :
    Aˣ →* ℍ[A]ˣ := (μ.app (.of K A)).hom

theorem cocharacter_map (μ : unitGroup K ⟶ units K) {A B : Type u} [CommRing A]
    [Algebra K A] [CommRing B] [Algebra K B] (f : A →ₐ[K] B) (u : Aˣ) :
    (cocharacter μ B (Units.map f u)).1 = map f.toRingHom (cocharacter μ A u).1 :=
  congrArg Units.val (ConcreteCategory.congr_hom (μ.naturality (CommAlgCat.ofHom f)) u)

/-- Over an ordered field every cocharacter of the units of the quaternions is central. -/
theorem commute_cocharacter [LinearOrder K] [IsStrictOrderedRing K] (μ : unitGroup K ⟶ units K)
    (A : CommAlgCat.{u} K) (t : Aˣ) (y : ℍ[A]ˣ) : Commute (cocharacter μ A t) y := by
  let x := (cocharacter μ K[T;T⁻¹] (unitT K)).1
  let two : Kˣ := Units.mk0 2 two_ne_zero
  let c (n : ℤ) : K[T;T⁻¹] →ₗ[K] K :=
    { toFun f := f.coeff n, map_add' _ _ := rfl, map_smul' _ _ := rfl }
  have h1 (n : ℤ) : (two ^ n).val • mapFun (c n) x = (cocharacter μ K two).1 * mapFun (c n) x := by
    have h2 : map (laurentMap K (Units.map (algebraMap K K[T;T⁻¹]) two * unitT K)).toRingHom x =
        map (algebraMap K K[T;T⁻¹]) (cocharacter μ K two).1 * x := by
      rw [← cocharacter_map, map_laurentMap_unitT, map_mul, Units.val_mul]
      exact congrArg (· * x) (cocharacter_map μ (Algebra.ofId K K[T;T⁻¹]) two)
    rw [← mapFun_map_mul, ← h2]
    ext <;> exact (coeff_laurentMap two _ n).symm
  obtain ⟨n, hn⟩ : ∃ n, mapFun (c n) x ≠ 0 := by
    by_contra! h
    refine (cocharacter μ K[T;T⁻¹] (unitT K)).ne_zero (Quaternion.ext _ _ ?_ ?_ ?_ ?_) <;>
      refine LaurentPolynomial.ext fun n => ?_
    · exact congrArg QuaternionAlgebra.re (h n)
    · exact congrArg QuaternionAlgebra.imI (h n)
    · exact congrArg QuaternionAlgebra.imJ (h n)
    · exact congrArg QuaternionAlgebra.imK (h n)
  have h2 {m : ℤ} (hm : mapFun (c m) x ≠ 0) : (cocharacter μ K two).1 = ((2 : K) ^ m : K) := by
    refine mul_right_cancel₀ hm ((h1 m).symm.trans ?_)
    rw [← Quaternion.coe_mul_eq_smul, Units.val_zpow_eq_zpow_val]
    rfl
  have h3 (m : ℤ) (hm : m ≠ n) : mapFun (c m) x = 0 := by
    by_contra h
    exact hm (zpow_right_injective₀ two_pos one_lt_two.ne'
      (Quaternion.coe_injective ((h2 h).symm.trans (h2 hn))))
  have h4 : map (laurentMap K (1 : Kˣ)).toRingHom x = 1 := by
    rw [← cocharacter_map, map_laurentMap_unitT, map_one, Units.val_one]
  have h5 (f : K[T;T⁻¹]) (hf : ∀ m ≠ n, f.coeff m = 0) (hf' : laurentMap K (1 : Kˣ) f = 0) :
      f = 0 := by
    have h6 : f = .single n (f.coeff n) := LaurentPolynomial.ext fun m => by
      rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      split_ifs with h
      · rw [h]
      · exact hf m (Ne.symm h)
    rw [h6, LaurentPolynomial.single_eq_C_mul_T, map_mul, laurentMap_T,
      LaurentPolynomial.C_eq_algebraMap, AlgHom.commutes, one_zpow, Units.val_one, mul_one] at hf'
    rw [h6, show f.coeff n = 0 from hf', AddMonoidAlgebra.single_zero]
  have hI : x.imI = 0 := h5 _ (fun m hm => congrArg QuaternionAlgebra.imI (h3 m hm))
    (congrArg QuaternionAlgebra.imI h4)
  have hJ : x.imJ = 0 := h5 _ (fun m hm => congrArg QuaternionAlgebra.imJ (h3 m hm))
    (congrArg QuaternionAlgebra.imJ h4)
  have hK : x.imK = 0 := h5 _ (fun m hm => congrArg QuaternionAlgebra.imK (h3 m hm))
    (congrArg QuaternionAlgebra.imK h4)
  have h6 : (cocharacter μ A t).1 = (laurentMap K t x.re : A) := by
    rw [← map_laurentMap_unitT K t, cocharacter_map, map_laurentMap_unitT]
    ext <;> simp [x, hI, hJ, hK]
  have h7 (z : ℍ[A]ˣ) : cocharacter μ A t * z = z * cocharacter μ A t := by
    refine Units.ext ?_
    rw [Units.val_mul, Units.val_mul, h6]
    exact Quaternion.coe_commutes _ _
  exact h7 y

end Anisotropic

end ComplementaryLemmas.QuaternionGroup
