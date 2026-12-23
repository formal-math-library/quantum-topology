import Canon.Algebra.Vertex.FieldTheory.Basic
import Canon.AlgebraicGeometry.Prestack.QuasiCoherent
import Canon.InfinityCat.SymmetricMonoidalFunctor
import Canon.InfinityCat.UnitAndTensor
import Canon.Lemmas.InfinityCat.UnderlyingMap
import Mathlib.Algebra.Vertex.VertexOperator
import Mathlib.CategoryTheory.Monoidal.Cartesian.FunctorCategory
import Mathlib.RingTheory.Derivation.Basic

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial SSet

namespace AlgebraicGeometry

variable {V : SSet.{u + 1}} {μ : V.MonoidalData}

/-- An ∞-category `C` over `QCoh(X)` (`X = S` affine): a quasi-category with a functor
`oblv : C → QCoh(X)` and a unit object lying over `O_X`. For `C = ComAlg(D-mod(X))`, `oblv` is
`oblv_l ∘ oblv^{ComAlg}` and the unit is `O_X` with its canonical `D`-algebra structure.
See more: GLC II (Kac–Moody localization and the FLE), §B.4.4. -/
structure QCohOver (Q : AffineQCoh.{w} V μ) (S : AffineScheme.{u}) where
  /-- The underlying simplicial set of `C`, e.g. `ComAlg(D-mod(X))`. -/
  carrier : SSet.{u + 1}
  /-- `C` is an ∞-category. -/
  quasicategory : carrier.Quasicategory
  /-- The functor `oblv : C → QCoh(X)`, e.g. `oblv_l ∘ oblv^{ComAlg}`. -/
  oblv : carrier ⟶ (Q.modules S).cat.carrier
  /-- The unit object of `C`, e.g. `O_X` with its canonical `D`-algebra structure. -/
  unit : carrier _⦋0⦌
  /-- The unit lies over `O_X`: `oblv(unit) = O_X`. -/
  oblv_unit : oblv.app _ unit = (Q.modules S).point

namespace QCohOver
variable {Q : AffineQCoh.{w} V μ} {S : AffineScheme.{u}} (C : QCohOver Q S)

/-- `A ∈ C` is *connective*: `oblv(A) ∈ QCoh(X)^{≤0}`.
See more: GLC II (Kac–Moody localization and the FLE), §B.4.4. -/
def IsConnective (A : C.carrier _⦋0⦌) : Prop := (Q.t S).le 0 (C.oblv.app _ A)

/-- `C^{≤0} = C ×_{QCoh(X)} QCoh(X)^{≤0}`, the full subcategory of connective objects.
See more: GLC II (Kac–Moody localization and the FLE), §B.4.4. -/
abbrev conn : C.carrier.Subcomplex := C.carrier.fullSubcomplex C.IsConnective

/-- `A ∈ C` is *connective and `n`-coconnective*: `oblv(A) ∈ QCoh(X)^{≤0,≥-n}`.
See more: GLC II (Kac–Moody localization and the FLE), §B.6.1. -/
def IsCoconnective (n : ℕ) (A : C.carrier _⦋0⦌) : Prop :=
  (Q.t S).le 0 (C.oblv.app _ A) ∧ (Q.t S).ge (-n) (C.oblv.app _ A)

/-- `C^{≤0,≥-n} = C ×_{QCoh(X)} QCoh(X)^{≤0,≥-n}`, e.g. `ComAlg(D-mod(X))^{≤0,≥-n}`.
See more: GLC II (Kac–Moody localization and the FLE), §B.6.1. -/
abbrev coconn (n : ℕ) : C.carrier.Subcomplex := C.carrier.fullSubcomplex (C.IsCoconnective n)

/-- `A ∈ C^{≤0,≥-n}` is *`n`-D-afp*: compact in `C^{≤0,≥-n}` (for `u`-small filtered diagrams).
See more: GLC II (Kac–Moody localization and the FLE), §B.6.1. -/
def IsNDAfp (n : ℕ) (A : (C.coconn n : SSet) _⦋0⦌) : Prop := IsCompactObject.{u} A

end QCohOver

open InfinityCat InfinityCat.SymmetricMonoidalInfinityCategory in
/-- `D`-modules on prestacks: a symmetric monoidal ∞-category `D(Y)` for every prestack `Y` and a
symmetric monoidal functor `f^! : D(Y') → D(Y)` for every `f : Y → Y'`, functorial in `f`. The
exterior product `⊠ : D(Y) × D(Y') → D(Y × Y')` is natural, and `⊠` followed by `Δ_Y^!` is the
tensor product of `D(Y)`. So `⊠` is symmetric and associative up to coherent equivalence.
Only these operations and their laws are recorded: other sheaves may have them as well.
See more: Gaitsgory, Contractibility of the space of rational maps, §5.2.1.
Catalogue: rt-def-symmetric-monoidal-structure-d. -/
structure DModuleTheory where
  /-- The symmetric monoidal ∞-category `D(Y)` of `D`-modules on a prestack `Y`. -/
  cat (Y : AffineScheme.{u}ᵒᵖ ⥤ Type u) : SymmetricMonoidalInfinityCategory.{u + 1}
  /-- The `!`-pullback along `f : Y → Y'`, on tuples of `D`-modules. -/
  pullback {Y Y' : AffineScheme.{u}ᵒᵖ ⥤ Type u} (f : Y ⟶ Y') : (cat Y').total ⟶ (cat Y).total
  /-- The `!`-pullback is a symmetric monoidal functor. -/
  isSymmetricMonoidalFunctor {Y Y' : AffineScheme.{u}ᵒᵖ ⥤ Type u} (f : Y ⟶ Y') :
    IsSymmetricMonoidalFunctor (cat Y') (cat Y) (pullback f)
  /-- `(id_Y)^! = id`. -/
  pullback_id (Y : AffineScheme.{u}ᵒᵖ ⥤ Type u) : pullback (𝟙 Y) = 𝟙 _
  /-- `(g ∘ f)^! = f^! ∘ g^!`. -/
  pullback_comp {Y Y' Y'' : AffineScheme.{u}ᵒᵖ ⥤ Type u} (f : Y ⟶ Y') (g : Y' ⟶ Y'') :
    pullback (f ≫ g) = pullback g ≫ pullback f
  /-- The exterior product `⊠ : D(Y) × D(Y') → D(Y × Y')`. -/
  boxtimes (Y Y' : AffineScheme.{u}ᵒᵖ ⥤ Type u) :
    (underlying (cat Y).proj : SSet.{u + 1}) ⊗ (underlying (cat Y').proj : SSet.{u + 1}) ⟶
      underlying (cat (Y ⊗ Y')).proj
  /-- `⊠` is natural: `(f × g)^!(M ⊠ N) ≃ f^! M ⊠ g^! N`. -/
  boxtimes_natural {Y₁ Y₂ Y₁' Y₂' : AffineScheme.{u}ᵒᵖ ⥤ Type u} (f : Y₁ ⟶ Y₁') (g : Y₂ ⟶ Y₂') :
    AreNaturallyEquivalent
      (boxtimes Y₁' Y₂' ≫ underlyingMap (pullback (f ⊗ₘ g)) (isSymmetricMonoidalFunctor _).1)
      ((underlyingMap (pullback f) (isSymmetricMonoidalFunctor f).1 ⊗ₘ
        underlyingMap (pullback g) (isSymmetricMonoidalFunctor g).1) ≫ boxtimes Y₁ Y₂)
  /-- `M ⊗^! N ≃ Δ_Y^!(M ⊠ N)`. -/
  isTensorProduct (Y : AffineScheme.{u}ᵒᵖ ⥤ Type u) : (cat Y).IsTensorProduct
    (boxtimes Y Y ≫ underlyingMap (pullback (lift (𝟙 Y) (𝟙 Y))) (isSymmetricMonoidalFunctor _).1)
  /-- The unit `k ∈ D(pt)`. -/
  unitPt : (underlying (cat (𝟙_ _)).proj : SSet.{u + 1}) _⦋0⦌
  isUnitObject_unitPt : (cat (𝟙_ _)).IsUnitObject unitPt

namespace DModuleTheory
variable (T : DModuleTheory.{u}) (Y : AffineScheme.{u}ᵒᵖ ⥤ Type u)

/-- The ∞-category `D(Y)` of `D`-modules on a prestack `Y`.
See more: Gaitsgory, Contractibility of the space of rational maps, §5.2.1.
Catalogue: rt-def-symmetric-monoidal-structure-d. -/
abbrev D : SSet.{u + 1} :=
  InfinityCat.underlying (T.cat Y).proj

/-- `D(Y)` is an ∞-category.
See more: Gaitsgory, Contractibility of the space of rational maps, §5.2.1.
Catalogue: rt-def-symmetric-monoidal-structure-d. -/
theorem quasicategory : (T.D Y).Quasicategory :=
  @InfinityCat.quasicategory_fibre _ _ _ (T.cat Y).isSymmetricMonoidal.isCoCartesianFibration.1 _

variable {Y} in
/-- The `!`-pullback `f^! : D(Y') → D(Y)` along `f : Y → Y'`.
See more: Gaitsgory, Contractibility of the space of rational maps, §5.2.1.
Catalogue: rt-def-symmetric-monoidal-structure-d. -/
noncomputable def upperShriek {Y' : AffineScheme.{u}ᵒᵖ ⥤ Type u} (f : Y ⟶ Y') : T.D Y' ⟶ T.D Y :=
  InfinityCat.underlyingMap (T.pullback f) (T.isSymmetricMonoidalFunctor f).1

/-- `(id_Y)^! = id`.
See more: Gaitsgory, Contractibility of the space of rational maps, §5.2.1.
Catalogue: rt-def-symmetric-monoidal-structure-d. -/
theorem upperShriek_id : T.upperShriek (𝟙 Y) = 𝟙 _ := by
  rw [← cancel_mono (InfinityCat.underlying (T.cat Y).proj).ι, upperShriek,
    InfinityCat.underlyingMap_ι, T.pullback_id, Category.comp_id, Category.id_comp]

variable {Y} in
/-- `(g ∘ f)^! = f^! ∘ g^!`.
See more: Gaitsgory, Contractibility of the space of rational maps, §5.2.1.
Catalogue: rt-def-symmetric-monoidal-structure-d. -/
theorem upperShriek_comp {Y' Y'' : AffineScheme.{u}ᵒᵖ ⥤ Type u} (f : Y ⟶ Y') (g : Y' ⟶ Y'') :
    T.upperShriek (f ≫ g) = T.upperShriek g ≫ T.upperShriek f := by
  rw [← cancel_mono (InfinityCat.underlying (T.cat Y).proj).ι, Category.assoc, upperShriek,
    upperShriek, upperShriek, InfinityCat.underlyingMap_ι, InfinityCat.underlyingMap_ι,
    InfinityCat.underlyingMap_ι_assoc, T.pullback_comp]

/-- The symmetric monoidal product `⊗^!` of `D(Y)`: `⊠ : D(Y) × D(Y) → D(Y × Y)`, then `Δ_Y^!`.
See more: Gaitsgory, Contractibility of the space of rational maps, §5.2.1.
Catalogue: rt-def-symmetric-monoidal-structure-d. -/
noncomputable def tensor : T.D Y ⊗ T.D Y ⟶ T.D Y :=
  T.boxtimes Y Y ≫ T.upperShriek (lift (𝟙 Y) (𝟙 Y))

/-- The unit `ω_Y = p_Y^! k` of `⊗^!`, `p_Y : Y → pt`.
See more: Gaitsgory, Contractibility of the space of rational maps, §5.2.1.
Catalogue: rt-def-symmetric-monoidal-structure-d. -/
noncomputable def omega : T.D Y _⦋0⦌ := (T.upperShriek (toUnit Y)).app _ T.unitPt

end DModuleTheory

end AlgebraicGeometry

namespace Derivation
variable {k A : Type*} [CommRing k] [Algebra ℚ k] [CommRing A] [Algebra k A]

/-- The vertex operator `Y(a, z) = Σ_{n ≥ 0} (z^n / n!) mult(T^n a) = mult(e^{zT} a)` of the
commutative vertex algebra `(A, |0⟩ = 1, T, Y)` of a commutative algebra with a derivation `T`.
See more: Frenkel, Langlands correspondence for loop groups, §2.2.2, formulas (2.2-1)-(2.2-2), p. 41.
Catalogue: rt-con-vertex-algebra-associated-commutative-algebra-derivation. -/
noncomputable def vertexOperator (T : Derivation k A A) (a : A) : VertexOperator k A :=
  VertexOperator.of_coeff (fun n => if 0 ≤ n then algebraMap ℚ k (n.toNat.factorial : ℚ)⁻¹ •
      LinearMap.mulLeft k ((T.toLinearMap ^ n.toNat) a) else 0)
    fun _ => ⟨0, fun _ hn => by_contra fun h => hn (by simp only [if_neg h, LinearMap.zero_apply])⟩

open VertexOperator in
/-- The commutative vertex algebra `(A, |0⟩ = 1, T, Y)` of a commutative algebra `A` with a
derivation `T`: vacuum `1`, translation `T` and `Y(a, z) = mult(e^{zT} a)`; locality holds with
`N = 0`, the modes of `Y(a, z)` being multiplication operators.
See more: Frenkel, Langlands correspondence for loop groups, §2.2.2, formulas (2.2-1)-(2.2-2), p. 41.
Catalogue: rt-con-vertex-algebra-associated-commutative-algebra-derivation. -/
noncomputable def vertexAlgebra (T : Derivation k A A) : VertexAlgebra k A :=
  have hc : ∀ (a : A) (n : ℤ), HVertexOperator.coeff (T.vertexOperator a) n = if 0 ≤ n then
      algebraMap ℚ k (n.toNat.factorial : ℚ)⁻¹ •
        LinearMap.mulLeft k ((T.toLinearMap ^ n.toNat) a) else 0 := fun _ _ => rfl
  have hY : ∀ (a : A) (n : ℤ), (T.vertexOperator a)[[n]] = if 0 ≤ -n - 1 then
      algebraMap ℚ k ((-n - 1).toNat.factorial : ℚ)⁻¹ •
        LinearMap.mulLeft k ((T.toLinearMap ^ (-n - 1).toNat) a) else 0 := fun a n =>
    VertexOperator.ncoeff_of_coeff _ _ n
  have hY' : ∀ (a : A) (j : ℕ), (T.vertexOperator a)[[-(j : ℤ) - 1]] =
      algebraMap ℚ k (j.factorial : ℚ)⁻¹ • LinearMap.mulLeft k ((T.toLinearMap ^ j) a) :=
    fun a j => by
      rw [hY, neg_sub, sub_neg_eq_add, add_sub_cancel_left, if_pos (Int.natCast_nonneg j),
        Int.toNat_natCast]
  have hY0 : ∀ (a : A) (n : ℤ), 0 ≤ n → (T.vertexOperator a)[[n]] = 0 := fun a n hn => by
    rw [hY, if_neg (by omega)]
  have hmul : ∀ (a : A) (n : ℤ), ∃ x, (T.vertexOperator a)[[n]] = LinearMap.mulLeft k x :=
    fun a n => by
      rcases lt_or_ge n 0 with hn | hn
      · obtain ⟨j, hj⟩ : ∃ j : ℕ, n = -(j : ℤ) - 1 := ⟨(-n - 1).toNat, by omega⟩
        refine ⟨algebraMap ℚ k (j.factorial : ℚ)⁻¹ • (T.toLinearMap ^ j) a, ?_⟩
        rw [hj, hY']
        exact LinearMap.ext fun v => by
          rw [LinearMap.smul_apply, LinearMap.mulLeft_apply, LinearMap.mulLeft_apply,
            smul_mul_assoc]
      · exact ⟨0, by rw [hY0 a n hn, LinearMap.mulLeft_zero_eq_zero]⟩
  have hsm : ∀ (c : k) (x : A), c • LinearMap.mulLeft k x = LinearMap.mulLeft k (c • x) :=
    fun c x => LinearMap.ext fun v => by
      rw [LinearMap.smul_apply, LinearMap.mulLeft_apply, LinearMap.mulLeft_apply, smul_mul_assoc]
  have hT1 : ∀ m : ℕ, (T.toLinearMap ^ (m + 1)) 1 = 0 := fun m => by
    rw [pow_succ, Module.End.mul_apply, Derivation.coeFn_coe, Derivation.map_one_eq_zero,
      map_zero]
  have hlie : ∀ x : A, ⁅T.toLinearMap, LinearMap.mulLeft k x⁆ = LinearMap.mulLeft k (T x) :=
    fun x => LinearMap.ext fun v => by
      rw [Ring.lie_def, LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply,
        LinearMap.mulLeft_apply, LinearMap.mulLeft_apply, LinearMap.mulLeft_apply,
        Derivation.coeFn_coe, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
        mul_comm v, add_sub_cancel_left]
  let Y : A →ₗ[k] VertexOperator k A :=
    { toFun := T.vertexOperator
      map_add' := fun a b => by
        refine HVertexOperator.coeff_inj (funext fun n => LinearMap.ext fun v => ?_)
        rw [map_add, Pi.add_apply, LinearMap.add_apply, hc, hc, hc]
        split_ifs
        · rw [LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply,
            LinearMap.mulLeft_apply, LinearMap.mulLeft_apply, LinearMap.mulLeft_apply, map_add,
            add_mul, smul_add]
        · rw [LinearMap.zero_apply, add_zero]
      map_smul' := fun c a => by
        refine HVertexOperator.coeff_inj (funext fun n => LinearMap.ext fun v => ?_)
        change _ = c • HVertexOperator.coeff (T.vertexOperator a) n v
        rw [hc, hc]
        split_ifs
        · rw [LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.mulLeft_apply,
            LinearMap.mulLeft_apply, _root_.map_smul, smul_mul_assoc, smul_comm]
        · rw [LinearMap.zero_apply, smul_zero] }
  have hYl : ∀ a, Y a = T.vertexOperator a := fun _ => rfl
  { vacuum := 1
    translation := T.toLinearMap
    Y := Y
    Y_vacuum := fun n => by
      rw [hYl]
      rcases lt_or_ge n 0 with hn | hn
      · obtain ⟨j, rfl⟩ : ∃ j : ℕ, n = -(j : ℤ) - 1 := ⟨(-n - 1).toNat, by omega⟩
        rw [hY']
        cases j with
        | zero =>
          rw [if_pos (by omega), Nat.factorial_zero, Nat.cast_one, inv_one, map_one, one_smul,
            pow_zero, Module.End.one_apply, LinearMap.mulLeft_one, Module.End.one_eq_id]
        | succ j =>
          rw [if_neg (by omega), hT1, LinearMap.mulLeft_zero_eq_zero, smul_zero]
      · rw [hY0 1 n hn, if_neg (by omega)]
    ncoeff_vacuum := fun a n hn => by
      rw [hYl, hY0 a n hn, LinearMap.zero_apply]
    ncoeff_neg_one_vacuum := fun a => by
      have h0 := hY' a 0
      simp only [Nat.cast_zero, neg_zero, zero_sub, Nat.factorial_zero, Nat.cast_one, inv_one,
        _root_.map_one, one_smul, pow_zero, Module.End.one_apply] at h0
      rw [hYl, h0, LinearMap.mulLeft_apply, mul_one]
    translation_vacuum := T.map_one_eq_zero
    lie_translation := fun a n => by
      rw [hYl]
      rcases lt_or_ge n 0 with hn | hn
      · obtain ⟨j, rfl⟩ : ∃ j : ℕ, n = -(j : ℤ) - 1 := ⟨(-n - 1).toNat, by omega⟩
        have key : ((j + 1 : ℕ) : k) * algebraMap ℚ k ((j + 1).factorial : ℚ)⁻¹ =
            algebraMap ℚ k (j.factorial : ℚ)⁻¹ := by
          rw [← _root_.map_natCast (algebraMap ℚ k), ← map_mul, Nat.factorial_succ, Nat.cast_mul,
            mul_inv, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
        rw [show -(j : ℤ) - 1 - 1 = -((j + 1 : ℕ) : ℤ) - 1 by push_cast; ring, hY' a j,
          hY' a (j + 1), hsm, hsm, hlie,
          show -(-(j : ℤ) - 1) = ((j + 1 : ℕ) : ℤ) by push_cast; ring]
        refine LinearMap.ext fun v => ?_
        rw [LinearMap.mulLeft_apply, natCast_zsmul, LinearMap.smul_apply, LinearMap.mulLeft_apply,
          Derivation.map_smul, ← Nat.cast_smul_eq_nsmul k, smul_mul_assoc, smul_mul_assoc,
          smul_smul, key, pow_succ', Module.End.mul_apply, Derivation.coeFn_coe]
      · rw [hY0 a n hn, Ring.lie_def, mul_zero, zero_mul, sub_zero]
        rcases eq_or_lt_of_le hn with rfl | hn
        · rw [neg_zero, zero_smul]
        · rw [hY0 a (n - 1) (by omega), smul_zero]
    locality := fun a b => ⟨0, fun m n => by
      obtain ⟨x, hx⟩ := hmul a (m + ((0 : ℕ) : ℤ) - ((0 : ℕ) : ℤ))
      obtain ⟨y, hy⟩ := hmul b (n + ((0 : ℕ) : ℤ))
      rw [Finset.sum_range_one, hYl, hYl, hx, hy, pow_zero,
        Nat.choose_self, Nat.cast_one, mul_one, one_smul]
      exact LinearMap.ext fun v => by
        rw [Ring.lie_def, LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply,
          LinearMap.mulLeft_apply, LinearMap.mulLeft_apply, LinearMap.mulLeft_apply,
          LinearMap.mulLeft_apply, mul_left_comm, sub_self, LinearMap.zero_apply]⟩ }

end Derivation
