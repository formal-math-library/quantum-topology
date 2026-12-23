import Canon.Lemmas.ComplementaryLemmas.EllipticCurve.GeneralizedWeierstrass
import Canon.Lemmas.ComplementaryLemmas.Gamma1Datum.RootsOfUnity
import Mathlib.Algebra.DualNumber
import Mathlib.RingTheory.Unramified.Field

/-!
# An embedding of the square roots of unity in an elliptic curve

The elliptic curve `(y - 1)² = x³ - x` has the point `(0, 1)` of order two, and so contains the group
scheme `μ₂` over a field in which `2` is invertible.

## Main definitions

* `ComplementaryLemmas.levelTwoMap`: the embedding of `μ₂`.

## Main results

* `ComplementaryLemmas.isMonHom_levelTwoMap`, `ComplementaryLemmas.isClosedImmersion_levelTwoMap`: it is a
  homomorphism and a closed immersion.
-/

open CategoryTheory hiding Projective
open Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open WeierstrassCurve (Projective)
open WeierstrassCurve.Projective
open FurtherNotions.WeierstrassScheme
open scoped MonObj TensorProduct

universe u

noncomputable section

namespace ComplementaryLemmas

variable (K : Type u) [Field K]

/-- Over a field in which `N` is invertible `μ_N × μ_N` is reduced. -/
theorem isReduced_rootsOfUnity_tensor {N : ℕ} (hN : IsUnit (N : K)) :
    IsReduced (rootsOfUnity K N ⊗ rootsOfUnity K N).left := by
  let B := MonoidAlgebra K (Multiplicative (ZMod N))
  have : Algebra.FormallyUnramified K B := formallyUnramified_monoidAlgebra K hN
  have : Module.Finite K B := finite_monoidAlgebra K hN
  have : Algebra.FormallyUnramified K (B ⊗[K] B) := Algebra.FormallyUnramified.comp K B _
  have : _root_.IsReduced (B ⊗[K] B) := Algebra.FormallyUnramified.isReduced_of_field K _
  have : IsReduced (Spec (.of (B ⊗[K] B))) := inferInstance
  have : IsReduced (pullback (Spec.map (CommRingCat.ofHom (algebraMap K B)))
      (Spec.map (CommRingCat.ofHom (algebraMap K B)))) :=
    isReduced_of_isOpenImmersion (pullbackSpecIso K B B).hom
  exact this

/-- The elliptic curve `y² - 2y = x³ - x - 1`, that is `(y - 1)² = x³ - x`. -/
def levelTwoCurve : Projective K := ⟨0, 0, -2, -1, -1⟩

/-- The discriminant of `(y - 1)² = x³ - x` is `64`. -/
theorem levelTwoCurve_Δ : (levelTwoCurve K).Δ = 64 := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈, levelTwoCurve]
  ring

variable [NeZero (2 : K)]

instance : (levelTwoCurve K).IsElliptic := by
  refine ⟨?_⟩
  rw [levelTwoCurve_Δ, isUnit_iff_ne_zero, show (64 : K) = 2 ^ 6 by norm_num]
  exact pow_ne_zero _ (NeZero.ne _)

/-- The idempotent `(1 - g)/2` of `K[ℤ/2]`, `g` the generator of `ℤ/2`. It is the function on `μ₂` that is
`0` at `1` and `1` at `-1`. -/
def signIdempotent : MonoidAlgebra K (Multiplicative (ZMod 2)) :=
  (2 : K)⁻¹ • (1 - MonoidAlgebra.of K _ (Multiplicative.ofAdd 1))

/-- `(1 - g)/2` is idempotent. -/
theorem signIdempotent_mul_self : signIdempotent K * signIdempotent K = signIdempotent K := by
  have h : MonoidAlgebra.of K (Multiplicative (ZMod 2)) (Multiplicative.ofAdd 1) *
      MonoidAlgebra.of K _ (Multiplicative.ofAdd 1) = 1 := by
    rw [← map_mul, ← ofAdd_add, show (1 : ZMod 2) + 1 = 0 from rfl, ofAdd_zero, map_one]
  have h2 : (2 : K) ≠ 0 := NeZero.ne _
  rw [signIdempotent, smul_mul_smul_comm, sub_mul, one_mul, mul_sub, mul_one, h]
  match_scalars <;> field_simp <;> ring

/-- `(0 : 1 : e)`, with `e` the idempotent of `K[ℤ/2]`, is a point of the curve. -/
theorem exists_levelTwoMap : ∃ p : Spec (.of (MonoidAlgebra K (Multiplicative (ZMod 2)))) ⟶
    scheme (levelTwoCurve K), HasCoord (levelTwoCurve K) p ![0, 1, signIdempotent K] := by
  refine exists_hasCoord (i := 0) ?_ isUnit_one
  have h := signIdempotent_mul_self K
  rw [equation_algebra_iff]
  change (1 : MonoidAlgebra K (Multiplicative (ZMod 2))) ^ 2 * signIdempotent K +
    algebraMap K _ 0 * 0 * 1 * signIdempotent K + algebraMap K _ (-2) * 1 * signIdempotent K ^ 2 -
    (0 ^ 3 + algebraMap K _ 0 * 0 ^ 2 * signIdempotent K +
      algebraMap K _ (-1) * 0 * signIdempotent K ^ 2 +
      algebraMap K _ (-1) * signIdempotent K ^ 3) = 0
  rw [map_neg, map_neg, map_one, map_zero, map_ofNat]
  linear_combination (signIdempotent K - 1) * h

/-- The map `μ₂ → E` that sends `1` to the origin and `-1` to the point `(0, 1)` of order two. -/
def levelTwoMap : rootsOfUnity K 2 ⟶ curve (levelTwoCurve K) :=
  Over.homMk (exists_levelTwoMap K).choose (exists_levelTwoMap K).choose_spec.comp_structureMap

omit [NeZero (2 : K)] in
/-- The tangent vector `(ε : 1 : 0)` of a Weierstrass curve at the origin. -/
theorem exists_tangentVector (W : Projective K) : ∃ p : Spec (.of (DualNumber K)) ⟶ scheme W,
    HasCoord W p ![DualNumber.eps, 1, 0] := by
  refine exists_hasCoord (i := 0) ?_ isUnit_one
  rw [equation_algebra_iff]
  change (1 : DualNumber K) ^ 2 * 0 + algebraMap K _ W.a₁ * DualNumber.eps * 1 * 0 +
    algebraMap K _ W.a₃ * 1 * 0 ^ 2 - (DualNumber.eps ^ 3 +
      algebraMap K _ W.a₂ * DualNumber.eps ^ 2 * 0 + algebraMap K _ W.a₄ * DualNumber.eps * 0 ^ 2 +
      algebraMap K _ W.a₆ * 0 ^ 3) = 0
  have h : (DualNumber.eps : DualNumber K) * DualNumber.eps = 0 := DualNumber.eps_mul_eps
  linear_combination (-DualNumber.eps) * h

variable {K} {L : Type u} [Field L] [Algebra K L]

/-- The point of `μ_N` with values in `L` given by a homomorphism `K[ℤ/N] → L`. -/
def rootsOfUnityPoint {N : ℕ} (φ : MonoidAlgebra K (Multiplicative (ZMod N)) →ₐ[K] L) :
    specOver K L ⟶ rootsOfUnity K N :=
  Spec.mapMulEquiv (WithConv.toConv φ)

omit [NeZero (2 : K)] in
/-- Every point of `μ_N` is given by a homomorphism `K[ℤ/N] → L`. -/
theorem exists_rootsOfUnityPoint_eq {N : ℕ} (x : specOver K L ⟶ rootsOfUnity K N) :
    ∃ φ, rootsOfUnityPoint φ = x :=
  ⟨(Spec.mapMulEquiv.symm x).ofConv, Spec.mapMulEquiv.apply_symm_apply x⟩

omit [NeZero (2 : K)] in
/-- Points of `μ_N` multiply as the homomorphisms convolve. -/
theorem rootsOfUnityPoint_mul {N : ℕ}
    (φ ψ : MonoidAlgebra K (Multiplicative (ZMod N)) →ₐ[K] L) :
    rootsOfUnityPoint φ * rootsOfUnityPoint ψ =
      rootsOfUnityPoint (WithConv.toConv φ * WithConv.toConv ψ).ofConv :=
  (map_mul Spec.mapMulEquiv (WithConv.toConv φ) (WithConv.toConv ψ)).symm

/-- The image in the curve of a point of `μ₂`, in homogeneous coordinates. -/
theorem toPoint_levelTwoMap (φ : MonoidAlgebra K (Multiplicative (ZMod 2)) →ₐ[K] L) :
    (toPoint (rootsOfUnityPoint φ ≫ levelTwoMap K)).point = ⟦![0, 1, φ (signIdempotent K)]⟧ := by
  rw [toPoint_point_eq_iff]
  have := (exists_levelTwoMap K).choose_spec.map φ
  rw [comp_fin3, map_zero, map_one] at this
  exact this

/-- A homomorphism `K[ℤ/2] → L` takes the value `0` or `1` at the idempotent. -/
theorem apply_signIdempotent_eq (φ : MonoidAlgebra K (Multiplicative (ZMod 2)) →ₐ[K] L) :
    φ (signIdempotent K) = 0 ∨ φ (signIdempotent K) = 1 :=
  IsIdempotentElem.iff_eq_zero_or_one.1
    ((map_mul φ _ _).symm.trans (congrArg φ (signIdempotent_mul_self K)))

/-- `2 φ((1 - g)/2) = 1 - φ(g)`. -/
theorem two_mul_apply_signIdempotent (φ : MonoidAlgebra K (Multiplicative (ZMod 2)) →ₐ[K] L) :
    2 * φ (signIdempotent K) = 1 - φ (MonoidAlgebra.of K _ (Multiplicative.ofAdd 1)) := by
  have h : (2 : K) • signIdempotent K = 1 - MonoidAlgebra.of K _ (Multiplicative.ofAdd 1) := by
    rw [signIdempotent, smul_smul, mul_inv_cancel₀ (NeZero.ne _), one_smul]
  rw [← map_one φ, ← map_sub, ← h, map_smul, Algebra.smul_def, map_ofNat]

/-- The value of a product of homomorphisms `K[ℤ/2] → L` at the idempotent. -/
theorem convMul_apply_signIdempotent (φ ψ : MonoidAlgebra K (Multiplicative (ZMod 2)) →ₐ[K] L) :
    (WithConv.toConv φ * WithConv.toConv ψ).ofConv (signIdempotent K) =
      φ (signIdempotent K) + ψ (signIdempotent K) -
        2 * (φ (signIdempotent K) * ψ (signIdempotent K)) := by
  have h2 : (2 : L) ≠ 0 := map_ofNat (algebraMap K L) 2 ▸ (map_ne_zero _).2 (NeZero.ne _)
  have key : (WithConv.toConv φ * WithConv.toConv ψ).ofConv
      (MonoidAlgebra.of K _ (Multiplicative.ofAdd 1)) =
      φ (MonoidAlgebra.of K _ (Multiplicative.ofAdd 1)) *
        ψ (MonoidAlgebra.of K _ (Multiplicative.ofAdd 1)) := by
    rw [AlgHom.convMul_apply, MonoidAlgebra.of_apply, MonoidAlgebra.comul_single]
    simp only [CommSemiring.comul_apply, TensorProduct.map_tmul, MonoidAlgebra.lsingle_apply,
      Algebra.TensorProduct.lift_tmul]
  refine mul_left_cancel₀ h2 ?_
  rw [two_mul_apply_signIdempotent, key]
  linear_combination (2 * ψ (signIdempotent K) - 1) * two_mul_apply_signIdempotent φ -
    φ (MonoidAlgebra.of K _ (Multiplicative.ofAdd 1)) * two_mul_apply_signIdempotent ψ

omit [NeZero (2 : K)] in
/-- The point `(0, 1)` has order two. -/
theorem add_self_of_point_eq {P : ((levelTwoCurve K)⁄L).Point} (hP : P.point = ⟦![0, 1, 1]⟧) :
    P + P = 0 := by
  rw [← neg_eq_iff_add_eq_zero]
  ext1
  rw [Point.neg_point, hP, negMap_eq]
  congr 1
  refine funext fun i => ?_
  fin_cases i
  · rfl
  · change -1 - algebraMap K L 0 * 0 - algebraMap K L (-2) * 1 = 1
    rw [map_neg, map_ofNat]
    ring
  · rfl

/-- `levelTwoMap` is additive on points with values in a field. -/
theorem toPoint_mul_levelTwoMap (x y : specOver K L ⟶ rootsOfUnity K 2) :
    toPoint ((x * y) ≫ levelTwoMap K) =
      toPoint (x ≫ levelTwoMap K) + toPoint (y ≫ levelTwoMap K) := by
  obtain ⟨φ, rfl⟩ := exists_rootsOfUnityPoint_eq x
  obtain ⟨ψ, rfl⟩ := exists_rootsOfUnityPoint_eq y
  rw [rootsOfUnityPoint_mul]
  have h0 (χ : MonoidAlgebra K (Multiplicative (ZMod 2)) →ₐ[K] L) (h : χ (signIdempotent K) = 0) :
      toPoint (rootsOfUnityPoint χ ≫ levelTwoMap K) = 0 := by
    ext1
    rw [toPoint_levelTwoMap, h, Point.zero_point]
  have hφψ := convMul_apply_signIdempotent φ ψ
  rcases apply_signIdempotent_eq φ with hφ | hφ
  · rw [h0 φ hφ, zero_add]
    ext1
    rw [toPoint_levelTwoMap, toPoint_levelTwoMap, hφψ, hφ, zero_mul, mul_zero, sub_zero, zero_add]
  rcases apply_signIdempotent_eq ψ with hψ | hψ
  · rw [h0 ψ hψ, add_zero]
    ext1
    rw [toPoint_levelTwoMap, toPoint_levelTwoMap, hφψ, hψ, mul_zero, mul_zero, sub_zero, add_zero]
  · rw [h0 _ (by rw [hφψ, hφ, hψ]; ring)]
    have h : toPoint (rootsOfUnityPoint φ ≫ levelTwoMap K) =
        toPoint (rootsOfUnityPoint ψ ≫ levelTwoMap K) := by
      ext1
      rw [toPoint_levelTwoMap, toPoint_levelTwoMap, hφ, hψ]
    rw [h, add_self_of_point_eq (by rw [toPoint_levelTwoMap, hψ])]

variable (K)

/-- `levelTwoMap` is a homomorphism of group schemes. -/
theorem isMonHom_levelTwoMap : letI := grpObj (levelTwoCurve K); IsMonHom (levelTwoMap K) := by
  let _ := grpObj (levelTwoCurve K)
  refine ⟨?_, ?_⟩
  · have : IsReduced (𝟙_ (Over (Spec (.of K)))).left := inferInstanceAs (IsReduced (Spec (.of K)))
    refine hom_ext_of_toPoint _ fun L _ _ t => ?_
    have h1 : t ≫ η[rootsOfUnity K 2] = 1 := by
      rw [Hom.one_def]
      exact congrArg (· ≫ _) (toUnit_unique _ _)
    have h2 := toPoint_mul_levelTwoMap (1 : specOver K L ⟶ rootsOfUnity K 2) 1
    rw [mul_one, left_eq_add] at h2
    rw [← Category.assoc, h1, h2]
    exact (toPoint_zeroSection _ t).symm
  · have : IsReduced (rootsOfUnity K 2 ⊗ rootsOfUnity K 2).left :=
      isReduced_rootsOfUnity_tensor K (isUnit_iff_ne_zero.2 (NeZero.ne _))
    refine hom_ext_of_toPoint _ fun L _ _ t => ?_
    have h1 : t ≫ μ[rootsOfUnity K 2] = (t ≫ fst _ _) * (t ≫ snd _ _) := by
      rw [Hom.mul_def, ← comp_lift, lift_fst_snd, Category.comp_id]
    have h2 := toPoint_add (levelTwoCurve K) (t ≫ (levelTwoMap K ⊗ₘ levelTwoMap K))
    rw [← Category.assoc, h1, toPoint_mul_levelTwoMap]
    rw [Category.assoc, Category.assoc, Category.assoc, tensorHom_fst, tensorHom_snd] at h2
    rw [Category.assoc, Category.assoc]
    exact h2.symm

/-- `levelTwoMap` is injective on geometric points. -/
theorem levelTwoMap_injective (L : Type u) [Field L] (s : Spec (.of L) ⟶ Spec (.of K)) :
    Function.Injective fun x : Over.mk s ⟶ rootsOfUnity K 2 => x ≫ levelTwoMap K := by
  obtain ⟨f, rfl⟩ := Spec.map_surjective s
  let _ : Algebra K L := f.hom.toAlgebra
  intro x y hxy
  obtain ⟨φ, rfl⟩ := exists_rootsOfUnityPoint_eq (L := L) x
  obtain ⟨ψ, rfl⟩ := exists_rootsOfUnityPoint_eq (L := L) y
  have h := congrArg (fun P => (toPoint P).point) hxy
  rw [toPoint_levelTwoMap, toPoint_levelTwoMap, Quotient.eq] at h
  obtain ⟨u, hu⟩ := h
  have h1 : (u : L) * 1 = 1 := congrFun hu 1
  have h2 : (u : L) * ψ (signIdempotent K) = φ (signIdempotent K) := congrFun hu 2
  rw [mul_one] at h1
  rw [h1, one_mul] at h2
  have h3 : φ (MonoidAlgebra.of K _ (Multiplicative.ofAdd 1)) =
      ψ (MonoidAlgebra.of K _ (Multiplicative.ofAdd 1)) := by
    linear_combination two_mul_apply_signIdempotent φ - two_mul_apply_signIdempotent ψ + 2 * h2
  refine congrArg rootsOfUnityPoint (MonoidAlgebra.algHom_ext (fun g => ?_) (Subsingleton.elim _ _))
  have hg : g = 1 ∨ g = Multiplicative.ofAdd 1 := by revert g; decide
  rcases hg with rfl | rfl
  · exact (map_one φ).trans (map_one ψ).symm
  · exact h3

/-- `levelTwoMap` is a closed immersion. -/
theorem isClosedImmersion_levelTwoMap : IsClosedImmersion (levelTwoMap K).left := by
  have h2 : IsUnit ((2 : ℕ) : K) := isUnit_iff_ne_zero.2 (NeZero.ne _)
  have := isFinite_rootsOfUnity K h2
  have := formallyUnramified_rootsOfUnity K h2
  have : IsSeparated (curve (levelTwoCurve K)).hom := inferInstanceAs (IsSeparated (structureMap _))
  exact isClosedImmersion_of_injective _ fun L _ _ s => levelTwoMap_injective K L s

end ComplementaryLemmas
