/-
The rational points and the tangent space of an elliptic curve.
-/
import Canon.Lemmas.ComplementaryLemmas.NeronSeveri.EllipticCurve
import Canon.Lemmas.ComplementaryLemmas.TangentModule
import Mathlib.RingTheory.DualNumber

/-!
# The rational points and the tangent space of an elliptic curve

The group scheme of a Weierstrass curve has as rational points Mathlib's group of points, and its
tangent space at the origin is a line.

## Main results

* `ComplementaryLemmas.NeronSeveri.exists_pointEquiv`: the rational points.
* `ComplementaryLemmas.NeronSeveri.exists_tangentEquiv`: the tangent vectors `(-aε : 1 : 0)`.
-/

universe u v

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open FurtherNotions.WeierstrassScheme
open WeierstrassCurve.Projective (Point)
open scoped WeierstrassCurve.Projective

noncomputable section

namespace ComplementaryLemmas.NeronSeveri

variable {K : Type u} [Field K] (R : Type v) [CommRing R] (W : WeierstrassCurve.Projective K)
  [W.IsElliptic]

section Points

attribute [local instance] grpObj in
theorem toPoint_comp_mul (x y : 𝟙_ (Over (Spec (.of K))) ⟶ curve W) :
    toPoint (toUnit (specOver K K) ≫ (x * y)) =
      toPoint (toUnit (specOver K K) ≫ x) + toPoint (toUnit (specOver K K) ≫ y) := by
  rw [MonObj.comp_mul]
  refine (toPoint_add W (lift (toUnit (specOver K K) ≫ x) (toUnit (specOver K K) ≫ y))).trans ?_
  rw [lift_fst, lift_snd]

/-- The rational points of an elliptic curve, as points of Mathlib's group. -/
def toPointHom : Additive (𝟙_ (Over (Spec (.of K))) ⟶ (ellipticCurve R W).toOver) →+ (W⁄K).Point :=
  AddMonoidHom.mk' (fun x => toPoint (W := W) (toUnit (specOver K K) ≫ x.toMul)) fun x y =>
    toPoint_comp_mul W x.toMul y.toMul

theorem toPointHom_injective : Function.Injective (toPointHom R W) := fun x y h => by
  have h1 : Spec.map (𝟙 (.of K)) ≫ x.toMul.left = Spec.map (𝟙 (.of K)) ≫ y.toMul.left :=
    congrArg (fun a => a.left) (toPoint_injective h)
  exact congrArg Additive.ofMul (Over.OverMorphism.ext ((cancel_epi _).1 h1))

/-- The points of Mathlib's group, as rational points of the elliptic curve. -/
theorem exists_toPointHom_eq (P : W.toAffine.Point) :
    ∃ x : Additive (𝟙_ (Over (Spec (.of K))) ⟶ (ellipticCurve R W).toOver),
      toPointHom R W x = Point.fromAffine P ∧ HasCoord W x.toMul.left
        (match P with
          | 0 => ![0, 1, 0]
          | .some x y _ => ![x, y, 1]) := by
  match P with
  | 0 => exact ⟨.ofMul (zeroSection W), toPoint_zeroSection W _, hasCoord_zeroSection W⟩
  | .some x y h =>
    obtain ⟨p, hp⟩ := exists_hasCoord_of_nonsingular (W := W) (K := K) (P := ![x, y, 1])
      ((WeierstrassCurve.Projective.nonsingular_some ..).2 h)
    exact ⟨.ofMul (Over.homMk p (hp.comp_structureMap.trans (Spec.map_id (.of K)))),
      Point.ext ((toPoint_point_eq_iff _ _).2 (hp.map (Algebra.ofId K K))), hp⟩

/-- **The group of rational points of an elliptic curve is Mathlib's group of points.** -/
theorem exists_pointEquiv [DecidableEq K] : ∃ e : W.toAffine.Point ≃+
      Additive (𝟙_ (Over (Spec (.of K))) ⟶ (ellipticCurve R W).toOver),
    HasCoord W (e 0).toMul.left ![0, 1, 0] ∧
      ∀ x y h, HasCoord W (e (.some x y h)).toMul.left ![x, y, 1] := by
  choose x hx hx' using exists_toPointHom_eq R W
  let f := Point.toAffineAddEquiv W
  let g := AddEquiv.ofBijective (toPointHom R W)
    ⟨toPointHom_injective R W, fun P => ⟨x (f P), (hx _).trans (f.symm_apply_apply P)⟩⟩
  have he (P : W.toAffine.Point) : (g.trans f).symm P = x P :=
    (g.trans f).symm_apply_eq.2 ((f.apply_symm_apply P).symm.trans (congrArg f (hx P).symm))
  refine ⟨(g.trans f).symm, ?_, fun a b h => ?_⟩
  · rw [he]
    exact hx' 0
  · rw [he]
    exact hx' (.some a b h)

end Points

section Tangent

theorem hasCoord_one :
    HasCoord W (1 : 𝟙_ (Over (Spec (.of K))) ⟶ (ellipticCurve R W).toOver).left ![0, 1, 0] :=
  hasCoord_zeroSection W

/-- The tangent vector `(aε : 1 : 0)` at the origin. -/
theorem exists_tangentVector (a : K) : ∃ t : tangentSpace (ellipticCurve R W).toOver,
    HasCoord W t.1.left ![a • DualNumber.eps, 1, 0] := by
  have h : DualNumber.eps (R := K) ^ 3 = 0 := by
    rw [pow_succ, sq, DualNumber.eps_mul_eps, zero_mul]
  obtain ⟨p, hp⟩ := exists_hasCoord (W := W) (B := DualNumber K) (P := ![a • DualNumber.eps, 1, 0])
    (i := 0) (by
      rw [equation_algebra_iff]
      simp [h, smul_pow]) isUnit_one
  refine ⟨⟨Over.homMk p hp.comp_structureMap, ?_⟩, hp⟩
  ext1
  refine HasCoord.unique (hp.map (TrivSqZeroExt.fstHom K K K)) ?_
  rw [show TrivSqZeroExt.fstHom K K K ∘ ![a • DualNumber.eps, 1, 0] = ![0, 1, 0] from
    funext fun k => by fin_cases k <;> simp]
  exact hasCoord_one R W

variable {R W}

theorem hasCoord_smul {t : tangentSpace (ellipticCurve R W).toOver} {a : K}
    (h : HasCoord W t.1.left ![a • DualNumber.eps, 1, 0]) (c : K) :
    HasCoord W (c • t).1.left ![(c * a) • DualNumber.eps, 1, 0] := by
  have := h.map (TrivSqZeroExt.map (c • LinearMap.id : K →ₗ[K] K))
  rwa [show TrivSqZeroExt.map (c • LinearMap.id : K →ₗ[K] K) ∘ ![a • DualNumber.eps, 1, 0] =
    ![(c * a) • DualNumber.eps, 1, 0] from funext fun k => by
      fin_cases k
      · ext <;> simp [mul_comm c a]
      · exact map_one _
      · exact map_zero _] at this

/-- Every tangent vector at the origin is of this form. -/
theorem exists_hasCoord_tangentVector (t : tangentSpace (ellipticCurve R W).toOver) :
    ∃ a : K, HasCoord W t.1.left ![a • DualNumber.eps, 1, 0] := by
  obtain ⟨i, P, hi, hP⟩ := exists_hasCoord_of_isLocalRing (p := t.1.left) (Over.w t.1)
  have h1 : HasCoord W (1 : 𝟙_ (Over (Spec (.of K))) ⟶ (ellipticCurve R W).toOver).left
      (TrivSqZeroExt.fstHom K K K ∘ P) := by
    rw [← show dualNumberPoint.closed K ≫ t.1 = 1 from t.2]
    exact hP.map (TrivSqZeroExt.fstHom K K K)
  obtain ⟨b, -, h⟩ := (hasCoord_one R W).exists_smul h1
  have k0 : (P 0).fst = 0 := by simpa using congrFun h 0
  have k2 : (P 2).fst = 0 := by simpa using congrFun h 2
  have e0 : P 0 = (P 0).snd • DualNumber.eps := by ext <;> simp [k0]
  have e2 : P 2 = (P 2).snd • DualNumber.eps := by ext <;> simp [k2]
  match i with
  | 1 =>
    have : (P 2).fst = 1 := congrArg TrivSqZeroExt.fst hi
    exact absurd (this.symm.trans k2) one_ne_zero
  | 0 =>
    have k1 : P 1 = 1 := hi
    have he := (equation_algebra_iff _ P).1 hP.equation
    have h : DualNumber.eps (R := K) ^ 2 = 0 := by rw [sq, DualNumber.eps_mul_eps]
    have h' : DualNumber.eps (R := K) ^ 3 = 0 := by rw [pow_succ, h, zero_mul]
    rw [k1, e0, e2] at he
    have he' : P 2 = 0 := by
      rw [e2]
      simpa [smul_pow, h, h', _root_.mul_assoc] using he
    refine ⟨(P 0).snd, ?_⟩
    rwa [show ![(P 0).snd • DualNumber.eps, 1, 0] = P from funext fun k => by
      fin_cases k
      · exact e0.symm
      · exact k1.symm
      · exact he'.symm]

variable (R W)

/-- **The tangent space of an elliptic curve at the origin is a line**: the number `a` stands for
the tangent vector `(-aε : 1 : 0)`. -/
theorem exists_tangentEquiv : ∃ d : K ≃ₗ[K] Additive (tangentSpace (ellipticCurve R W).toOver),
    ∀ a, HasCoord W (d a).toMul.1.left ![-a • DualNumber.eps, 1, 0] := by
  obtain ⟨t, ht⟩ := exists_tangentVector R W (-1)
  let f := LinearMap.toSpanSingleton K (Additive (tangentSpace (ellipticCurve R W).toOver))
    (.ofMul t)
  have hf (a : K) : HasCoord W (f a).toMul.1.left ![-a • DualNumber.eps, 1, 0] := by
    have := hasCoord_smul ht a
    rwa [mul_neg_one] at this
  refine ⟨LinearEquiv.ofBijective f ⟨(injective_iff_map_eq_zero _).2 fun a ha => ?_, fun u => ?_⟩,
    hf⟩
  · have h1 := hf a
    rw [ha] at h1
    obtain ⟨b, -, h⟩ := ((hasCoord_one R W).map (Algebra.ofId K (DualNumber K))).exists_smul h1
    have h2 := congrArg TrivSqZeroExt.snd (congrFun h 0)
    simpa using h2
  · obtain ⟨a, ha⟩ := exists_hasCoord_tangentVector u.toMul
    refine ⟨-a, congrArg Additive.ofMul (Subtype.ext (Over.OverMorphism.ext ?_))⟩
    refine (hf (-a)).unique ?_
    rwa [neg_neg]

end Tangent

end ComplementaryLemmas.NeronSeveri

end
