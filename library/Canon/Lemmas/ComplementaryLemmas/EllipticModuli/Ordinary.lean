import Canon.Lemmas.ComplementaryLemmas.EllipticModuli.Coordinate
import Canon.Lemmas.ComplementaryLemmas.EllipticModuli.Double
import Canon.Lemmas.ComplementaryLemmas.FormalDeformation.Lifting
import Canon.Lemmas.FurtherNotions.AbelianVariety.Rigidity

/-!
# Ordinary elliptic curves in characteristic two

In the coordinate `t = x / y` of an elliptic curve in Weierstrass form, multiplication by two on the
formal group is `2t + a₁t² + ⋯`.  So in characteristic two the formal group has height one if and
only if the coefficient `a₁` is not zero.

## Main results

* `ComplementaryLemmas.EllipticModuli.formalCoord_mul_self`: multiplication by two, up to third order.
* `ComplementaryLemmas.EllipticModuli.isOrdinary_two_iff`: the criterion for ordinary curves.
-/

universe u

open CategoryTheory hiding Projective
open Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open FurtherNotions.WeierstrassScheme
open WeierstrassCurve (Projective)
open WeierstrassCurve.Projective
open scoped MonObj

noncomputable section

namespace ComplementaryLemmas.EllipticModuli

section Series

open MvPowerSeries FormalGroupOfPoints

/-- The series `[2](X)` of a formal group law `F` is `F(X, X)`. -/
theorem nSeries_two {R : Type*} [CommRing R] (F : FormalGroup R) :
    F.nSeries 2 = F.toPowerSeries.subst ![PowerSeries.X, PowerSeries.X] := by
  have h : F.nSeries 1 = PowerSeries.X :=
    F.zero_add (PowerSeries.HasSubst.of_constantCoeff_zero PowerSeries.constantCoeff_X)
  rw [FormalGroup.nSeries, h]

/-- The value of the series `[2](X)` is the value of the law. -/
theorem map_nSeries_two {R : Type u} [CommRing R] (F : FormalGroup R) {B : Type u} [CommRing B]
    [Algebra R B] (π : PowerSeries R →ₐ[R] B) {n : ℕ} (h : π PowerSeries.X ^ n = 0) :
    π (F.nSeries 2) = value F.toPowerSeries n (π PowerSeries.X) (π PowerSeries.X) := by
  let X : MvPowerSeries Unit R := PowerSeries.X
  have hs : HasSubst ![X, X] := hasSubst_of_constantCoeff_zero fun i => by
    fin_cases i <;> exact PowerSeries.constantCoeff_X
  rw [nSeries_two, value]
  refine Eq.trans ?_ (eval₂_map_eq π X X _).symm
  rw [← subst_coe, ← sub_eq_zero]
  refine (map_sub π _ _).symm.trans ?_
  rw [← subst_sub hs]
  refine subst_mem_of_mem_highIdeal (N := n) (I := RingHom.ker π) (fun d hd => ?_) hs fun i => ?_
  · rw [map_sub, MvPolynomial.coeff_coe, coeff_trunc, if_pos, sub_self]
    refine lt_of_le_of_ne (fun i => (hd i).le) fun h => ?_
    exact (hd 0).ne (congrArg (fun e : Fin 2 →₀ ℕ => e 0) h)
  · fin_cases i <;> exact (map_pow π _ n).trans h

end Series

/-- Mathlib's formula for the double of a point in the coordinate `x / y`, up to third order. -/
theorem dblXYZ_eq_smul {B : Type*} [CommRing B] (W : Projective B) {t : B} (ht : t ^ 3 = 0)
    (h : W.Equation ![t, 1, 0]) :
    W.dblXYZ ![t, 1, 0] = ((1 + W.a₂ * t ^ 2) * (1 + W.a₁ * t - W.a₂ * t ^ 2)) •
      ![2 * t + W.a₁ * t ^ 2, 1, 0] := by
  rw [← lineSum_self W h, lineSum, cross_apply]
  simp only [sumLine, sumLine', fin3_def_ext, smul_fin3]
  refine Matrix.vec3_eq ?_ ?_ ?_
  · linear_combination (-W.a₂ * (2 + W.a₁ * t) * (1 + W.a₁ * t - W.a₂ * t ^ 2)) * ht
  · linear_combination (3 * (W.a₄ * t - W.a₃)) * ht
  · linear_combination 3 * (2 + W.a₁ * t) * ht

variable {K : Type u} [Field K] {W : Projective K} [W.IsElliptic] {E : EllipticCurve (.of K)}
  (e : E.obj ≅ Under.mk (zeroSection W)) {B : Type u} [CommRing B] [Algebra K B]

/-- The group law of an elliptic curve in Weierstrass form is the standard one. -/
theorem mul_self_comp (x : specOver K B ⟶ E.obj.right) :
    letI := E.grpObj
    (x * x) ≫ e.hom.right = (x ≫ e.hom.right) ≫ double W := by
  let := E.grpObj
  let := grpObj W
  have h₁ : η[E.obj.right] = E.obj.hom := Classical.choose_spec E.property.2.2.2
  let f : curve W ⟶ E.obj.right := e.inv.right
  let g : E.obj.right ⟶ curve W := e.hom.right
  have hgf : g ≫ f = 𝟙 _ := congrArg CommaMorphism.right e.hom_inv_id
  have hfg : f ≫ g = 𝟙 _ := congrArg CommaMorphism.right e.inv_hom_id
  have h₂ : η[curve W] ≫ f = η[E.obj.right] := (Under.w e.inv).trans h₁.symm
  have hg : E.obj.right.hom = g.left ≫ structureMap W := (Over.w g).symm
  have : IsIso g := ⟨f, hgf, hfg⟩
  have : IsIso g.left := inferInstanceAs (IsIso ((Over.forget _).map g))
  have : IsSeparated E.obj.right.hom := by
    rw [hg]
    infer_instance
  have : LocallyOfFiniteType E.obj.right.hom := by
    rw [hg]
    infer_instance
  have : IsProper (curve W).hom := inferInstanceAs (IsProper (structureMap W))
  have : GeometricallyIntegral (curve W).hom :=
    inferInstanceAs (GeometricallyIntegral (structureMap W))
  have := FurtherNotions.AbelianVariety.isMonHom_of_one_comp h₂
  have hx : x = (x ≫ g) ≫ f := by rw [Category.assoc, hgf, Category.comp_id]
  have h₃ : x * x = ((x ≫ g) * (x ≫ g)) ≫ f := by
    rw [MonObj.mul_comp, ← hx]
  have h₄ : (x ≫ g) * (x ≫ g) = (x ≫ g) ≫ double W := by
    rw [Hom.mul_def, double, ← Category.assoc, comp_lift, Category.comp_id]
    rfl
  rw [h₃, ← h₄, Category.assoc]
  exact (congrArg _ hfg).trans (Category.comp_id _)

/-- The double of a point in the coordinate `x / y`, up to third order. -/
theorem formalCoord_mul_self (x : E.formalPoints (specOver K B))
    (hx : (formalCoord e x : B) ^ 3 = 0) :
    letI := E.grpObj
    (formalCoord e (x * x) : B) =
      2 * formalCoord e x + algebraMap K B W.a₁ * (formalCoord e x : B) ^ 2 := by
  let := E.grpObj
  obtain ⟨z, hz, h⟩ := exists_hasCoord_coordValue e x
  let t : B := formalCoord e x
  change t ^ 3 = 0 at hx
  have h0 : (W⁄B).Equation ![t, 1, 0] := by
    rw [WeierstrassCurve.Projective.equation_iff]
    simp [hx]
  obtain rfl := (existsUnique_equation_of_isNilpotent W (coordValue e x).2).unique
    ⟨hz, h.equation⟩ ⟨.zero, h0⟩
  have hd := dblXYZ_eq_smul (W⁄B) hx h0
  change HasCoord W (x.1 ≫ e.hom.right).left ![t, 1, 0] at h
  have ht : IsNilpotent t := ⟨3, hx⟩
  have hu : IsUnit ((1 + (W⁄B).a₂ * t ^ 2) * (1 + (W⁄B).a₁ * t - (W⁄B).a₂ * t ^ 2)) := by
    refine IsUnit.mul ?_ ?_
    · exact ((Commute.all _ _).isNilpotent_mul_left (ht.pow_succ 1)).isUnit_one_add
    · rw [show 1 + (W⁄B).a₁ * t - (W⁄B).a₂ * t ^ 2 = 1 + t * ((W⁄B).a₁ - (W⁄B).a₂ * t) by ring1]
      exact ((Commute.all _ _).isNilpotent_mul_right ht).isUnit_one_add
  have h₁ := hasCoord_double (q := x.1 ≫ e.hom.right) (i := 0) h (by
    rw [hd]
    exact hu.mul isUnit_one)
  rw [hd] at h₁
  have h₂ := h₁.smul hu.unit⁻¹.isUnit
  rw [smul_smul, hu.val_inv_mul, one_smul, ← mul_self_comp] at h₂
  exact coordValue_eq e h₂

/-- A formal group law is zero at zero. -/
theorem value_zero {R : Type u} [CommRing R] (F : FormalGroup R) {B : Type u} [CommRing B]
    [Algebra R B] : FormalGroupOfPoints.value F.toPowerSeries 1 (0 : B) 0 = 0 := by
  have h : (![0, 0] : Fin 2 → B) = 0 := by
    funext i
    fin_cases i <;> rfl
  rw [FormalGroupOfPoints.value, h, ← MvPolynomial.aeval_def, MvPolynomial.aeval_zero,
    MvPolynomial.constantCoeff_eq, MvPowerSeries.coeff_trunc]
  split_ifs
  · exact (congrArg _ F.zero_constantCoeff).trans (map_zero _)
  · exact map_zero _

/-- The ring of power series modulo `X ^ 3`. -/
theorem exists_thirdOrder (K : Type u) [Field K] : ∃ (B : Type u) (_ : CommRing B)
    (π : PowerSeries K →+* B), (∀ f, π f = 0 ↔ PowerSeries.X ^ 3 ∣ f) ∧
      ∀ t : B, IsNilpotent t → t ^ 3 = 0 := by
  refine ⟨PowerSeries K ⧸ Ideal.span {(PowerSeries.X ^ 3 : PowerSeries K)}, inferInstance,
    Ideal.Quotient.mk _, fun f => Ideal.Quotient.eq_zero_iff_dvd _ f, fun t ⟨n, hn⟩ => ?_⟩
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective t
  rw [← map_pow, Ideal.Quotient.eq_zero_iff_dvd] at hn ⊢
  exact pow_dvd_pow_of_dvd
    (PowerSeries.X_prime.dvd_of_dvd_pow ((dvd_pow_self _ three_ne_zero).trans hn)) 3

include e in
/-- An elliptic curve in Weierstrass form over a field of characteristic two is ordinary if and only
if the coefficient `a₁` is not zero. -/
theorem isOrdinary_two_iff [CharP K 2] : E.IsOrdinary 2 ↔ W.a₁ ≠ 0 := by
  let := E.grpObj
  obtain ⟨B, _, π, hπ, hB⟩ := exists_thirdOrder K
  let φ : CommRingCat.of K ⟶ .of B := CommRingCat.ofHom (π.comp PowerSeries.C)
  let : Algebra K B := φ.hom.toAlgebra
  let π' : PowerSeries K →ₐ[K] B := ⟨π, fun _ => rfl⟩
  have hX : π PowerSeries.X ^ 3 = 0 := by
    rw [← map_pow, hπ]
  have h2 : (2 : B) = 0 := by
    have := congrArg φ.hom (CharP.cast_eq_zero K 2)
    rwa [map_natCast, map_zero] at this
  have hsq (x : E.formalPoints (specOver K B)) : (formalCoord e (x * x) : B) =
      algebraMap K B W.a₁ * (formalCoord e x : B) ^ 2 := by
    rw [formalCoord_mul_self e x (hB _ (formalCoord e x).2), h2, zero_mul, zero_add]
  have key (c : E.Coordinate) : ∃ x, (c.coord _ φ x : B) = π PowerSeries.X ∧
      (c.coord _ φ (x * x) : B) = π (c.law.nSeries 2) := by
    have h := (c.coord _ φ).apply_symm_apply ⟨π PowerSeries.X, 3, hX⟩
    refine ⟨_, congrArg Subtype.val h, ?_⟩
    have h₁ := c.mul _ φ _ _ 3 (by rw [h]; exact hX) (by rw [h]; exact hX)
    rw [h] at h₁
    exact h₁.trans (map_nSeries_two c.law π' hX).symm
  have : Nontrivial (K ⧸ Ideal.span {((2 : ℕ) : K)}) := Ideal.Quotient.nontrivial_iff.2 (by
    rw [CharP.cast_eq_zero K 2, Ideal.span_singleton_zero]
    exact bot_ne_top)
  have : CharP (K ⧸ Ideal.span {((2 : ℕ) : K)}) 2 :=
    charP_of_injective_ringHom (Ideal.Quotient.mk (Ideal.span {((2 : ℕ) : K)})).injective 2
  constructor
  · rintro ⟨c, hc⟩ h0
    obtain ⟨x, -, hx⟩ := key c
    let y := (c.coord _ φ).symm ⟨0, .zero⟩
    have hy : (c.coord _ φ y : B) = 0 := congrArg Subtype.val ((c.coord _ φ).apply_symm_apply _)
    have hyy : (c.coord _ φ (y * y) : B) = 0 := by
      have h₁ := c.mul _ φ y y 1 (by rw [hy, pow_one]) (by rw [hy, pow_one])
      rw [hy] at h₁
      exact h₁.trans (value_zero c.law)
    have hxy : x * x = y * y := (formalCoord e).injective (Subtype.ext ((hsq x).trans
      (Eq.trans (by rw [h0, map_zero, zero_mul, zero_mul]) (hsq y).symm)))
    rw [hxy, hyy] at hx
    have h3 := PowerSeries.X_pow_dvd_iff.1 ((hπ _).1 hx.symm) 2 (by norm_num)
    have h4 := hc.2
    rw [ComplementaryLemmas.FormalGroup.nSeries_map, PowerSeries.coeff_map, pow_one, h3, map_zero] at h4
    exact not_isUnit_zero h4
  · intro h
    refine ⟨coordinate e, ComplementaryLemmas.FormalGroup.hasHeight_map ?_ _⟩
    obtain ⟨x, hx, hxx⟩ := key (coordinate e)
    have h3 : π ((coordinate e).law.nSeries 2) = π (PowerSeries.C W.a₁ * PowerSeries.X ^ 2) := by
      rw [map_mul, map_pow, ← hx]
      exact hxx.symm.trans (hsq x)
    rw [← sub_eq_zero, ← map_sub, hπ, PowerSeries.X_pow_dvd_iff] at h3
    have h4 (k : ℕ) (hk : k < 3) : PowerSeries.coeff k ((coordinate e).law.nSeries 2) =
        if k = 2 then W.a₁ else 0 := by
      rw [← PowerSeries.coeff_C_mul_X_pow, ← sub_eq_zero, ← map_sub, h3 k hk]
    refine ⟨fun k hk => (h4 k (by omega)).trans (if_neg (by omega)), ?_⟩
    rw [pow_one, h4 2 (by norm_num), if_pos rfl]
    exact h.isUnit

end ComplementaryLemmas.EllipticModuli
