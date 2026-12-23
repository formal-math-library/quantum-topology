import Canon.Lemmas.FurtherNotions.EllipticCurve.Double

/-!
# Coordinates of the double of a point

On an elliptic curve in Weierstrass form the double of a point with values in any algebra is given
by Mathlib's formula, if the formula gives homogeneous coordinates of a point.
-/

universe u

open CategoryTheory hiding Projective
open AlgebraicGeometry
open FurtherNotions.WeierstrassScheme
open WeierstrassCurve (Projective)
open WeierstrassCurve.Projective

noncomputable section

namespace ComplementaryLemmas.EllipticModuli

variable {R : Type u} [CommRing R] {W : Projective R} [W.IsElliptic] {B : Type u} [CommRing B]
  [Algebra R B] {q : specOver R B ⟶ curve W} {P : Fin 3 → B}

theorem equation_dblXYZ [_root_.IsReduced B] (h : HasCoord W q.left P) :
    (W⁄B).Equation ((W⁄B).dblXYZ P) :=
  equation_of_field fun K _ _ φ => by
    have hφ := (h.map φ).nonsingular
    rw [← baseChange_dblXYZ, ← add_self]
    exact (nonsingular_add hφ hφ).1

variable [IsNoetherianRing R] [_root_.IsReduced R] {i : Fin 2}

theorem hasCoord_double_of_isReduced [_root_.IsReduced B] (h : HasCoord W q.left P)
    (hi : IsUnit ((W⁄B).dblXYZ P i.succ)) :
    HasCoord W (q ≫ double W).left ((W⁄B).dblXYZ P) := by
  obtain ⟨r, hr⟩ := exists_hasCoord (equation_dblXYZ h) hi
  have : IsReduced (specOver R B).left := inferInstanceAs (IsReduced (Spec (.of B)))
  have hq : q ≫ double W = Over.homMk r hr.comp_structureMap :=
    hom_ext_of_toPoint W fun K _ _ t => by
      obtain ⟨φ, rfl⟩ := exists_specOverMap_eq t
      ext1
      have h₁ : (toPoint (specOverMap φ ≫ q)).point = ⟦φ ∘ P⟧ :=
        (toPoint_point_eq_iff _ _).2 (h.map φ)
      rw [← Category.assoc, toPoint_double, Projective.Point.add_point, h₁, addMap_eq, add_self,
        baseChange_dblXYZ]
      exact ((toPoint_point_eq_iff _ _).2 (hr.map φ)).symm
  rw [hq]
  exact hr

/-- The double of a point is given by Mathlib's formula. -/
theorem hasCoord_double (h : HasCoord W q.left P) (hi : IsUnit ((W⁄B).dblXYZ P i.succ)) :
    HasCoord W (q ≫ double W).left ((W⁄B).dblXYZ P) := by
  obtain ⟨j, φ, hj, hφ, hq⟩ := h
  let A := ChartRing W j.succ
  let X : Fin 3 → A := chartCoord W j.succ
  have hP : P = P j.succ • (φ ∘ X) := funext fun k => (hφ k).symm
  have hd : (W⁄B).dblXYZ P = P j.succ ^ 4 • (φ ∘ (W⁄A).dblXYZ X) := by
    rw [← baseChange_dblXYZ, ← dblXYZ_smul, ← hP]
  let s : A := (W⁄A).dblXYZ X i.succ
  have hs : IsUnit (φ s) := by
    rw [hd] at hi
    exact isUnit_of_mul_isUnit_right hi
  let B₁ := Localization.Away s
  let ψ : A →ₐ[R] B₁ := IsScalarTower.toAlgHom R A B₁
  let θ : B₁ →ₐ[R] B := IsLocalization.liftAlgHom (M := Submonoid.powers s) (f := φ)
    (by rintro ⟨_, n, rfl⟩; exact (map_pow φ s n).symm ▸ hs.pow n)
  have hθ : θ.comp ψ = φ := AlgHom.ext fun a => IsLocalization.lift_eq _ a
  have hk : HasCoord W (Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ chart W j) (ψ ∘ X) := by
    have h₁ : (ψ ∘ X) j.succ = 1 := (congrArg ψ (chartCoord_self W j.succ)).trans (map_one ψ)
    exact ⟨j, ψ, h₁ ▸ isUnit_one, fun k => (congrArg (· * ψ (X k)) h₁).trans (one_mul _), rfl⟩
  let k : specOver R B₁ ⟶ curve W := Over.homMk _ hk.comp_structureMap
  have : IsOpenImmersion k.left := inferInstanceAs (IsOpenImmersion
    (Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away s))) ≫ chart W j))
  have : IsReduced (Spec (.of B₁)) := isReduced_of_isOpenImmersion k.left
  have : _root_.IsReduced B₁ := (affine_isReduced_iff (.of B₁)).1 this
  have hqk : q = specOverMap θ ≫ k := by
    ext1
    rw [← hq, ← hθ]
    exact (congrArg (· ≫ chart W j) (Spec.map_comp (CommRingCat.ofHom ψ.toRingHom)
      (CommRingCat.ofHom θ.toRingHom))).trans (Category.assoc _ _ _)
  have hu : IsUnit ((W⁄B₁).dblXYZ (ψ ∘ X) i.succ) := by
    rw [baseChange_dblXYZ]
    exact IsLocalization.Away.algebraMap_isUnit s
  have h₂ := (hasCoord_double_of_isReduced (q := k) hk hu).map θ
  rw [← baseChange_dblXYZ, ← Function.comp_assoc, ← AlgHom.coe_comp, hθ, baseChange_dblXYZ] at h₂
  rw [hd, hqk, Category.assoc]
  exact h₂.smul (hj.pow 4)

end ComplementaryLemmas.EllipticModuli
