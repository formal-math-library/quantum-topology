/-
Tests of the automorphism of the identity functor defined by an invertible object, and of perfect
pairings of groups.
-/
import Canon.CategoryTheory.Monoidal.Fusion.ProjectiveCentralizer
import Canon.Lemmas.FurtherTheorems.InvertiblePairing.Perfect
import Canon.Lemmas.TensorCat.PointedMonodromy
import Canon.FurtherTheorems.InvertiblePairing
import Mathlib.LinearAlgebra.PerfectPairing.Basic

/-!
# Invertible objects and the identity functor: tests

* `α(X)_Y ⊗ X` is the double braiding of `Y` with `X`, and this determines `α(X)_Y`;
* `α(X)` depends only on the isomorphism class of `X`, is compatible with tensor products, and is
  the identity for the unit object and in a symmetric category;
* in the pointed category of a bicharacter `b` it multiplies `y` by `b(y, x) b(x, y)`;
* a finite abelian group is perfectly paired with its characters; trivial pairings and the pairing
  of `ℤ` with its characters are not perfect.
-/

namespace FurtherTheorems.InvertiblePairing

open CategoryTheory MonoidalCategory BraidedCategory

universe v u

section Braided

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- In a braided category an object with invertible coevaluation is invertible. -/
theorem isInvertible_of_isIso_coevaluation (X X' : C) [ExactPairing X X'] [IsIso (η_ X X')] :
    TensorCat.IsInvertible X ∧ TensorCat.IsInvertible X' := by
  have e := asIso (η_ X X')
  exact ⟨.of_tensorIso e.symm (β_ X' X ≪≫ e.symm), .of_tensorIso (β_ X' X ≪≫ e.symm) e.symm⟩

/-- The components of `α(X)`, tensored with `X`, are the double braidings with `X`. -/
theorem identityAut_whiskerRight (X X' Y : C) [ExactPairing X X'] [IsIso (η_ X X')] :
    (identityAut X X').hom.app Y ▷ X = (β_ Y X).hom ≫ (β_ X Y).hom := by
  rw [← closedMonodromy_whiskerRight (isInvertible_of_isIso_coevaluation X X').2 Y]
  simp [identityAut, coevIso, closedMonodromy]

/-- An endomorphism `a` of `Y` is the component of `α(X)` exactly when `a ⊗ X` is the double
braiding. -/
theorem eq_identityAut_iff (X X' : C) [ExactPairing X X'] [IsIso (η_ X X')] {Y : C} (a : Y ⟶ Y) :
    a = (identityAut X X').hom.app Y ↔ a ▷ X = (β_ Y X).hom ≫ (β_ X Y).hom :=
  ⟨fun h => h ▸ identityAut_whiskerRight X X' Y, fun h => whiskerRight_injective
    (isInvertible_of_isIso_coevaluation X X').1 (h.trans (identityAut_whiskerRight X X' Y).symm)⟩

/-- `α(X)` depends only on the isomorphism class of `X`; in particular not on the dual. -/
theorem identityAut_congr {X Z : C} (i : X ≅ Z) (X' Z' : C) [ExactPairing X X'] [IsIso (η_ X X')]
    [ExactPairing Z Z'] [IsIso (η_ Z Z')] : identityAut X X' = identityAut Z Z' :=
  Iso.ext (NatTrans.ext (funext fun Y => (eq_identityAut_iff Z Z' _).2
    (whiskerRight_eq_doubleBraiding_of_iso i (identityAut_whiskerRight X X' Y))))

/-- `α(X)` is compatible with tensor products of objects. -/
theorem identityAut_tensor (X X' Y Z : C) [ExactPairing X X'] [IsIso (η_ X X')] :
    (identityAut X X').hom.app (Y ⊗ Z) =
      (identityAut X X').hom.app Y ⊗ₘ (identityAut X X').hom.app Z :=
  ((eq_identityAut_iff X X' _).2 (tensorHom_whiskerRight_eq_doubleBraiding
    (identityAut_whiskerRight X X' Y) (identityAut_whiskerRight X X' Z))).symm

/-- The unit object defines the identity. -/
theorem identityAut_unit (X' : C) [ExactPairing (𝟙_ C) X'] [IsIso (η_ (𝟙_ C) X')] :
    identityAut (𝟙_ C) X' = Iso.refl _ :=
  Iso.ext (NatTrans.ext (funext fun Y => ((eq_identityAut_iff (𝟙_ C) X' _).2 (by simp)).symm))

/-- In a symmetric category every invertible object defines the identity. -/
theorem identityAut_of_symmetric {D : Type u} [Category.{v} D] [MonoidalCategory D]
    [SymmetricCategory D] (X X' : D) [ExactPairing X X'] [IsIso (η_ X X')] :
    identityAut X X' = Iso.refl _ :=
  Iso.ext (NatTrans.ext (funext fun Y => ((eq_identityAut_iff X X' _).2 (by simp)).symm))

/-- The automorphism agrees with the one that is defined with a chosen right dual. -/
theorem identityAut_eq_invertibleObjectAut (X : C) [HasRightDual X] [IsIso (η_ X Xᘁ)] :
    identityAut X Xᘁ = invertibleObjectAut X := by
  ext Y
  simp [identityAut, coevIso, invertibleObjectAut]

end Braided

section Pointed

open TensorCat TensorCat.Pointed

/-- In the pointed category of a bicharacter every object has an invertible coevaluation. -/
theorem isIso_coevaluation_pointed {G : Type u} {R : Type v} [AddCommGroup G] [CommRing R]
    {b : Bicharacter G R} (x : Pointed b) : IsIso (η_ x xᘁ) :=
  ⟨ofScalar 1 (by simp), hom_ext (by simp), hom_ext (by simp)⟩

/-- In the pointed category of a bicharacter `b` the automorphism `α(x)` multiplies `y` by
`b(y, x) b(x, y)`. -/
theorem scalar_identityAut {G : Type u} {R : Type v} [AddCommGroup G] [CommRing R]
    {b : Bicharacter G R} (x x' y : Pointed b) [ExactPairing x x'] [IsIso (η_ x x')] :
    scalar ((identityAut x x').hom.app y) =
      ((b.toFun y.deg x.deg * b.toFun x.deg y.deg : Rˣ) : R) :=
  congrArg scalar (identityAut_whiskerRight x x' y)

/-- For the bicharacter `2 ^ (x y)` on `ℤ/3` over `ℤ/7` the object of degree one acts on itself by
`4`, so neither trivially nor by the inverse. -/
theorem scalar_identityAut_bicharThree (x' : Pointed bicharThree)
    [ExactPairing (⟨1⟩ : Pointed bicharThree) x'] [IsIso (η_ (⟨1⟩ : Pointed bicharThree) x')] :
    scalar ((identityAut ⟨1⟩ x').hom.app (⟨1⟩ : Pointed bicharThree)) = 4 :=
  (scalar_identityAut _ _ _).trans (by decide)

end Pointed

section Perfect

/-- A pairing is perfect when its flip is. -/
theorem isPerfect_flip_iff {A B M : Type*} [Group A] [Group B] [CommGroup M] (p : A →* B →* M) :
    IsPerfect p.flip ↔ IsPerfect p :=
  and_comm

/-- A finite abelian group is perfectly paired with the group of its characters. -/
theorem isPerfect_eval (k : Type*) [Field k] [IsAlgClosed k] [CharZero k] (A : Type*) [CommGroup A]
    [Finite A] : IsPerfect (MonoidHom.id (A →* kˣ)) := by
  have h := bijective_of_mulEquiv_monoidHom (U := A →* kˣ) (MulEquiv.refl _)
  exact ⟨Function.bijective_id, h⟩

/-- The trivial pairing of a nontrivial group is not perfect. -/
theorem not_isPerfect_one {A B M : Type*} [Group A] [Nontrivial A] [Group B] [CommGroup M] :
    ¬ IsPerfect (1 : A →* B →* M) := fun h => by
  obtain ⟨a, b, hab⟩ := exists_pair_ne A
  exact hab (h.1.1 rfl)

/-- A pairing of groups that is a bilinear form over `ℤ` is bijective when the form is. -/
theorem bijective_iff_of_bilin {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    (B : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) (p : Multiplicative M →* Multiplicative N →* Multiplicative ℤ)
    (hp : ∀ x y, p (.ofAdd x) (.ofAdd y) = .ofAdd (B x y)) :
    Function.Bijective p ↔ Function.Bijective B := by
  let e : (N →ₗ[ℤ] ℤ) ≃ (Multiplicative N →* Multiplicative ℤ) :=
    (addMonoidHomLequivInt ℤ).symm.toEquiv.trans AddMonoidHom.toMultiplicative
  rw [← Multiplicative.ofAdd.bijective_comp, ← e.comp_bijective]
  exact iff_of_eq (congrArg _ (funext fun x => MonoidHom.ext fun y => hp x y))

/-- A pairing of groups that is a bilinear form over `ℤ` is perfect exactly when it is a perfect
pairing of modules. -/
theorem isPerfect_iff_isPerfPair {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    (B : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) (p : Multiplicative M →* Multiplicative N →* Multiplicative ℤ)
    (hp : ∀ x y, p (.ofAdd x) (.ofAdd y) = .ofAdd (B x y)) : IsPerfect p ↔ B.IsPerfPair :=
  have h₁ := bijective_iff_of_bilin B p hp
  have h₂ := bijective_iff_of_bilin B.flip p.flip fun x y => hp y x
  ⟨fun h => ⟨h₁.1 h.1, h₂.1 h.2⟩, fun h => ⟨h₁.2 h.1, h₂.2 h.2⟩⟩

/-- The pairing `(m, n) ↦ m n` of `ℤ` with itself is perfect. -/
theorem isPerfect_zpowers : IsPerfect (zpowersMulHom (Multiplicative ℤ)).toMonoidHom := by
  have h : Function.Bijective (LinearMap.mul ℤ ℤ) :=
    ⟨fun x y hxy => by simpa using LinearMap.congr_fun hxy 1,
      fun f => ⟨f 1, LinearMap.ext_ring (by simp)⟩⟩
  refine (isPerfect_iff_isPerfPair (LinearMap.mul ℤ ℤ) _ fun x y => ?_).2 ⟨h, ?_⟩
  · exact congrArg Multiplicative.ofAdd (mul_comm y x)
  · rwa [show (LinearMap.mul ℤ ℤ).flip = LinearMap.mul ℤ ℤ from LinearMap.ext₂ fun x y => mul_comm y x]

/-- The pairing `(m, n) ↦ 2 m n` of `ℤ` with itself is not perfect, though it has no kernel. -/
theorem not_isPerfect_zpowers_sq :
    ¬ IsPerfect ((zpowersMulHom (Multiplicative ℤ)).toMonoidHom.comp (powMonoidHom 2)) := fun h => by
  obtain ⟨m, hm⟩ := h.1.2 (MonoidHom.id _)
  have h1 := congrArg Multiplicative.toAdd (DFunLike.congr_fun hm (Multiplicative.ofAdd 1))
  simp at h1
  omega

/-- The pairing `(z, n) ↦ z ^ n` of `ℂˣ` with `ℤ` is not perfect, though `ℂˣ` is the character group
of `ℤ`: complex conjugation is a character of `ℂˣ` that is not a power. -/
theorem not_isPerfect_zpowers_complex : ¬ IsPerfect (zpowersMulHom ℂˣ).toMonoidHom := fun h => by
  obtain ⟨n, hn⟩ := h.2.2 (Units.map (starRingEnd ℂ : ℂ →* ℂ))
  have key (z : ℂˣ) : (z : ℂ) ^ n.toAdd = starRingEnd ℂ z := by
    simpa using congrArg Units.val (DFunLike.congr_fun hn z)
  have h2 : (2 : ℝ) ^ n.toAdd = 2 ^ (1 : ℤ) := by
    have := key (Units.mk0 2 two_ne_zero)
    rw [Units.val_mk0, Complex.conj_ofNat] at this
    exact Complex.ofReal_injective (by rw [zpow_one]; push_cast; exact this)
  have h3 := key (Units.mk0 Complex.I Complex.I_ne_zero)
  rw [zpow_right_injective₀ two_pos (by norm_num) h2, zpow_one, Units.val_mk0, Complex.conj_I] at h3
  exact Complex.I_ne_zero (self_eq_neg.1 h3)

end Perfect

end FurtherTheorems.InvertiblePairing
