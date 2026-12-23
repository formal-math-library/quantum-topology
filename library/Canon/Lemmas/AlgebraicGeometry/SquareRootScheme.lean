/-
Schemes of square roots of a sign over the rationals.
-/
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
import Mathlib.RingTheory.Etale.StandardEtale
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Square roots of a sign

For a sign `ε` the scheme `Spec ℚ[t]/(t² - ε)` is étale over `ℚ` and its points are the square
roots of `ε`.  For `ε = 1` it is the group `μ₂`, which acts simply transitively on the points of
every one of them; for `ε = -1` it has no rational point.

* `AlgebraicGeometry.squareRoots`: the scheme.
* `AlgebraicGeometry.SquareRoots.val`: the square root given by a point.
-/

open CategoryTheory Limits CartesianMonoidalCategory MonoidalCategory Polynomial
open scoped MonObj

noncomputable section

namespace AlgebraicGeometry

namespace SquareRoots

/-- The standard étale pair of `t² - ε`. -/
def pair (ε : ℤˣ) : StandardEtalePair ℚ where
  f := X ^ 2 - C ((ε : ℤ) : ℚ)
  monic_f := monic_X_pow_sub_C _ two_ne_zero
  g := 1
  cond := ⟨C (((ε : ℤ) : ℚ) / 2) * X, C (-((ε : ℤ) : ℚ)), 0, by
    rw [derivative_sub, derivative_X_pow, derivative_C, sub_zero, pow_zero, Nat.cast_two,
      Nat.add_sub_cancel_right (n := 1) (m := 1), pow_one, mul_mul_mul_comm, ← C_mul,
      mul_div_cancel₀ _ two_ne_zero, C_neg]
    have h : (C ((ε : ℤ) : ℚ)) * C ((ε : ℤ) : ℚ) = 1 := by
      rw [← C_mul, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one,
        Int.cast_one, C_1]
    linear_combination h⟩

end SquareRoots

/-- The scheme of square roots of the sign `ε` over the rationals. -/
def squareRoots (ε : ℤˣ) : Over (Spec (CommRingCat.of ℚ)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℚ (SquareRoots.pair ε).Ring)))

namespace SquareRoots

variable {ε : ℤˣ} {T T' : Over (Spec (CommRingCat.of ℚ))}

/-- A scheme has at most one map to the spectrum of the rationals. -/
theorem hom_spec_rat_unique {Y : Scheme.{0}} (f g : Y ⟶ Spec (CommRingCat.of ℚ)) : f = g :=
  (ΓSpec.adjunction.homEquiv Y (Opposite.op (CommRingCat.of ℚ))).symm.injective
    (Quiver.Hom.unop_inj (CommRingCat.hom_ext (Subsingleton.elim _ _)))

/-- A map from the ring of square roots is determined by the image of the generator. -/
theorem ringHom_ext {R : Type} [CommRing R] {φ ψ : (pair ε).Ring →+* R}
    (h : φ (pair ε).X = ψ (pair ε).X) : φ = ψ := by
  let _ : Algebra ℚ R := (φ.comp (algebraMap ℚ (pair ε).Ring)).toAlgebra
  let a : (pair ε).Ring →ₐ[ℚ] R := { φ with commutes' := fun _ => rfl }
  let b : (pair ε).Ring →ₐ[ℚ] R :=
    { ψ with commutes' := fun r => DFunLike.congr_fun (Subsingleton.elim
        (ψ.comp (algebraMap ℚ (pair ε).Ring)) (algebraMap ℚ R)) r }
  exact congrArg AlgHom.toRingHom ((pair ε).hom_ext (f := a) (g := b) h)

/-- The coordinate on the scheme of square roots. -/
def coord (ε : ℤˣ) : Γ((squareRoots ε).left, ⊤) :=
  (Scheme.ΓSpecIso (CommRingCat.of (pair ε).Ring)).inv (pair ε).X

/-- The square root given by a point. -/
def val (x : T ⟶ squareRoots ε) : Γ(T.left, ⊤) :=
  x.left.appTop (coord ε)

theorem val_comp (f : T' ⟶ T) (x : T ⟶ squareRoots ε) :
    val (f ≫ x) = f.left.appTop (val x) := by
  rw [val, Over.comp_left, Scheme.Hom.comp_appTop]
  rfl

theorem X_sq : (pair ε).X ^ 2 = ((ε : ℤ) : (pair ε).Ring) := by
  have h := (StandardEtalePair.hasMap_X (P := pair ε)).1
  have hf : (pair ε).f = X ^ 2 - C ((ε : ℤ) : ℚ) := rfl
  rw [hf, aeval_sub, map_pow, aeval_X, aeval_C, map_intCast, sub_eq_zero] at h
  exact h

theorem val_sq (x : T ⟶ squareRoots ε) : val x ^ 2 = ((ε : ℤ) : Γ(T.left, ⊤)) := by
  have hc : (Scheme.ΓSpecIso (CommRingCat.of (pair ε).Ring)).inv.hom (pair ε).X ^ 2 =
      ((ε : ℤ) : Γ(Spec (CommRingCat.of (pair ε).Ring), ⊤)) := by
    rw [← map_pow, X_sq, map_intCast]
  exact ((map_pow x.left.appTop.hom (coord ε) 2).symm.trans (congrArg x.left.appTop.hom hc)).trans
    (map_intCast x.left.appTop.hom (ε : ℤ))

theorem val_injective : Function.Injective (val : (T ⟶ squareRoots ε) → Γ(T.left, ⊤)) := by
  intro x y h
  have key : ∀ f : T.left ⟶ Spec (CommRingCat.of (pair ε).Ring), f = T.left.toSpecΓ ≫
      Spec.map ((Scheme.ΓSpecIso (CommRingCat.of (pair ε).Ring)).inv ≫ f.appTop) := by
    intro f
    rw [Spec.map_comp, ← Scheme.toSpecΓ_naturality_assoc]
    exact ((congrArg (f ≫ ·) (toSpecΓ_SpecMap_ΓSpecIso_inv _)).trans (Category.comp_id _)).symm
  refine Over.OverMorphism.ext ((key x.left).trans (Eq.trans ?_ (key y.left).symm))
  exact congrArg (fun φ => T.left.toSpecΓ ≫ Spec.map φ) (CommRingCat.hom_ext (ringHom_ext h))

/-- The point with the given square root. -/
def mkPoint (t : Γ(T.left, ⊤)) (h : t ^ 2 = ((ε : ℤ) : Γ(T.left, ⊤))) : T ⟶ squareRoots ε :=
  letI : Algebra ℚ Γ(T.left, ⊤) :=
    ((Scheme.ΓSpecIso (CommRingCat.of ℚ)).inv ≫ T.hom.appTop).hom.toAlgebra
  Over.homMk (T.left.toSpecΓ ≫ Spec.map (CommRingCat.ofHom ((pair ε).lift t
    ⟨by simp [pair, h], by simp [pair]⟩).toRingHom)) (hom_spec_rat_unique _ _)

theorem val_mkPoint (t : Γ(T.left, ⊤)) (h : t ^ 2 = ((ε : ℤ) : Γ(T.left, ⊤))) :
    val (mkPoint t h) = t := by
  let _ : Algebra ℚ Γ(T.left, ⊤) :=
    ((Scheme.ΓSpecIso (CommRingCat.of ℚ)).inv ≫ T.hom.appTop).hom.toAlgebra
  change ((Scheme.ΓSpecIso (CommRingCat.of (pair ε).Ring)).inv ≫ (T.left.toSpecΓ ≫
    Spec.map _).appTop) (pair ε).X = t
  rw [Scheme.Hom.comp_appTop, ← Scheme.ΓSpecIso_inv_naturality_assoc, Scheme.toSpecΓ_appTop,
    Iso.inv_hom_id, Category.comp_id]
  exact (pair ε).lift_X t ⟨by simp [pair, h], by simp [pair]⟩

@[ext]
theorem point_ext {x y : T ⟶ squareRoots ε} (h : val x = val y) : x = y :=
  val_injective h

instance : Etale (squareRoots ε).hom := by
  change Etale (Spec.map (CommRingCat.ofHom (algebraMap ℚ (pair ε).Ring)))
  rw [HasRingHomProperty.Spec_iff (P := @Etale), CommRingCat.hom_ofHom, RingHom.etale_algebraMap]
  infer_instance

instance : Surjective (squareRoots ε).hom := by
  refine ⟨fun x => ?_⟩
  have : Nontrivial (pair ε).Ring := by
    let _ : Algebra ℚ ℂ := inferInstance
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq ((ε : ℤ) : ℂ) zero_lt_two
    exact ((pair ε).lift z ⟨by simp [pair, hz], by simp [pair]⟩).toRingHom.domain_nontrivial
  exact ⟨(Classical.arbitrary _ : PrimeSpectrum (pair ε).Ring), Subsingleton.elim _ _⟩

/-- The point `1` of `μ₂`. -/
abbrev onePoint : T ⟶ squareRoots 1 :=
  mkPoint 1 (by simp)

/-- The product of a point of `μ₂` and a square root. -/
abbrev mulPoint (g : T ⟶ squareRoots 1) (x : T ⟶ squareRoots ε) : T ⟶ squareRoots ε :=
  mkPoint (val g * val x) (by simp [mul_pow, val_sq])

/-- The multiplication of square roots makes `μ₂` a group. -/
instance : GrpObj (squareRoots 1) where
  one := onePoint
  mul := mulPoint (fst _ _) (snd _ _)
  one_mul := by
    ext
    simp only [val_comp, val_mkPoint, map_mul]
    simp only [← val_comp]
    simp [leftUnitor_hom]
    simp [val_comp, val_mkPoint]
  mul_one := by
    ext
    simp only [val_comp, val_mkPoint, map_mul]
    simp only [← val_comp]
    simp [rightUnitor_hom]
    simp [val_comp, val_mkPoint]
  mul_assoc := by
    ext
    simp only [val_comp, val_mkPoint, map_mul]
    simp only [← val_comp]
    simp
    simp only [val_comp, val_mkPoint, map_mul]
    simp only [← val_comp]
    simp [mul_assoc]
  inv := 𝟙 _
  left_inv := by
    ext
    simp only [val_comp, val_mkPoint, map_mul]
    simp only [← val_comp, lift_fst, lift_snd]
    simp [← sq, val_sq]
  right_inv := by
    ext
    simp only [val_comp, val_mkPoint, map_mul]
    simp only [← val_comp, lift_fst, lift_snd]
    simp [← sq, val_sq]

/-- The action of `μ₂` on square roots by multiplication. -/
instance : ModObj (squareRoots 1) (squareRoots ε) where
  smul := mulPoint (fst _ _) (snd _ _)
  one_smul := by
    ext
    simp only [MonObj.one, val_comp, val_mkPoint, map_mul]
    simp only [← val_comp]
    simp [leftUnitor_hom]
    simp [val_comp, val_mkPoint]
  mul_smul := by
    ext
    simp only [MonObj.mul, val_comp, val_mkPoint, map_mul]
    simp only [← val_comp]
    simp
    simp only [val_comp, val_mkPoint, map_mul]
    simp only [← val_comp]
    simp [mul_assoc]

@[simp]
theorem val_one : val (1 : T ⟶ squareRoots 1) = 1 := by
  simp [Hom.one_def, MonObj.one, val_comp, val_mkPoint]

@[simp]
theorem val_mul (g h : T ⟶ squareRoots 1) : val (g * h) = val g * val h := by
  simp only [Hom.mul_def, MonObj.mul, val_comp, val_mkPoint, map_mul]
  simp only [← val_comp]
  simp

@[simp]
theorem val_smul (g : T ⟶ squareRoots 1) (x : T ⟶ squareRoots ε) :
    val (g • x) = val g * val x := by
  simp only [Hom.smul_def, ModObj.smul, val_comp, val_mkPoint, map_mul]
  simp only [← val_comp]
  simp

/-- Any two square roots differ by a unique point of `μ₂`. -/
theorem existsUnique_smul_eq (x y : T ⟶ squareRoots ε) :
    ∃! g : T ⟶ squareRoots 1, g • x = y := by
  have hu : ((ε : ℤ) : Γ(T.left, ⊤)) * (ε : ℤ) = 1 := by
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
  have hx := val_sq x
  refine ⟨mkPoint (((ε : ℤ) : Γ(T.left, ⊤)) * val x * val y) ?_, ?_, fun g hg => ?_⟩
  · simp only [mul_pow, val_sq, Units.val_one, Int.cast_one]
    linear_combination (((ε : ℤ) : Γ(T.left, ⊤)) * (ε : ℤ) + 1) * hu
  · ext
    rw [val_smul, val_mkPoint]
    linear_combination ((ε : ℤ) : Γ(T.left, ⊤)) * val y * hx + val y * hu
  · subst hg
    ext
    rw [val_mkPoint, val_smul]
    linear_combination -((ε : ℤ) : Γ(T.left, ⊤)) * val g * hx - val g * hu

/-- Minus one has no rational square root. -/
theorem isEmpty_point_neg_one :
    IsEmpty (Over.mk (𝟙 (Spec (CommRingCat.of ℚ))) ⟶ squareRoots (-1)) := by
  refine ⟨fun x => ?_⟩
  have h := congrArg (Scheme.ΓSpecIso (CommRingCat.of ℚ)).hom (val_sq x)
  simp only [map_pow, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one] at h
  rw [map_neg, map_one] at h
  exact absurd h (ne_of_gt (lt_of_lt_of_le neg_one_lt_zero (sq_nonneg (_ : ℚ))))

/-- Minus one is not one, as a point of `μ₂`. -/
theorem exists_ne_one :
    ∃ g : Over.mk (𝟙 (Spec (CommRingCat.of ℚ))) ⟶ squareRoots 1, g ≠ 1 := by
  refine ⟨mkPoint (-1) (by simp), fun h => ?_⟩
  have h' := congrArg (fun g => (Scheme.ΓSpecIso (CommRingCat.of ℚ)).hom (val g)) h
  simp [val_mkPoint] at h'
  norm_num at h'

end SquareRoots

end AlgebraicGeometry
