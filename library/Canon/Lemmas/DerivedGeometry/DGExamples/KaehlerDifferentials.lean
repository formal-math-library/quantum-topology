import Canon.DerivedGeometry.DG.DegreeZeroAlgebra
import Canon.Lemmas.DerivedGeometry.DGModule.HeartObjects
import Canon.Lemmas.DerivedGeometry.ReducedPoints.KoszulDiscrete
import Canon.Lemmas.SatakeTheory.DerivedFoundations.Derivations
import Mathlib.RingTheory.Kaehler.Polynomial

/-!
# The differentials of a commutative algebra in degree zero

They are its Kähler differentials; for the line they are free on that of the coordinate.

## Main definitions and results

* `DerivedGeometry.DG.kaehlerEquiv k A`: the isomorphism, which sends `D a` to the universal
  derivation of `a`.
* `DerivedGeometry.DGExamples.bijective_smul_lineCoordinate`: the line.
-/

universe u

open CategoryTheory CommDGAlgCat Polynomial SatakeTheory.DerivedFoundations

open scoped KaehlerDifferential

noncomputable section

namespace DerivedGeometry.DG

variable (k A : Type u) [CommRing k] [CommRing A] [Algebra k A]

/-- The differentials, as a module over the algebra. -/
local instance : Module A (differentials (ofAlgebra k A)).carrier :=
  (differentials (ofAlgebra k A)).module

local instance : Module k (differentials (ofAlgebra k A)).carrier :=
  Module.compHom _ (algebraMap k A)

local instance : IsScalarTower k A (differentials (ofAlgebra k A)).carrier :=
  ⟨fun c a x => by rw [Algebra.smul_def, mul_smul]; rfl⟩

/-- The Leibniz rule has no signs. -/
theorem universalDerivation_ofAlgebra_mul (a b : A) : universalDerivation (ofAlgebra k A) (a * b) =
    a • universalDerivation (ofAlgebra k A) b + b • universalDerivation (ofAlgebra k A) a := by
  refine (universalDerivation_mul (R := ofAlgebra k A) (mem_degreeZeroDeg_zero a) b).trans ?_
  rw [add_comm, Twist.twistPow_apply 0 (mem_degreeZeroDeg_zero b)]
  simp

/-- The universal derivation, over the scalars. -/
def scalarDerivation : Derivation k A (differentials (ofAlgebra k A)).carrier :=
  have hc (c : k) : universalDerivation (ofAlgebra k A) (algebraMap k A c) = 0 :=
    Subtype.ext (sub_eq_zero.2 (((derivationSection _).hom.toAlgHom.commutes c).trans
      ((zeroSection _).hom.toAlgHom.commutes c).symm))
  Derivation.mk'
    { toFun := universalDerivation (ofAlgebra k A)
      map_add' := map_add _
      map_smul' c a := by
        rw [Algebra.smul_def, universalDerivation_ofAlgebra_mul, hc, smul_zero, add_zero]
        rfl } (universalDerivation_ofAlgebra_mul k A)

/-- The Kähler differentials, as a dg module in degree zero. -/
def kaehlerModule : DGModule (ofAlgebra k A).obj where
  carrier := Ω[A⁄k]
  addCommGroup := inferInstance
  module := (inferInstance : Module A Ω[A⁄k])
  deg := DGModule.zeroDeg Ω[A⁄k]
  isInternal := DGModule.isInternal_zeroDeg Ω[A⁄k]
  smul_mem {m n a x} ha hx := by
    rcases eq_or_ne m 0 with rfl | hm
    · rcases eq_or_ne n 0 with rfl | hn
      · exact DGModule.mem_zeroDeg_zero _ _
      · rw [DGModule.eq_zero_of_mem_zeroDeg _ hn hx, smul_zero]
        exact zero_mem _
    · rw [eq_zero_of_mem_degreeZeroDeg hm ha, zero_smul]
      exact zero_mem _
  d := 0
  d_mem _ := zero_mem _
  d_d _ := rfl
  d_smul _ _ := by simp

/-- **The differentials of an algebra in degree zero are its Kähler differentials.** -/
theorem bijective_liftKaehlerDifferential :
    Function.Bijective (scalarDerivation k A).liftKaehlerDifferential := by
  let φ := (scalarDerivation k A).liftKaehlerDifferential
  have htw (n : ℤ) (b : A) : Twist.twistPow (ofAlgebra k A).obj n b = b := by
    rw [Twist.twistPow_apply n (mem_degreeZeroDeg_zero b)]
    simp
  obtain ⟨f, hf, hD⟩ := exists_comp_universalDerivation (M := kaehlerModule k A) (n := 0)
    (δ := (KaehlerDifferential.D k A).toLinearMap.toAddMonoidHom)
    ⟨fun {m a} ha => by
      rcases eq_or_ne m 0 with rfl | hm
      · exact DGModule.mem_zeroDeg_zero _ _
      · obtain rfl := eq_zero_of_mem_degreeZeroDeg hm ha
        exact (map_zero (KaehlerDifferential.D k A)).symm ▸
          zero_mem ((kaehlerModule k A).deg (m + 0)),
      (KaehlerDifferential.D k A).map_algebraMap, fun {m a} _ b => by
        rw [htw, zero_mul, Int.negOnePow_zero, Units.val_one, one_smul, add_comm]
        exact (KaehlerDifferential.D k A).leibniz a b⟩
  let ψ : (differentials (ofAlgebra k A)).carrier →ₗ[A] Ω[A⁄k] :=
    { f with map_smul' a w := (map_smul_twistPow hf a w).trans (by rw [htw]; rfl) }
  have h : ψ ∘ₗ φ = LinearMap.id :=
    Derivation.liftKaehlerDifferential_unique _ _ (Derivation.ext fun a =>
      (congrArg ψ ((scalarDerivation k A).liftKaehlerDifferential_comp_D a)).trans
        (DFunLike.congr_fun hD a))
  refine ⟨Function.LeftInverse.injective (g := ψ) (LinearMap.congr_fun h), fun w => ?_⟩
  have hw := closure_universalDerivation (R := ofAlgebra k A) ▸ AddSubgroup.mem_top w
  induction hw using AddSubgroup.closure_induction with
  | mem w h =>
    obtain ⟨a, b, rfl⟩ := h
    exact ⟨(a : A) • KaehlerDifferential.D k A b, by
      rw [map_smul, Derivation.liftKaehlerDifferential_comp_D]
      rfl⟩
  | zero => exact ⟨0, map_zero _⟩
  | add x y _ _ hx hy =>
    obtain ⟨x, rfl⟩ := hx
    obtain ⟨y, rfl⟩ := hy
    exact ⟨x + y, map_add _ _ _⟩
  | neg x _ hx =>
    obtain ⟨x, rfl⟩ := hx
    exact ⟨-x, map_neg _ _⟩

/-- The isomorphism from the Kähler differentials. -/
def kaehlerEquiv : Ω[A⁄k] ≃+ (differentials (ofAlgebra k A)).carrier :=
  AddEquiv.ofBijective _ (bijective_liftKaehlerDifferential k A)

theorem kaehlerEquiv_D (a : A) :
    kaehlerEquiv k A (KaehlerDifferential.D k A a) = universalDerivation (ofAlgebra k A) a :=
  (scalarDerivation k A).liftKaehlerDifferential_comp_D a

theorem kaehlerEquiv_smul (a : (ofAlgebra k A).obj.carrier) (w : Ω[A⁄k]) :
    kaehlerEquiv k A ((a : A) • w) = a • kaehlerEquiv k A w :=
  map_smul (scalarDerivation k A).liftKaehlerDifferential _ _

end DerivedGeometry.DG

namespace DerivedGeometry.DGExamples

open DG

variable (k : Type u) [CommRing k]

/-- The functions on the line. -/
def line : CommDGAlgCat.{u} k :=
  ofAlgebra k k[X]

/-- The coordinate of the line. -/
def lineCoordinate : (line k).obj.carrier :=
  (X : k[X])

/-- The differentials of the line are free on that of the coordinate. -/
theorem bijective_smul_lineCoordinate : Function.Bijective
    fun p : (line k).obj.carrier => p • universalDerivation (line k) (lineCoordinate k) := by
  let e := (KaehlerDifferential.polynomialEquiv k).symm.toAddEquiv.trans (kaehlerEquiv k k[X])
  refine (congrArg Function.Bijective (funext fun p : k[X] => ?_)).mp e.bijective
  change kaehlerEquiv k k[X] (p • KaehlerDifferential.D k k[X] X) = _
  rw [kaehlerEquiv_smul, kaehlerEquiv_D]
  rfl

/-- The map of the line that squares the coordinate. -/
def squareCoordinate : line k ⟶ line k :=
  ofAlgebraMap (aeval (X ^ 2 : k[X]))

theorem squareCoordinate_lineCoordinate :
    (squareCoordinate k).hom.toAlgHom (lineCoordinate k) = lineCoordinate k ^ 2 :=
  aeval_X (X ^ 2 : k[X])

/-- The differential of the square of the coordinate. -/
theorem universalDerivation_lineCoordinate_sq :
    universalDerivation (line k) (lineCoordinate k ^ 2) =
      (2 * lineCoordinate k) • universalDerivation (line k) (lineCoordinate k) := by
  rw [sq, two_mul, add_smul]
  exact universalDerivation_ofAlgebra_mul k k[X] X X

end DerivedGeometry.DGExamples

end
