/-
The extended mapping class group of the torus.
-/
import Canon.Lemmas.FundamentalGroup.TorusMonomial
import Canon.Lemmas.Surface.TorusType
import Canon.Surface.DehnNielsenBaer.Proofs
import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# The extended mapping class group of the torus

An invertible integral matrix acts on the torus by a monomial homeomorphism.  Every homeomorphism
of the torus is isotopic to exactly one of these, so the extended mapping class group of the torus
is `GL (Fin 2) ℤ`, matrices of determinant `-1` included.
-/

open Homeomorph

noncomputable section

namespace Checks.ExtendedMappingClasses

/-- The monomial map of the torus with the exponents `A`. -/
def monomial (A : Matrix (Fin 2) (Fin 2) ℤ) (x : Circle × Circle) : Circle × Circle :=
  (x.1 ^ A 0 0 * x.2 ^ A 0 1, x.1 ^ A 1 0 * x.2 ^ A 1 1)

/-- Monomial maps compose as their matrices multiply. -/
theorem monomial_monomial (A B : Matrix (Fin 2) (Fin 2) ℤ) (x : Circle × Circle) :
    monomial A (monomial B x) = monomial (A * B) x := by
  have key : ∀ (a b : Circle) (p q r s k l : ℤ),
      (a ^ r * b ^ s) ^ p * (a ^ k * b ^ l) ^ q = a ^ (p * r + q * k) * b ^ (p * s + q * l) := by
    intro a b p q r s k l
    rw [mul_zpow, mul_zpow, zpow_add, zpow_add, mul_comm p r, mul_comm q k, mul_comm p s,
      mul_comm q l, zpow_mul, zpow_mul, zpow_mul, zpow_mul]
    exact mul_mul_mul_comm _ _ _ _
  refine Prod.ext ?_ ?_ <;> simp only [monomial, Matrix.mul_apply, Fin.sum_univ_two] <;>
    exact key _ _ _ _ _ _ _ _

/-- The identity matrix gives the identity. -/
theorem monomial_one (x : Circle × Circle) : monomial 1 x = x := by
  simp [monomial]

/-- Monomial maps are continuous. -/
theorem continuous_monomial (A : Matrix (Fin 2) (Fin 2) ℤ) : Continuous (monomial A) := by
  unfold monomial
  fun_prop

/-- The monomial homeomorphism of the torus with an invertible matrix of exponents. -/
def monomialHomeomorph (A : GL (Fin 2) ℤ) : Circle × Circle ≃ₜ Circle × Circle where
  toFun := monomial A
  invFun := monomial (A⁻¹ : GL (Fin 2) ℤ)
  left_inv x := by
    rw [monomial_monomial, ← Units.val_mul, inv_mul_cancel, Units.val_one, monomial_one]
  right_inv x := by
    rw [monomial_monomial, ← Units.val_mul, mul_inv_cancel, Units.val_one, monomial_one]
  continuous_toFun := continuous_monomial _
  continuous_invFun := continuous_monomial _

/-- The mapping classes of the monomial homeomorphisms, as a homomorphism. -/
def monomialClass : GL (Fin 2) ℤ →* MappingClassGroup (Circle × Circle) where
  toFun A := MappingClassGroup.mk (monomialHomeomorph A)
  map_one' := congrArg MappingClassGroup.mk (Homeomorph.ext fun x => monomial_one x)
  map_mul' A B := congrArg MappingClassGroup.mk
    (Homeomorph.ext fun x => (monomial_monomial (A : Matrix (Fin 2) (Fin 2) ℤ) B x).symm)

/-- The winding numbers of the loops of the torus. -/
def winding : FundamentalGroup.Concat (Circle × Circle) (1, 1) ≃* Multiplicative (Fin 2 → ℤ) where
  toFun y := Multiplicative.ofAdd
    ![Multiplicative.toAdd (FundamentalGroup.torusEquiv 1 1 y.unop).1,
      Multiplicative.toAdd (FundamentalGroup.torusEquiv 1 1 y.unop).2]
  invFun v := MulOpposite.op ((FundamentalGroup.torusEquiv 1 1).symm
    (Multiplicative.ofAdd (Multiplicative.toAdd v 0),
      Multiplicative.ofAdd (Multiplicative.toAdd v 1)))
  left_inv y := by simp
  right_inv v := by
    refine Multiplicative.toAdd.injective (funext fun i => ?_)
    fin_cases i <;> simp
  map_mul' y z := by
    rw [MulOpposite.unop_mul, map_mul, mul_comm]
    refine Multiplicative.toAdd.injective (funext fun i => ?_)
    fin_cases i <;> rfl

/-- A monomial homeomorphism acts on the winding numbers through its matrix. -/
theorem winding_monomialHomeomorph (A : GL (Fin 2) ℤ)
    (γ : Path (monomialHomeomorph A (1, 1)) (1, 1))
    (y : FundamentalGroup.Concat (Circle × Circle) (1, 1)) :
    Multiplicative.toAdd (winding ((monomialHomeomorph A).mulAutFundamentalGroup γ y)) =
      (A : Matrix (Fin 2) (Fin 2) ℤ).mulVec (Multiplicative.toAdd (winding y)) := by
  have h : FundamentalGroup.torusEquiv 1 1
      ((monomialHomeomorph A).mulAutFundamentalGroup γ y).unop = _ :=
    (FundamentalGroup.torusEquiv_mulEquivOfPath (z := (monomialHomeomorph A (1, 1)).1)
      (w := (monomialHomeomorph A (1, 1)).2) γ _).trans (FundamentalGroup.torusEquiv_map_monomial
        (monomialHomeomorph A : C(Circle × Circle, Circle × Circle)) (A 0 0) (A 0 1) (A 1 0)
        (A 1 1) (fun _ _ => rfl) 1 1 y.unop)
  refine funext fun i => ?_
  fin_cases i <;> simp [winding, h, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- The fundamental group of the torus is commutative, so an outer class holds one automorphism. -/
theorem eq_of_mk_eq {φ ψ : MulAut (FundamentalGroup.Concat (Circle × Circle) (1, 1))}
    (h : (QuotientGroup.mk φ : OuterMulAut _) = QuotientGroup.mk ψ) : φ = ψ := by
  obtain ⟨c, hc⟩ := QuotientGroup.eq.1 h
  have h1 : MulAut.conj c = 1 := MulEquiv.ext fun y => winding.injective <| by
    rw [MulAut.conj_apply, map_mul, map_mul, map_inv, mul_comm, inv_mul_cancel_left]
    rfl
  exact (inv_mul_eq_one.1 (hc.symm.trans h1))

/-- Each automorphism of the fundamental group of the torus is given by an invertible matrix. -/
theorem exists_matrix (φ : MulAut (FundamentalGroup.Concat (Circle × Circle) (1, 1))) :
    ∃ A : GL (Fin 2) ℤ, ∀ y, Multiplicative.toAdd (winding (φ y)) =
      (A : Matrix (Fin 2) (Fin 2) ℤ).mulVec (Multiplicative.toAdd (winding y)) := by
  let L : (Fin 2 → ℤ) ≃ₗ[ℤ] (Fin 2 → ℤ) := (MulEquiv.toAdditive
    (winding.symm.trans (φ.trans winding)) : (Fin 2 → ℤ) ≃+ (Fin 2 → ℤ)).toIntLinearEquiv
  refine ⟨⟨LinearMap.toMatrix' (L : (Fin 2 → ℤ) →ₗ[ℤ] (Fin 2 → ℤ)),
    LinearMap.toMatrix' (L.symm : (Fin 2 → ℤ) →ₗ[ℤ] (Fin 2 → ℤ)), ?_, ?_⟩, fun y => ?_⟩
  · rw [← LinearMap.toMatrix'_comp]; simp
  · rw [← LinearMap.toMatrix'_comp]; simp
  · rw [LinearMap.toMatrix'_mulVec]
    exact congrArg (fun z => Multiplicative.toAdd (winding (φ z))) (winding.symm_apply_apply y).symm

/-- **The extended mapping class group of the torus is `GL (Fin 2) ℤ`**: every homeomorphism of the
torus is isotopic to exactly one monomial homeomorphism. -/
theorem bijective_monomialClass : Function.Bijective monomialClass := by
  have hP : PathConnectedSpace (Circle × Circle) := inferInstance
  have hinj := (Surface.toOuterMulAut_bijective_proved le_rfl Surface.isOfType_torus
    ((1, 1) : Circle × Circle)).2.1
  let γ : ∀ f : Circle × Circle ≃ₜ Circle × Circle, Path (f (1, 1)) (1, 1) :=
    fun f => PathConnectedSpace.somePath _ _
  constructor
  · refine (injective_iff_map_eq_one _).2 fun A hA => Units.ext ?_
    have h := congrArg (MappingClassGroup.toOuterMulAut ((1, 1) : Circle × Circle)) hA
    rw [map_one] at h
    have h1 : (monomialHomeomorph A).mulAutFundamentalGroup (γ _) = 1 :=
      eq_of_mk_eq ((toOuterMulAut_eq_mk _ _ _).symm.trans h)
    refine Matrix.ext_of_mulVec_single fun i => ?_
    have h2 := winding_monomialHomeomorph A (γ _)
      (winding.symm (Multiplicative.ofAdd (Pi.single i 1)))
    rw [h1, MulAut.one_apply, MulEquiv.apply_symm_apply] at h2
    rw [Units.val_one, Matrix.one_mulVec]
    exact h2.symm
  · intro c
    obtain ⟨⟨f, hf⟩, rfl⟩ := QuotientGroup.mk_surjective c
    obtain ⟨A, hA⟩ := exists_matrix (f.mulAutFundamentalGroup (γ f))
    refine ⟨A, hinj ?_⟩
    have h : (monomialHomeomorph A).mulAutFundamentalGroup (γ _) =
        f.mulAutFundamentalGroup (γ f) := MulEquiv.ext fun y =>
      winding.injective (Multiplicative.toAdd.injective
        ((winding_monomialHomeomorph A (γ _) y).trans (hA y).symm))
    exact ((toOuterMulAut_eq_mk _ _ (γ _)).trans (congrArg QuotientGroup.mk h)).trans
      (toOuterMulAut_eq_mk _ f (γ f)).symm

/-- The same in full: there is an isomorphism from `GL (Fin 2) ℤ` that takes a matrix to the mapping
class of the homeomorphism with these exponents. -/
theorem exists_torus_mulEquiv :
    ∃ e : GL (Fin 2) ℤ ≃* MappingClassGroup (Circle × Circle),
      ∀ (A : GL (Fin 2) ℤ) (f : Circle × Circle ≃ₜ Circle × Circle),
        (∀ x, f x = (x.1 ^ A 0 0 * x.2 ^ A 0 1, x.1 ^ A 1 0 * x.2 ^ A 1 1)) →
          e A = MappingClassGroup.mk f :=
  ⟨MulEquiv.ofBijective monomialClass bijective_monomialClass, fun _ _ hf =>
    congrArg MappingClassGroup.mk (Homeomorph.ext fun x => (hf x).symm)⟩

end Checks.ExtendedMappingClasses
