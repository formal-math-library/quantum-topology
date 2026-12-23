/-
Tests of ribbon elements of quasitriangular Hopf algebras, ordinary or topological.
-/
import Canon.Hadic.RibbonElement
import Canon.Hadic.Core
import Canon.Hopf.Ribbon
import Canon.Lemmas.Hadic.NicholsTwo
import Canon.Lemmas.Hadic.OrdinaryRibbon
import Canon.Lemmas.Hadic.QuadRibbonElement
import Canon.Lemmas.Hopf.CyclicThreeStar
import Canon.Lemmas.Hopf.NicholsTwoRibbon
import Canon.Lemmas.Hopf.RMatrixExamples
import Canon.Lemmas.Hopf.Ribbon

/-!
# Tests of ribbon elements

* The form of the sources: `Δ(v) = (R₂₁ R)⁻¹ (v ⊗̂ v)`
  (`comul_eq_inverse_mul_of_isRibbonElement`).  A ribbon element of a topological Hopf algebra is
  invertible, `g = u v⁻¹` satisfies `g x = S²(x) g`, and the sums `∑ S(R₁) g R₂` and `∑ R₂ g R₁`
  of Habiro and Lê are `v` and `v⁻¹` (`ribbonElement_eq_of_isRibbonElement`).
* A topological example over `k⟦X⟧`: the functions on `ℤ/2 × ℤ/2` with the R-matrix of the
  bicharacter `(-1)^(a₁ b₂)`, which is not triangular.  Its ribbon elements are the four
  functions `a ↦ (-1)^(a₁ a₂) χ(a)`, `χ` a character (`isRibbonElement_quadFun_iff`,
  `isRibbonElement_quadFun_mul_chi`); `1` is not one.  Each of the laws `v² = u S(u)`,
  `S(v) = v` and `ε(v) = 1` fails alone for a changed antipode or counit.
* Ordinary Hopf algebras over `k`, on which `X` acts as zero: the notion is
  `Hopf.IsRibbonElement` (`isRibbonElement_ordinary_iff`).  Nichols' Hopf algebra `E(2)` and
  Sweedler's Hopf algebra, which are neither commutative nor cocommutative, are examples; the
  group-like element of Sweedler's Hopf algebra satisfies every law but is not central.  In the
  group algebra of `ℤ/3` neither `R₂₁ R` nor the ribbon element is an involution.
* Hopf algebras over `k⟦X⟧` in the algebraic sense (`isRibbonElement_toCompletion`): `E(2)` over
  `k⟦X⟧` with an R-matrix and a ribbon element that depend on `h`.
* Hopf-∗-algebras: a ribbon element is unitary on both sides and `v⁻¹ = v*`.  The functions on
  `ℤ/2 × ℤ/2` with the exchange of the coordinates, where one of the ribbon elements of the
  Hopf algebra is not unitary; the group algebra of `ℤ/3` over `ℂ`, whose ribbon element is
  unitary and not self-adjoint.
-/

namespace Hadic.RibbonElementSanity

open PowerSeries TensorProduct

section General

variable (k : Type*) [CommRing k] {A : Type*} [Ring A] [Algebra k⟦X⟧ A]
  [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A] {Λ : Type*} [CommRing Λ] [Algebra k⟦X⟧ Λ]

/-- The coproduct of a ribbon element in the form of the sources:
`Δ(v) = (R₂₁ R)⁻¹ (v ⊗̂ v)`. -/
theorem comul_eq_inverse_mul_of_isRibbonElement {Δ : A →ₐ[k⟦X⟧] completedTensor k A A}
    {ε : A →ₐ[k⟦X⟧] Λ} {S : A →ₗ[k⟦X⟧] A} {R : completedTensor k A A} {v : A}
    (h : IsRibbonElement k Δ ε S R v) :
    Δ v = Ring.inverse (completedTensorComm k A A R * R) * tmul k v v := by
  have hu : IsUnit (completedTensorComm k A A R * R) := (h.isUnit.map _).mul h.isUnit
  rw [← h.comul, ← mul_assoc, Ring.inverse_mul_cancel _ hu, one_mul]

variable {Δ : A →ₐ[k⟦X⟧] completedTensor k A A} {ε : A →ₐ[k⟦X⟧] k⟦X⟧} {S : A →ₗ[k⟦X⟧] A}
  {R : completedTensor k A A} {v : A}

/-- A ribbon element of a topological Hopf algebra is invertible: its square `u S(u)` is. -/
theorem isUnit_of_isRibbonElement (hA : IsAntipode k Δ ε S) (h : IsRibbonElement k Δ ε S R v) :
    IsUnit v := by
  have hsq : IsUnit (v * v) := by
    rw [h.sq]
    exact (h.toIsUniversalRMatrix.isUnit_drinfeldElement k hA).mul
      (h.toIsUniversalRMatrix.isUnit_antipode_drinfeldElement k hA)
  obtain ⟨w, hw1, hw2⟩ := isUnit_iff_exists.1 hsq
  refine isUnit_iff_exists.2 ⟨v * w, ?_, ?_⟩
  · rw [← mul_assoc, hw1]
  · rw [← h.central (v * w), ← mul_assoc, hw1]

/-- In a topological ribbon Hopf algebra the element `g = u v⁻¹` satisfies `g x = S²(x) g`: it
is the balanced element. -/
theorem drinfeldElement_mul_inverse_mul_of_isRibbonElement (hA : IsAntipode k Δ ε S)
    (h : IsRibbonElement k Δ ε S R v) (x : A) :
    drinfeldElement k S R * Ring.inverse v * x =
      S (S x) * (drinfeldElement k S R * Ring.inverse v) :=
  h.toIsUniversalRMatrix.mul_eq_antipode_antipode_mul k hA (isUnit_of_isRibbonElement k hA h)
    h.central (by rw [mul_assoc, Ring.inverse_mul_cancel _ (isUnit_of_isRibbonElement k hA h),
      mul_one]) x

/-- Link with the formulas of Habiro and Lê.  In a topological ribbon Hopf algebra with ribbon
element `v` and balanced element `g = u v⁻¹`, the sum `∑ S(R₁) g R₂` of `Hadic.ribbonFormula` is
`v` and the sum `∑ R₂ g R₁` of `Hadic.ribbonInverse` is its inverse. -/
theorem ribbonElement_eq_of_isRibbonElement (hA : IsAntipode k Δ ε S)
    (h : IsRibbonElement k Δ ε S R v) :
    ribbonFormula k S R (drinfeldElement k S R * Ring.inverse v) = v ∧
      ribbonInverse k R (drinfeldElement k S R * Ring.inverse v) = Ring.inverse v := by
  have hv := isUnit_of_isRibbonElement k hA h
  have hg : drinfeldElement k S R * Ring.inverse v * v = drinfeldElement k S R := by
    rw [mul_assoc, Ring.inverse_mul_cancel _ hv, mul_one]
  exact ⟨h.toIsUniversalRMatrix.completionLinearLift_antipode_mul_mul_eq k hA hv h.central h.sq
    hg, (h.toIsUniversalRMatrix.inverse_eq_completionLinearLift_mul_mul k hA hv h.central
      hg).symm⟩

end General

/-! ### The functions on `ℤ/2 × ℤ/2` -/

section Quad

open Quad QuadFun

variable (k : Type*) [CommRing k]

attribute [local instance] QuadFun.isAdicComplete

/-- A real example.  The functions on `ℤ/2 × ℤ/2` with values in `k⟦X⟧`, with the coproduct of
the group, the evaluation at `0` as counit, the identity as antipode and the universal R-matrix
`∑ (-1)^(a₁ b₂) • δ_a ⊗̂ δ_b`, are a ribbon Hopf algebra with the ribbon element
`a ↦ (-1)^(a₁ a₂)`, which is also the Drinfeld element. -/
theorem isRibbonElement_quadFun :
    IsRibbonElement k (QuadFun.comul k) (Pi.evalAlgHom k⟦X⟧ (fun _ : Quad => k⟦X⟧) 0)
      LinearMap.id (rMatrix k) (ribbon k) where
  toIsUniversalRMatrix := QuadFun.isUniversalRMatrix k
  central := fun x => mul_comm _ _
  sq := by rw [drinfeldElement_id_rMatrix, LinearMap.id_apply]
  antipode_eq := rfl
  counit_eq := ribbon_zero k
  comul := (comm_rMatrix_mul_rMatrix_mul_comul_eq_tmul_iff k _).2 (chiSgn_mul_ribbon_add k)

/-- The Drinfeld element of the functions on `ℤ/2 × ℤ/2` is `1 - 2 e e'`, where `e` and `e'` are
the indicator functions of the elements with first and with second coordinate `1`: the antipode
is applied to the second factor of `R = 1 - 2 e ⊗̂ e'` and the product is taken with the second
factor on the left. -/
theorem drinfeldElement_quadFun :
    drinfeldElement k LinearMap.id (rMatrix k) =
      1 + (-2 : k⟦X⟧) • (sndOne k * fstOne k) := by
  rw [drinfeldElement_rMatrix, LinearMap.id_apply, LinearMap.id_apply]

/-- The ribbon elements of the functions on `ℤ/2 × ℤ/2`, in coordinates: the functions `v` with
`v² = 1`, `v(0) = 1` and `(-1)^(a₁ b₂ + a₂ b₁) v(a + b) = v(a) v(b)` for all `a` and `b`. -/
theorem isRibbonElement_quadFun_iff (v : QuadFun k) :
    IsRibbonElement k (QuadFun.comul k) (Pi.evalAlgHom k⟦X⟧ (fun _ : Quad => k⟦X⟧) 0)
        LinearMap.id (rMatrix k) v ↔
      v * v = 1 ∧ v 0 = 1 ∧ ∀ a b : Quad, (chiSgn a b : k⟦X⟧) * v (a + b) = v a * v b := by
  constructor
  · intro h
    refine ⟨?_, h.counit_eq, (comm_rMatrix_mul_rMatrix_mul_comul_eq_tmul_iff k v).1 h.comul⟩
    rw [h.sq, drinfeldElement_id_rMatrix, LinearMap.id_apply, ribbon_mul_ribbon]
  · rintro ⟨h1, h2, h3⟩
    exact ⟨QuadFun.isUniversalRMatrix k, fun x => mul_comm _ _, by
      rw [h1, drinfeldElement_id_rMatrix, LinearMap.id_apply, ribbon_mul_ribbon], rfl, h2,
      (comm_rMatrix_mul_rMatrix_mul_comul_eq_tmul_iff k v).2 h3⟩

/-- A ribbon element is a choice: the products of the function `a ↦ (-1)^(a₁ a₂)` with the four
characters `χ_c` of the group are ribbon elements of the functions on `ℤ/2 × ℤ/2`. -/
theorem isRibbonElement_quadFun_mul_chi (c : Quad) :
    IsRibbonElement k (QuadFun.comul k) (Pi.evalAlgHom k⟦X⟧ (fun _ : Quad => k⟦X⟧) 0)
      LinearMap.id (rMatrix k) (ribbon k * chi k c) := by
  refine (isRibbonElement_quadFun_iff k _).2 ⟨?_, ?_, fun a b => ?_⟩
  · rw [mul_mul_mul_comm, ribbon_mul_ribbon, chi_mul_chi, one_mul]
  · change ribbon k 0 * chi k c 0 = 1
    rw [ribbon_zero, chi_zero, one_mul]
  · change (chiSgn a b : k⟦X⟧) * (ribbon k (a + b) * chi k c (a + b)) =
      ribbon k a * chi k c a * (ribbon k b * chi k c b)
    rw [← mul_assoc, chiSgn_mul_ribbon_add, chi_add]
    ring

/-- The unit is not a ribbon element of the functions on `ℤ/2 × ℤ/2` when `2 ≠ 0` in `k`: the
R-matrix is not triangular, and `Δ(1) = 1 ⊗̂ 1` differs from `(R₂₁ R)⁻¹`. -/
theorem not_isRibbonElement_quadFun_one (h2 : (2 : k) ≠ 0) :
    ¬ IsRibbonElement k (QuadFun.comul k) (Pi.evalAlgHom k⟦X⟧ (fun _ : Quad => k⟦X⟧) 0)
      LinearMap.id (rMatrix k) 1 := by
  intro h
  have h3 := ((isRibbonElement_quadFun_iff k 1).1 h).2.2 (1, 0) (0, 1)
  have hc : chiSgn (1, 0) (0, 1) = -1 := by decide
  rw [hc] at h3
  simp only [Pi.one_apply, mul_one, Int.cast_neg, Int.cast_one] at h3
  exact neg_one_ne_one k h2 h3

/-- The law `v² = u S(u)` sees the antipode.  With the exchange of the two coordinates in place
of the antipode, the function `a ↦ (-1)^(a₁ a₂)` satisfies every law of a ribbon element except
this one, for then `u S(u)` is `a ↦ (-1)^(a₁ + a₂)`, and it is not a ribbon element when `2 ≠ 0`
in `k`. -/
theorem not_isRibbonElement_quadFun_funLeft_swap (h2 : (2 : k) ≠ 0) :
    ¬ IsRibbonElement k (QuadFun.comul k) (Pi.evalAlgHom k⟦X⟧ (fun _ : Quad => k⟦X⟧) 0)
      (LinearMap.funLeft k⟦X⟧ k⟦X⟧ (Prod.swap : Quad → Quad)) (rMatrix k) (ribbon k) := by
  intro h
  have h3 := congrFun h.sq (1, 0)
  rw [drinfeldElement_rMatrix] at h3
  have e1 : LinearMap.funLeft k⟦X⟧ k⟦X⟧ (Prod.swap : Quad → Quad) (1 : QuadFun k) = 1 := rfl
  have e2 : LinearMap.funLeft k⟦X⟧ k⟦X⟧ (Prod.swap : Quad → Quad) (sndOne k) = fstOne k := rfl
  rw [e1, e2] at h3
  have f10 : fstOne k (1, 0) = 1 := by
    have e : (((1, 0) : Quad).1.val : ℤ) = 1 := by decide
    change (((((1, 0) : Quad).1.val : ℤ)) : k⟦X⟧) = 1
    rw [e, Int.cast_one]
  have f01 : fstOne k (0, 1) = 0 := by
    have e : (((0, 1) : Quad).1.val : ℤ) = 0 := by decide
    change (((((0, 1) : Quad).1.val : ℤ)) : k⟦X⟧) = 0
    rw [e, Int.cast_zero]
  simp only [Pi.mul_apply, Pi.add_apply, Pi.smul_apply, Pi.one_apply, funLeft_swap_apply,
    Prod.swap_prod_mk, ribbon_one_zero, f10, f01, smul_eq_mul, mul_one, mul_zero, add_zero]
    at h3
  exact neg_one_ne_one k h2 (by linear_combination -h3)

/-- The law `S(v) = v` is a condition of its own.  With the map `f ↦ f(0) 1`, the unit after the
counit, in place of the antipode, the function `a ↦ (-1)^(a₁ a₂)` satisfies every law of a ribbon
element except `S(v) = v`, and it is not a ribbon element when `2 ≠ 0` in `k`. -/
theorem not_isRibbonElement_quadFun_unit_comp_counit (h2 : (2 : k) ≠ 0) :
    ¬ IsRibbonElement k (QuadFun.comul k) (Pi.evalAlgHom k⟦X⟧ (fun _ : Quad => k⟦X⟧) 0)
      (Algebra.linearMap k⟦X⟧ (QuadFun k) ∘ₗ LinearMap.proj 0) (rMatrix k) (ribbon k) := by
  intro h
  have h3 := congrFun h.antipode_eq (1, 1)
  simp only [LinearMap.comp_apply, LinearMap.proj_apply, Algebra.linearMap_apply, ribbon_zero,
    map_one, Pi.one_apply, ribbon_one_one] at h3
  exact neg_one_ne_one k h2 h3.symm

/-- The law `ε(v) = 1` is a condition of its own.  With the evaluation at `(1, 1)` in place of
the counit, the function `a ↦ (-1)^(a₁ a₂)` satisfies every law of a ribbon element except
`ε(v) = 1`, and it is not a ribbon element when `2 ≠ 0` in `k`. -/
theorem not_isRibbonElement_quadFun_eval_one_one (h2 : (2 : k) ≠ 0) :
    ¬ IsRibbonElement k (QuadFun.comul k) (Pi.evalAlgHom k⟦X⟧ (fun _ : Quad => k⟦X⟧) (1, 1))
      LinearMap.id (rMatrix k) (ribbon k) := by
  intro h
  have h3 := h.counit_eq
  rw [Pi.evalAlgHom_apply, ribbon_one_one] at h3
  exact neg_one_ne_one k h2 h3

end Quad

/-! ### Hopf-∗-algebras -/

section Star

variable (k : Type*) [CommRing k] {A : Type*} [Ring A] [Algebra k⟦X⟧ A]
  [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A] {Λ : Type*} [CommRing Λ] [Algebra k⟦X⟧ Λ]
  [StarRing A] {Δ : A →ₐ[k⟦X⟧] completedTensor k A A} {ε : A →ₐ[k⟦X⟧] Λ} {S : A →ₗ[k⟦X⟧] A}
  {R : completedTensor k A A} {v : A}

/-- A ribbon element of a Hopf-∗-algebra is unitary on both sides: `v v* = 1` too. -/
theorem mul_star_self_of_isStarRibbonElement (h : IsStarRibbonElement k Δ ε S R v) :
    v * star v = 1 := by
  rw [h.central (star v)]
  exact h.star_mul_self

/-- A ribbon element of a Hopf-∗-algebra is invertible and its inverse is `v*`. -/
theorem inverse_eq_star_of_isStarRibbonElement (h : IsStarRibbonElement k Δ ε S R v) :
    IsUnit v ∧ Ring.inverse v = star v := by
  have h1 := mul_star_self_of_isStarRibbonElement k h
  have hu : IsUnit v := isUnit_iff_exists.2 ⟨star v, h1, h.star_mul_self⟩
  refine ⟨hu, ?_⟩
  rw [← mul_one (Ring.inverse v), ← h1, ← mul_assoc, Ring.inverse_mul_cancel v hu, one_mul]

end Star

section QuadStar

open Quad QuadFun

variable (k : Type*) [CommRing k]

attribute [local instance] QuadFun.isAdicComplete QuadFun.swapStarRing

/-- A real example of the ∗-case.  With the involution `f* = f ∘ swap`, which exchanges the two
coordinates, the functions on `ℤ/2 × ℤ/2` are a Hopf-∗-algebra whose R-matrix is unitary: the
image `R*` of `R` under `ξ ⊗̂ η ↦ η* ⊗̂ ξ*` is `R`, and `R R = 1`. -/
theorem rMatrix_unitary_quadFun :
    completedTensorComm k (QuadFun k) (QuadFun k)
        (completionLinearMap k (TensorProduct.map
          (LinearMap.funLeft k⟦X⟧ k⟦X⟧ (Prod.swap : Quad → Quad))
          (LinearMap.funLeft k⟦X⟧ k⟦X⟧ (Prod.swap : Quad → Quad))) (rMatrix k)) *
      rMatrix k = 1 ∧
      ∀ f : QuadFun k, star f = LinearMap.funLeft k⟦X⟧ k⟦X⟧ (Prod.swap : Quad → Quad) f :=
  ⟨by rw [comm_funLeft_swap_rMatrix, rMatrix_mul_rMatrix], fun _ => rfl⟩

/-- The function `a ↦ (-1)^(a₁ a₂)` is a ribbon element of this Hopf-∗-algebra: it is its own
adjoint and its own inverse. -/
theorem isStarRibbonElement_quadFun :
    IsStarRibbonElement k (QuadFun.comul k) (Pi.evalAlgHom k⟦X⟧ (fun _ : Quad => k⟦X⟧) 0)
      LinearMap.id (rMatrix k) (ribbon k) :=
  { isRibbonElement_quadFun k with
    star_mul_self := by
      funext a
      change ribbon k a.swap * ribbon k a = 1
      rw [ribbon_swap]
      exact congrFun (ribbon_mul_ribbon k) a }

/-- A ribbon element of the Hopf algebra that is not one of the Hopf-∗-algebra.  The product of
the function `a ↦ (-1)^(a₁ a₂)` with the character `a ↦ (-1)^(a₁)` is a ribbon element of the
functions on `ℤ/2 × ℤ/2`, but it is not unitary for the involution `f* = f ∘ swap` when `2 ≠ 0`
in `k`: `v* v` is the character `a ↦ (-1)^(a₁ + a₂)`. -/
theorem not_isStarRibbonElement_quadFun_mul_chi (h2 : (2 : k) ≠ 0) :
    IsRibbonElement k (QuadFun.comul k) (Pi.evalAlgHom k⟦X⟧ (fun _ : Quad => k⟦X⟧) 0)
        LinearMap.id (rMatrix k) (ribbon k * chi k (0, 1)) ∧
      ¬ IsStarRibbonElement k (QuadFun.comul k) (Pi.evalAlgHom k⟦X⟧ (fun _ : Quad => k⟦X⟧) 0)
        LinearMap.id (rMatrix k) (ribbon k * chi k (0, 1)) := by
  refine ⟨isRibbonElement_quadFun_mul_chi k (0, 1), fun h => ?_⟩
  have h3 := congrFun h.star_mul_self (1, 0)
  have c01 : chi k (0, 1) (0, 1) = 1 := by
    have e : chiSgn (0, 1) (0, 1) = 1 := by decide
    change ((chiSgn (0, 1) (0, 1) : ℤ) : k⟦X⟧) = 1
    rw [e, Int.cast_one]
  change ribbon k (0, 1) * chi k (0, 1) (0, 1) * (ribbon k (1, 0) * chi k (0, 1) (1, 0)) = 1
    at h3
  rw [ribbon_zero_one, ribbon_one_zero, c01, chi_zero_one_one_zero] at h3
  exact neg_one_ne_one k h2 (by linear_combination h3)

end QuadStar

/-! ### Ordinary Hopf algebras -/

section Ordinary

variable (k : Type*) [CommRing k] {H : Type*} [Ring H] [HopfAlgebra k H] [Algebra k⟦X⟧ H]
  [IsScalarTower k k⟦X⟧ H] [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) H] [Algebra k⟦X⟧ k]
  [IsScalarTower k k⟦X⟧ k]

/-- The ordinary case, and the link with `Hopf.IsRibbonElement`.  Let `H` be a Hopf algebra over
a commutative ring `k`, regarded as an algebra over `k⟦X⟧` on which `X` acts as zero, as is the
ground ring `k`.  Its completed tensor square is its tensor square over `k`, its coproduct,
counit and antipode are linear over `k⟦X⟧`, and for a two-tensor `R` of `H ⊗ H` an element `v` is
a ribbon element in the sense of this file exactly when `R` is a universal R-matrix and `v` a
ribbon element of the Hopf algebra `H` over `k`. -/
theorem isRibbonElement_ordinary_iff (hX : algebraMap k⟦X⟧ H X = 0)
    (hk : algebraMap k⟦X⟧ k X = 0) (R : H ⊗[k] H) (v : H) :
    IsRibbonElement k (ordinaryComul k hX) (ordinaryCounit k hX hk) (ordinaryAntipode k hX)
        (ordinaryTensor k H H R) v ↔
      Hopf.IsRibbonElement k R v := by
  rw [Hopf.isRibbonElement_iff_central]
  have hbij := ordinaryTensor_bijective k hX hX
  constructor
  · intro h
    have hR := (isUniversalRMatrix_ordinaryTensor_iff k hX R).1 h.toIsUniversalRMatrix
    refine ⟨hR, h.central, ?_, h.antipode_eq, h.counit_eq, ?_⟩
    · have h1 := h.sq
      rwa [drinfeldElement_ordinaryTensor] at h1
    · rw [← hR.comm_mul_mul_comul]
      apply hbij.1
      rw [map_mul, map_mul, ← completedTensorComm_ordinaryTensor, ordinaryTensor_tmul]
      exact h.comul
  · rintro ⟨hR, hc, hsq, hS, hε, hΔ⟩
    refine ⟨(isUniversalRMatrix_ordinaryTensor_iff k hX R).2 hR, hc, ?_, hS, hε, ?_⟩
    · rw [drinfeldElement_ordinaryTensor]
      exact hsq
    · rw [ordinaryComul_apply, completedTensorComm_ordinaryTensor, ← map_mul, ← map_mul,
        hR.comm_mul_mul_comul, hΔ, ordinaryTensor_tmul]

end Ordinary

section OrdinaryExamples

open Hopf

variable (k : Type*) [CommRing k] [Algebra k⟦X⟧ k] [IsScalarTower k k⟦X⟧ k]

/-- An ordinary example that is neither commutative nor cocommutative: Nichols' Hopf algebra
`E(2)` of dimension eight over a ring `k` in which `2` is invertible, with the universal R-matrix
`R_s`, has the ribbon element `1 - s xy`. -/
theorem isRibbonElement_nicholsTwo [Algebra k⟦X⟧ (NicholsTwo k)]
    [IsScalarTower k k⟦X⟧ (NicholsTwo k)]
    [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) (NicholsTwo k)]
    (hX : algebraMap k⟦X⟧ (NicholsTwo k) X = 0) (hk : algebraMap k⟦X⟧ k X = 0) {h : k}
    (hh : 2 * h = 1) (s : k) :
    IsRibbonElement k (ordinaryComul k hX) (ordinaryCounit k hX hk) (ordinaryAntipode k hX)
      (ordinaryTensor k _ _ (NicholsTwo.rMatrix h s)) ((1 : NicholsTwo k) - s • NicholsTwo.xy) :=
  (isRibbonElement_ordinary_iff k hX hk _ _).2 (NicholsTwo.isRibbonElement_rMatrix hh s)

/-- Sweedler's Hopf algebra of dimension four over a ring `k` in which `2` is invertible, with
its triangular R-matrix `R_a`, has the ribbon element `1`. -/
theorem isRibbonElement_sweedler_one [Algebra k⟦X⟧ (Sweedler k)]
    [IsScalarTower k k⟦X⟧ (Sweedler k)] [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) (Sweedler k)]
    (hX : algebraMap k⟦X⟧ (Sweedler k) X = 0) (hk : algebraMap k⟦X⟧ k X = 0) {h : k}
    (hh : 2 * h = 1) (a : k) :
    IsRibbonElement k (ordinaryComul k hX) (ordinaryCounit k hX hk) (ordinaryAntipode k hX)
      (ordinaryTensor k _ _ (Sweedler.rMatrix h a)) 1 :=
  (isRibbonElement_ordinary_iff k hX hk _ _).2
    (Hopf.isRibbonElement_one_iff.mpr (Sweedler.isTriangular_rMatrix hh a))

/-- A ribbon element is central.  In Sweedler's Hopf algebra the group-like element `g`
satisfies `g² = u S(u)`, `S(g) = g`, `ε(g) = 1` and `R₂₁ R Δ(g) = g ⊗ g`, but it is not a ribbon
element: `g x = -x g`. -/
theorem not_isRibbonElement_sweedler_g [Nontrivial k] [Algebra k⟦X⟧ (Sweedler k)]
    [IsScalarTower k k⟦X⟧ (Sweedler k)] [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) (Sweedler k)]
    (hX : algebraMap k⟦X⟧ (Sweedler k) X = 0) (hk : algebraMap k⟦X⟧ k X = 0) {h : k}
    (hh : 2 * h = 1) (a : k) :
    ¬ IsRibbonElement k (ordinaryComul k hX) (ordinaryCounit k hX hk) (ordinaryAntipode k hX)
      (ordinaryTensor k _ _ (Sweedler.rMatrix h a)) (Sweedler.g : Sweedler k) := by
  intro hv
  have h1 := hv.central Sweedler.x
  rw [Sweedler.g_mul_x, Sweedler.x_mul_g] at h1
  have h2 : (1 : k) = -1 := by
    have := congrArg Sweedler.coeffGX h1
    simpa using this
  have h3 : (1 : k) = 0 := by linear_combination h * h2 - hh
  exact one_ne_zero h3

end OrdinaryExamples

/-- The structures of the ordinary case exist: every algebra over `k`, and `k` itself, is an
algebra over `k⟦X⟧` on which `X` acts as zero, it is then separated and complete, and so
Sweedler's Hopf algebra over `k` with `R_a` and the element `1` is a ribbon Hopf algebra in the
sense of this file. -/
theorem exists_isRibbonElement_sweedler_one (k : Type*) [CommRing k] {h : k} (hh : 2 * h = 1)
    (a : k) :
    ∃ (_ : Algebra k⟦X⟧ (Hopf.Sweedler k)) (_ : IsScalarTower k k⟦X⟧ (Hopf.Sweedler k))
      (_ : IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) (Hopf.Sweedler k)) (_ : Algebra k⟦X⟧ k)
      (_ : IsScalarTower k k⟦X⟧ k) (hX : algebraMap k⟦X⟧ (Hopf.Sweedler k) X = 0)
      (hk : algebraMap k⟦X⟧ k X = 0),
      IsRibbonElement k (ordinaryComul k hX) (ordinaryCounit k hX hk) (ordinaryAntipode k hX)
        (ordinaryTensor k _ _ (Hopf.Sweedler.rMatrix h a)) 1 := by
  obtain ⟨i, ht, hX⟩ := exists_algebra_powerSeries_X_eq_zero k (Hopf.Sweedler k)
  obtain ⟨j, ht', hk⟩ := exists_algebra_powerSeries_X_eq_zero k k
  exact ⟨i, ht, isAdicComplete_of_algebraMap_X_eq_zero k hX, j, ht', hX, hk,
    @isRibbonElement_sweedler_one k _ j ht' i ht (isAdicComplete_of_algebraMap_X_eq_zero k hX)
      hX hk h hh a⟩

/-! ### The group algebra of the group of order three -/

section CyclicThree

open Hopf

variable (k : Type*) [CommRing k] [Invertible (3 : k)] [Algebra k⟦X⟧ k] [IsScalarTower k k⟦X⟧ k]
  [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) (MonoidAlgebra k (Multiplicative (ZMod 3)))]

/-- An example in which neither `R₂₁ R` nor the ribbon element is an involution.  The group
algebra of `ℤ/3` over `k`, on which `X` acts as zero as it does on `k`, with the R-matrix
`R = ⅓ ∑ ζ^(-a b) g^a ⊗ g^b` for a root `ζ` of `X² + X + 1`, is a ribbon Hopf algebra whose
ribbon element is its Drinfeld element `u = ⅓ ((1 + 2 ζ²) + (2 + ζ) (g + g²))`. -/
theorem isRibbonElement_cyclicThree
    (hX : algebraMap k⟦X⟧ (MonoidAlgebra k (Multiplicative (ZMod 3))) X = 0)
    (hk : algebraMap k⟦X⟧ k X = 0) {ζ : k} (hζ : ζ ^ 2 + ζ + 1 = 0) :
    IsRibbonElement k (ordinaryComul k hX) (ordinaryCounit k hX hk) (ordinaryAntipode k hX)
      (ordinaryTensor k _ _ (CyclicThree.rMatrix k ζ (CyclicThree.gen k)))
      ((⅟3 : k) • ((1 + 2 * ζ ^ 2) • (1 : MonoidAlgebra k (Multiplicative (ZMod 3))) +
        (2 + ζ) • (CyclicThree.gen k + CyclicThree.gen k ^ 2))) := by
  rw [← CyclicThree.drinfeldElement_rMatrix ζ (CyclicThree.isGroupLikeElem_gen k)
    (CyclicThree.gen_pow_three k)]
  exact (isRibbonElement_ordinary_iff k hX hk _ _).2
    ((CyclicThree.isUniversalRMatrix_rMatrix hζ (CyclicThree.isGroupLikeElem_gen k)
      (CyclicThree.gen_pow_three k)).isRibbonElement_drinfeldElement (fun _ => mul_comm _ _)
      (CyclicThree.antipode_drinfeldElement_rMatrix ζ (CyclicThree.isGroupLikeElem_gen k)
        (CyclicThree.gen_pow_three k)))

variable [StarRing k]

attribute [local instance] CyclicThree.starRing CyclicThree.starModule

omit [Algebra k⟦X⟧ k] [IsScalarTower k k⟦X⟧ k]
  [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) (MonoidAlgebra k (Multiplicative (ZMod 3)))] in
/-- The group algebra of `ℤ/3` over a commutative ring `k` with an involution is a
Hopf-∗-algebra for `(∑ c_a g^a)* = ∑ c_a* g^(-a)`: the coproduct and the counit are compatible
with the involutions, where `(ξ ⊗ η)* = η* ⊗ ξ*`.  When `ζ* = ζ²` its R-matrix
`R = ⅓ ∑ ζ^(-a b) g^a ⊗ g^b` is unitary: `R* R = 1`. -/
theorem rMatrix_unitary_cyclicThree {ζ : k} (hζ : ζ ^ 2 + ζ + 1 = 0) (hs : star ζ = ζ ^ 2) :
    TensorProduct.comm k _ _ (star (CyclicThree.rMatrix k ζ (CyclicThree.gen k))) *
        CyclicThree.rMatrix k ζ (CyclicThree.gen k) = 1 ∧
      (∀ x : MonoidAlgebra k (Multiplicative (ZMod 3)),
        Coalgebra.comul (R := k) (star x) =
          TensorProduct.comm k _ _ (star (Coalgebra.comul (R := k) x))) ∧
      ∀ x : MonoidAlgebra k (Multiplicative (ZMod 3)),
        Coalgebra.counit (R := k) (star x) = star (Coalgebra.counit (R := k) x) :=
  ⟨CyclicThree.comm_star_rMatrix_mul_rMatrix hζ hs, CyclicThree.comul_star k,
    CyclicThree.counit_star k⟩

/-- A ribbon Hopf-∗-algebra whose ribbon element is not an involution.  When `ζ* = ζ²`, the
Drinfeld element `u = ⅓ ((1 + 2 ζ²) + (2 + ζ) (g + g²))` of the group algebra of `ℤ/3` is a
ribbon element of the Hopf-∗-algebra: its adjoint `⅓ ((1 + 2 ζ) + (2 + ζ²) (g + g²))` is its
inverse. -/
theorem isStarRibbonElement_cyclicThree
    (hX : algebraMap k⟦X⟧ (MonoidAlgebra k (Multiplicative (ZMod 3))) X = 0)
    (hk : algebraMap k⟦X⟧ k X = 0) {ζ : k} (hζ : ζ ^ 2 + ζ + 1 = 0) (hs : star ζ = ζ ^ 2) :
    IsStarRibbonElement k (ordinaryComul k hX) (ordinaryCounit k hX hk) (ordinaryAntipode k hX)
      (ordinaryTensor k _ _ (CyclicThree.rMatrix k ζ (CyclicThree.gen k)))
      ((⅟3 : k) • ((1 + 2 * ζ ^ 2) • (1 : MonoidAlgebra k (Multiplicative (ZMod 3))) +
        (2 + ζ) • (CyclicThree.gen k + CyclicThree.gen k ^ 2))) :=
  { isRibbonElement_cyclicThree k hX hk hζ with
    star_mul_self := by
      rw [← CyclicThree.drinfeldElement_rMatrix ζ (CyclicThree.isGroupLikeElem_gen k)
        (CyclicThree.gen_pow_three k)]
      exact CyclicThree.star_drinfeldElement_mul_drinfeldElement hζ hs }

/-- The example exists over the complex numbers with the complex conjugation, for the number
`ζ = -½ + (√3/2) i` and the structure of `ℂ⟦X⟧`-algebra on `ℂ` for which `X` acts as zero; the
ribbon element `u` of this ribbon Hopf-∗-algebra is not self-adjoint, so that `u* = u⁻¹` differs
from `u`. -/
theorem exists_isStarRibbonElement_cyclicThree_complex [Invertible (3 : ℂ)] :
    ∃ (_ : Algebra ℂ⟦X⟧ ℂ) (_ : IsScalarTower ℂ ℂ⟦X⟧ ℂ)
      (_ : IsAdicComplete (Ideal.span {(X : ℂ⟦X⟧)}) (MonoidAlgebra ℂ (Multiplicative (ZMod 3))))
      (hX : algebraMap ℂ⟦X⟧ (MonoidAlgebra ℂ (Multiplicative (ZMod 3))) X = 0)
      (hk : algebraMap ℂ⟦X⟧ ℂ X = 0) (ζ : ℂ),
      IsStarRibbonElement ℂ (ordinaryComul ℂ hX) (ordinaryCounit ℂ hX hk)
          (ordinaryAntipode ℂ hX)
          (ordinaryTensor ℂ _ _ (CyclicThree.rMatrix ℂ ζ (CyclicThree.gen ℂ)))
          ((⅟3 : ℂ) • ((1 + 2 * ζ ^ 2) • (1 : MonoidAlgebra ℂ (Multiplicative (ZMod 3))) +
            (2 + ζ) • (CyclicThree.gen ℂ + CyclicThree.gen ℂ ^ 2))) ∧
        star ((⅟3 : ℂ) • ((1 + 2 * ζ ^ 2) • (1 : MonoidAlgebra ℂ (Multiplicative (ZMod 3))) +
            (2 + ζ) • (CyclicThree.gen ℂ + CyclicThree.gen ℂ ^ 2))) ≠
          (⅟3 : ℂ) • ((1 + 2 * ζ ^ 2) • (1 : MonoidAlgebra ℂ (Multiplicative (ZMod 3))) +
            (2 + ζ) • (CyclicThree.gen ℂ + CyclicThree.gen ℂ ^ 2)) := by
  obtain ⟨j, ht, hk⟩ := exists_algebra_powerSeries_X_eq_zero ℂ ℂ
  obtain ⟨ζ, hζ, hs⟩ := CyclicThree.exists_complex_root
  have hX : algebraMap ℂ⟦X⟧ (MonoidAlgebra ℂ (Multiplicative (ZMod 3))) X = 0 := by
    simp [MonoidAlgebra.coe_algebraMap, hk]
  have hc := isAdicComplete_of_algebraMap_X_eq_zero ℂ hX
  refine ⟨j, ht, hc, hX, hk, ζ, isStarRibbonElement_cyclicThree ℂ hX hk hζ hs, ?_⟩
  rw [← CyclicThree.drinfeldElement_rMatrix ζ (CyclicThree.isGroupLikeElem_gen ℂ)
    (CyclicThree.gen_pow_three ℂ)]
  exact CyclicThree.star_drinfeldElement_ne hζ hs

end CyclicThree

/-! ### Hopf algebras over `k⟦X⟧` -/

section Algebraic

open Hopf

variable (k : Type*) [CommRing k]

/-- Link with `Hopf.IsRibbonElement` over the ring `k⟦X⟧`.  For a Hopf algebra `A` over `k⟦X⟧`
in the algebraic sense that is separated and complete, a ribbon element `v` for a universal
R-matrix `R` of `A ⊗ A` is a ribbon element in the sense of this file for the image of `R` in
the completed tensor square and the coproduct followed by the canonical map to it. -/
theorem isRibbonElement_toCompletion {A : Type*} [Ring A] [HopfAlgebra k⟦X⟧ A]
    [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A] {R : A ⊗[k⟦X⟧] A} {v : A}
    (h : Hopf.IsRibbonElement k⟦X⟧ R v) :
    IsRibbonElement k
      ((toCompletion k (A ⊗[k⟦X⟧] A)).comp (Bialgebra.comulAlgHom k⟦X⟧ A))
      (Bialgebra.counitAlgHom k⟦X⟧ A) (HopfAlgebra.antipode k⟦X⟧)
      (toCompletion k (A ⊗[k⟦X⟧] A) R) v where
  toIsUniversalRMatrix := by
    refine ⟨h.isUnit.map _, fun x => ?_, ?_, ?_⟩
    · exact (map_mul (toCompletion k (A ⊗[k⟦X⟧] A)) _ _).symm.trans
        ((congrArg (toCompletion k (A ⊗[k⟦X⟧] A)) (h.mul_comul x)).trans
          (map_mul (toCompletion k (A ⊗[k⟦X⟧] A)) _ _))
    · exact (congrArg (toCompletion k (completedTensor k A A ⊗[k⟦X⟧] A))
        (h.toIsUniversalRMatrix.map_comp_comulAlgHom_id (toCompletion k (A ⊗[k⟦X⟧] A)))).trans
          (map_mul (toCompletion k (completedTensor k A A ⊗[k⟦X⟧] A)) _ _)
    · exact (congrArg (toCompletion k (A ⊗[k⟦X⟧] completedTensor k A A))
        (h.toIsUniversalRMatrix.map_id_comp_comulAlgHom (toCompletion k (A ⊗[k⟦X⟧] A)))).trans
          (map_mul (toCompletion k (A ⊗[k⟦X⟧] completedTensor k A A)) _ _)
  central := h.central
  sq := by
    rw [drinfeldElement_toCompletion]
    exact h.sq
  antipode_eq := h.antipode_eq
  counit_eq := h.counit_eq
  comul := by
    have h1 := h.toIsUniversalRMatrix.comm_mul_mul_comul v
    rw [h.comul_mul] at h1
    rw [completedTensorComm_toCompletion]
    exact (congrArg₂ (· * ·) (map_mul (toCompletion k (A ⊗[k⟦X⟧] A)) _ _).symm rfl).trans
      ((map_mul (toCompletion k (A ⊗[k⟦X⟧] A)) _ _).symm.trans
        (congrArg (toCompletion k (A ⊗[k⟦X⟧] A)) h1))

attribute [local instance] isAdicComplete_nicholsTwo

/-- A topological example that depends on `h`.  Nichols' Hopf algebra `E(2)` over `k⟦X⟧`, which
is neither commutative nor cocommutative, with the universal R-matrix `R_s` for a power series
`s`, has the ribbon element `1 - s xy`.  For `s = X` the R-matrix is `R_0` modulo `h` and the
ribbon element is `1 - h xy`. -/
theorem isRibbonElement_nicholsTwo_powerSeries (c : k) (hc : 2 * c = 1) (s : k⟦X⟧) :
    IsRibbonElement k
      ((toCompletion k (NicholsTwo k⟦X⟧ ⊗[k⟦X⟧] NicholsTwo k⟦X⟧)).comp
        (Bialgebra.comulAlgHom k⟦X⟧ (NicholsTwo k⟦X⟧)))
      (Bialgebra.counitAlgHom k⟦X⟧ (NicholsTwo k⟦X⟧)) (HopfAlgebra.antipode k⟦X⟧)
      (toCompletion k (NicholsTwo k⟦X⟧ ⊗[k⟦X⟧] NicholsTwo k⟦X⟧) (NicholsTwo.rMatrix (C c) s))
      ((1 : NicholsTwo k⟦X⟧) - s • NicholsTwo.xy) :=
  isRibbonElement_toCompletion k
    (NicholsTwo.isRibbonElement_rMatrix (by rw [← map_ofNat C 2, ← map_mul, hc, map_one]) s)

end Algebraic

end Hadic.RibbonElementSanity
