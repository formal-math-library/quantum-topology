/-
The residue form on a loop algebra.
-/
import Canon.Lemmas.ComplementaryLemmas.GelfandDickey.LoopCoefficient
import Canon.RepresentationTheory.GeometricLanglands.Oper.HamiltonianReduction
import Canon.RingTheory.LaurentSeries.Derivation

/-!
# The residue form on a loop algebra

The form `Res Φ(u, v) dt` on the loop algebra of a Lie algebra `g` with an invariant symmetric form
`Φ` is again invariant and symmetric, and `d/dt` is skew for it. If `g` has finite dimension and `Φ`
is nondegenerate, the form makes the loop algebra its own continuous dual.

* `ComplementaryLemmas.GelfandDickey.loopResidueForm_single`: the form singles out the coefficients.
* `ComplementaryLemmas.GelfandDickey.exists_loopResidueForm_eq`: every continuous functional on the loop
  algebra is `Res Φ(u, ·) dt`.
-/

namespace ComplementaryLemmas.GelfandDickey

open TensorProduct LieAlgebra

section Scalar

variable {k : Type*} [Field k]

/-- The coefficients of a product of series with bounded poles. -/
theorem coeff_mul_eq_zero {f h : LaurentSeries k} {M N i : ℤ} (hf : ∀ j < M, f.coeff j = 0)
    (hh : ∀ j < N, h.coeff j = 0) (hi : i < M + N) : (f * h).coeff i = 0 := by
  rw [HahnSeries.coeff_mul]
  refine Finset.sum_eq_zero fun j hj => ?_
  have hj' := (Finset.mem_antidiagonal.1 hj).2.2
  rcases lt_or_ge j.1 M with h₁ | h₁
  · rw [hf _ h₁, zero_mul]
  · rw [hh _ (by omega), mul_zero]

/-- A continuous functional on Laurent series that vanishes on all powers of `t` is zero. -/
theorem eq_zero_of_forall_single {F : LaurentSeries k →ₗ[k] k} {N : ℤ}
    (hF : ∀ h : LaurentSeries k, (∀ i < N, h.coeff i = 0) → F h = 0)
    (hs : ∀ i : ℤ, F (HahnSeries.single i 1) = 0) : F = 0 := by
  ext h
  have h₁ : F (h - ∑ i ∈ Finset.Ico h.order N, h.coeff i • HahnSeries.single i 1) = 0 :=
    hF _ fun i hi => by
      rw [HahnSeries.coeff_sub, HahnSeries.coeff_sum]
      rcases lt_or_ge i h.order with hi' | hi'
      · rw [HahnSeries.coeff_eq_zero_of_lt_order hi', Finset.sum_eq_zero fun j hj => ?_, sub_zero]
        have := (Finset.mem_Ico.1 hj).1
        rw [HahnSeries.coeff_smul, HahnSeries.coeff_single_of_ne (by omega), smul_zero]
      · rw [Finset.sum_eq_single i (fun j _ hj => by
          rw [HahnSeries.coeff_smul, HahnSeries.coeff_single_of_ne hj.symm, smul_zero]) fun h => by
          exact absurd (Finset.mem_Ico.2 ⟨hi', hi⟩) h]
        simp
  rw [map_sub, map_sum, sub_eq_zero] at h₁
  simpa [hs] using h₁

/-- Every continuous functional on Laurent series is the residue of the product with a series. -/
theorem exists_coeff_mul_eq (F : LaurentSeries k →ₗ[k] k) {N : ℤ}
    (hF : ∀ h : LaurentSeries k, (∀ i < N, h.coeff i = 0) → F h = 0) :
    ∃ u : LaurentSeries k, ∀ h, F h = (u * h).coeff (-1) := by
  have hu (i : ℤ) (hi : i < -N) : F (HahnSeries.single (-1 - i) 1) = 0 := hF _ fun j hj =>
    HahnSeries.coeff_single_of_ne (by omega)
  refine ⟨HahnSeries.ofSuppBddBelow (fun i => F (HahnSeries.single (-1 - i) 1))
    ⟨-N, fun i hi => not_lt.1 fun h => hi (hu i h)⟩, fun h => ?_⟩
  set u := HahnSeries.ofSuppBddBelow (fun i => F (HahnSeries.single (-1 - i) 1)) _
  have h₀ := eq_zero_of_forall_single (N := N)
    (F := F - HahnSeries.coeff.linearMap (-1) ∘ₗ LinearMap.mulLeft k u) (fun h hh => ?_)
    fun i => ?_
  · have := LinearMap.congr_fun h₀ h
    simpa [sub_eq_zero] using this
  · have := coeff_mul_eq_zero (f := u) (i := -1) hu hh (by omega)
    simp [hF h hh, this]
  · have : (u * HahnSeries.single i 1).coeff (-1) = u.coeff (-1 - i) * 1 :=
      HahnSeries.coeff_mul_single
    have hui : u.coeff (-1 - i) = F (HahnSeries.single i 1) := by
      change F (HahnSeries.single (-1 - (-1 - i)) 1) = _
      rw [sub_sub_cancel]
    simp [this, hui]

end Scalar

attribute [local instance 100] LieRing.ofAssociativeRing

variable {k g : Type*} [Field k] [LieRing g] [LieAlgebra k g] {Φ : LinearMap.BilinForm k g}

theorem loopResidueForm_tmul (f h : LaurentSeries k) (x y : g) :
    loopResidueForm k Φ (f ⊗ₜ x) (h ⊗ₜ y) = (f * h).coeff (-1) * Φ x y := by
  simp [loopResidueForm, mul_comm]

/-- Pairing with the tensors `t ^ j ⊗ x` singles out the coefficients. -/
theorem loopResidueForm_single (j : ℤ) (x : g) (y : formalLoopAlgebra k g) :
    loopResidueForm k Φ (HahnSeries.single j 1 ⊗ₜ x) y = Φ x (loopCoeff (-1 - j) y) := by
  induction y using TensorProduct.induction_on with
  | zero => simp
  | tmul h y => rw [loopResidueForm_tmul, HahnSeries.coeff_single_mul]; simp
  | add y z hy hz => simp [hy, hz]

theorem loopResidueForm_symm (hs : Φ.IsSymm) (x y : formalLoopAlgebra k g) :
    loopResidueForm k Φ x y = loopResidueForm k Φ y x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x z hx hz => simp [hx, hz]
  | tmul f x =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add y z hy hz => simp [hy, hz]
    | tmul h y => rw [loopResidueForm_tmul, loopResidueForm_tmul, mul_comm f, hs.eq]

theorem loopResidueForm_lie (hΦ : Φ.lieInvariant g) (x y z : formalLoopAlgebra k g) :
    loopResidueForm k Φ ⁅x, y⁆ z = loopResidueForm k Φ x ⁅y, z⁆ := by
  have h : (LieAlgebra.ad k (formalLoopAlgebra k g)).toLinearMap.compr₂ (loopResidueForm k Φ) =
      ((LinearMap.llcomp k _ _ _).flip.comp
        (LieAlgebra.ad k (formalLoopAlgebra k g)).toLinearMap).flip.comp (loopResidueForm k Φ) :=
    TensorProduct.ext' fun f x => TensorProduct.ext' fun h y => TensorProduct.ext' fun l z => by
      change loopResidueForm k Φ ((f * h) ⊗ₜ ⁅x, y⁆) (l ⊗ₜ z) =
        loopResidueForm k Φ (f ⊗ₜ x) ((h * l) ⊗ₜ ⁅y, z⁆)
      rw [loopResidueForm_tmul, loopResidueForm_tmul, mul_assoc, ← lie_skew, map_neg,
        LinearMap.neg_apply, hΦ, neg_neg]
  exact LinearMap.congr_fun (LinearMap.congr_fun₂ h x y) z

variable (k g) in
/-- The derivation `d/dt` of the loop algebra. -/
noncomputable def loopDeriv : formalLoopAlgebra k g →ₗ[k] formalLoopAlgebra k g :=
  (LaurentSeries.derivative k).rTensor g

@[simp]
theorem loopDeriv_tmul (f : LaurentSeries k) (x : g) :
    loopDeriv k g (f ⊗ₜ x) = LaurentSeries.derivative k f ⊗ₜ x := rfl

theorem coeff_derivative (f : LaurentSeries k) (i : ℤ) :
    (LaurentSeries.derivative k f).coeff i = (i + 1 : ℤ) * f.coeff (i + 1) := by
  simp [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff]

theorem loopCoeff_loopDeriv (i : ℤ) (x : formalLoopAlgebra k g) :
    loopCoeff i (loopDeriv k g x) = ((i + 1 : ℤ) : k) • loopCoeff (i + 1) x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, smul_add, hx, hy]
  | tmul f x => rw [loopDeriv_tmul, loopCoeff_tmul, loopCoeff_tmul, coeff_derivative, mul_smul]

theorem loopDeriv_lie (x y : formalLoopAlgebra k g) :
    loopDeriv k g ⁅x, y⁆ = ⁅loopDeriv k g x, y⁆ + ⁅x, loopDeriv k g y⁆ := by
  have h : (LieAlgebra.ad k (formalLoopAlgebra k g)).toLinearMap.compr₂ (loopDeriv k g) =
      (LieAlgebra.ad k (formalLoopAlgebra k g)).toLinearMap ∘ₗ loopDeriv k g +
        (LieAlgebra.ad k (formalLoopAlgebra k g)).toLinearMap.compl₂ (loopDeriv k g) :=
    TensorProduct.ext' fun f x => TensorProduct.ext' fun h y => by
      simp only [LinearMap.compr₂_apply, LinearMap.add_apply, LinearMap.comp_apply,
        LinearMap.compl₂_apply, LieHom.coe_toLinearMap, LieAlgebra.ad_apply, loopDeriv_tmul,
        ExtendScalars.bracket_tmul, LaurentSeries.derivative_mul, TensorProduct.add_tmul]
      rw [add_comm, mul_comm h]
  exact LinearMap.congr_fun₂ h x y

theorem loopResidueForm_loopDeriv (x y : formalLoopAlgebra k g) :
    loopResidueForm k Φ (loopDeriv k g x) y = -loopResidueForm k Φ x (loopDeriv k g y) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x w hx hw => simp only [map_add, LinearMap.add_apply, hx, hw, neg_add]
  | tmul f x =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add y w hy hw => simp only [map_add, hy, hw, neg_add]
    | tmul h y =>
      have h₁ := coeff_derivative (f * h) (-1)
      rw [LaurentSeries.derivative_mul, HahnSeries.coeff_add] at h₁
      simp only [loopDeriv_tmul, loopResidueForm_tmul]
      rw [← neg_mul, mul_comm _ h]
      congr 1
      rw [eq_neg_iff_add_eq_zero, add_comm, h₁]
      simp

/-- The form makes the loop algebra its own continuous dual. -/
theorem exists_loopResidueForm_eq [FiniteDimensional k g] (hn : Φ.Nondegenerate)
    (F : formalLoopAlgebra k g →ₗ[k] k) {N : ℤ}
    (hF : ∀ x, (∀ i < N, loopCoeff i x = 0) → F x = 0) :
    ∃ u, ∀ x, F x = loopResidueForm k Φ u x := by
  classical
  let e := Module.finBasis k g
  have h (a) := exists_coeff_mul_eq (N := N) (F ∘ₗ (TensorProduct.mk k (LaurentSeries k) g).flip
    (e a)) fun h hh => hF _ fun i hi => by simp [hh i hi]
  choose u hu using h
  refine ⟨∑ a, u a ⊗ₜ Φ.dualBasis hn e a, LinearMap.congr_fun (f := F) (g := loopResidueForm k Φ _)
    (TensorProduct.ext' fun h y => ?_)⟩
  have key : F ∘ₗ TensorProduct.mk k (LaurentSeries k) g h =
      loopResidueForm k Φ (∑ a, u a ⊗ₜ Φ.dualBasis hn e a) ∘ₗ TensorProduct.mk k _ g h :=
    e.ext fun b => by
      simp only [LinearMap.comp_apply, TensorProduct.mk_apply, map_sum, LinearMap.sum_apply,
        loopResidueForm_tmul, LinearMap.BilinForm.apply_dualBasis_left, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, if_true]
      exact hu b h
  exact LinearMap.congr_fun key y

end ComplementaryLemmas.GelfandDickey
