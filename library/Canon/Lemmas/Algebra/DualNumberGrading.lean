import Mathlib.Algebra.DualNumber
import Mathlib.RingTheory.GradedAlgebra.Basic
import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.Algebra.Polynomial.AlgebraMap

/-!
# Small graded algebras with comultiplications, for examples

* The dual numbers `R[ε]` form the exterior algebra on one generator. They are graded by `ℕ`
  with the scalars in degree `0` and the multiples of `ε` in degree `1`; the grading is given
  as a definition, to be used as a local instance. The file holds the comultiplication with
  `Δ ε = ε ⊗ 1 + 1 ⊗ ε`, the linear form that reads off the coefficient of `ε ⊗ ε`, and the
  comultiplication with `Δ ε = ε ⊗ 1 + 1 ⊗ ε + ε ⊗ ε`, which is coassociative, counital and
  multiplicative for the sign rule but does not respect the grading.
* Every algebra is graded by the trivial monoid `Unit`, with all elements in the only degree;
  again the grading is a definition, to be used as a local instance.
* The algebra homomorphism `R[X] → R[X] ⊗ R[X]` that substitutes the law
  `F(x, y) = x + y + x ^ 2 y` has evaluation at `0` as a counit, and over `ℚ` it is not
  coassociative.
-/

open scoped DualNumber TensorProduct

namespace DualNumber

variable (R : Type*) [CommRing R]

/-- The homogeneous parts of the dual numbers: the scalars in degree `0`, the multiples of `ε`
in degree `1`, and `0` in every other degree. -/
def grading (n : ℕ) : Submodule R R[ε] where
  carrier := {x | (n ≠ 0 → TrivSqZeroExt.fst x = 0) ∧ (n ≠ 1 → TrivSqZeroExt.snd x = 0)}
  add_mem' := by
    rintro x y ⟨hx, hx'⟩ ⟨hy, hy'⟩
    exact ⟨fun h => by rw [TrivSqZeroExt.fst_add, hx h, hy h, add_zero],
      fun h => by rw [TrivSqZeroExt.snd_add, hx' h, hy' h, add_zero]⟩
  zero_mem' := ⟨fun _ => rfl, fun _ => rfl⟩
  smul_mem' := by
    rintro c x ⟨hx, hx'⟩
    exact ⟨fun h => by rw [TrivSqZeroExt.fst_smul, hx h, smul_zero],
      fun h => by rw [TrivSqZeroExt.snd_smul, hx' h, smul_zero]⟩

variable {R}

/-- The scalars have degree `0`. -/
theorem inl_mem_grading (r : R) : (TrivSqZeroExt.inl r : R[ε]) ∈ grading R 0 :=
  ⟨fun h => absurd rfl h, fun _ => rfl⟩

/-- The unit has degree `0`. -/
theorem one_mem_grading : (1 : R[ε]) ∈ grading R 0 :=
  inl_mem_grading 1

/-- The multiples of `ε` have degree `1`. -/
theorem inr_mem_grading (r : R) : (TrivSqZeroExt.inr r : R[ε]) ∈ grading R 1 :=
  ⟨fun _ => rfl, fun h => absurd rfl h⟩

/-- The generator `ε` has degree `1`. -/
theorem eps_mem_grading : (ε : R[ε]) ∈ grading R 1 :=
  inr_mem_grading 1

/-- A dual number of degree at least `2` is `0`. -/
theorem eq_zero_of_mem_grading {n : ℕ} (hn : 2 ≤ n) {x : R[ε]} (hx : x ∈ grading R n) : x = 0 :=
  TrivSqZeroExt.ext (hx.1 (by omega)) (hx.2 (by omega))

variable (R)

/-- The homogeneous parts of the dual numbers are multiplicative. -/
theorem gradedMonoid_grading : SetLike.GradedMonoid (grading R) where
  one_mem := one_mem_grading
  mul_mem := by
    rintro m n x y ⟨hx, hx'⟩ ⟨hy, hy'⟩
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [TrivSqZeroExt.fst_mul]
      by_cases hm : m = 0
      · rw [hy (by omega), mul_zero]
      · rw [hx hm, zero_mul]
    · rw [DualNumber.snd_mul]
      by_cases hm : m = 0
      · rw [hy' (by omega), hx' (by omega), mul_zero, zero_mul, add_zero]
      · rw [hx hm, zero_mul, zero_add]
        by_cases hn : n = 0
        · rw [hx' (by omega), zero_mul]
        · rw [hy hn, mul_zero]

/-- The dual numbers as a graded algebra: `R[ε] = R ⊕ R ε`. -/
@[instance_reducible]
def gradedAlgebra : GradedAlgebra (grading R) :=
  letI := gradedMonoid_grading R
  { gradedMonoid_grading R with
    toDecomposition := DirectSum.Decomposition.ofAddHom (grading R)
      { toFun := fun x =>
          DirectSum.of (fun n => grading R n) 0 ⟨TrivSqZeroExt.inl (TrivSqZeroExt.fst x),
              inl_mem_grading _⟩ +
            DirectSum.of (fun n => grading R n) 1 ⟨TrivSqZeroExt.inr (TrivSqZeroExt.snd x),
              inr_mem_grading _⟩
        map_zero' := by
          have h0 : (⟨TrivSqZeroExt.inl (TrivSqZeroExt.fst (0 : R[ε])), inl_mem_grading _⟩ :
              grading R 0) = 0 := Subtype.ext (TrivSqZeroExt.inl_zero R)
          have h1 : (⟨TrivSqZeroExt.inr (TrivSqZeroExt.snd (0 : R[ε])), inr_mem_grading _⟩ :
              grading R 1) = 0 := Subtype.ext (TrivSqZeroExt.inr_zero R)
          rw [h0, h1, map_zero, map_zero, add_zero]
        map_add' := fun x y => by
          have h0 : (⟨TrivSqZeroExt.inl (TrivSqZeroExt.fst (x + y)), inl_mem_grading _⟩ :
              grading R 0) = ⟨TrivSqZeroExt.inl (TrivSqZeroExt.fst x), inl_mem_grading _⟩ +
                ⟨TrivSqZeroExt.inl (TrivSqZeroExt.fst y), inl_mem_grading _⟩ :=
            Subtype.ext (by
              change TrivSqZeroExt.inl (TrivSqZeroExt.fst (x + y)) =
                TrivSqZeroExt.inl (TrivSqZeroExt.fst x) + TrivSqZeroExt.inl (TrivSqZeroExt.fst y)
              rw [TrivSqZeroExt.fst_add, TrivSqZeroExt.inl_add])
          have h1 : (⟨TrivSqZeroExt.inr (TrivSqZeroExt.snd (x + y)), inr_mem_grading _⟩ :
              grading R 1) = ⟨TrivSqZeroExt.inr (TrivSqZeroExt.snd x), inr_mem_grading _⟩ +
                ⟨TrivSqZeroExt.inr (TrivSqZeroExt.snd y), inr_mem_grading _⟩ :=
            Subtype.ext (by
              change TrivSqZeroExt.inr (TrivSqZeroExt.snd (x + y)) =
                TrivSqZeroExt.inr (TrivSqZeroExt.snd x) + TrivSqZeroExt.inr (TrivSqZeroExt.snd y)
              rw [TrivSqZeroExt.snd_add, TrivSqZeroExt.inr_add])
          rw [h0, h1, map_add, map_add]
          abel }
      (by
        ext x
        · simp
        · simp)
      (by
        refine DirectSum.addHom_ext fun n x => ?_
        rw [AddMonoidHom.comp_apply, DirectSum.coeAddMonoidHom_of, AddMonoidHom.id_apply]
        change DirectSum.of (fun n => grading R n) 0 ⟨TrivSqZeroExt.inl
            (TrivSqZeroExt.fst (x : R[ε])), inl_mem_grading _⟩ +
          DirectSum.of (fun n => grading R n) 1 ⟨TrivSqZeroExt.inr
            (TrivSqZeroExt.snd (x : R[ε])), inr_mem_grading _⟩ = _
        obtain ⟨x, hx⟩ := x
        rcases n with _ | _ | n
        · have h1 : (⟨TrivSqZeroExt.inr (TrivSqZeroExt.snd x), inr_mem_grading _⟩ :
              grading R 1) = 0 := Subtype.ext (by
            change TrivSqZeroExt.inr (TrivSqZeroExt.snd x) = 0
            rw [hx.2 (by omega), TrivSqZeroExt.inr_zero])
          have h0 : (⟨TrivSqZeroExt.inl (TrivSqZeroExt.fst x), inl_mem_grading _⟩ :
              grading R 0) = ⟨x, hx⟩ := Subtype.ext (by
            change TrivSqZeroExt.inl (TrivSqZeroExt.fst x) = x
            exact TrivSqZeroExt.ext rfl (hx.2 (by omega)).symm)
          rw [h0, h1, map_zero, add_zero]
        · have h0 : (⟨TrivSqZeroExt.inl (TrivSqZeroExt.fst x), inl_mem_grading _⟩ :
              grading R 0) = 0 := Subtype.ext (by
            change TrivSqZeroExt.inl (TrivSqZeroExt.fst x) = 0
            rw [hx.1 (by omega), TrivSqZeroExt.inl_zero])
          have h1 : (⟨TrivSqZeroExt.inr (TrivSqZeroExt.snd x), inr_mem_grading _⟩ :
              grading R 1) = ⟨x, hx⟩ := Subtype.ext (by
            change TrivSqZeroExt.inr (TrivSqZeroExt.snd x) = x
            exact TrivSqZeroExt.ext (hx.1 (by omega)).symm rfl)
          rw [h0, h1, map_zero, zero_add]
        · have hx0 : x = 0 := eq_zero_of_mem_grading (by omega) hx
          subst hx0
          have h0 : (⟨TrivSqZeroExt.inl (TrivSqZeroExt.fst (0 : R[ε])), inl_mem_grading _⟩ :
              grading R 0) = 0 := Subtype.ext (TrivSqZeroExt.inl_zero R)
          have h1 : (⟨TrivSqZeroExt.inr (TrivSqZeroExt.snd (0 : R[ε])), inr_mem_grading _⟩ :
              grading R 1) = 0 := Subtype.ext (TrivSqZeroExt.inr_zero R)
          have h2 : (⟨0, hx⟩ : grading R (n + 1 + 1)) = 0 := rfl
          rw [h0, h1, h2, map_zero, map_zero, map_zero, add_zero]) }

/-- Linear maps out of the dual numbers are equal if they agree at `1` and at `ε`. -/
theorem linearMap_ext_one_eps {N : Type*} [AddCommGroup N] [Module R N] {f g : R[ε] →ₗ[R] N}
    (h1 : f 1 = g 1) (he : f ε = g ε) : f = g := by
  refine TrivSqZeroExt.linearMap_ext (fun r => ?_) (fun m => ?_)
  · have h : (TrivSqZeroExt.inl r : R[ε]) = r • (1 : R[ε]) := by
      ext <;> simp
    rw [h, map_smul, map_smul, h1]
  · have h : (TrivSqZeroExt.inr m : R[ε]) = m • (ε : R[ε]) := by
      ext <;> simp
    rw [h, map_smul, map_smul, he]

/-- The comultiplication of the exterior algebra on one generator: the linear map with
`Δ 1 = 1 ⊗ 1` and `Δ ε = ε ⊗ 1 + 1 ⊗ ε`. -/
noncomputable def primitiveComul : R[ε] →ₗ[R] R[ε] ⊗[R] R[ε] :=
  (TrivSqZeroExt.fstHom R R R).toLinearMap.smulRight ((1 : R[ε]) ⊗ₜ[R] (1 : R[ε])) +
    (TrivSqZeroExt.sndHom R R).smulRight ((ε : R[ε]) ⊗ₜ[R] (1 : R[ε]) + (1 : R[ε]) ⊗ₜ[R] ε)

/-- The value `Δ x = x₀ (1 ⊗ 1) + x₁ (ε ⊗ 1 + 1 ⊗ ε)` for `x = x₀ + x₁ ε`. -/
theorem primitiveComul_apply (x : R[ε]) :
    primitiveComul R x = TrivSqZeroExt.fst x • ((1 : R[ε]) ⊗ₜ[R] (1 : R[ε])) +
      TrivSqZeroExt.snd x • ((ε : R[ε]) ⊗ₜ[R] (1 : R[ε]) + (1 : R[ε]) ⊗ₜ[R] ε) := by
  simp only [primitiveComul, LinearMap.add_apply, LinearMap.smulRight_apply,
    AlgHom.toLinearMap_apply, TrivSqZeroExt.fstHom_apply, TrivSqZeroExt.sndHom_apply]

/-- `Δ 1 = 1 ⊗ 1`. -/
theorem primitiveComul_one : primitiveComul R 1 = (1 : R[ε]) ⊗ₜ[R] (1 : R[ε]) := by
  simp [primitiveComul]

/-- `Δ ε = ε ⊗ 1 + 1 ⊗ ε`. -/
theorem primitiveComul_eps :
    primitiveComul R ε = (ε : R[ε]) ⊗ₜ[R] (1 : R[ε]) + (1 : R[ε]) ⊗ₜ[R] ε := by
  simp [primitiveComul]

/-- The linear form on `R[ε] ⊗ R[ε]` that reads off the coefficient of `ε ⊗ ε`. -/
noncomputable def epsCoeff : R[ε] ⊗[R] R[ε] →ₗ[R] R :=
  (TensorProduct.lid R R).toLinearMap ∘ₗ
    TensorProduct.map (TrivSqZeroExt.sndHom R R) (TrivSqZeroExt.sndHom R R)

/-- The coefficient of `ε ⊗ ε` in `x ⊗ y` is the product of the coefficients of `ε`. -/
theorem epsCoeff_tmul (x y : R[ε]) :
    epsCoeff R (x ⊗ₜ[R] y) = TrivSqZeroExt.snd x * TrivSqZeroExt.snd y := by
  simp [epsCoeff]

/-- A comultiplication of the dual numbers that does not respect the grading: the linear map
with `Δ 1 = 1 ⊗ 1` and `Δ ε = ε ⊗ 1 + 1 ⊗ ε + ε ⊗ ε`. -/
noncomputable def nonGradedComul : R[ε] →ₗ[R] R[ε] ⊗[R] R[ε] :=
  primitiveComul R + (TrivSqZeroExt.sndHom R R).smulRight ((ε : R[ε]) ⊗ₜ[R] (ε : R[ε]))

/-- `Δ 1 = 1 ⊗ 1`. -/
theorem nonGradedComul_one : nonGradedComul R 1 = (1 : R[ε]) ⊗ₜ[R] (1 : R[ε]) := by
  simp [nonGradedComul, primitiveComul_one]

/-- `Δ ε = ε ⊗ 1 + 1 ⊗ ε + ε ⊗ ε`. -/
theorem nonGradedComul_eps :
    nonGradedComul R ε = (ε : R[ε]) ⊗ₜ[R] (1 : R[ε]) + (1 : R[ε]) ⊗ₜ[R] ε +
      (ε : R[ε]) ⊗ₜ[R] (ε : R[ε]) := by
  simp [nonGradedComul, primitiveComul_eps]

/-- The comultiplication `nonGradedComul` is coassociative. -/
theorem nonGradedComul_coassoc :
    (TensorProduct.assoc R R[ε] R[ε] R[ε]).toLinearMap ∘ₗ (nonGradedComul R).rTensor R[ε] ∘ₗ
        nonGradedComul R = (nonGradedComul R).lTensor R[ε] ∘ₗ nonGradedComul R := by
  refine linearMap_ext_one_eps R ?_ ?_
  · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, nonGradedComul_one,
      LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, TensorProduct.assoc_tmul]
  · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, nonGradedComul_eps,
      nonGradedComul_one, map_add, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
      TensorProduct.assoc_tmul, TensorProduct.add_tmul, TensorProduct.tmul_add]
    abel

/-- The projection to the scalars is a left counit of `nonGradedComul`. -/
theorem rTensor_fstHom_comp_nonGradedComul :
    (TrivSqZeroExt.fstHom R R R).toLinearMap.rTensor R[ε] ∘ₗ nonGradedComul R =
      TensorProduct.mk R R R[ε] 1 := by
  refine linearMap_ext_one_eps R ?_ ?_
  · simp [nonGradedComul_one]
  · simp [nonGradedComul_eps]

/-- The projection to the scalars is a right counit of `nonGradedComul`. -/
theorem lTensor_fstHom_comp_nonGradedComul :
    (TrivSqZeroExt.fstHom R R R).toLinearMap.lTensor R[ε] ∘ₗ nonGradedComul R =
      (TensorProduct.mk R R[ε] R).flip 1 := by
  refine linearMap_ext_one_eps R ?_ ?_
  · simp [nonGradedComul_one]
  · simp [nonGradedComul_eps]

/-- The comultiplication `nonGradedComul` is multiplicative for every bilinear multiplication
of `R[ε] ⊗ R[ε]` that follows the sign rule: `(x₁ ⊗ x₂) (x₁' ⊗ x₂') = c μ ν (x₁ x₁') ⊗ (x₂ x₂')`
for `x₂` of degree `μ` and `x₁'` of degree `ν`, with `c 1 1 = -1` and `c 0 ν = 1 = c μ 0`. -/
theorem nonGradedComul_mul
    (m : R[ε] ⊗[R] R[ε] →ₗ[R] R[ε] ⊗[R] R[ε] →ₗ[R] R[ε] ⊗[R] R[ε]) (c : ℕ → ℕ → R)
    (hc : c 1 1 = -1) (hc0 : ∀ ν, c 0 ν = 1) (hc0' : ∀ μ, c μ 0 = 1)
    (hm : ∀ (μ ν : ℕ) (x₁ x₂ x₁' x₂' : R[ε]), x₂ ∈ grading R μ → x₁' ∈ grading R ν →
      m (x₁ ⊗ₜ[R] x₂) (x₁' ⊗ₜ[R] x₂') = c μ ν • ((x₁ * x₁') ⊗ₜ[R] (x₂ * x₂'))) (x y : R[ε]) :
    nonGradedComul R (x * y) = m (nonGradedComul R x) (nonGradedComul R y) := by
  have h11 := hm 0 0 1 1 1 1 one_mem_grading one_mem_grading
  have key : (LinearMap.mul R R[ε]).compr₂ (nonGradedComul R) =
      m.compl₁₂ (nonGradedComul R) (nonGradedComul R) := by
    refine linearMap_ext_one_eps R (linearMap_ext_one_eps R ?_ ?_)
      (linearMap_ext_one_eps R ?_ ?_)
    · simp only [LinearMap.compr₂_apply, LinearMap.mul_apply', LinearMap.compl₁₂_apply,
        mul_one, nonGradedComul_one, h11, hc0, one_smul]
    · simp only [LinearMap.compr₂_apply, LinearMap.mul_apply', LinearMap.compl₁₂_apply,
        one_mul, nonGradedComul_one, nonGradedComul_eps, map_add,
        hm 0 1 1 1 ε 1 one_mem_grading eps_mem_grading,
        hm 0 0 1 1 1 ε one_mem_grading one_mem_grading,
        hm 0 1 1 1 ε ε one_mem_grading eps_mem_grading, hc0, one_smul, mul_one]
    · simp only [LinearMap.compr₂_apply, LinearMap.mul_apply', LinearMap.compl₁₂_apply,
        mul_one, nonGradedComul_one, nonGradedComul_eps, map_add, LinearMap.add_apply,
        hm 0 0 ε 1 1 1 one_mem_grading one_mem_grading,
        hm 1 0 1 ε 1 1 eps_mem_grading one_mem_grading,
        hm 1 0 ε ε 1 1 eps_mem_grading one_mem_grading, hc0, hc0', one_smul, mul_one]
    · simp only [LinearMap.compr₂_apply, LinearMap.mul_apply', LinearMap.compl₁₂_apply,
        eps_mul_eps, map_zero, nonGradedComul_eps, map_add, LinearMap.add_apply,
        hm 0 1 ε 1 ε 1 one_mem_grading eps_mem_grading,
        hm 0 0 ε 1 1 ε one_mem_grading one_mem_grading,
        hm 0 1 ε 1 ε ε one_mem_grading eps_mem_grading,
        hm 1 1 1 ε ε 1 eps_mem_grading eps_mem_grading,
        hm 1 0 1 ε 1 ε eps_mem_grading one_mem_grading,
        hm 1 1 1 ε ε ε eps_mem_grading eps_mem_grading,
        hm 1 1 ε ε ε 1 eps_mem_grading eps_mem_grading,
        hm 1 0 ε ε 1 ε eps_mem_grading one_mem_grading,
        hm 1 1 ε ε ε ε eps_mem_grading eps_mem_grading, hc0, hc0', one_smul, mul_one,
        one_mul, TensorProduct.zero_tmul, TensorProduct.tmul_zero, smul_zero, add_zero, zero_add]
      have h1 : c 1 1 • ((ε : R[ε]) ⊗ₜ[R] (ε : R[ε])) + (ε : R[ε]) ⊗ₜ[R] (ε : R[ε]) =
          (c 1 1 + 1) • ((ε : R[ε]) ⊗ₜ[R] (ε : R[ε])) := by rw [add_smul, one_smul]
      rw [h1, hc, neg_add_cancel, zero_smul]
  have h2 := LinearMap.congr_fun₂ key x y
  rwa [LinearMap.compr₂_apply, LinearMap.mul_apply', LinearMap.compl₁₂_apply] at h2

/-- The coefficient of `ε ⊗ ε` vanishes on the part of degree `1` of `R[ε] ⊗ R[ε]`. -/
theorem epsCoeff_eq_zero_of_mem {t : R[ε] ⊗[R] R[ε]}
    (ht : t ∈ ⨆ p : {p : ℕ × ℕ // p.1 + p.2 = 1},
      LinearMap.range (TensorProduct.map (grading R p.1.1).subtype (grading R p.1.2).subtype)) :
    epsCoeff R t = 0 := by
  have hle : (⨆ p : {p : ℕ × ℕ // p.1 + p.2 = 1},
      LinearMap.range (TensorProduct.map (grading R p.1.1).subtype (grading R p.1.2).subtype)) ≤
      LinearMap.ker (epsCoeff R) := by
    refine iSup_le ?_
    rintro ⟨⟨m, n⟩, hmn⟩
    have hmn' : m + n = 1 := hmn
    rintro _ ⟨s, rfl⟩
    rw [LinearMap.mem_ker]
    induction s using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add s t hs ht => simp only [map_add, hs, ht, add_zero]
    | tmul x y =>
      rw [TensorProduct.map_tmul, epsCoeff_tmul, Submodule.subtype_apply, Submodule.subtype_apply]
      by_cases hm : m = 1
      · rw [y.2.2 (show n ≠ 1 by omega), mul_zero]
      · rw [x.2.2 (show m ≠ 1 from hm), zero_mul]
  exact hle ht

end DualNumber

open scoped TensorProduct Polynomial

namespace GradedAlgebra

variable (R B : Type*) [CommRing R] [Ring B] [Algebra R B]

/-- Every algebra is graded by the trivial monoid, with all of its elements in the only
degree. -/
@[instance_reducible]
def trivial : GradedAlgebra (fun _ : Unit => (⊤ : Submodule R B)) :=
  letI : SetLike.GradedMonoid (fun _ : Unit => (⊤ : Submodule R B)) :=
    { one_mem := Submodule.mem_top
      mul_mem := fun _ _ _ _ _ _ => Submodule.mem_top }
  { toDecomposition := DirectSum.Decomposition.ofAddHom (fun _ : Unit => (⊤ : Submodule R B))
      { toFun := fun x => DirectSum.of (fun _ : Unit => (⊤ : Submodule R B)) ()
          ⟨x, Submodule.mem_top⟩
        map_zero' := map_zero (DirectSum.of (fun _ : Unit => (⊤ : Submodule R B)) ())
        map_add' := fun x y =>
          map_add (DirectSum.of (fun _ : Unit => (⊤ : Submodule R B)) ()) ⟨x, Submodule.mem_top⟩
            ⟨y, Submodule.mem_top⟩ }
      (by
        ext x
        simp)
      (by
        refine DirectSum.addHom_ext fun n x => ?_
        rw [AddMonoidHom.comp_apply, DirectSum.coeAddMonoidHom_of, AddMonoidHom.id_apply]
        rfl) }

variable {R B}

/-- For the trivial grading, every tensor lies in the only homogeneous part of the tensor
square. -/
theorem mem_iSup_range_trivial (ν : Unit) (t : B ⊗[R] B) :
    t ∈ ⨆ _ : {p : Unit × Unit // p.1 + p.2 = ν},
      LinearMap.range (TensorProduct.map (⊤ : Submodule R B).subtype
        (⊤ : Submodule R B).subtype) := by
  refine Submodule.mem_iSup_of_mem ⟨((), ()), rfl⟩ ?_
  induction t using TensorProduct.induction_on with
  | zero => exact Submodule.zero_mem _
  | tmul x y =>
    exact ⟨(⟨x, Submodule.mem_top⟩ : (⊤ : Submodule R B)) ⊗ₜ[R]
      (⟨y, Submodule.mem_top⟩ : (⊤ : Submodule R B)), rfl⟩
  | add s t hs ht => exact Submodule.add_mem _ hs ht

end GradedAlgebra

namespace Polynomial

variable (R : Type*) [CommRing R]

/-- The algebra homomorphism `R[X] → R[X] ⊗ R[X]` with `X ↦ X ⊗ 1 + 1 ⊗ X + X ^ 2 ⊗ X`: the
substitution of the law `F(x, y) = x + y + x ^ 2 y`, which is unital and not associative. -/
noncomputable def nonassocComul : R[X] →ₐ[R] R[X] ⊗[R] R[X] :=
  aeval ((X : R[X]) ⊗ₜ[R] (1 : R[X]) + (1 : R[X]) ⊗ₜ[R] (X : R[X]) +
    ((X : R[X]) ^ 2) ⊗ₜ[R] (X : R[X]))

theorem nonassocComul_X :
    nonassocComul R X = (X : R[X]) ⊗ₜ[R] (1 : R[X]) + (1 : R[X]) ⊗ₜ[R] (X : R[X]) +
      ((X : R[X]) ^ 2) ⊗ₜ[R] (X : R[X]) :=
  aeval_X _

/-- Evaluation at `0` is a left counit of `nonassocComul`. -/
theorem rTensor_aeval_zero_comp_nonassocComul :
    (aeval (0 : R) : R[X] →ₐ[R] R).toLinearMap.rTensor R[X] ∘ₗ (nonassocComul R).toLinearMap =
      TensorProduct.mk R R R[X] 1 := by
  have h : (Algebra.TensorProduct.map (aeval (0 : R) : R[X] →ₐ[R] R) (AlgHom.id R R[X])).comp
      (nonassocComul R) = Algebra.TensorProduct.includeRight := by
    refine Polynomial.algHom_ext ?_
    rw [AlgHom.comp_apply, nonassocComul_X]
    simp
  exact LinearMap.ext fun x => DFunLike.congr_fun h x

/-- Evaluation at `0` is a right counit of `nonassocComul`. -/
theorem lTensor_aeval_zero_comp_nonassocComul :
    (aeval (0 : R) : R[X] →ₐ[R] R).toLinearMap.lTensor R[X] ∘ₗ (nonassocComul R).toLinearMap =
      (TensorProduct.mk R R[X] R).flip 1 := by
  have h : (Algebra.TensorProduct.map (AlgHom.id R R[X]) (aeval (0 : R) : R[X] →ₐ[R] R)).comp
      (nonassocComul R) = Algebra.TensorProduct.includeLeft := by
    refine Polynomial.algHom_ext ?_
    rw [AlgHom.comp_apply, nonassocComul_X]
    simp
  exact LinearMap.ext fun x => DFunLike.congr_fun h x

/-- Over `ℚ` the homomorphism `nonassocComul` is not coassociative: evaluation of the three
variables at `1` gives `F(F(1, 1), 1) = 13` on one side and `F(1, F(1, 1)) = 7` on the other. -/
theorem nonassocComul_not_coassoc :
    (TensorProduct.assoc ℚ ℚ[X] ℚ[X] ℚ[X]).toLinearMap ∘ₗ
        (nonassocComul ℚ).toLinearMap.rTensor ℚ[X] ∘ₗ (nonassocComul ℚ).toLinearMap ≠
      (nonassocComul ℚ).toLinearMap.lTensor ℚ[X] ∘ₗ (nonassocComul ℚ).toLinearMap := by
  intro h
  let e : ℚ[X] →ₐ[ℚ] ℚ := aeval 1
  let E : ℚ[X] ⊗[ℚ] ℚ[X] →ₐ[ℚ] ℚ := Algebra.TensorProduct.lift e e fun _ _ => Commute.all _ _
  let ψ : ℚ[X] ⊗[ℚ] (ℚ[X] ⊗[ℚ] ℚ[X]) →ₐ[ℚ] ℚ :=
    Algebra.TensorProduct.lift e E fun _ _ => Commute.all _ _
  have h1 := congrArg ψ (LinearMap.congr_fun h X)
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, nonassocComul_X, map_add,
    LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, map_one, sq, map_mul, add_mul,
    mul_add, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.one_def,
    TensorProduct.add_tmul, TensorProduct.tmul_add, LinearEquiv.coe_coe,
    TensorProduct.assoc_tmul, ψ, E, e, Algebra.TensorProduct.lift_tmul, aeval_X, mul_one,
    one_mul] at h1
  norm_num at h1

end Polynomial
