/-
Dual numbers in two parameters.
-/
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.SubquotientCoherent
import Mathlib.Algebra.DualNumber

/-!
# Dual numbers in two parameters

The square-zero extension of `R` by `R × R` has the two parameters `(1, 0)` and `(0, 1)`; sending
them to `a ε` and `b ε` gives maps to `R[ε]`, and the two with `(a, b)` equal to `(1, 0)` and
`(0, 1)` make it the fibre product of `R[ε]` with itself over `R`.  A coaction on `R` extends to it
with both parameters of one weight, compatibly with these maps.

## Main definitions and results

* `DualNumber.Pair`, `DualNumber.Pair.proj`, `DualNumber.Pair.lift`
* `DualNumber.Pair.coaction`, `DualNumber.Pair.mapCoeff_proj_coaction`,
  `DualNumber.Pair.isCoaction_coaction`
-/

noncomputable section

open TrivSqZeroExt LaurentPolynomial LaurentCoaction AlgebraicGeometry GradedRingDiagram

namespace DualNumber

/-- The dual numbers over `R` in two parameters. -/
abbrev Pair (R : Type) : Type := TrivSqZeroExt R (R × R)

namespace Pair

variable {R S : Type} [CommRing R] [Algebra ℂ R] [CommRing S] [Algebra ℂ S]

/-- The parameters become `a ε` and `b ε`. -/
def proj (a b : ℂ) : Pair R →ₐ[ℂ] R[ε] :=
  (TrivSqZeroExt.map (algebraMap ℂ R a • LinearMap.fst R R R +
    algebraMap ℂ R b • LinearMap.snd R R R)).restrictScalars ℂ

theorem fst_proj (a b : ℂ) (x : Pair R) : (proj a b x).fst = x.fst :=
  fst_map _ x

theorem snd_proj (a b : ℂ) (x : Pair R) : (proj a b x).snd = a • x.snd.1 + b • x.snd.2 := by
  refine (snd_map _ x).trans ?_
  simp [Algebra.smul_def]

theorem proj_inl (a b : ℂ) (r : R) : proj a b (inl r : Pair R) = inl r := by
  ext <;> simp [fst_proj, snd_proj]

theorem proj_inr (a b : ℂ) (q : R × R) :
    proj a b (inr q : Pair R) = inl (a • q.1 + b • q.2) * ε := by
  ext <;> simp [fst_proj, snd_proj]

/-- Two elements agree if their images at either parameter do. -/
theorem ext_proj {x y : Pair R} (h₁ : proj 1 0 x = proj 1 0 y) (h₂ : proj 0 1 x = proj 0 1 y) :
    x = y := by
  have h0 := congrArg fst h₁
  have e₁ := congrArg snd h₁
  have e₂ := congrArg snd h₂
  simp only [fst_proj, snd_proj, one_smul, zero_smul, add_zero, zero_add] at h0 e₁ e₂
  exact TrivSqZeroExt.ext h0 (Prod.ext e₁ e₂)

/-- All other projections are combinations of the first two. -/
theorem snd_proj_eq (a b : ℂ) (x : Pair R) :
    (proj a b x).snd = a • (proj 1 0 x).snd + b • (proj 0 1 x).snd := by
  simp [snd_proj]

/-- If `(a, b)` is not zero, the projection is surjective. -/
theorem surjective_proj {a b : ℂ} (h : a ≠ 0 ∨ b ≠ 0) :
    Function.Surjective (proj (R := R) a b) := fun y => by
  rcases h with h | h
  · refine ⟨inl y.fst + inr (a⁻¹ • y.snd, 0), TrivSqZeroExt.ext ?_ ?_⟩
    · simp [fst_proj]
    · simp [snd_proj, smul_smul, mul_inv_cancel₀ h]
  · refine ⟨inl y.fst + inr (0, b⁻¹ • y.snd), TrivSqZeroExt.ext ?_ ?_⟩
    · simp [fst_proj]
    · simp [snd_proj, smul_smul, mul_inv_cancel₀ h]

/-- Two maps to dual numbers with one reduction, as a map to dual numbers in two parameters. -/
def lift (f g : S →ₐ[ℂ] R[ε]) (h : ∀ s, (g s).fst = (f s).fst) : S →ₐ[ℂ] Pair R where
  toFun s := inl (f s).fst + inr ((f s).snd, (g s).snd)
  map_one' := ext_proj (by ext <;> simp [fst_proj, snd_proj]) (by ext <;> simp [fst_proj, snd_proj])
  map_mul' s t := by
    ext
    · simp
    · simp [mul_comm]
    · simp [h, mul_comm]
  map_zero' := by ext <;> simp
  map_add' s t := by
    ext <;> simp
  commutes' z := by
    ext <;> simp [TrivSqZeroExt.algebraMap_eq_inl']

theorem proj_one_zero_lift (f g : S →ₐ[ℂ] R[ε]) (h : ∀ s, (g s).fst = (f s).fst) (s : S) :
    proj 1 0 (lift f g h s) = f s := by
  ext <;> simp [lift, fst_proj, snd_proj]

theorem proj_zero_one_lift (f g : S →ₐ[ℂ] R[ε]) (h : ∀ s, (g s).fst = (f s).fst) (s : S) :
    proj 0 1 (lift f g h s) = g s := by
  ext <;> simp [lift, fst_proj, snd_proj, h]

/-! ### The coaction -/

variable (σ : R →ₐ[ℂ] R[T;T⁻¹]) (m : ℤ)

/-- The part of the coaction at the parameters. -/
def coactionParam : R × R →ₗ[ℂ] (Pair R)[T;T⁻¹] where
  toFun q := mapCoeff (inlAlgHom ℂ R (R × R)) (σ q.1) * (C (inr (1, 0)) * T m) +
    mapCoeff (inlAlgHom ℂ R (R × R)) (σ q.2) * (C (inr (0, 1)) * T m)
  map_add' x y := by
    simp only [Prod.fst_add, Prod.snd_add, map_add, add_mul]
    abel
  map_smul' z x := by
    simp [map_smul, smul_add]

theorem coactionParam_apply (q : R × R) : coactionParam σ m q =
    mapCoeff (inlAlgHom ℂ R (R × R)) (σ q.1) * (C (inr (1, 0)) * T m) +
      mapCoeff (inlAlgHom ℂ R (R × R)) (σ q.2) * (C (inr (0, 1)) * T m) :=
  rfl

theorem coactionParam_mul (x y : R × R) : coactionParam σ m x * coactionParam σ m y = 0 := by
  have h (u v : R × R) : C (inr u : Pair R) * T m * (C (inr v) * T m) = 0 := by
    rw [show C (inr u : Pair R) * T m * (C (inr v) * T m) = C (inr u * inr v) * (T m * T m) by
      rw [map_mul]; ring, inr_mul_inr, map_zero, zero_mul]
  simp only [coactionParam_apply]
  generalize mapCoeff (inlAlgHom ℂ R (R × R)) (σ x.1) = a
  generalize mapCoeff (inlAlgHom ℂ R (R × R)) (σ x.2) = b
  generalize mapCoeff (inlAlgHom ℂ R (R × R)) (σ y.1) = a'
  generalize mapCoeff (inlAlgHom ℂ R (R × R)) (σ y.2) = b'
  linear_combination (a * a') * h (1, 0) (1, 0) + (a * b') * h (1, 0) (0, 1) +
    (b * a') * h (0, 1) (1, 0) + (b * b') * h (0, 1) (0, 1)

/-- The coaction in which both parameters have weight `m`. -/
def coaction : Pair R →ₐ[ℂ] (Pair R)[T;T⁻¹] :=
  TrivSqZeroExt.lift ((mapCoeff (inlAlgHom ℂ R (R × R))).comp σ) (coactionParam σ m)
    (coactionParam_mul σ m)
    (fun r x => by
      simp only [coactionParam_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, map_mul,
        AlgHom.comp_apply]
      ring)
    (fun r x => by
      simp only [coactionParam_apply, Prod.smul_fst, Prod.smul_snd, MulOpposite.smul_eq_mul_unop,
        MulOpposite.unop_op, map_mul, AlgHom.comp_apply]
      ring)

theorem coaction_inl (r : R) :
    coaction σ m (inl r) = mapCoeff (inlAlgHom ℂ R (R × R)) (σ r) :=
  TrivSqZeroExt.lift_apply_inl _ _ _ _ _ r

theorem coaction_inr (p : R × R) : coaction σ m (inr p) = coactionParam σ m p :=
  TrivSqZeroExt.lift_apply_inr _ _ _ _ _ p

/-- The first parameter has weight `m`. -/
theorem coaction_inr_one_zero : coaction σ m (inr (1, 0)) = C (inr (1, 0)) * T m := by
  rw [coaction_inr, coactionParam_apply]
  simp

/-- The second parameter has weight `m`. -/
theorem coaction_inr_zero_one : coaction σ m (inr (0, 1)) = C (inr (0, 1)) * T m := by
  rw [coaction_inr, coactionParam_apply]
  simp

variable {σ m}

/-- **The projections respect the coactions.** -/
theorem mapCoeff_proj_coaction {ρ : R[ε] →ₐ[ℂ] R[ε][T;T⁻¹]}
    (hinl : ∀ r, ρ (inl r) = mapCoeff (inlAlgHom ℂ R R) (σ r))
    (hε : ρ ε = C ε * T m) (a b : ℂ) (x : Pair R) :
    mapCoeff (proj a b) (coaction σ m x) = ρ (proj a b x) := by
  have hl (r : R) : mapCoeff (proj a b) (mapCoeff (inlAlgHom ℂ R (R × R)) (σ r)) = ρ (inl r) := by
    rw [hinl]
    refine AddMonoidAlgebra.coeff_injective (Finsupp.ext fun k => ?_)
    rw [coeff_mapCoeff, coeff_mapCoeff, coeff_mapCoeff]
    exact proj_inl a b _
  induction x using TrivSqZeroExt.ind with
  | inl_add_inr r p =>
    rw [map_add, map_add, map_add, map_add, coaction_inl, hl, proj_inl]
    congr 1
    rw [coaction_inr, coactionParam_apply, map_add,
      map_mul (mapCoeff (proj (R := R) a b)) (mapCoeff (inlAlgHom ℂ R (R × R)) (σ p.1)),
      map_mul (mapCoeff (proj (R := R) a b)) (mapCoeff (inlAlgHom ℂ R (R × R)) (σ p.2)),
      mapCoeff_C_mul_T,
      mapCoeff_C_mul_T,
      hl, hl, proj_inr, proj_inr, proj_inr, map_mul ρ, hε]
    simp only [smul_zero, add_zero, zero_add, map_add, inl_add, inl_smul, map_smul, map_mul,
      inl_one]
    rw [Algebra.smul_def a, Algebra.smul_def b, Algebra.smul_def a, Algebra.smul_def b]
    simp only [LaurentPolynomial.algebraMap_apply, map_mul, map_one]
    ring

/-- The components project to the components. -/
theorem proj_coeff_coaction {ρ : R[ε] →ₐ[ℂ] R[ε][T;T⁻¹]}
    (hinl : ∀ r, ρ (inl r) = mapCoeff (inlAlgHom ℂ R R) (σ r))
    (hε : ρ ε = C ε * T m) (a b : ℂ) (x : Pair R) (k : ℤ) :
    proj a b ((coaction σ m x).coeff k) = (ρ (proj a b x)).coeff k := by
  rw [← mapCoeff_proj_coaction hinl hε]
  exact (coeff_mapCoeff _ _ k).symm

/-- It is a coaction. -/
theorem isCoaction_coaction {ρ : R[ε] →ₐ[ℂ] R[ε][T;T⁻¹]}
    (hinl : ∀ r, ρ (inl r) = mapCoeff (inlAlgHom ℂ R R) (σ r))
    (hε : ρ ε = C ε * T m) (hρ : IsCoaction ρ) : IsCoaction (coaction σ m) := by
  have h1 (a b : ℂ) (x : Pair R) :
      proj a b (eval₂ (RingHom.id _) 1 (coaction σ m x)) = proj a b x := by
    have : ∀ f : (Pair R)[T;T⁻¹], proj a b (eval₂ (RingHom.id _) 1 f) =
        eval₂ (RingHom.id _) 1 (mapCoeff (proj a b) f) := fun f => by
      induction f using LaurentPolynomial.induction_on' with
      | add p q hp hq => simp only [map_add, hp, hq]
      | C_mul_T k z => simp [mapCoeff_C_mul_T, eval₂_C_mul_T]
    rw [this, mapCoeff_proj_coaction hinl hε, hρ.1]
  have h2 (a b : ℂ) (x : Pair R) (k : ℤ) :
      mapCoeff (proj a b) (coaction σ m ((coaction σ m x).coeff k)) =
        mapCoeff (proj a b) (C ((coaction σ m x).coeff k) * T k) := by
    rw [mapCoeff_proj_coaction hinl hε, mapCoeff_C_mul_T, ← coeff_mapCoeff,
      mapCoeff_proj_coaction hinl hε, hρ.2]
  refine ⟨fun x => ext_proj (h1 1 0 x) (h1 0 1 x), fun x k =>
    AddMonoidAlgebra.coeff_injective (Finsupp.ext fun j => ext_proj ?_ ?_)⟩
  · rw [← coeff_mapCoeff, ← coeff_mapCoeff, h2]
  · rw [← coeff_mapCoeff, ← coeff_mapCoeff, h2]

end Pair

end DualNumber

end
