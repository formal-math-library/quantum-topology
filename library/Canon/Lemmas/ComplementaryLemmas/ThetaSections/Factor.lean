/-
The sections of the theta line bundle of a circle that belong to functions on the plane.
-/
import Canon.AlgebraicTopology.TQFT.ChernSimons.Torus
import Canon.Lemmas.ComplementaryLemmas.ThetaSections.Level

/-!
# Sections of the theta line bundle in genus one

For the circle group on a surface of genus one, with the twisting that corresponds to the form
`k x y`, the two periods of a flat connection give a point of the plane, once a point `σ` of the
upper half-plane is chosen. Up to a fixed factor the sections of the theta line bundle are then
functions on the plane, and the theta functions of level `k` give sections.

## Main results

* `ComplementaryLemmas.ChernSimons.sectionMap_add_iff`: which functions on the plane give sections.
* `ComplementaryLemmas.ChernSimons.exists_differentiable_section`: there is a differentiable section that
  is not zero.
-/

noncomputable section

open Complex Set ChernSimons TwistedSkyscraper
open scoped Real

namespace ComplementaryLemmas.ChernSimons

variable {L : Submodule ℤ ℝ} {τ : Twisting L} {k : ℕ} {σ : ℂ}

/-- The form of a twisting of the circle is given by its value at `1`. -/
theorem form_apply (hτ : τ.form 1 1 = k) (x y : ℝ) : τ.form x y = k * x * y := by
  have h : τ.form x y = τ.form (x • 1) (y • 1) := by simp
  rw [h, map_smul, map_smul, LinearMap.smul_apply, hτ, smul_eq_mul, smul_eq_mul]
  ring

/-- Two families of periods are equal when both periods are. -/
theorem periods_ext {v w : Fin 1 × Fin 2 → ℝ} (h0 : v (0, 0) = w (0, 0))
    (h1 : v (0, 1) = w (0, 1)) : v = w := by
  ext ⟨i, j⟩
  obtain rfl := Subsingleton.elim i 0
  fin_cases j
  exacts [h0, h1]

/-- The point of the plane given by the two periods of a flat connection. -/
def planePoint (σ : ℂ) : (Fin 1 × Fin 2 → ℝ) →L[ℝ] ℂ :=
  ofRealCLM.comp (ContinuousLinearMap.proj (0, 0)) +
    (ofRealCLM.comp (ContinuousLinearMap.proj (0, 1))).smulRight σ

/-- The point of the plane in terms of the two periods. -/
theorem planePoint_apply (v : Fin 1 × Fin 2 → ℝ) :
    planePoint σ v = v (0, 0) + v (0, 1) * σ := by
  simp [planePoint]

/-- The factor between a theta function and its section. -/
def sectionFactor (k : ℕ) (σ : ℂ) (v : Fin 1 × Fin 2 → ℝ) : ℂ :=
  exp (π * I * k * (v (0, 0) * v (0, 1) + σ * v (0, 1) ^ 2))

/-- The factor has no zero. -/
theorem sectionFactor_ne_zero (v : Fin 1 × Fin 2 → ℝ) : sectionFactor k σ v ≠ 0 := exp_ne_zero _

/-- The section of a function on the plane. -/
def sectionMap (k : ℕ) (σ : ℂ) : (ℂ → ℂ) →ₗ[ℂ] (Fin 1 × Fin 2 → ℝ) → ℂ where
  toFun θ v := sectionFactor k σ v * θ (planePoint σ v)
  map_add' _ _ := funext fun _ => mul_add _ _ _
  map_smul' _ _ := funext fun _ => mul_left_comm _ _ _

/-- The derivative of the factor. -/
theorem hasFDerivAt_sectionFactor (v : Fin 1 × Fin 2 → ℝ) :
    ∃ f' : (Fin 1 × Fin 2 → ℝ) →L[ℝ] ℂ, HasFDerivAt (sectionFactor k σ) f' v ∧
      ∀ w, f' w = sectionFactor k σ v * (π * I * k * (w (0, 0) * v (0, 1) + v (0, 0) * w (0, 1) +
        2 * σ * v (0, 1) * w (0, 1))) := by
  have h0 : HasFDerivAt (fun v : Fin 1 × Fin 2 → ℝ => (v (0, 0) : ℂ))
      (ofRealCLM.comp (ContinuousLinearMap.proj (0, 0))) v :=
    (ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) (0, 0))).hasFDerivAt
  have h1 : HasFDerivAt (fun v : Fin 1 × Fin 2 → ℝ => (v (0, 1) : ℂ))
      (ofRealCLM.comp (ContinuousLinearMap.proj (0, 1))) v :=
    (ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) (0, 1))).hasFDerivAt
  refine ⟨_, (((h0.mul h1).add ((h1.pow 2).const_mul σ)).const_mul (π * I * k)).cexp, fun w => ?_⟩
  simp only [sectionFactor, FunLike.coe_smul, FunLike.coe_add, Pi.smul_apply, Pi.add_apply,
    Pi.mul_apply, ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.proj_apply,
    ofRealCLM_apply, smul_eq_mul, nsmul_eq_mul]
  push_cast
  ring

/-- The periods that give a point of the plane. -/
def planePeriods (σ z : ℂ) (i : Fin 1 × Fin 2) : ℝ :=
  if i.2 = 0 then z.re - z.im / σ.im * σ.re else z.im / σ.im

/-- The periods of a point of the plane give this point. -/
theorem planePoint_planePeriods (hσ : 0 < σ.im) (z : ℂ) : planePoint σ (planePeriods σ z) = z := by
  rw [planePoint_apply, planePeriods, planePeriods, if_pos rfl, if_neg one_ne_zero]
  refine Complex.ext (by simp) (by simp [hσ.ne'])

/-- A theta function of level `k` is multiplied by an exponential under the translations of the
lattice. -/
theorem apply_add_lattice {θ : ℂ → ℂ} (hθ : θ ∈ thetaFunctions k σ) (m n : ℤ) (z : ℂ) :
    θ (z + m + n * σ) = exp (-(π * I * k * (n ^ 2 * σ + 2 * n * z))) * θ z := by
  have h1 : ∀ z, θ (z + m) = θ z := fun z => by
    simpa using (show Function.Periodic θ 1 from hθ.2.1).int_mul m z
  rw [add_right_comm, h1]
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
    have h2 := hθ.2.2 (z + (n : ℤ) * σ)
    rw [ih, ← mul_assoc, ← exp_add] at h2
    rw [show z + ((n + 1 : ℤ) : ℂ) * σ = z + (n : ℤ) * σ + σ by push_cast; ring, h2]
    congr 2
    push_cast
    ring
  | pred n ih =>
    have h2 := hθ.2.2 (z + ((-n - 1 : ℤ) : ℂ) * σ)
    rw [show z + ((-n - 1 : ℤ) : ℂ) * σ + σ = z + (-n : ℤ) * σ by push_cast; ring, ih] at h2
    have h3 := congrArg (fun w => exp (π * I * k * (σ + 2 * (z + ((-n - 1 : ℤ) : ℂ) * σ))) * w) h2
    simp only [← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul] at h3
    rw [← h3]
    congr 2
    push_cast
    ring

variable [DiscreteTopology L] [IsZLattice ℝ L]

/-- The multipliers of the theta line bundle are those of theta functions of level `k`, up to the
fixed factor. -/
theorem thetaMultiplier_mul_sectionFactor (hτ : τ.form 1 1 = k) (l v : Fin 1 × Fin 2 → ℝ) :
    thetaMultiplier τ l v * sectionFactor k σ v = sectionFactor k σ (v + l) *
      exp (-(π * I * k * (l (0, 1) ^ 2 * σ + 2 * l (0, 1) * planePoint σ v))) := by
  have h : thetaMultiplier τ l v = exp (π * I * k * (l (0, 0) * v (0, 1) - l (0, 1) * v (0, 0) +
      l (0, 0) * l (0, 1))) := by
    rw [thetaMultiplier, Circle.coe_exp]
    congr 1
    simp [form_apply hτ]
    ring
  rw [h, sectionFactor, sectionFactor, ← exp_add, ← exp_add]
  congr 1
  simp only [planePoint_apply, Pi.add_apply]
  push_cast
  ring

/-- The section of a function has the periods of the theta line bundle exactly when the function is
multiplied by the exponentials of a theta function of level `k`. -/
theorem sectionMap_add_iff (hτ : τ.form 1 1 = k) (θ : ℂ → ℂ) (l v : Fin 1 × Fin 2 → ℝ) :
    sectionMap k σ θ (v + l) = thetaMultiplier τ l v * sectionMap k σ θ v ↔
      θ (planePoint σ v + l (0, 0) + l (0, 1) * σ) =
        exp (-(π * I * k * (l (0, 1) ^ 2 * σ + 2 * l (0, 1) * planePoint σ v))) *
          θ (planePoint σ v) := by
  show sectionFactor k σ (v + l) * θ (planePoint σ (v + l)) =
    thetaMultiplier τ l v * (sectionFactor k σ v * θ (planePoint σ v)) ↔ _
  rw [← mul_assoc, thetaMultiplier_mul_sectionFactor hτ, mul_assoc,
    mul_right_inj' (sectionFactor_ne_zero _), map_add, planePoint_apply l, ← add_assoc]

/-- The section of a theta function of level `k` has the periods of the theta line bundle. -/
theorem sectionMap_add_of_mem (hL : ∀ x, x ∈ L ↔ ∃ n : ℤ, x = n) (hτ : τ.form 1 1 = k) {θ : ℂ → ℂ}
    (hθ : θ ∈ thetaFunctions k σ) {l : Fin 1 × Fin 2 → ℝ} (hl : ∀ i, l i ∈ L)
    (v : Fin 1 × Fin 2 → ℝ) :
    sectionMap k σ θ (v + l) = thetaMultiplier τ l v * sectionMap k σ θ v := by
  refine (sectionMap_add_iff hτ θ l v).2 ?_
  obtain ⟨m, hm⟩ := (hL _).1 (hl (0, 0))
  obtain ⟨n, hn⟩ := (hL _).1 (hl (0, 1))
  rw [hm, hn]
  exact mod_cast apply_add_lattice hθ m n (planePoint σ v)

/-- The section of a differentiable function is differentiable. -/
theorem differentiable_sectionMap {θ : ℂ → ℂ} (hθ : Differentiable ℝ θ) :
    Differentiable ℝ (sectionMap k σ θ) := fun v => by
  obtain ⟨_, h, -⟩ := hasFDerivAt_sectionFactor (k := k) (σ := σ) v
  exact h.differentiableAt.mul ((hθ _).comp v (planePoint σ).differentiableAt)

/-- The theta line bundle has a differentiable section that is not zero. -/
theorem exists_differentiable_section (hL : ∀ x, x ∈ L ↔ ∃ n : ℤ, x = n) (hτ : τ.form 1 1 = k)
    (hk : k ≠ 0) : ∃ f : (Fin 1 × Fin 2 → ℝ) → ℂ, Differentiable ℝ f ∧ f ≠ 0 ∧
      ∀ l, (∀ i, l i ∈ L) → ∀ v, f (v + l) = thetaMultiplier τ l v * f v := by
  have hI : 0 < I.im := by simp
  have : Nontrivial (thetaFunctions k I) := Module.nontrivial_of_finrank_pos (R := ℂ) (by
    rw [finrank_thetaFunctions hk hI]
    exact Nat.pos_of_ne_zero hk)
  obtain ⟨⟨θ, hθ⟩, h0⟩ := exists_ne (0 : thetaFunctions k I)
  obtain ⟨z, hz⟩ := Function.ne_iff.1 fun h : θ = 0 => h0 (Subtype.ext h)
  refine ⟨sectionMap k I θ, differentiable_sectionMap (hθ.1.restrictScalars ℝ), fun h => hz ?_,
    fun l hl v => sectionMap_add_of_mem hL hτ hθ hl v⟩
  have h := congrFun h (planePeriods I z)
  change sectionFactor k I (planePeriods I z) * θ (planePoint I (planePeriods I z)) = 0 at h
  rw [planePoint_planePeriods hI] at h
  exact (mul_eq_zero.1 h).resolve_left (sectionFactor_ne_zero _)

end ComplementaryLemmas.ChernSimons
