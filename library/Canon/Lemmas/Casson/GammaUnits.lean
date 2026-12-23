/-
The number `Γ` of a Laurent polynomial and its value at one, up to units and reparametrisation.
-/
import Canon.Casson.Walker

/-!
# `Γ` and the value at one under units and changes of variable

Multiplying `Δ = ∑ c_a t^a` by `c t^k` multiplies `Δ(1)` by `c` and leaves `Γ(Δ)` unchanged, and
so does `t ↦ t⁻¹`.  So `|Δ(1)|` and `Γ` are defined for an element of the group ring of an
infinite cyclic group up to units, whichever generator is used to read it in `ℤ[t, t⁻¹]`.

Route: expand the three moments `∑ c_a a^d`, `d ≤ 2`, of the product.

## Main results

* `Casson.IsWalkerInvariant.gamma_single_mul`
* `Casson.IsWalkerInvariant.gamma_mapDomain_neg`
* `Casson.IsWalkerInvariant.gamma_mapDomain_eq_of_addEquiv`
* `AddMonoidAlgebra.abs_coeff_sum_single_mul`
-/

noncomputable section

namespace AddMonoidAlgebra

variable {R A B : Type*} [CommRing R]

/-- A sum over the terms of an image of a group ring element. -/
theorem coeff_sum_mapDomain {N : Type*} [AddCommMonoid N] (f : A → B)
    (D : AddMonoidAlgebra R A) (g : B → R → N) (h0 : ∀ b, g b 0 = 0)
    (hadd : ∀ b x y, g b (x + y) = g b x + g b y) :
    (mapDomain f D).coeff.sum g = D.coeff.sum fun a x => g (f a) x := by
  rw [mapDomain, coeff_ofCoeff, Finsupp.sum_mapDomain_index h0 hadd]

/-- A sum over the terms of a monomial multiple of a group ring element. -/
theorem coeff_sum_single_mul [Add A] {N : Type*} [AddCommMonoid N] (k : A) (c : R)
    (D : AddMonoidAlgebra R A) (g : A → R → N) (h0 : ∀ a, g a 0 = 0)
    (hadd : ∀ a x y, g a (x + y) = g a x + g a y) :
    (single k c * D).coeff.sum g = D.coeff.sum fun a x => g (k + a) (c * x) := by
  induction D using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add p q hp hq =>
    rw [mul_add, coeff_add, coeff_add, Finsupp.sum_add_index' h0 hadd,
      Finsupp.sum_add_index' (by simp [h0]) fun a x y => by rw [mul_add, hadd], hp, hq]
  | single a x =>
    rw [single_mul_single, coeff_single, coeff_single, Finsupp.sum_single_index (h0 _),
      Finsupp.sum_single_index (by simp [h0])]

/-- The value at one is unchanged by a change of variable. -/
theorem coeff_sum_cast_mapDomain (f : A → B) (D : AddMonoidAlgebra ℤ A) :
    ((mapDomain f D).coeff.sum fun _ x => (x : ℚ)) = D.coeff.sum fun _ x => (x : ℚ) :=
  coeff_sum_mapDomain f D _ (fun _ => Int.cast_zero) fun _ _ _ => Int.cast_add _ _

/-- The value at one of a monomial multiple. -/
theorem coeff_sum_cast_single_mul [Add A] (k : A) (c : ℤ) (D : AddMonoidAlgebra ℤ A) :
    ((single k c * D).coeff.sum fun _ x => (x : ℚ)) = c * D.coeff.sum fun _ x => (x : ℚ) := by
  rw [coeff_sum_single_mul k c D (fun _ x => (x : ℚ)) (fun _ => Int.cast_zero)
    fun _ _ _ => Int.cast_add _ _, Finsupp.mul_sum]
  exact Finsupp.sum_congr fun a _ => Int.cast_mul _ _

/-- The absolute value at one does not change under multiplication by a unit `± t^k`. -/
theorem abs_coeff_sum_single_mul [Add A] (k : A) {c : ℤ} (hc : IsUnit c)
    (D : AddMonoidAlgebra ℤ A) :
    |(single k c * D).coeff.sum fun _ x => (x : ℚ)| = |D.coeff.sum fun _ x => (x : ℚ)| := by
  rw [coeff_sum_cast_single_mul, abs_mul]
  rcases Int.isUnit_eq_one_or hc with rfl | rfl <;> simp

end AddMonoidAlgebra

namespace Casson.IsWalkerInvariant

open AddMonoidAlgebra

/-- `Γ` does not change when the Laurent polynomial is multiplied by `c t^k` with `c ≠ 0`. -/
theorem gamma_single_mul (k : ℤ) {c : ℤ} (hc : c ≠ 0) (Δ : AddMonoidAlgebra ℤ ℤ) :
    gamma (single k c * Δ) = gamma Δ := by
  have hc' : (c : ℚ) ≠ 0 := Int.cast_ne_zero.2 hc
  set S₀ := Δ.coeff.sum fun _ x => (x : ℚ)
  set S₁ := Δ.coeff.sum fun a x => (x : ℚ) * (a : ℚ)
  set S₂ := Δ.coeff.sum fun a x => (x : ℚ) * (a : ℚ) ^ 2
  have h0 : ((single k c * Δ).coeff.sum fun _ x => (x : ℚ)) = c * S₀ :=
    coeff_sum_cast_single_mul k c Δ
  have h1 : ((single k c * Δ).coeff.sum fun a x => (x : ℚ) * (a : ℚ)) =
      c * (S₁ + k * S₀) := by
    rw [coeff_sum_single_mul k c Δ (fun a x => (x : ℚ) * (a : ℚ)) (by simp)
      fun a x y => by push_cast; ring]
    simp only [S₀, S₁, Finsupp.sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => by push_cast; ring
  have h2 : ((single k c * Δ).coeff.sum fun a x => (x : ℚ) * (a : ℚ) ^ 2) =
      c * (S₂ + 2 * k * S₁ + k ^ 2 * S₀) := by
    rw [coeff_sum_single_mul k c Δ (fun a x => (x : ℚ) * (a : ℚ) ^ 2) (by simp)
      fun a x y => by push_cast; ring]
    simp only [S₀, S₁, S₂, Finsupp.sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => by push_cast; ring
  rw [gamma, gamma, h0, h1, h2, mul_div_mul_left _ _ hc', mul_div_mul_left _ _ hc']
  change _ = S₂ / S₀ - (S₁ / S₀) ^ 2
  by_cases hS : S₀ = 0
  · simp [hS]
  · field_simp
    ring

/-- `Γ` does not change under `t ↦ t⁻¹`. -/
theorem gamma_mapDomain_neg (Δ : AddMonoidAlgebra ℤ ℤ) :
    gamma (mapDomain Neg.neg Δ) = gamma Δ := by
  rw [gamma, gamma, coeff_sum_cast_mapDomain,
    coeff_sum_mapDomain _ Δ (fun (a : ℤ) (x : ℤ) => (x : ℚ) * (a : ℚ)) (by simp)
      fun a x y => by push_cast; ring,
    coeff_sum_mapDomain _ Δ (fun (a : ℤ) (x : ℤ) => (x : ℚ) * (a : ℚ) ^ 2) (by simp)
      fun a x y => by push_cast; ring]
  simp [Finsupp.sum, neg_div]

/-- `Γ` of an element of the group ring of an infinite cyclic group does not depend on the
isomorphism with `ℤ` through which it is read. -/
theorem gamma_mapDomain_eq_of_addEquiv {H : Type*} [AddCommGroup H] (ψ ψ' : H ≃+ ℤ)
    (D : AddMonoidAlgebra ℤ H) :
    gamma (mapDomain ψ D) = gamma (mapDomain ψ' D) := by
  let e : ℤ ≃+ ℤ := ψ'.symm.trans ψ
  have he : (ψ : H → ℤ) = e ∘ ψ' := funext fun x => by simp [e]
  have hn : ∀ n : ℤ, e n = n * e 1 := fun n => by
    rw [← smul_eq_mul, ← map_zsmul, smul_eq_mul, mul_one]
  have hu : IsUnit (e 1) := IsUnit.of_mul_eq_one_right (e.symm 1) <| by
    rw [← hn, AddEquiv.apply_symm_apply]
  have hD : mapDomain ψ D = mapDomain e (mapDomain ψ' D) := by
    rw [he]
    ext
    simp [mapDomain, Finsupp.mapDomain_comp]
  rw [hD]
  rcases Int.isUnit_eq_one_or hu with h1 | h1
  · have : (e : ℤ → ℤ) = id := funext fun n => by rw [hn, h1, mul_one, id]
    rw [this]
    simp [mapDomain, Finsupp.mapDomain_id]
  · have : (e : ℤ → ℤ) = Neg.neg := funext fun n => by rw [hn, h1, mul_neg, mul_one]
    rw [this, gamma_mapDomain_neg]

end Casson.IsWalkerInvariant

end
