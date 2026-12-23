import Canon.Lemmas.BMW.MarkovModel.Recursion
import Canon.Lemmas.BMW.MarkovModel.Spectral

/-!
# The generating function along one step of a walk

If the expectation of the resolvent of `L m` acts on `S` by the generating function of a vertex
`a`, and `T` lies under `S` with `L m` acting on it by the eigenvalue of a step from `a` to `b`,
then the expectation of the resolvent of `L (m + 1)` acts on `T` by the generating function of
`b`.
-/

open Filter

namespace BMW

namespace MarkovModel

variable {r q : ℂˣ} {B : Type*} [Ring B] [Algebra ℂ B]
  (M : MarkovModel r q B) {Γ : WalkGraph r q}

/-- The generating function is handed on along a step. -/
theorem cond_gen_step (hx : loop r q ≠ 0) (hη : eta q ≠ 0) {m : ℕ} {S T : B} {a b : Γ.V}
    (hb : b ∈ Γ.nbr a) (hST : S * T = T) (hLT : (M.L m : B) * T = Γ.val a b • T)
    (hS : ∀ᶠ u : ℂ in cofinite, ∀ R ∈ M.level (m + 1), R * (u • 1 - (M.L m : B)) = 1 →
      (u • 1 - (M.L m : B)) * R = 1 → M.cond m R * S = Γ.gen a u • S) :
    ∀ᶠ u : ℂ in cofinite, ∀ R' ∈ M.level (m + 1 + 1),
      R' * (u • 1 - (M.L (m + 1) : B)) = 1 → (u • 1 - (M.L (m + 1) : B)) * R' = 1 →
        M.cond (m + 1) R' * T = Γ.gen b u • T := by
  set v := Γ.val a b with hv
  have hv0 : v ≠ 0 := Γ.val_ne_zero hb
  have hne : ∀ z : ℂ, ∀ᶠ u : ℂ in cofinite, u - z ≠ 0 := fun z =>
    (Set.finite_singleton z).eventually_cofinite_notMem.mono fun u hu h => hu (sub_eq_zero.mp h)
  have hsq : ∀ᶠ u : ℂ in cofinite, u ^ 2 - ((r : ℂ) ^ 2)⁻¹ ≠ 0 := by
    filter_upwards [hne (r : ℂ)⁻¹, hne (-(r : ℂ)⁻¹)] with u h1 h2
    rw [← inv_pow, sq_sub_sq]
    exact mul_ne_zero (by rwa [sub_neg_eq_add] at h2) h1
  have hres := eventually_exists_resolvent (M.finite (m + 1)) (M.L_mem m).1
  have hresw := eventually_exists_resolvent (M.finite (m + 1))
    (Subalgebra.smul_mem (M.level (m + 1)) (M.L_mem m).2 ((r : ℂ) ^ 2)⁻¹)
  filter_upwards [hS, Γ.gen_recursion hb, hres, hresw, hne 0, hne v, hne ((r : ℂ) ^ 2 * v)⁻¹,
    hne ((q : ℂ) ^ 2 * v), hne (((q : ℂ) ^ 2)⁻¹ * v), hsq]
    with u hu hrec ⟨R, hRm, hR, hR₂⟩ ⟨W, hWm, hW, hW₂⟩ h0 h1 h2 h3 h4 h5 R' _ hR' hR'₂
  have hp : M.cond m R * T = Γ.gen a u • T := by
    rw [← hST, ← mul_assoc, hu R hRm hR hR₂, smul_mul_assoc]
  rw [M.cond_resolvent_mul hx hη m hRm hWm hR hR₂ hR' hR'₂ hW hW₂ hLT hv0 hp
    (by rwa [sub_zero] at h0) h1 h2 h3 h4 h5, ← hrec, add_sub_cancel_right]

end MarkovModel

end BMW
