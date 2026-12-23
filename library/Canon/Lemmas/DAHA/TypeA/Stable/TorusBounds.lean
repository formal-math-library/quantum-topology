/-
The superpolynomial from the bounds of the values of the Macdonald polynomials.
-/
import Canon.Lemmas.DAHA.TypeA.Stable.InvariantQ
import Canon.Lemmas.DAHA.TypeA.Stable.InvariantQLead
import Canon.Lemmas.DAHA.TypeA.Stable.InvariantT
import Canon.Lemmas.DAHA.TypeA.Stable.Superpolynomial

/-!
# The superpolynomial from the bounds of the values

The bounds of the values start the three inductions over the first columns of the torus words.

## Main results

* `DAHA.TypeA.MacdonaldData.exists_superpolynomial_of_valueBounds`: the superpolynomial.
-/

noncomputable section

open YoungDiagram

namespace DAHA.TypeA.MacdonaldData

variable {K F : Type*} [Field K] [Field F] {c v : Kˣ} (D : MacdonaldData c v)
  {φ ψ : K →+* LaurentSeries F} {w : Fˣ}

/-- The bounds of the values give the superpolynomial of every torus knot. -/
theorem exists_superpolynomial_of_valueBounds (hgen : IndependentParameters (c ^ 2) v)
    (lam : YoungDiagram) {J : Family K}
    (hJ : IsStable (Subring.closure {(((c ^ 2)⁻¹ : Kˣ) : K), (v : K) ^ 2}) v (lam.colLen 0) 0 J)
    (hJD : ∀ n, lam.colLen 0 ≤ n + 1 → boxNorm (c ^ 2) v lam • D.poly lam n = J n)
    (hvalue : D.value ⊥ lam =
      Polynomial.C (boxNorm (c ^ 2) v lam)⁻¹ * boxValue (c ^ 2) v lam)
    (hw : LinearIndependent ℤ fun j : ℤ => (w : F) ^ j)
    (hc : φ (c : K) = HahnSeries.single 1 1) (hv : φ (v : K) = HahnSeries.single 0 (w : F))
    (hv' : ψ (v : K) = HahnSeries.single 1 1) (hc' : ψ (c : K) = HahnSeries.single 0 (w : F))
    (hQ : D.ValueBoundsQ φ w) (hT : D.ValueBoundsT ψ w) {m k : ℕ} (hm : 0 < m) (hk : 0 < k)
    (hcop : m.Coprime k) :
    ∃ (HD₀ : MvPolynomial (Fin 2) ℤ) (HD₁ : MvPolynomial (Fin 3) ℤ) (e : ℕ),
      MvPolynomial.coeff 0 HD₀ = 1 ∧ ∀ n, lam.colLen 0 ≤ n + 1 →
        evalRho v (D.poly lam n) ≠ 0 ∧ ∃ a b : ℤ, ∀ g : FreeGroup (Fin 2),
          (modularImage g).1 0 0 = (m : ℤ) → (modularImage g).1 1 0 = (k : ℤ) →
            (evaluation n (c ^ 2) v (tauWord n c v g (ofLaurent (D.poly lam n))) /
        evalRho v (D.poly lam n)) = ((c ^ a * v ^ b : Kˣ) : K) *
              (MvPolynomial.eval₂ (Int.castRingHom K) ![(c : K) ^ 2, (v : K) ^ 2] HD₀ +
                -((v : K) ^ 2) ^ (n + 1) * (((v : K) ^ 2) ^ e)⁻¹ *
                  MvPolynomial.eval₂ (Int.castRingHom K)
                    ![(c : K) ^ 2, (v : K) ^ 2, -((v : K) ^ 2) ^ (n + 1)] HD₁) := by
  have hex : ∀ m k, 0 < m → m.Coprime k → ∀ ν, ∃ θ, D.IsTorusExpansion lam m k ν θ :=
    fun m k hm hcop ν => D.exists_torusExpansion lam hm hcop ν
  have hqb : ∀ {m k : ℕ}, 0 < m → m.Coprime k → D.QBound φ lam m k := fun hm hcop =>
    D.qBound hgen lam hex φ (D.qBound_base hgen hQ)
      (fun _ _ _ _ _ hq hθ μ i => D.qBound_twist hgen hc hv hQ hq hθ μ i) hm hcop
  have hql : D.QLead φ w lam m k := by
    refine D.qLead hgen lam hex φ w (D.qLead_base hQ fun ν θ hθ μ => ?_)
      (fun m k a b θ hm hcop hl hθ => D.qLead_twist hc hv hQ hm b hθ
        (D.rowsLE_of_qBound hgen hQ (hqb hm hcop) hθ)
        (D.coeff_of_qBound hgen hQ (hqb hm hcop) hθ) hl) hm hcop
    obtain ⟨θ₁, hθ₁, h₁⟩ := D.exists_torusExpansion_base hgen lam ν
    rw [D.torusPairing_congr hgen Nat.one_pos (Nat.coprime_one_left 0) hθ hθ₁, h₁]
  have hw' : Function.Injective fun z : ℤ => w ^ z := fun a b h =>
    hw.injective (by
      simp only at h ⊢
      rw [← Units.val_zpow_eq_zpow_val, ← Units.val_zpow_eq_zpow_val, h])
  have htb : D.TBound ψ lam m k :=
    D.tBound hgen lam hex ψ (D.tBound_base hgen hT)
      (fun _ _ _ _ hm hcop hb hθ μ => D.tBound_twist hv' hc' hT hw' hb hθ
        (D.rowsLE_of_qBound hgen hQ (hqb hm hcop) hθ) μ) hm hcop
  exact D.exists_superpolynomial hgen lam hJ hJD hvalue hw hc hv hv' hc' hQ hT hm hk hcop
    (hqb hm hcop) hql htb

end DAHA.TypeA.MacdonaldData
