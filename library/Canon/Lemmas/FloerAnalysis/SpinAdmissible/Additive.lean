/-
The pairing with the first Chern class is additive in the domain.
-/
import Canon.Lemmas.FloerAnalysis.SpinAdmissible.DegreeProduct
import Canon.Lemmas.FloerAnalysis.SpinAdmissible.DualLift

/-!
# The pairing is additive

The product of maps dual to two domains lifts on the surface like a map dual to their sum, so on
a pointed Heegaard diagram the value on the sum is the sum of the values.

## Main results

* `FloerAnalysis.SpinAdmissible.hasChernPairing_add`: the value is additive in the domain.
-/

open scoped Manifold ContDiff Real
open Set Manifold MeasureTheory

noncomputable section

namespace FloerAnalysis.SpinAdmissible

open HeegaardFloer HeegaardFloer.HasChernPairing Manifold3 SeibergWitten

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x} {o : Manifold.Orientation (𝓡 3) M}

/-- On a pointed Heegaard diagram the value on a sum of domains is the sum of the values. -/
theorem hasChernPairing_add {H₁ H₂ : Set M} {n k : ℕ} {α β : Fin (n + k - 1) → Circle → M}
    {w : Fin k → M} (hD : IsPointedHeegaardDiagram n k H₁ H₂ α β w)
    {s : Manifold.VectorFieldClass (𝓡 3) M} {φ ψ : M → ℤ} {a b c : ℤ}
    (h : HasChernPairing o H₁ H₂ α β φ s a) (h' : HasChernPairing o H₁ H₂ α β ψ s b)
    (h'' : HasChernPairing o H₁ H₂ α β (fun y => φ y + ψ y) s c) : c = a + b := by
  obtain ⟨e₀, he, u, hu, θ, ho, rfl, hus, hθ, hθ1, hd, hk⟩ := h
  obtain ⟨e', he', u', hu', θ', ho', hs', hus', hθ', hθ'1, hd', hk'⟩ := h'
  obtain ⟨e'', he'', u'', hu'', η, ho'', hs'', hus'', hη, hη1, hd'', hk''⟩ := h''
  have : LocallyConnectedSpace M :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 3)) _
  borelize M
  have e1 : IsTuraevClass.degree o he θ' u = IsTuraevClass.degree o he' θ' u' :=
    (integral_wedgeOne_halfChernForm_eq_of_homologous o he ho hθ' hθ'1 hus hu.2.1 hus' hu'.2.1
      (Quotient.exact hs'.symm)).trans
      (integral_wedgeOne_halfChernForm_eq_of_frames o he ho he' ho' hθ' hθ'1 hus' hu'.2.1)
  have e2 : IsTuraevClass.degree o he η u = IsTuraevClass.degree o he'' η u'' :=
    (integral_wedgeOne_halfChernForm_eq_of_homologous o he ho hη hη1 hus hu.2.1 hus'' hu''.2.1
      (Quotient.exact hs''.symm)).trans
      (integral_wedgeOne_halfChernForm_eq_of_frames o he ho he'' ho'' hη hη1 hus'' hu''.2.1)
  obtain ⟨f₁, f₂, hc₁, hc₂, l₁, l₂, lj⟩ := exists_surface_lifts hd
  obtain ⟨g₁, g₂, hg₁, hg₂, m₁, m₂, mj⟩ := exists_surface_lifts hd'
  obtain ⟨p₁, p₂, hp₁, hp₂, q₁, q₂, qj⟩ := exists_surface_lifts hd''
  have hm : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ fun x => θ x * θ' x :=
    (contDiff_mul (𝕜 := ℝ) (𝔸 := ℂ)).comp_contMDiff (hθ.prodMk_space hθ')
  have hm1 : ∀ x, ‖θ x * θ' x‖ = 1 := fun x => by rw [norm_mul, hθ1, hθ'1, one_mul]
  obtain ⟨f, hf, hfθ⟩ := exists_lift_of_surface_lifts hD hη.continuous hm.continuous hη1 hm1
    (d₁ := fun x => p₁ x - (f₁ x + g₁ x)) (d₂ := fun x => p₂ x - (f₂ x + g₂ x))
    (hp₁.sub (hc₁.add hg₁)) (hp₂.sub (hc₂.add hg₂))
    (fun x hx => by
      have := qj x hx
      push_cast at this
      linarith [lj x hx, mj x hx])
    (fun x hx => by
      rw [q₁ x hx, l₁ x hx, m₁ x hx, mul_sub, mul_add, Circle.exp_sub, Circle.exp_add,
        Circle.coe_div, Circle.coe_mul])
    (fun x hx => by
      rw [q₂ x hx, l₂ x hx, m₂ x hx, mul_sub, mul_add, Circle.exp_sub, Circle.exp_add,
        Circle.coe_div, Circle.coe_mul])
  have e3 := degree_eq_of_lift o he ho hη hm hm1 hf hfθ hus hu.2.1
  have : (c : ℝ) = ((a + b : ℤ) : ℝ) := by
    rw [hk'', ← e2, e3, degree_mul he ho hθ hθ' hθ1 hθ'1 hus hu.2.1, Int.cast_add, hk, hk', ← e1]
    ring
  exact_mod_cast this

end FloerAnalysis.SpinAdmissible
