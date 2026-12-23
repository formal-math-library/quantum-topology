/-
The class and the degree of a lens space surgery on a knot.
-/
import Canon.Knot.DoublyPrimitive.Proofs.GridHomologyReduction
import Canon.Lemmas.FloerLinks.Greene.ClassOfTorsion
import Canon.Lemmas.FloerLinks.Greene.Gamma.Proofs.WalkerConstant
import Canon.Lemmas.FloerLinks.Staircase.Proofs.LensSurgery

/-!
# The class and the degree of a lens space surgery

Let the `n`-surgery on a knot be the oriented `L(n, q)` and let its normalised Alexander
polynomial have the torsion `ε t ^ j (t - 1) ^ 2 / ((t ^ a - 1) (t ^ (q a) - 1))` at the `n`-th
roots of unity, `q a ^ 2 ≡ -1`.  The staircase gives the shape of the polynomial and Walker's
formula its `Γ`, so `a` is on the Berge list up to sign and inversion and the degree is at most
`n / 2`.

## Main results

* `FloerLinks.Greene.exists_shape_of_surgery`: the shape of the polynomial.
* `FloerLinks.Greene.exists_isBergeParameter_of_surgery`: the class and the degree.
-/

open Metric LaurentPolynomial
open scoped Manifold ContDiff LaurentPolynomial

noncomputable section

namespace FloerLinks.Greene

open _root_.Greene FloerAnalysis.Surgery

-- the statements were elaborated without these instances of `Geometry.Manifold.VectorField`
attribute [local instance 50] instIsManifoldOfNatWithTopENatOfMinSmoothness
  instIsManifoldOfNatWithTopENatOfMinSmoothness_1 instIsManifoldMinSmoothnessOfNatWithTopENat
  instIsManifoldMinSmoothnessOfNatWithTopENat_1

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube K}
  {n : ℕ} {q : ℤ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {oM : Manifold.Orientation (𝓡 3) M}
  {L : Type} [TopologicalSpace L] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) L]
  [IsManifold (𝓡 3) ∞ L] {oL : Manifold.Orientation (𝓡 3) L} {Δ : ℤ[T;T⁻¹]} {a : ℤ}

/-- The normalised Alexander polynomial of a knot with a lens space surgery of positive slope has
staircase shape. -/
theorem exists_shape_of_surgery (hT : T.IsZeroFramed) (hn : 2 ≤ n) (hq : IsCoprime (n : ℤ) q)
    (hM : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T ![(n : ℤ)] ![1] oM)
    (hL : Manifold3.IsOrientedLensSpace n q oL) (h : M ≃ₜ L)
    (hΔ : Alexander.IsNormalizedAlexanderPolynomial ↥K.complement Δ) :
    ∃ g : ℕ, IsGreatest {x : ℤ | Δ.coeff x ≠ 0} g ∧ Δ.coeff g = 1 ∧
      (∀ x, Δ.coeff x = 0 ∨ Δ.coeff x = 1 ∨ Δ.coeff x = -1) ∧
      ∀ a b : ℤ, a < b → Δ.coeff a ≠ 0 → Δ.coeff b ≠ 0 →
        (∀ c : ℤ, a < c → c < b → Δ.coeff c = 0) → Δ.coeff a * Δ.coeff b < 0 := by
  obtain ⟨e⟩ := Knot.nonempty_homeomorph_lensSpace_of_isOrientedLensSpace hL
  obtain ⟨G, _, C, hC⟩ := FloerLinks.Staircase.exists_isStaircaseOf_of_lensSurgery hT
    (n := (n : ℤ)) (by omega) hM (p := n) (by omega) hq (h.trans e)
  obtain ⟨hval, halt, g, hg, htop⟩ := hC.alexander_shape hΔ
  have hneg : Δ.coeff (-g) ≠ 0 := by rw [coeff_neg_of_invert_eq hΔ.2.1, htop]; exact one_ne_zero
  have hg0 : 0 ≤ g := by have := hg.2 hneg; omega
  lift g to ℕ using hg0
  refine ⟨g, hg, htop, fun x => ?_, halt⟩
  have := hval x
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this
  omega

/-- **The class and the degree of a lens space surgery.** -/
theorem exists_isBergeParameter_of_surgery (hT : T.IsZeroFramed) (hn : 2 ≤ n)
    (hM : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T ![(n : ℤ)] ![1] oM)
    (hL : Manifold3.IsOrientedLensSpace n q oL) {h : M ≃ₜ L} (hh : oM.HomeomorphPreserves oL h)
    (hΔ : Alexander.IsNormalizedAlexanderPolynomial ↥K.complement Δ)
    (ha : (n : ℤ) ∣ q * a ^ 2 + 1)
    (hA : ∃ (ε : ℤˣ) (j : ℤ), ∀ t : ℂˣ, t ^ n = 1 → eval₂ (Int.castRingHom ℂ) t Δ *
      ((t : ℂ) ^ a - 1) * ((t : ℂ) ^ (q * a) - 1) =
        ((ε : ℤ) : ℂ) * (t : ℂ) ^ j * ((t : ℂ) - 1) ^ 2) :
    (∃ k : ℤ, IsBergeParameter n k ∧
      ((n : ℤ) ∣ k - a ∨ (n : ℤ) ∣ k + a ∨ (n : ℤ) ∣ k * a - 1 ∨ (n : ℤ) ∣ k * a + 1)) ∧
      ∀ i, Δ.coeff i ≠ 0 → 2 * |i| ≤ (n : ℤ) := by
  have hq : IsCoprime (n : ℤ) q := by
    obtain ⟨v, hv⟩ := ha
    exact ⟨v, -(a ^ 2), by linear_combination -hv⟩
  obtain ⟨g, hg, htop, hval, halt⟩ := exists_shape_of_surgery hT hn hq hM hL h hΔ
  obtain ⟨ε, j, hA⟩ := hA
  exact exists_isBergeParameter_and_degree_le hn hq ha (coeff_neg_of_invert_eq hΔ.2.1)
    (sum_coeff_eq_one_of_eval₂ hΔ.2.2) hg htop hval halt hA
    (gamma_eq_of_lensSpace_surgery hT (by omega) hM hL hh hΔ.1)

end FloerLinks.Greene

end
