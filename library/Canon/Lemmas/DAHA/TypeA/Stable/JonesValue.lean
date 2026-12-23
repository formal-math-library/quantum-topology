/-
The DAHA-Jones values of a torus knot in all ranks from one polynomial in q, t and a.
-/
import Canon.Lemmas.DAHA.TypeA.Stable.BoxValueLead
import Canon.Lemmas.DAHA.TypeA.Stable.IntegralData
import Canon.Lemmas.DAHA.TypeA.Stable.TorusBounds
import Canon.Lemmas.DAHA.TypeA.Stable.ValueBounds

/-!
# DAHA-Jones values of torus knots in all ranks

For every colour the values of the words of a torus knot at the Macdonald polynomials of all ranks
are monomials times the values at `a = -t^N` of one polynomial in `q`, `a` and `t`, `t⁻¹`.

## Main results

* `StatementNotions.RefinedChernSimons.exists_stable_jonesValue`: the polynomial, by its part free of
  `a` and the rest.
-/

noncomputable section

open DAHA.TypeA MvPolynomial

namespace StatementNotions.RefinedChernSimons

/-- The Macdonald polynomials of a colour exist in every rank that admits it, and the words of a
torus knot have one value at them: a monomial times `HD₀(q, t) + a t^(-e) HD₁(q, t, a)` at
`a = -t^(n+1)`. -/
theorem exists_stable_jonesValue {r v : (FractionRing (MvPolynomial (Fin 2) ℚ))ˣ}
    (hr : (r : FractionRing (MvPolynomial (Fin 2) ℚ)) = algebraMap (MvPolynomial (Fin 2) ℚ) _ (X 0))
    (hv : (v : FractionRing (MvPolynomial (Fin 2) ℚ)) = algebraMap (MvPolynomial (Fin 2) ℚ) _ (X 1))
    {m k : ℕ} (hm : 0 < m) (hk : 0 < k) (hcop : m.Coprime k) (μ : YoungDiagram) :
    let K := FractionRing (MvPolynomial (Fin 2) ℚ)
    ∃ (HD₀ : MvPolynomial (Fin 2) ℤ) (HD₁ : MvPolynomial (Fin 3) ℤ) (e : ℕ), coeff 0 HD₀ = 1 ∧
      ∀ n, μ.colLen 0 ≤ n + 1 →
        (∃! P, IsMacdonaldPolynomial (n := n) (r ^ 2) v μ P) ∧
        ∀ P, IsMacdonaldPolynomial (n := n) (r ^ 2) v μ P →
          evalRho v P ≠ 0 ∧ ∃ c d : ℤ, ∀ g : FreeGroup (Fin 2),
            (modularImage g).1 0 0 = (m : ℤ) → (modularImage g).1 1 0 = (k : ℤ) →
              evaluation n (r ^ 2) v (tauWord n r v g (ofLaurent P)) / evalRho v P =
                ((r ^ c * v ^ d : Kˣ) : K) *
                  (eval₂ (Int.castRingHom K) ![(r : K) ^ 2, (v : K) ^ 2] HD₀ +
                    -((v : K) ^ 2) ^ (n + 1) * (((v : K) ^ 2) ^ e)⁻¹ *
                      eval₂ (Int.castRingHom K)
                        ![(r : K) ^ 2, (v : K) ^ 2, -((v : K) ^ 2) ^ (n + 1)] HD₁) := by
  intro K
  have hgen := independentParameters_sq_variables hr hv
  obtain ⟨D, hJ, hval⟩ := exists_integral_macdonaldData hgen
  set w : (RatFunc ℚ)ˣ := Units.mk0 RatFunc.X RatFunc.X_ne_zero
  have hl : ∀ a b : ℤ, leftOrderHom ((r ^ a * v ^ b : Kˣ) : K) =
      HahnSeries.single a ((w : RatFunc ℚ) ^ b) := leftOrderHom_monomial hr hv
  have hR : ∀ a b : ℤ, rightOrderHom ((r ^ a * v ^ b : Kˣ) : K) =
      HahnSeries.single b ((w : RatFunc ℚ) ^ a) := rightOrderHom_monomial hr hv
  have hc : leftOrderHom (r : K) = HahnSeries.single 1 1 := by simpa using hl 1 0
  have hv₁ : leftOrderHom (v : K) = HahnSeries.single 0 (w : RatFunc ℚ) := by simpa using hl 0 1
  have hv₂ : rightOrderHom (v : K) = HahnSeries.single 1 1 := by simpa using hR 0 1
  have hc₂ : rightOrderHom (r : K) = HahnSeries.single 0 (w : RatFunc ℚ) := by simpa using hR 1 0
  have hlin : LinearIndependent ℤ fun j : ℤ => (w : RatFunc ℚ) ^ j := linearIndependent_zpow_X
  have hw : Function.Injective fun z : ℤ => w ^ z := fun a b h =>
    linearIndependent_zpow_X.injective (by simpa [w] using congrArg Units.val h)
  have hQ := valueBoundsQ_variables hr hv D hJ
    (fun ν => by rw [hval ν]; exact seriesPart_normalizedBoxValue_ne_zero hc hv₁ hw ν)
    (fun ν b hb => by rw [hval, hval]; exact seriesPart_normalizedBoxValue_scaleRows hc hv₁ hw ν hb)
  have hT := valueBoundsT_variables hr hv D hJ
  obtain ⟨J, hJs, hJD⟩ := hJ μ
  have hμ := hval μ
  obtain ⟨HD₀, HD₁, e, h1, h⟩ := D.exists_superpolynomial_of_valueBounds hgen μ hJs hJD hμ
    hlin hc hv₁ hv₂ hc₂ hQ hT hm hk hcop
  refine ⟨HD₀, HD₁, e, h1, fun n hn => ⟨⟨D.poly μ n, D.isMacdonald μ n hn,
    fun P hP => hP.unique hgen (D.isMacdonald μ n hn)⟩, fun P hP => ?_⟩⟩
  rw [hP.unique hgen (D.isMacdonald μ n hn)]
  exact h n hn

end StatementNotions.RefinedChernSimons
