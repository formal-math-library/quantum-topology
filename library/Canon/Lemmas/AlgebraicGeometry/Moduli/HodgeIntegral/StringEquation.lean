/-
The string and dilaton equations of Hodge integrals.
-/
import Canon.Lemmas.AlgebraicGeometry.Moduli.HodgeIntegral.StringDilaton
import Canon.Lemmas.TopologicalRecursion.Local.KontsevichWitten.PsiIntegral

/-!
# The string and dilaton equations of Hodge integrals

The intersection numbers of the cotangent classes have both equations, so by Mumford's recursion
the integrals with Chern characters or Chern classes of the Hodge bundle have them.

## Main results

* `GromovWitten.hodgeCharNumber_zero_cons`, `GromovWitten.hodgeCharNumber_one_cons`.
* `GromovWitten.hodgeNumber_zero_cons`, `GromovWitten.hodgeNumber_one_cons`.
-/

noncomputable section

namespace GromovWitten

/-- The string equation of the intersection numbers in the form that Mumford's recursion carries. -/
theorem psiNumber_zero_cons (g : ℕ) (d : Multiset ℕ) :
    psiNumber g (0 ::ₘ d) = loweredSum (psiNumber g) d + stringDefect g 0 d := by
  rw [TopologicalRecursion.Local.psiNumber_string, loweredSum, stringDefect]
  simp

/-- The dilaton equation of the intersection numbers in that form. -/
theorem psiNumber_one_cons (g : ℕ) (d : Multiset ℕ) :
    psiNumber g (1 ::ₘ d) =
      (2 * g - 2 + (Multiset.card d : ℚ)) * psiNumber g d + dilatonDefect g 0 d := by
  rw [TopologicalRecursion.Local.psiNumber_dilaton, dilatonDefect]
  simp

/-- **The string equation** of the integrals of Chern characters. -/
theorem hodgeCharNumber_zero_cons (g : ℕ) (c d : Multiset ℕ) :
    hodgeCharNumber g c (0 ::ₘ d) =
      loweredSum (hodgeCharNumber g c) d + stringDefect g c d :=
  hodgeCharNumber_zero_cons_of_psi psiNumber_zero_cons g c d

/-- **The dilaton equation** of the integrals of Chern characters. -/
theorem hodgeCharNumber_one_cons (g : ℕ) (c d : Multiset ℕ) :
    hodgeCharNumber g c (1 ::ₘ d) =
      (2 * g - 2 + (Multiset.card d : ℚ)) * hodgeCharNumber g c d + dilatonDefect g c d :=
  hodgeCharNumber_one_cons_of_psi psiNumber_one_cons g c d

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- **The string equation of Hodge integrals** over a stable space. -/
theorem hodgeNumber_zero_cons (g : ℕ) (d : Multiset ℕ) (hs : 2 < 2 * g + d.card)
    (P : MvPolynomial ℕ R) :
    hodgeNumber g (0 ::ₘ d) P =
      (d.map fun k => if k = 0 then 0 else hodgeNumber g ((k - 1) ::ₘ d.erase k) P).sum :=
  hodgeNumber_zero_cons_of_psi psiNumber_zero_cons g d hs P

/-- **The dilaton equation of Hodge integrals** off the exceptional case. -/
theorem hodgeNumber_one_cons (g : ℕ) (d : Multiset ℕ) (he : ¬(g = 1 ∧ d = 0))
    (P : MvPolynomial ℕ R) :
    hodgeNumber g (1 ::ₘ d) P =
      (2 * g - 2 + (Multiset.card d : R)) * hodgeNumber g d P :=
  hodgeNumber_one_cons_of_psi psiNumber_one_cons g d he P

end GromovWitten
