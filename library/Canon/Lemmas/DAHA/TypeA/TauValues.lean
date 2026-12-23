/-
Values of τ₋ and of the trefoil at the colour of one box.
-/
import Canon.Lemmas.DAHA.TypeA.ColumnTrefoil
import Canon.Lemmas.DAHA.TypeA.WeightWord

/-!
# Values at `P_(ω_1)` on the weight lattice

With `q = u^(2N)` and `t = v²` the unknot word `τ₋` has the value
`q^(-n/(2N)) t^(-n/2) = q^(-(ω_1, ω_1)/2) t^(-(ω_1, ρ))` and the trefoil has
`u^(-6n) v^(-4n) (1 + q t - q t^N)`, the value of `1 + q t + q a` at `a = -t^N`, for every rank.

## Main results

* `DAHA.TypeA.weightQuotient_unknot_box`, `DAHA.TypeA.weightQuotient_trefoil_box`: the values.
* `DAHA.TypeA.reverseHom_tauMinus`, `DAHA.TypeA.reverseHom_tauPlus`: the anti-involution exchanges
  `τ₊` and `τ₋`.
-/

noncomputable section

namespace DAHA.TypeA

variable {K : Type*} [Field K] {n : ℕ} {r u v : Kˣ}

/-- The anti-involution carries `τ₋` to `τ₊`. -/
theorem reverseHom_tauMinus (a : ScaledAlgebra n (r ^ 2) 1 v) :
    (reverseHom (tauMinus r a)).unop = tauPlus r (reverseHom a).unop := by
  have h := reverseHom_scalarTauWord (c := r) (FreeGroup.of 1) a
  rwa [show swapLetters (FreeGroup.of 1) = FreeGroup.of 0 by simp [swapLetters]] at h

/-- The anti-involution carries `τ₊` to `τ₋`. -/
theorem reverseHom_tauPlus (a : ScaledAlgebra n (r ^ 2) 1 v) :
    (reverseHom (tauPlus r a)).unop = tauMinus r (reverseHom a).unop := by
  have h := reverseHom_scalarTauWord (c := r) (FreeGroup.of 0) a
  rwa [show swapLetters (FreeGroup.of 0) = FreeGroup.of 1 by simp [swapLetters]] at h

variable (hv : (v : K) ^ 2 ≠ 1) {μ : YoungDiagram} (hcol : μ.colLen 0 = 1)
  (h0 : μ.rowLen 0 = 1) (hpos : ∀ j, 0 < j → μ.rowLen j = 0) {P : Laurent K n}
include hv hcol h0 hpos

/-- The value of the unknot word `τ₋` at the Macdonald polynomial of one box. -/
theorem weightQuotient_unknot_box
    (hP : IsMacdonaldPolynomial (u ^ (2 * (n + 1))) v μ P) (hs : evalRho v P ≠ 0) :
    weightEvaluation n u v (weightTauWord n u v (FreeGroup.of 1) (toWeight n u v (scaledOfLaurent P))) /
        evalRho v P =
      ((u ^ (-(n : ℤ)) * v ^ (-(n : ℤ)) : Kˣ) : K) := by
  obtain rfl := (isMacdonaldPolynomial_box_iff _ v μ hcol h0 hpos P).1 hP
  rw [weightQuotient_variableSum hv hs]
  have h := scalarTauWord_letterProd (n := n) (q := u ^ (2 * (n + 1))) (e := u ^ 2) (v := v)
    (c := u ^ n) [true]
  rw [show ((xUnit : (ScaledAlgebra n (u ^ (2 * (n + 1))) (u ^ 2) v)ˣ) :
      ScaledAlgebra n (u ^ (2 * (n + 1))) (u ^ 2) v) =
    letterProd ((xUnit : (ScaledAlgebra n (u ^ (2 * (n + 1))) (u ^ 2) v)ˣ) :
        ScaledAlgebra n (u ^ (2 * (n + 1))) (u ^ 2) v)
      ((y 0 : (ScaledAlgebra n (u ^ (2 * (n + 1))) (u ^ 2) v)ˣ) :
        ScaledAlgebra n (u ^ (2 * (n + 1))) (u ^ 2) v) [true] by simp [letterProd], h.2, map_smul,
    show minusLetters [true] = [false] ++ [true] from rfl, evaluation_letterProd,
    show stableWord [false] = 1 by
      rw [stableWord, stableRun, stableRun, stableY_one, map_one]]
  simp [pairCount]
  field_simp
  rw [show ((n : ℤ) * 2) = ((n * 2 : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
  ring

/-- The value of the trefoil word at the Macdonald polynomial of one box. -/
theorem weightQuotient_trefoil_box
    (hP : IsMacdonaldPolynomial (u ^ (2 * (n + 1))) v μ P) (hs : evalRho v P ≠ 0) :
    weightEvaluation n u v (weightTauWord n u v trefoilWord (toWeight n u v (scaledOfLaurent P))) /
        evalRho v P =
      ((u ^ (-(6 * n : ℤ)) * v ^ (-(4 * n : ℤ)) : Kˣ) : K) *
        (1 + ((u ^ (2 * (n + 1)) : Kˣ) : K) * (v : K) ^ 2 -
          ((u ^ (2 * (n + 1)) : Kˣ) : K) * ((v : K) ^ 2) ^ (n + 1)) := by
  obtain rfl := (isMacdonaldPolynomial_box_iff _ v μ hcol h0 hpos P).1 hP
  rw [weightQuotient_variableSum hv hs, evaluation_trefoil_xUnit, ← mul_assoc, ← Units.val_mul]
  congr 2
  rw [show u ^ 2 * (u ^ (2 * (n + 1)))⁻¹ = u ^ (-(2 * n : ℤ)) by
      rw [← zpow_natCast u 2, ← zpow_natCast u (2 * (n + 1)), ← zpow_neg, ← zpow_add]
      congr 1; push_cast; ring,
    ← zpow_natCast v n, ← zpow_natCast (u ^ (-(2 * n : ℤ))) 3, ← zpow_mul,
    mul_left_comm, ← zpow_add]
  congr 2 <;> push_cast <;> ring

end DAHA.TypeA
