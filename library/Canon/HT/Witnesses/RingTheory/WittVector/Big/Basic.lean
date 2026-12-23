import Canon.RingTheory.WittVector.Big.Basic
import Canon.RingTheory.WittVector.Big.Basic.Sanity

noncomputable section

namespace HT.Witnesses.RingTheory.WittVector.Big.Basic

/-- The element `2 = 1 + 1` of the ring `W(ℤ)` of big Witt vectors of `ℤ`, the sum taken with the
Witt addition polynomials `L_n` (Hazewinkel, Formal Groups and Applications, §17.1,
Construction (17.1.13)). -/
def bigWittTwo : BigWittVector ℤ := 1 + 1

/-- The second coordinate of `2 ∈ W(ℤ)` is `L_2(1, 0; 1, 0) = −1`: `2` is not the coordinatewise
sum `(2, 0, …)`. -/
theorem bigWittTwo_coeff_two : bigWittTwo.coeff 2 = -1 :=
  BigWittVector.one_add_one_coeff_two

/-- The element `(1, 0, …) + (1, 0, …)` of the Witt vector group `W_F(ℤ)` of the multiplicative
formal group law `G_m(X, Y) = X + Y − XY` over `ℤ` (logarithm `logGm`), the sum taken with `Σ_F`
(Hazewinkel, Formal Groups and Applications, (25.1.10), (25.1.14)). -/
def gmWittTwo : GenWittVector (logGm.wittFormalGroup (RingHom.id ℤ)) ℤ :=
  ⟨fun n ↦ if n = 1 then 1 else 0⟩ + ⟨fun n ↦ if n = 1 then 1 else 0⟩

/-- The second coordinate of `(1, 0, …) + (1, 0, …)` in `W_{G_m}(ℤ)` is `−1`, as in `W(ℤ)`. -/
theorem gmWittTwo_coeff_two : gmWittTwo.coeff 2 = -1 :=
  wittVectorFunctor_logGm_coeff_two

end HT.Witnesses.RingTheory.WittVector.Big.Basic

