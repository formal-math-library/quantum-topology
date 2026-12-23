/-
The proof of the criterion for quasi-ribbon elements of the Drinfeld double.
-/
import Canon.Hopf.Modulus.Proofs
import Canon.Lemmas.FurtherTheorems.DrinfeldDouble.QuasiRibbon
import Canon.FurtherTheorems.QuasiRibbon.Statements

/-!
# Quasi-ribbon elements of the Drinfeld double: proof

Main result: `FurtherTheorems.exists_isQuasiRibbon_iff_proved`.
-/

universe u v

open Hopf Hopf.DrinfeldDouble

namespace FurtherTheorems

/-- Kauffman and Radford's criterion for quasi-ribbon elements of the Drinfeld double.

Route: The page quotes the theorem from Kauffman and Radford and gives no proof. Theirs is followed.
The distinguished elements exist and are unique: `Hopf.exists_radford_antipode_iterate_four_proved`.
For a quasi-ribbon element `v` the element `u v⁻¹` is group-like with square `u S(u)⁻¹`, and every
such square root gives a quasi-ribbon element
(`FurtherTheorems.DrinfeldDouble.exists_quasiRibbon_iff_exists_isGroupLikeElem`). In the double
`u S(u)⁻¹ = α g`, and the group-like elements are the products `β l`
(`FurtherTheorems.DrinfeldDouble.exists_quasiRibbon_iff_exists_sqrt`). -/
theorem exists_isQuasiRibbon_iff_proved (k : Type u) (H : Type v) [Field k] [Ring H]
    [HopfAlgebra k H] [FiniteDimensional k H] :
    (∃! α : H →ₐ[k] k, IsDistinguishedCharacter k α) ∧
      (∃! g : H, IsRightDistinguishedGroupLike k g) ∧
      ∀ (α : H →ₐ[k] k) (g : H), IsDistinguishedCharacter k α → IsRightDistinguishedGroupLike k g →
        ((∃ v : DrinfeldDouble k H, IsQuasiRibbon k (DrinfeldDouble.rMatrix k H) v) ↔
          ∃ (l : H) (β : Dual k H), IsGroupLikeElem k l ∧ IsGroupLikeElem k β ∧ l * l = g ∧
            ∀ h : H, (β * β) h = α h) := by
  obtain ⟨α₀, g₀, -, hα₀, hα₀', hg₀, hg₀', -⟩ :=
    exists_radford_antipode_iterate_four_proved (k := k) (H := H)
  refine ⟨⟨α₀, hα₀, hα₀'⟩, ⟨g₀, hg₀, hg₀'⟩, fun α g hα hg => ?_⟩
  have hR := isUniversalRMatrix_rMatrix k H
  rw [← DrinfeldDouble.exists_quasiRibbon_iff_exists_sqrt hα hg]
  constructor
  · rintro ⟨v, hv⟩
    exact ⟨v, hv.sq, hv.antipode_eq, hv.counit_eq, by rw [← hR.comm_mul_mul_comul, hv.mul_comul_eq]⟩
  · rintro ⟨v, h1, h2, h3, h4⟩
    exact ⟨v, { toIsUniversalRMatrix := hR
                isUnit_quasiRibbon := DrinfeldDouble.isUnit_of_mul_self_eq hR h1
                sq := h1
                antipode_eq := h2
                counit_eq := h3
                mul_comul_eq := by rw [hR.comm_mul_mul_comul, h4] }⟩

end FurtherTheorems
