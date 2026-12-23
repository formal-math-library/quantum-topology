/-
Conditional expectations as positive linear maps between von Neumann algebras.
-/
import Canon.Subfactor.ConditionalExpectation
import Mathlib.Algebra.Order.Module.PositiveLinearMap

/-!
# Conditional expectations as positive linear maps

Chen, *Standard λ-lattices, rigid C* tensor categories, and (bi)modules*, Definition 1.1.1, defines
a conditional expectation of a von Neumann algebra `M` onto a subalgebra `N` as a positive linear
map `M → N`; `Subfactor.IsExpectation` asks for the same conditions of a map of the bounded
operators, of which only the values on `M` count.

## Main statements

* `Checks.ConditionalExpectation.isExpectation_iff_exists_positiveLinearMap`: the two forms agree.
-/

namespace Checks.ConditionalExpectation

open Subfactor

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H} {E : (H →L[ℂ] H) → (H →L[ℂ] H)}

/-- A map of the bounded operators is a conditional expectation of `M` onto `N` exactly when it
restricts to a positive linear map from `M` to `N` that fixes `N` and is a map of
`N`-`N`-bimodules. -/
theorem isExpectation_iff_exists_positiveLinearMap (h : N ≤ M) :
    IsExpectation N M E ↔ ∃ F : M.toStarSubalgebra →ₚ[ℂ] N.toStarSubalgebra,
      (∀ x, (F x : H →L[ℂ] H) = E x) ∧ (∀ a, F (StarSubalgebra.inclusion h a) = a) ∧
        ∀ a b x, F (StarSubalgebra.inclusion h a * x * StarSubalgebra.inclusion h b) =
          a * F x * b := by
  constructor
  · rintro ⟨-, hmem, hadd, hsmul, hpos, hmul, hfix⟩
    refine ⟨⟨⟨⟨fun x ↦ ⟨E x, hmem x x.2⟩, fun x y ↦ Subtype.ext (hadd x x.2 y y.2)⟩,
      fun c x ↦ Subtype.ext (hsmul c x x.2)⟩, fun x y hxy ↦ ?_⟩, fun _ ↦ rfl,
      fun a ↦ Subtype.ext (hfix a a.2), fun a b x ↦ Subtype.ext (hmul a a.2 x x.2 b b.2)⟩
    change E x ≤ E y
    have h1 := hpos (y - x) (sub_mem y.2 x.2) (sub_nonneg.2 hxy)
    have h2 := hadd (y - x) (sub_mem y.2 x.2) x x.2
    rw [sub_add_cancel] at h2
    rw [h2]
    exact le_add_of_nonneg_left h1
  · rintro ⟨F, hF, hfix, hmul⟩
    refine ⟨h, fun x hx ↦ hF ⟨x, hx⟩ ▸ (F ⟨x, hx⟩).2, fun x hx y hy ↦ ?_, fun c x hx ↦ ?_,
      fun x hx h0 ↦ ?_, fun a ha x hx b hb ↦ ?_, fun a ha ↦ ?_⟩
    · simpa [hF] using congrArg Subtype.val (map_add F ⟨x, hx⟩ ⟨y, hy⟩)
    · exact (hF (c • ⟨x, hx⟩)).symm.trans
        ((congrArg Subtype.val (map_smul F c ⟨x, hx⟩)).trans (congrArg (c • ·) (hF ⟨x, hx⟩)))
    · have h1 : (0 : H →L[ℂ] H) ≤ F ⟨x, hx⟩ := F.map_nonneg (x := ⟨x, hx⟩) h0
      exact h1.trans_eq (hF ⟨x, hx⟩)
    · simpa [hF] using congrArg Subtype.val (hmul ⟨a, ha⟩ ⟨b, hb⟩ ⟨x, hx⟩)
    · simpa [hF] using congrArg Subtype.val (hfix ⟨a, ha⟩)

end Checks.ConditionalExpectation
