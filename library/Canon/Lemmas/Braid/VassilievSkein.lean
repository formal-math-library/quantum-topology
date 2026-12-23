/-
Vassiliev invariants of braids and the skein relation.
-/
import Canon.Lemmas.Braid.VassilievExamples

/-!
# Vassiliev invariants of braids by the skein relation

## Main results

* `Braid.isVassilievOn_iff_exists_skein`: the order of an invariant by its extension to singular
  braids.
-/

namespace Braid

open BraidGroup SingularBraidMonoid

variable {n : ℕ} {A : Type*} [AddCommGroup A]

/-- **An invariant of braids is of order at most `k` exactly if it extends to singular braids by the
Vassiliev skein relation and the extension vanishes on those with more than `k` double points.** -/
theorem isVassilievOn_iff_exists_skein {s : Equiv.Perm (Fin n)} {k : ℕ} {v : BraidGroup n → A} :
    IsVassilievOn s k v ↔ ∃ w : SingularBraidMonoid n → A, (∀ b, w (ofBraid n b) = v b) ∧
      (∀ x y i, w (x * τ i * y) = w (x * ofBraid n (σ i) * y) - w (x * ofBraid n (σ i)⁻¹ * y)) ∧
      ∀ x, SingularBraidMonoid.toPerm n x = s → k < x.doublePoints → w x = 0 := by
  refine ⟨fun h => ⟨skeinExtension v, skeinExtension_ofBraid v, skeinExtension_mul_τ_mul v, h⟩,
    fun ⟨w, h₁, h₂, h⟩ x hx hk => ?_⟩
  rw [← skeinExtension_unique v w h₁ h₂ x]
  exact h x hx hk

end Braid
