/-
The mirror automorphism of the braid group.
-/
import Canon.Braid.Pure

/-!
# The mirror image of braids

The assignment `σ_i ↦ σ_i⁻¹` extends to an involutive automorphism of the braid group, the
mirror image.

## Main results

* `Braid.BraidGroup.mirror`: the automorphism `σ_i ↦ σ_i⁻¹` as a homomorphism.
* `Braid.BraidGroup.mirror_mirror`: it is an involution.
-/

namespace Braid

namespace BraidGroup

variable {n : ℕ}

/-- The mirror image of braids: the homomorphism of the braid group with `σ_i ↦ σ_i⁻¹`. -/
def mirror (n : ℕ) : BraidGroup n →* BraidGroup n :=
  lift (fun i => (σ i)⁻¹)
    (fun i j h => by rw [← mul_inv_rev, ← mul_inv_rev, σ_comm h])
    (fun i j h => by rw [← mul_inv_rev, ← mul_inv_rev, ← mul_inv_rev, ← mul_inv_rev,
      ← mul_assoc, ← mul_assoc, σ_braid h])

/-- The mirror image of the generator `σ i` of the braid group is its inverse. -/
@[simp]
theorem mirror_σ (i : Fin (n - 1)) : mirror n (σ i) = (σ i)⁻¹ :=
  lift_σ _ _ _ i

/-- The mirror image is an involution. -/
theorem mirror_mirror (b : BraidGroup n) : mirror n (mirror n b) = b := by
  have h : (mirror n).comp (mirror n) = MonoidHom.id _ :=
    hom_ext fun i => by simp
  exact DFunLike.congr_fun h b

end BraidGroup

end Braid
