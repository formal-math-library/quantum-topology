import Canon.BMW.Braid
import Canon.Braid.ExponentSum

/-!
# Maps from the braid group to the Birman–Murakami–Wenzl algebra

The crossing generators determine `BMWAlgebraB.ofBraid`. If they are multiplied by a unit `κ⁻¹` of
the ring, they give another homomorphism, which differs from the first by powers of `κ`.

## Main results

* `BMWAlgebraB.eq_ofBraid_iff`: the values on the Artin generators.
* `BMWAlgebraB.exists_eq_iff_rescaled`: the rescaled homomorphism.
-/

namespace BMWAlgebraB

open Braid.BraidGroup

variable {R : Type*} [CommRing R] (a z : Rˣ) {n : ℕ}

/-- A homomorphism is `ofBraid` exactly if it takes every Artin generator to the crossing generator
with the same index. -/
theorem eq_ofBraid_iff (f : Braid.BraidGroup n →* (BMWAlgebraB R a z n)ˣ) :
    f = ofBraid a z n ↔ ∀ i, f (σ i) = g a z i := by
  have h : ∀ i, ofBraid a z n (σ i) = g a z i := lift_σ _ _ _
  exact ⟨fun hf i => hf ▸ h i, fun hf => hom_ext fun i => (hf i).trans (h i).symm⟩

/-- **The rescaled homomorphism.** There is exactly one homomorphism that takes every Artin
generator to `κ⁻¹` times the crossing generator, and on a braid of exponent sum `e` it is `κ ^ (-e)`
times `ofBraid`. -/
theorem exists_eq_iff_rescaled (κ : Rˣ) :
    ∃ f₀ : Braid.BraidGroup n →* (BMWAlgebraB R a z n)ˣ,
      (∀ β, f₀ β = κ ^ (-(exponentSum n β).toAdd) • ofBraid a z n β) ∧
      ∀ f : Braid.BraidGroup n →* (BMWAlgebraB R a z n)ˣ,
        f = f₀ ↔ ∀ i, f (σ i) = κ⁻¹ • g a z i := by
  let f₀ : Braid.BraidGroup n →* (BMWAlgebraB R a z n)ˣ :=
    { toFun := fun β => κ ^ (-(exponentSum n β).toAdd) • ofBraid a z n β
      map_one' := by simp
      map_mul' := fun β γ => Units.ext <| by
        rw [(exponentSum n).map_mul, (ofBraid a z n).map_mul, toAdd_mul, neg_add, zpow_add]
        exact (smul_mul_smul_comm _ (ofBraid a z n β).1 _ (ofBraid a z n γ).1).symm }
  have h : ∀ i, f₀ (σ i) = κ⁻¹ • g a z i := fun i => by
    have h1 : exponentSum n (σ i) = Multiplicative.ofAdd 1 := lift_σ _ _ _ i
    change κ ^ (-(exponentSum n (σ i)).toAdd) • ofBraid a z n (σ i) = _
    rw [h1, (eq_ofBraid_iff a z _).1 rfl i, toAdd_ofAdd, zpow_neg_one]
  exact ⟨f₀, fun _ => rfl, fun f =>
    ⟨fun hf i => hf ▸ h i, fun hf => hom_ext fun i => (hf i).trans (h i).symm⟩⟩

end BMWAlgebraB
