/-
The action of a group on the classes of cochains that trivialize a 3-cocycle on a normal subgroup.
-/
import Canon.Lemmas.Checks.ConjugateCochain
import Canon.Lemmas.TensorCat.GroupTheoretical.ConjugateAlgebra

/-!
# The action on classes of trivializations

Let `ω` be a 3-cocycle on a group `G` with values in the units of a field.  Naidu and Nikshych
(page 8) let `G` act from the right on the cochains that trivialize `ω` on a normal subgroup, taken
up to coboundaries.  By `Canon.Lemmas.Checks.ConjugateCochain` the conjugate cochain is compatible
with products up to a coboundary; here the action is put together.

* `exists_mulAction`: the right action on classes.
-/

universe u

open groupCohomology TensorCat TensorCat.VecG

namespace Checks.ConjugateCochain

variable {k : Type u} [Field k] {G : Type} [Group G] (ω : mulCocycles₃ G kˣ) (H : Subgroup G)

/-- The cochains that trivialize `ω` on `H`, up to coboundaries. -/
def cochainSetoid : Setoid {ψ : H → H → kˣ // IsTwistedCochain ω H ψ} where
  r ψ ψ' := IsCohomologousCochain ψ.1 ψ'.1
  iseqv :=
    { refl := fun _ => ⟨1, fun _ _ => by simp⟩
      symm := fun ⟨c, hc⟩ => ⟨c⁻¹, fun a b => by
        rw [Pi.inv_apply, Pi.inv_apply, Pi.inv_apply, mul_inv_eq_iff_eq_mul, ← mul_inv, mul_assoc,
          hc, inv_mul_cancel_left]⟩
      trans := fun ⟨c, hc⟩ ⟨c', hc'⟩ => ⟨c' * c, fun a b => by
        rw [Pi.mul_apply, Pi.mul_apply, Pi.mul_apply, ← mul_assoc, hc', mul_assoc, hc, ← mul_assoc,
          mul_mul_mul_comm]⟩ }

variable [H.Normal]

/-- A normal subgroup is contained in its conjugates. -/
theorem le_map_conj (g : G) : H ≤ H.map (MulAut.conj g⁻¹).toMonoidHom :=
  (Subgroup.Normal.map_conj_eq H g⁻¹).ge

/-- The conjugate of a trivialization of `ω` on a normal subgroup. -/
def conjugate (g : G) (ψ : {ψ : H → H → kˣ // IsTwistedCochain ω H ψ}) :
    {ψ : H → H → kˣ // IsTwistedCochain ω H ψ} :=
  ⟨conjugateCochain ω g ψ.1 (le_map_conj H g),
    isTwistedCochain_conjugateCochain ω g ψ.2 (le_map_conj H g)⟩

/-- **The right action of the group** on the trivializations of `ω` on a normal subgroup, up to
coboundaries: `g` acts by the conjugate cochain. -/
theorem exists_mulAction :
    ∃ _ : MulAction Gᵐᵒᵖ (Quotient (cochainSetoid ω H)), ∀ g ψ,
      MulOpposite.op g • Quotient.mk (cochainSetoid ω H) ψ =
        Quotient.mk (cochainSetoid ω H) (conjugate ω H g ψ) := by
  refine ⟨{ smul := fun g => Quotient.map (conjugate ω H g.unop) fun ψ ψ' h =>
              isCohomologousCochain_conjugateCochain ω g.unop h (le_map_conj H g.unop)
            mul_smul := ?_
            one_smul := ?_ }, fun g ψ => rfl⟩
  · rintro x y ⟨ψ⟩
    exact Quotient.sound ⟨fun a => slant ω y.unop x.unop a, conjugateCochain_conjugateCochain ω
      y.unop x.unop ψ.1 (le_map_conj H _) (le_map_conj H _) (le_map_conj H _)⟩
  · rintro ⟨ψ⟩
    exact Quotient.sound
      ((cochainSetoid ω H).symm (isCohomologousCochain_one ω ψ.1 (le_map_conj H 1)))

end Checks.ConjugateCochain
