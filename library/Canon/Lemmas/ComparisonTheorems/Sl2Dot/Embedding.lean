/-
The idempotented quantum group of `sl₂` inside quantum `sl₂` with idempotents adjoined.
-/
import Canon.Lemmas.QuantumGroup.IdempotentedSl2Iso
import Canon.QuantumGroup.CartanSlTwo
import Canon.QuantumGroup.SignedMonomial

/-!
# The elements of `U̇(sl₂)` as elements of an algebra with unit

The idempotented quantum group `U̇` of the root datum of `sl₂`, the direct sum of its weight spaces,
embeds into the algebra `QuantumGroup.Sl2Dot.Uext` that is obtained from `U_q(sl₂)` by adjoining the
idempotents `1_n`.  Equations in `U̇` can be checked there.

## Main definition

* `ComparisonTheorems.Sl2Dot.Embedding.intoUext`: the embedding.
-/

namespace ComparisonTheorems.Sl2Dot.Embedding

open QuantumGroup QuantumGroup.UdotSl2 QuantumGroup.UdotOver
open QuantumGroup.Sl2Dot (Uext idem idemIdeal)

/-- The embedding of the idempotented quantum group of `sl₂` into the algebra obtained from
`U_q(sl₂)` by adjoining the idempotents `1_n`. -/
noncomputable def intoUext : Udot.Total CartanDatum.slTwo root coroot →ₗ[RatFunc ℚ] Uext :=
  idemIdeal.toSubmodule.subtype.comp (totalMap CartanDatum.slTwo rfl)

/-- The embedding is injective. -/
theorem intoUext_injective : Function.Injective intoUext :=
  Subtype.val_injective.comp (totalMap_injective CartanDatum.slTwo rfl)

/-- The embedding respects products. -/
theorem intoUext_mul (x y : Udot.Total CartanDatum.slTwo root coroot) :
    intoUext (x * y) = intoUext x * intoUext y :=
  congrArg Subtype.val (totalMap_mul CartanDatum.slTwo rfl x y)

/-- The value of the embedding on an element of a weight space. -/
theorem intoUext_of (n m : ℤ) (x : Udot.Hom CartanDatum.slTwo root coroot n m) :
    intoUext (DirectSum.of (fun p : ℤ × ℤ => Udot.Hom CartanDatum.slTwo root coroot p.1 p.2)
      (n, m) x) = fromMap CartanDatum.slTwo rfl n x.1 :=
  congrArg Subtype.val (totalMap_of CartanDatum.slTwo rfl n m x)

/-- The embedding sends a product of generators `E 1_m`, `F 1_m` to the product of the letters `E`
and `F`, followed by an idempotent. -/
theorem intoUext_signedMonomial (s : List (ℤˣ × Fin 1)) (n : ℤ) :
    intoUext (Udot.signedMonomial CartanDatum.slTwo root coroot s n) =
      (s.map letter).prod * idem n := by
  refine (intoUext_of _ _ _).trans ((fromMap_mkFrom CartanDatum.slTwo rfl n _).trans ?_)
  rw [word, map_list_prod, List.map_map]
  congr 3
  funext t
  exact wordHom_ι t

/-- Membership in a span can be tested after injective linear maps. -/
theorem mem_span_iff_of_image_eq {k M N P : Type*} [Ring k] [AddCommGroup M] [AddCommGroup N]
    [AddCommGroup P] [Module k M] [Module k N] [Module k P] {f : M →ₗ[k] P} {g : N →ₗ[k] P}
    (hf : Function.Injective f) (hg : Function.Injective g) {S : Set M} {T : Set N}
    (hST : f '' S = g '' T) {x : M} {y : N} (hxy : f x = g y) :
    x ∈ Submodule.span k S ↔ y ∈ Submodule.span k T := by
  have h1 : x ∈ Submodule.span k S ↔ f x ∈ Submodule.span k (f '' S) := by
    rw [← Submodule.map_span]
    exact ⟨Submodule.mem_map_of_mem, fun ⟨z, hz, e⟩ => hf e ▸ hz⟩
  have h2 : y ∈ Submodule.span k T ↔ g y ∈ Submodule.span k (g '' T) := by
    rw [← Submodule.map_span]
    exact ⟨Submodule.mem_map_of_mem, fun ⟨z, hz, e⟩ => hg e ▸ hz⟩
  rw [h1, h2, hST, hxy]

end ComparisonTheorems.Sl2Dot.Embedding
