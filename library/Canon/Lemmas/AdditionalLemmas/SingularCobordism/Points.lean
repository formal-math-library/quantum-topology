/-
The points of a doubled space over a point of the doubled subset.
-/
import Canon.Lemmas.InstantonFloer.DoubledPoints

/-!
# The points over the doubled subset

The points of the doubled space of `S ⊆ X` over a point `x` of `S` are the points of the cover over
`x`.  For a double cover there are two of them.

* `AdditionalLemmas.exists_ofCover_eq`, `AdditionalLemmas.ncard_proj_eq_two`: the two statements.
-/

open Set SingularInstanton

namespace AdditionalLemmas

variable {X E : Type} {S : Set X} {p : E → S}

/-- A point of the doubled space over a point of `S` comes from the cover. -/
theorem exists_ofCover_eq {y : NonHausdorffDouble S p} {x : S} (h : y.proj = x) :
    ∃ e, p e = x ∧ ofCover p e = y := by
  rcases y with ⟨z | e, hz⟩
  · exact absurd (show z = x from h) fun h => hz z rfl (h ▸ x.2)
  · exact ⟨e, Subtype.ext h, rfl⟩

/-- Two points of the doubled space lie over each point of `S`. -/
theorem ncard_proj_eq_two [TopologicalSpace X] [TopologicalSpace E] (hp : IsDoubleCover p) (x : S) :
    {y : NonHausdorffDouble S p | y.proj = x}.ncard = 2 := by
  have h : {y : NonHausdorffDouble S p | y.proj = x} = ofCover p '' (p ⁻¹' {x}) :=
    Subset.antisymm (fun _ hy => exists_ofCover_eq hy) fun _ ⟨_, he, h⟩ =>
      h ▸ congrArg Subtype.val he
  rw [h, ncard_image_of_injective _ fun _ _ h => Sum.inr_injective
    (congrArg NonHausdorffDouble.toSum h), ← Nat.card_coe_set_eq, hp.card_fiber]

end AdditionalLemmas
