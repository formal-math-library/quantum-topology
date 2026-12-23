import Canon.CobordismGeneral.Slices.Proofs.Cover

/-!
# Theories glue over open sets of colours

When the fields of a kind have a continuous colour which linear maps keep, the bordisms coloured in
two open sets include locally into those coloured in their union.  So complete targets see this
inclusion as an equivalence, also read in one direction more.

## Main results

* `CobordismGeneral.Values.isLocal_colour_union_le`: excision over open sets of colours.
* `CobordismGeneral.Values.isWeakEquivalence_precomp_colour_union_le`, and the same read in one
  direction more: complete targets see it as an equivalence.
* `CobordismGeneral.Values.valueSub_colour_inter`: intersections of colours.
-/

open CategoryTheory Simplicial Opposite HigherCat CobordismLow
open Canon (mapSpace)

noncomputable section

namespace CobordismGeneral.Values

variable {n : ℕ} {D : Canon.Bordism.FieldType n} {Y : Type} [TopologicalSpace Y]
  (c : C(D.Value, Y))

/-- The bordisms coloured in a smaller set are fewer. -/
theorem valueSub_colour_mono {U V : Set Y} (h : U ⊆ V) :
    Opens.valueSub D (fun x ↦ c x ∈ U) ≤ Opens.valueSub D fun x ↦ c x ∈ V :=
  fun _ _ _ hσ p ↦ h (hσ p)

/-- The bordisms coloured in an intersection are those coloured in both sets. -/
theorem valueSub_colour_inter (U V : Set Y) :
    Opens.valueSub D (fun x ↦ c x ∈ U ∩ V) =
      Local.Sub.inter (Opens.valueSub D fun x ↦ c x ∈ U) (Opens.valueSub D fun x ↦ c x ∈ V) :=
  le_antisymm (fun _ _ _ h ↦ ⟨fun p ↦ (h p).1, fun p ↦ (h p).2⟩) fun _ _ _ h p ↦ ⟨h.1 p, h.2 p⟩

/-- The bordisms coloured in one of two sets are coloured in their union. -/
theorem valueSub_colour_union_le (U V : Set Y) :
    Local.Sub.union (Opens.valueSub D fun x ↦ c x ∈ U) (Opens.valueSub D fun x ↦ c x ∈ V) ≤
      Opens.valueSub D fun x ↦ c x ∈ U ∪ V :=
  fun _ _ _ h ↦ h.elim (fun h p ↦ Or.inl (h p)) fun h p ↦ Or.inr (h p)

variable {c} (hc : ∀ L x, c (D.map L x) = c x) {U V : Set Y} (hU : IsOpen U) (hV : IsOpen V)

include hc hU hV in
/-- **Excision over open sets of colours.** -/
theorem isLocal_colour_union_le :
    Local.IsLocal (Local.Sub.homOfLE (valueSub_colour_union_le c U V)) := by
  have e : Local.Sub.union (Opens.valueSub D fun x ↦ c x ∈ U ∪ V ∧ c x ∈ U)
      (Opens.valueSub D fun x ↦ c x ∈ U ∪ V ∧ c x ∈ V) =
      Local.Sub.union (Opens.valueSub D fun x ↦ c x ∈ U) (Opens.valueSub D fun x ↦ c x ∈ V) :=
    Local.Sub.ext fun _ ↦ ⟨fun h ↦ h.imp (fun h p ↦ (h p).2) fun h p ↦ (h p).2,
      fun h ↦ h.imp (fun h p ↦ ⟨Or.inl (h p), h p⟩) fun h p ↦ ⟨Or.inr (h p), h p⟩⟩
  have h := fun hle ↦ Slices.isLocal_union_valueSub_le (D := D) (fun x ↦ c x ∈ U ∪ V)
    (fun x ↦ c x ∈ U) (fun x ↦ c x ∈ V) (fun L x h ↦ (hc L x).symm ▸ h)
    (fun L x h ↦ (hc L x).symm ▸ h) (fun L x h ↦ (hc L x).symm ▸ h)
    (hU.preimage c.continuous) (hV.preimage c.continuous) (fun _ h ↦ h) hle
  revert h
  rw [e]
  exact fun h ↦ h _

include hc hU hV in
/-- Complete targets see excision over open sets of colours as an equivalence. -/
theorem isWeakEquivalence_precomp_colour_union_le {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n}
    (hC : IsSymmetricMonoidalComplete C) :
    Canon.IsWeakEquivalence (mapSpace.precomp
      (Local.Sub.homOfLE (valueSub_colour_union_le c U V)) (Local.model C)) :=
  (isLocal_colour_union_le hc hU hV).isWeakEquivalence
    (Local.isTarget_of_isSymmetricMonoidalComplete hC)

include hc hU hV in
/-- Complete targets in one direction more see excision over open sets of colours as an
equivalence. -/
theorem isWeakEquivalence_precomp_forgetLast_colour_union_le
    {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (n + 1)} (hC : IsSymmetricMonoidalComplete C) :
    Canon.IsWeakEquivalence (mapSpace.precomp (Functor.whiskerLeft (Slices.forgetLast n)
      (Local.Sub.homOfLE (valueSub_colour_union_le c U V))) (Local.model C)) :=
  Slices.isWeakEquivalence_precomp_forgetLast (isLocal_colour_union_le hc hU hV) hC

end CobordismGeneral.Values
