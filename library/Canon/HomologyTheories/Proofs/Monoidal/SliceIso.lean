/-
Isomorphisms and slices on vertices with a property.
-/
import Canon.HomologyTheories.Proofs.Parametrised.SectionNaturality

/-!
# Slices along isomorphisms

An isomorphism of simplicial sets that matches two properties of vertices identifies the slices
on the vertices with these properties.

## Main results

* `HomologyTheories.isIso_sliceRestrict`
-/

universe u

open CategoryTheory SSet Simplicial Opposite
open Canon.RelativeExtension (slice)

namespace HomologyTheories

noncomputable section

variable {X X' : SSet.{u}} (j : X' ⟶ X) {P : X _⦋0⦌ → Prop} {P' : X' _⦋0⦌ → Prop}
  (hP : ∀ v, P' v → P (j.app _ v))

/-- An isomorphism that matches the properties of vertices gives an isomorphism of slices. -/
theorem isIso_sliceRestrict [IsIso j] (hP' : ∀ v, P (j.app _ v) → P' v) (x : X' _⦋0⦌) :
    IsIso (sliceRestrict j hP x) := by
  have hb : ∀ m, Function.Bijective (j.app m) := fun m =>
    (isIso_iff_bijective _).1 inferInstance
  rw [NatTrans.isIso_iff_isIso_app]
  intro m
  refine (isIso_iff_bijective _).2 ⟨fun σ τ h => Subtype.ext (Subtype.ext
    ((hb _).1 (congrArg (fun z => z.1.1) h))), fun τ => ?_⟩
  obtain ⟨σ, hσ⟩ := (hb _).2 τ.1.1
  let σ' : (SSet.overVertex x).obj m := ⟨σ, (hb _).1 (by
    rw [NatTrans.naturality_apply, hσ]
    exact τ.1.2)⟩
  have e : (SSet.overVertex.mapTo j x).app m σ' = τ.1 := Subtype.ext hσ
  refine ⟨⟨σ', fun i => hP' _ ?_⟩, Subtype.ext e⟩
  refine (congrArg P ?_).mpr (τ.2 i)
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app
    (SSet.overVertex.mapTo_forget j x) (op ⦋0⦌)) _).symm.trans ?_
  exact congrArg ((SSet.overVertex.forget (j.app _ x)).app _)
    ((NatTrans.naturality_apply (SSet.overVertex.mapTo j x) _ σ').trans (congrArg _ e))

end

end HomologyTheories
