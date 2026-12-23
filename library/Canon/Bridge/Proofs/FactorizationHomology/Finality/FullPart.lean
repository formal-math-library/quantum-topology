import Canon.Bridge.Proofs.FactorizationHomology.Finality.HomEquivalence

/-!
# Full parts

The inclusion of the full part on some vertices is an isomorphism on spaces of maps: a simplex
with its vertices among them lies in the part.

## Main results

* `SSet.isHomEquivalence_fullSubcomplex_ι`
-/

open CategoryTheory Simplicial Opposite

universe u

namespace SSet

/-- The inclusion of a full part is an equivalence on spaces of maps. -/
theorem isHomEquivalence_fullSubcomplex_ι {X : SSet.{u}} (P : X _⦋0⦌ → Prop) :
    IsHomEquivalence (X.fullSubcomplex_o P).ι := by
  intro x y
  let f := (X.fullSubcomplex_o P).ι
  have : ∀ m, IsIso ((fibreMap f x y).app m) := fun m ↦ (isIso_iff_bijective _).2 ⟨?_, ?_⟩
  · have : IsIso (fibreMap f x y) := NatIso.isIso_of_isIso_app _
    exact .of_isIso _
  · rintro ⟨⟨a, ha⟩, ha'⟩ ⟨⟨b, hb⟩, hb'⟩ h
    exact Subtype.ext (Subtype.ext (Subtype.ext
      (congrArg (fun z ↦ z.1.1) h : _)))
  · rintro ⟨σ, p, hp⟩
    have hmem : σ.1 ∈ (X.fullSubcomplex_o P).obj (op ⦋m.unop.len + 1⦌) := fun i ↦ by
      refine i.lastCases ?_ fun j ↦ ?_
      · refine Eq.mpr (congrArg P (σ.2.trans ?_)) (y.2 0)
        exact ((congrArg (fun g ↦ X.map (Quiver.Hom.op g) y.1)
          (SimplexCategory.isTerminalZero.hom_ext _ (𝟙 _))).trans (X.map_id_apply _ _)).symm
      · refine Eq.mpr (congrArg P ?_) ((x.app m p).2 j)
        refine ((overVertex.forget_map_const σ j).symm.trans ?_)
        refine (NatTrans.naturality_apply (overVertex.forget (f.app _ y))
          (SimplexCategory.const ⦋0⦌ m.unop j).op σ).trans ?_
        exact congrArg (X.map _) hp.symm
    refine ⟨⟨⟨⟨σ.1, hmem⟩, Subtype.ext σ.2⟩, p, Subtype.ext ?_⟩, Subtype.ext (Subtype.ext rfl)⟩
    exact hp

end SSet
