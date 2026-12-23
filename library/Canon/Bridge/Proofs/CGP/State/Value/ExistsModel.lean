/-
Closed models of the clopen parts of bordisms without ends.
-/
import Canon.Bridge.Proofs.Bordism.CollarModel
import Canon.Lemmas.Bordism.Components
import Canon.Lemmas.Manifold.Orientation.OpensMap
import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.ClosedSides

/-!
# Models over space of the parts of a bordism without ends

A bordism between empty manifolds is a closed manifold in the charts of a half-space. Each of its
clopen parts is orientation-preservingly diffeomorphic to a closed oriented manifold charted over
space.

## Main results

* `BordismB.exists_partModel`
-/

open scoped Manifold ContDiff
open Set TopologicalSpace

noncomputable section

namespace BordismB

variable {A A' : ClosedOrientedManifold 2} [IsEmpty A.carrier] [IsEmpty A'.carrier]
  (W : BordismB A A')

/-- **A clopen connected part has a connected closed model over space.** -/
theorem exists_partModel (U : Opens W.carrier) (hU : IsClosed (U : Set W.carrier))
    (hUc : IsConnected (U : Set W.carrier)) :
    ∃ (C : ClosedOrientedManifold 3) (_ : ConnectedSpace C.carrier)
      (f : U ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡 3⟯ C.carrier),
      (W.orientation.restrictOpens U).Preserves C.orientation f := by
  have : IsEmpty A.toOther.carrier := inferInstanceAs (IsEmpty A.carrier)
  have : IsEmpty A'.toOther.carrier := inferInstanceAs (IsEmpty A'.carrier)
  obtain ⟨C₀, κ, hκ⟩ := W.toOther.exists_closedOrientedManifold_diffeomorph
  obtain ⟨C, ψ, hψ⟩ : ∃ (C : ClosedOrientedManifold 3)
      (ψ : C.carrier ≃ₘ^∞⟮𝓡 3, 𝓡∂ (2 + 1)⟯ W.carrier),
      C.orientation.Preserves W.orientation ψ := by
    refine ⟨.ofOther C₀, κ.trans W.toOtherDiffeomorph.symm, fun x => ?_⟩
    exact (Manifold.ModelChange.preserves_equiv_symm _ _ W.orientation (κ x)).comp
      (((Manifold.Orientation.ofOther C₀.orientation).preserves_toOther_iff
        (OverCollarModel.orientation W.carrier W.orientation) κ).1 hκ x)
      (W.toOtherDiffeomorph.symm.mdifferentiable (by simp) _)
      (κ.mdifferentiable (by simp) _)
  let V : Opens C.carrier := ⟨ψ ⁻¹' (U : Set W.carrier), U.isOpen.preimage ψ.continuous⟩
  have hV : IsClosed (V : Set C.carrier) := hU.preimage ψ.continuous
  let e : U ≃ V :=
    { toFun := fun x => ⟨ψ.symm x.1, by show ψ (ψ.symm x.1) ∈ U; rw [ψ.apply_symm_apply]; exact x.2⟩
      invFun := fun y => ⟨ψ y.1, y.2⟩
      left_inv := fun x => Subtype.ext (ψ.apply_symm_apply x.1)
      right_inv := fun y => Subtype.ext (ψ.symm_apply_apply y.1) }
  let f : U ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡 3⟯ (C.restrictOpens V hV).carrier :=
    { e with
      contMDiff_toFun := Manifold.contMDiff_opens_iff.2 (ψ.symm.contMDiff.comp contMDiff_subtype_val)
      contMDiff_invFun := Manifold.contMDiff_opens_iff.2 (ψ.contMDiff.comp contMDiff_subtype_val) }
  have := isConnected_iff_connectedSpace.1 hUc
  exact ⟨C.restrictOpens V hV, f.surjective.connectedSpace f.continuous, f,
    Manifold.Orientation.preserves_restrictOpens_of_eq (ψ.symm.contMDiff.of_le (by simp))
      (fun x => hψ.diffeomorph_symm x.1) fun _ => rfl⟩

end BordismB

end
