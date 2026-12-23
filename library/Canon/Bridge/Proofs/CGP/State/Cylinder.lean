/-
Cylinders of this library read in the other part of the library.
-/
import Canon.Bridge.Proofs.CGP.State.Cylinder.Decorations
import Canon.Bridge.Proofs.CGP.State.Cylinder.Degree
import Canon.CGP.StructureCylinder

/-!
# Cylinders in the two parts of the library

Every reading of a mapping cylinder of this library is diffeomorphic to the identity cylinder of
the other part of the library relabelled by the same diffeomorphism, whatever representatives are taken; in
particular identities and associators go to relabelled identities.  Degree
cylinders are in `Canon.Bridge.Proofs.CGP.State.Cylinder.Degree`.

## Main results

* `CGP.DecoratedCobordism.IsPlainReading.isDiffeomorphic_relabel`: mapping cylinders.
* `CGP.DecoratedCobordism.IsPlainReading.isIdentity`,
  `CGP.DecoratedCobordism.IsPlainReading.isAssociator`: the cylinders of the monoidal structure.
-/

open scoped Manifold ContDiff

noncomputable section

namespace CGP.DecoratedCobordism.IsPlainReading

variable {r : ℕ} [NeZero r] [r.AtLeastTwo] {S S' : DecoratedSurface r}
  {M : DecoratedCobordism S S'} {W : Canon.DecoratedCobordism S.toOther S'.toOther}
  {J : M.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), Canon.collarModel 2⟯ W.Carrier}

/-- **A mapping cylinder is read as the relabelled identity cylinder**, up to diffeomorphism. -/
theorem isDiffeomorphic_relabel (hW : M.IsPlainReading W J)
    {f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S'.surface.carrier} (h : M.IsMappingCylinder f)
    (K : Canon.DecoratedSurface.Relabelling S.toOther S'.toOther) (hK : K.toDiffeomorph = f) :
    W.IsDiffeomorphic (S.toOther.identityCylinder.relabel K) := by
  subst hK
  obtain ⟨ψ, hψ, hfig, hω, hw⟩ := h
  have hI := S.toOther.isIdentity_identityCylinder.relabel K
  exact hW.isDiffeomorphic hψ hfig hI.1 hω hw hI

/-- An identity cylinder is read as the identity. -/
theorem isIdentity {T : DecoratedSurface r} {M : DecoratedCobordism T T}
    {W : Canon.DecoratedCobordism T.toOther T.toOther}
    {J : M.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), Canon.collarModel 2⟯ W.Carrier}
    (hW : M.IsPlainReading W J)
    (h : M.IsMappingCylinder (Diffeomorph.refl (𝓡 2) T.surface.carrier ∞)) :
    W.IsDiffeomorphic T.toOther.identityCylinder := by
  obtain ⟨ψ, hψ, hfig, hω, hw⟩ := h
  exact hW.isDiffeomorphic hψ hfig T.toOther.carriesDecorations_refl hω hw
    T.toOther.isIdentity_identityCylinder

/-- An associator is read as the relabelled identity. -/
theorem isAssociator {S T U : DecoratedSurface r}
    {M : DecoratedCobordism ((S.sum T).sum U) (S.sum (T.sum U))}
    {W : Canon.DecoratedCobordism ((S.sum T).sum U).toOther (S.sum (T.sum U)).toOther}
    {J : M.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), Canon.collarModel 2⟯ W.Carrier}
    (hW : M.IsPlainReading W J) (h : M.IsAssociator) :
    W.IsDiffeomorphic (((S.sum T).sum U).toOther.identityCylinder.relabel (S.toOtherAssoc T U)) :=
  hW.isDiffeomorphic_relabel h _ (S.toOtherAssoc_toDiffeomorph T U)

end CGP.DecoratedCobordism.IsPlainReading

end
