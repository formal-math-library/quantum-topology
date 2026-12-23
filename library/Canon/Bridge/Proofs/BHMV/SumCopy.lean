/-
Disjoint unions of bordisms in the two parts of the library.
-/
import Canon.Bridge.Proofs.Bordism.CollarModel
import Canon.Bordism.Monoidal

/-!
# Disjoint unions of bordisms in the two parts of the library

The copy over `ℝ² × [0, ∞)` of a disjoint union of bordisms is, by the identity of the points,
diffeomorphic to the disjoint union of the copies; the diffeomorphism keeps the orientations and
both collars.

## Main results

* `BordismB.sumCopyDiffeomorph`: the diffeomorphism.
* `BordismB.isOrientationPreserving_sumCopyDiffeomorph`, `BordismB.sumCopyDiffeomorph_inCollar`,
  `BordismB.sumCopyDiffeomorph_outCollar`: its properties.
-/

open scoped Manifold ContDiff

noncomputable section

namespace BordismB

variable {M N M' N' : ClosedOrientedManifold 2} (W : BordismB M N) (W' : BordismB M' N')

/-- The sum of the two identities onto the copies. -/
def sumCopyMap :
    (W.sum W').carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), Canon.collarModel 2⟯
      W.toOther.carrier ⊕ W'.toOther.carrier where
  toEquiv := Equiv.sumCongr W.toOtherDiffeomorph.toEquiv W'.toOtherDiffeomorph.toEquiv
  contMDiff_toFun := ContMDiff.sumElim
    (ContMDiff.inl.comp W.toOtherDiffeomorph.contMDiff)
    (ContMDiff.inr.comp W'.toOtherDiffeomorph.contMDiff)
  contMDiff_invFun := ContMDiff.sumElim
    (ContMDiff.inl.comp W.toOtherDiffeomorph.symm.contMDiff)
    (ContMDiff.inr.comp W'.toOtherDiffeomorph.symm.contMDiff)

/-- The copy of a disjoint union of bordisms is the disjoint union of the copies. -/
def sumCopyDiffeomorph :
    (W.sum W').toOther.carrier ≃ₘ^∞⟮Canon.collarModel 2, Canon.collarModel 2⟯
      W.toOther.carrier ⊕ W'.toOther.carrier :=
  (W.sum W').toOtherDiffeomorph.symm.trans (W.sumCopyMap W')

/-- It carries the orientation to the sum of the orientations. -/
theorem isOrientationPreserving_sumCopyDiffeomorph :
    Canon.IsOrientationPreserving (W.sum W').toOther.orientation
      (W.toOther.sum W'.toOther).orientation (W.sumCopyDiffeomorph W') := by
  have h : (OverCollarModel.orientation (W.sum W').carrier (W.sum W').orientation).Preserves
      ((OverCollarModel.orientation W.carrier W.orientation).sum
        (OverCollarModel.orientation W'.carrier W'.orientation)) (W.sumCopyDiffeomorph W') :=
    fun x => ((Manifold.Orientation.Preserves.sumMap
      (Manifold.ModelChange.preserves_equiv _ _ W.orientation)
      (Manifold.ModelChange.preserves_equiv _ _ W'.orientation)) _).comp
        (Manifold.ModelChange.preserves_equiv_symm _ _ (W.sum W').orientation x)
        ((W.sumCopyMap W').mdifferentiable (by simp) _)
        ((W.sum W').toOtherDiffeomorph.symm.mdifferentiable (by simp) _)
  have e : (W.toOther.sum W'.toOther).orientation =
      ((OverCollarModel.orientation W.carrier W.orientation).sum
        (OverCollarModel.orientation W'.carrier W'.orientation)).toOther := by
    ext1
    funext x
    cases x <;> rfl
  rw [e]
  exact (Manifold.Orientation.preserves_toOther_iff _ _ _).2 h

/-- It carries the incoming collar to the incoming collar. -/
theorem sumCopyDiffeomorph_inCollar (p : (M.sum M').carrier × EuclideanHalfSpace 1) :
    W.sumCopyDiffeomorph W' ((W.sum W').toOther.inCollar p) =
      (W.toOther.sum W'.toOther).inCollar p := by
  obtain ⟨x | x, t⟩ := p <;> rfl

/-- It carries the outgoing collar to the outgoing collar. -/
theorem sumCopyDiffeomorph_outCollar (p : (N.sum N').carrier × EuclideanHalfSpace 1) :
    W.sumCopyDiffeomorph W' ((W.sum W').toOther.outCollar p) =
      (W.toOther.sum W'.toOther).outCollar p := by
  obtain ⟨x | x, t⟩ := p <;> rfl

end BordismB

end
