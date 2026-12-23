/-
The reductions along the circle are the theories isomorphic to the product with the circle.
-/
import Canon.Lemmas.Bordism.CircleReductionTheory
import Canon.Lemmas.Bordism.TQFT

/-!
# Reductions along the circle and the product with the circle

The reduction along the circle of a theory `Z` on extended surfaces is the theory `M ↦ V (M × S¹)`,
`Y ↦ Z (Y × S¹)`.  A two-dimensional theory is a reduction of `Z` exactly if it is isomorphic to this
one as a symmetric monoidal functor.

## Main result

* `BordismB.ExtendedTQFTB.isCircleReduction_iff_nonempty_iso`
-/

open CategoryTheory TensorProduct

noncomputable section

namespace BordismB.ExtendedTQFTB

variable {V : ExtendedSurface → Type} [∀ S, AddCommGroup (V S)] [∀ S, Module ℂ (V S)]

/-- **The reductions of `Z` along the circle are the product with the circle**, up to isomorphism:
`R` is a reduction of `Z` exactly if it is isomorphic, as a symmetric monoidal functor, to the theory
`Z.circleReductionTQFT` with the values `V (M × S¹)` and `Z (Y × S¹)`. -/
theorem isCircleReduction_iff_nonempty_iso (Z : ExtendedTQFTB V) (R : TQFT 1 (ModuleCat.{0} ℂ)) :
    Z.IsCircleReduction R ↔ Nonempty (R ≅ Z.circleReductionTQFT) := by
  refine ⟨fun h => ?_, fun ⟨φ⟩ => ?_⟩
  · obtain ⟨f⟩ := h.nonempty_hom Z.isCircleReduction_circleReductionTQFT
    have := TQFT.isIso_hom f
    exact ⟨asIso f⟩
  · obtain ⟨ι, hι, hμ⟩ := Z.isCircleReduction_circleReductionTQFT
    let τ := φ.hom.hom.hom
    have hτ := φ.hom.hom.isMonoidal
    have : IsIso τ := ⟨φ.inv.hom.hom, congr($(φ.hom_inv_id).hom.hom), congr($(φ.inv_hom_id).hom.hom)⟩
    refine ⟨fun M T e h => (asIso (τ.app M)).toLinearEquiv ≪≫ₗ ι M T e h,
      fun M N T T' e e' h h' Y W hW => LinearMap.ext fun x => ?_,
      fun M N T T' e e' e'' h h' h'' hl hr => TensorProduct.ext' fun x y => ?_⟩
    · refine (LinearMap.congr_fun (hι M N T T' e e' h h' Y W hW) ((τ.app M).hom x)).trans ?_
      exact congrArg (ι N T' e' h') congr($((τ.naturality (Hom.mk Y)).symm).hom x)
    · refine Eq.trans ?_ (LinearMap.congr_fun (hμ M N T T' e e' e'' h h' h'' hl hr)
        ((τ.app M).hom x ⊗ₜ[ℂ] (τ.app N).hom y))
      exact congrArg (ι (M.sum N) (T.sum T') e'' h'') congr($(hτ.tensor M N).hom (x ⊗ₜ[ℂ] y))

end BordismB.ExtendedTQFTB

end
