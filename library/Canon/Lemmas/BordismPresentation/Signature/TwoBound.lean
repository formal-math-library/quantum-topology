/-
Closed oriented surfaces bound, component by component.
-/
import Canon.Bordism.TwoMappingCylinder
import Canon.Lemmas.Bordism.BoundarylessEnds
import Canon.Lemmas.Bordism.Components
import Canon.Lemmas.Bordism.SignatureBall
import Canon.Lemmas.Bordism.SignatureDisjointUnion
import Canon.Lemmas.BordismPresentation.Signature.ClosedSurface
import Canon.Lemmas.BordismPresentation.Signature.Componentwise
import Canon.Lemmas.BordismPresentation.Signature.StandardHandlebody
import Canon.Lemmas.Manifold.Sum
import Canon.Lemmas.Surface.SmoothClassification

/-!
# Closed oriented surfaces bound, component by component

A closed connected oriented surface of genus `g` is the standard surface of genus `g` with either
orientation, so it bounds a handlebody.  A closed oriented surface is the disjoint union of its
components, so it bounds a disjoint union of handlebodies, one for each component.

## Main results

* `BordismPresentation.SignatureLayer.exists_componentwise_bounding_of_connected`: the connected
  case.
* `BordismB.exists_componentwise_twoBordism`: every closed oriented surface has a componentwise
  bounding 3-manifold.
-/

open scoped Manifold ContDiff
open Set Function

noncomputable section

namespace BordismPresentation.SignatureLayer

open BordismB
open BordismB.ClosedOrientedManifold (empty)

/-- A componentwise bounding 3-manifold, carried along an orientation-preserving diffeomorphism
of the surface. -/
theorem exists_componentwise_bounding_of_diffeomorph {C C' : BordismB (empty 1) (empty 1)}
    (ψ : C.carrier ≃ₘ^∞⟮𝓡∂ (1 + 1), 𝓡∂ (1 + 1)⟯ C'.carrier)
    (hψ : C.orientation.Preserves C'.orientation ψ)
    (h : ∃ V : TwoBordism (emptyBordism (empty 1) (empty 1)) C, IsComponentwise fun p =>
      V.targetCollar (Manifold.halfLineMk 0, p)) :
    ∃ V : TwoBordism (emptyBordism (empty 1) (empty 1)) C', IsComponentwise fun p =>
      V.targetCollar (Manifold.halfLineMk 0, p) := by
  obtain ⟨V, hV⟩ := h
  exact ⟨V.relabelTarget ψ hψ ⟨1, one_pos, fun p _ => isEmptyElim p.2⟩
      ⟨1, one_pos, fun p _ => isEmptyElim p.2⟩,
    hV.comp_homeomorph ψ.toHomeomorph.symm (Homeomorph.refl _)⟩

/-- **A closed connected oriented surface bounds a connected 3-manifold.** -/
theorem exists_componentwise_bounding_of_connected (C : BordismB (empty 1) (empty 1))
    [ConnectedSpace C.carrier] :
    ∃ V : TwoBordism (emptyBordism (empty 1) (empty 1)) C, IsComponentwise fun p =>
      V.targetCollar (Manifold.halfLineMk 0, p) := by
  obtain ⟨x⟩ : Nonempty C.carrier := inferInstance
  set g := BordismB.genus C (ConnectedComponents.mk x) with hg
  obtain ⟨o, H, hH⟩ := exists_standardHandlebody g
  have : ConnectedSpace (Surface.standard g) :=
    isConnected_iff_connectedSpace.1 (Surface.StandardModel.isPathConnected_carrier g).isConnected
  have : CompactSpace (Surface.standard g) :=
    isCompact_iff_compactSpace.1 (Surface.isCompact_standard g)
  obtain ⟨W, e, hWc, hWg, he⟩ := Surface.exists_closedBordism_of_isOfType_of_type o
    (Surface.isOfType_of_homeomorph_standard (Homeomorph.refl _))
  obtain ⟨φ, hφ, -, -⟩ := BordismB.equiv_of_genus_eq W C fun c c' => by
    rw [hWg c, Subsingleton.elim c' (ConnectedComponents.mk x)]
  -- the standard surface over the half-plane, carried to `C`
  have : IsManifold (𝓡∂ (1 + 1)) ∞ (Manifold.OverHalfSpace 2 (Surface.standard g)) :=
    inferInstanceAs (IsManifold (𝓡∂ 2) ∞ (Manifold.OverHalfSpace 2 (Surface.standard g)))
  let D := Manifold.OverHalfSpace.diffeomorph 2 (Surface.standard g) ∞
  have hD : (Manifold.OverHalfSpace.orientation 2 o).Preserves o D.symm :=
    Manifold.ModelChange.preserves_equiv_symm _ _ o
  refine exists_componentwise_bounding_of_diffeomorph
    (C := BordismB.ofClosed (Manifold.OverHalfSpace 2 (Surface.standard g))
      (Manifold.OverHalfSpace.orientation 2 o))
    ((D.symm.trans e).trans φ) ((hD.diffeomorph_trans he).diffeomorph_trans hφ)
    ⟨SignatureBall.toTwoBordism H, ?_⟩
  have : ConnectedSpace (SignatureBall.toTwoBordism H).carrier :=
    (Manifold.ModelChange.homeomorph SignatureBall.modelMap H.carrier
      fun _ => SignatureBall.mem_source _).surjective.connectedSpace
      (Manifold.ModelChange.homeomorph SignatureBall.modelMap H.carrier
        fun _ => SignatureBall.mem_source _).continuous
  have : ConnectedSpace (BordismB.ofClosed (M := empty 1) (N := empty 1)
      (Manifold.OverHalfSpace 2 (Surface.standard g))
      (Manifold.OverHalfSpace.orientation 2 o)).carrier :=
    inferInstanceAs (ConnectedSpace (Manifold.OverHalfSpace 2 (Surface.standard g)))
  refine ⟨fun w => ⟨Classical.arbitrary _, ?_⟩, fun p q _ => ?_⟩ <;>
    rw [PreconnectedSpace.connectedComponent_eq_univ] <;> exact mem_univ _

/-- **Every closed oriented surface has a componentwise bounding 3-manifold.** -/
theorem _root_.BordismB.exists_componentwise_twoBordism (C : BordismB (empty 1) (empty 1)) :
    ∃ V : TwoBordism (emptyBordism (empty 1) (empty 1)) C, IsComponentwise fun p =>
      V.targetCollar (Manifold.halfLineMk 0, p) := by
  suffices key : ∀ (M : ClosedOrientedManifold 2),
      ∃ V : TwoBordism (emptyBordism (empty 1) (empty 1)) (closedOfManifold M),
        IsComponentwise fun p => V.targetCollar (Manifold.halfLineMk 0, p) by
    let M : ClosedOrientedManifold 2 :=
      { carrier := Manifold.OverEuclidean 2 C.carrier
        orientation := Manifold.OverEuclidean.orientation 2 C.orientation }
    exact exists_componentwise_bounding_of_diffeomorph
      ((closedOfManifoldDiffeomorph M).symm.trans
        (Manifold.OverEuclidean.diffeomorph 2 C.carrier ∞).symm)
      ((preserves_closedOfManifoldDiffeomorph M).2.diffeomorph_trans
        (Manifold.ModelChange.preserves_equiv_symm _ _ C.orientation))
      (key M)
  intro M
  refine ClosedOrientedManifold.induction_on_components
    (P := fun M => ∃ V : TwoBordism (emptyBordism (empty 1) (empty 1)) (closedOfManifold M),
      IsComponentwise fun p => V.targetCollar (Manifold.halfLineMk 0, p))
      (fun M N φ hφ h => ?_) ?_ (fun C₀ N hC₀ hN => ?_) M
  · exact exists_componentwise_bounding_of_diffeomorph
      (((closedOfManifoldDiffeomorph M).symm.trans φ).trans (closedOfManifoldDiffeomorph N))
      (((preserves_closedOfManifoldDiffeomorph M).2.diffeomorph_trans hφ).diffeomorph_trans
        (preserves_closedOfManifoldDiffeomorph N).1) h
  · have : IsEmpty (closedOfManifold (empty 2)).carrier :=
      (closedOfManifoldDiffeomorph (empty 2)).symm.toEquiv.isEmpty
    have : IsEmpty (emptyBordism (empty 1) (empty 1)).carrier := inferInstanceAs (IsEmpty Empty)
    let φ : (emptyBordism (empty 1) (empty 1)).carrier ≃ₘ^∞⟮𝓡∂ (1 + 1), 𝓡∂ (1 + 1)⟯
        (closedOfManifold (empty 2)).carrier :=
      { toEquiv := Equiv.equivOfIsEmpty _ _
        contMDiff_toFun := fun p => isEmptyElim p
        contMDiff_invFun := fun p => isEmptyElim p }
    refine exists_componentwise_bounding_of_diffeomorph φ (fun p => isEmptyElim p)
      ⟨TwoBordism.cylinder (emptyBordism (empty 1) (empty 1)), ?_⟩
    have : IsEmpty (TwoBordism.cylinder (emptyBordism (empty 1) (empty 1))).carrier :=
      inferInstanceAs (IsEmpty (Set.Icc (0 : ℝ) 1 × (emptyBordism (empty 1) (empty 1)).carrier))
    exact ⟨fun w => isEmptyElim w, fun p => isEmptyElim p⟩
  · have : ConnectedSpace (closedOfManifold C₀).carrier :=
      (closedOfManifoldDiffeomorph C₀).surjective.connectedSpace
        (closedOfManifoldDiffeomorph C₀).continuous
    obtain ⟨V₁, hV₁⟩ := exists_componentwise_bounding_of_connected (closedOfManifold C₀)
    obtain ⟨V₂, hV₂⟩ := hN
    let ψ : (CSig.closedSum (closedOfManifold C₀) (closedOfManifold N)).carrier
        ≃ₘ^∞⟮𝓡∂ (1 + 1), 𝓡∂ (1 + 1)⟯ (closedOfManifold (C₀.sum N)).carrier :=
      (Diffeomorph.sumCongrModel (closedOfManifoldDiffeomorph C₀).symm
        (closedOfManifoldDiffeomorph N).symm).trans (closedOfManifoldDiffeomorph (C₀.sum N))
    refine exists_componentwise_bounding_of_diffeomorph ψ ?_
      ⟨CSig.boundingSum V₁ V₂, ?_⟩
    · exact ((preserves_closedOfManifoldDiffeomorph C₀).2.sumMap
        (preserves_closedOfManifoldDiffeomorph N).2).diffeomorph_trans
        (preserves_closedOfManifoldDiffeomorph (C₀.sum N)).1
    · refine (congrArg IsComponentwise (funext fun p => ?_)).mp (hV₁.sumMap hV₂)
      cases p <;> rfl

end BordismPresentation.SignatureLayer
