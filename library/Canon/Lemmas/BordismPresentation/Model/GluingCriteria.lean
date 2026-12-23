/-
The boundary of an oriented bordism between bordisms, and orientations near it.
-/
import Canon.Lemmas.Bordism.Oriented.TwoClassGlue
import Canon.Lemmas.Bordism.Oriented.TwoGluingUnique
import Canon.Lemmas.Bordism.TwoHGlue
import Canon.Lemmas.Bordism.TwoInterchange
import Canon.Lemmas.Bordism.TwoOrientation
import Canon.Lemmas.Bordism.TwoVGlue
import Canon.Lemmas.Bordism.Unoriented.TwoCornerCollarUnique

/-!
# The boundary of an oriented bordism between bordisms

## Main results

* `BordismPresentation.boundary_eq_faces`: the boundary is the union of the four faces.
* `BordismPresentation.preservesAt_of_collar`: orientations along a collar which a map respects.
-/

open scoped Manifold ContDiff Topology
open Set Function Manifold

noncomputable section

namespace BordismPresentation

open BordismB BordismB.TwoBordism

variable {m : ℕ} {M N P : ClosedOrientedManifold m} {S T U : BordismB M N}

/-- The boundary of an oriented bordism between bordisms is the union of its four faces. -/
theorem boundary_eq_faces (W : TwoBordism S T) :
    ((𝓡∂ 1).prod (𝓡∂ (m + 1))).boundary W.carrier =
      (range (fun p : S.carrier => W.sourceCollar (halfLineMk 0, p)) ∪
        range fun q : T.carrier => W.targetCollar (halfLineMk 0, q)) ∪
      (range (fun c : (BordismB.cylinder M).carrier => W.inCollar (halfLineMk 0, c)) ∪
        range fun c : (BordismB.cylinder N).carrier => W.outCollar (halfLineMk 0, c)) :=
  W.forget.boundary_eq_union_range

/-- A local diffeomorphism which carries a collar to a collar near a point and both of which
preserve (or both reverse) the orientations preserves orientation at that point. -/
theorem preservesAt_of_collar {F : Type} [TopologicalSpace F]
    [ChartedSpace (EuclideanHalfSpace (m + 1)) F] [IsManifold (𝓡∂ (m + 1)) ∞ F]
    {W W' : TwoBordism S T} {oF : Manifold.Orientation (𝓡∂ (m + 1)) F}
    {oW : Manifold.Orientation ((𝓡∂ 1).prod (𝓡∂ (m + 1))) W.carrier}
    {oW' : Manifold.Orientation ((𝓡∂ 1).prod (𝓡∂ (m + 1))) W'.carrier}
    {c : EuclideanHalfSpace 1 × F → W.carrier} {c' : EuclideanHalfSpace 1 × F → W'.carrier}
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞ c)
    (ho : (BordismB.halfLine.prod oF).Preserves oW c)
    (ho' : (BordismB.halfLine.prod oF).Preserves oW' c')
    (e : W.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (m + 1)), (𝓡∂ 1).prod (𝓡∂ (m + 1))⟯ W'.carrier)
    {ε : ℝ} (hε : 0 < ε)
    (he : ∀ p : EuclideanHalfSpace 1 × F, p.1.1 0 < ε → e (c p) = c' p) (x : F) :
    oW.PreservesAt oW' e (c (halfLineMk 0, x)) := by
  have hopen : IsOpen {p : EuclideanHalfSpace 1 × F | p.1.1 0 < ε} :=
    isOpen_lt (continuous_halfLineCoord.comp continuous_fst) continuous_const
  have hmem : ((halfLineMk 0, x) : EuclideanHalfSpace 1 × F) ∈
      {p : EuclideanHalfSpace 1 × F | p.1.1 0 < ε} := by
    show halfLineCoord (halfLineMk 0) < ε
    rw [halfLineCoord_mk, max_self]
    exact hε
  exact Orientation.PreservesAt.of_comp_right (ho _)
    ((ho' _).congr_of_eventuallyEq
      (Filter.eventually_of_mem (hopen.mem_nhds hmem) fun p hp => (he p hp).symm))
    (e.mdifferentiable (by simp) _) ((hc _).mdifferentiableAt (by simp))

end BordismPresentation
