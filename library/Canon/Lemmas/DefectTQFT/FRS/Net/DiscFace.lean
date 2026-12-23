/-
An open set of a surface which is homeomorphic to the plane is a disc face.
-/
import Canon.Lemmas.DefectTQFT.FRS.Net.CommonCores
import Canon.Lemmas.DefectTQFT.FRS.Net.Independence
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.Surface.PlaneCylinderType
import Canon.Lemmas.Surface.PuncturedClassification

/-!
# Faces homeomorphic to the plane

The faces of a decomposition are asked to be homeomorphic to `ℝ × ℝ`.  By the smooth
classification of punctured surfaces such a face is diffeomorphic to a round disc, so it is the
domain of a chart of the smooth structure: it is a disc face (`DefectTQFT.Net.IsDiscFace`).  Hence
two nets through the marks with such faces are related by moves away from the interior marks and
moves at them (`DefectTQFT.Net.related_of_planeFaces`): the latter give both nets common cores.
-/

open Set Metric Topology Filter TopologicalSpace
open scoped Manifold ContDiff

namespace DefectTQFT.Net

noncomputable section

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  [IsManifold (𝓡∂ 2) ∞ X]

/-- The product of two lines is the Euclidean plane. -/
def prodHomeomorphPlane : ℝ × ℝ ≃ₜ Plane :=
  Homeomorph.finTwoArrow.symm.trans (EuclideanSpace.equiv (Fin 2) ℝ).toHomeomorph.symm

/-- **A face homeomorphic to the plane is a disc face.** -/
theorem isDiscFace_of_homeomorph (o : Manifold.Orientation (𝓡∂ 2) X) {F : Set X} (hF : IsOpen F)
    (e : F ≃ₜ ℝ × ℝ) : IsDiscFace F := by
  classical
  -- the round disc, in the half plane
  set c : Plane := !₂[2, 0] with hc
  have hball : ball c 1 ⊆ range (𝓡∂ 2) := fun z hz => by
    rw [range_modelWithCornersEuclideanHalfSpace]
    have h1 : dist (z 0) (c 0) ≤ dist z c := PiLp.dist_apply_le z c 0
    have h2 : dist z c < 1 := hz
    have h3 : c 0 = 2 := by simp [hc]
    rw [Real.dist_eq, h3] at h1
    show 0 ≤ z 0
    linarith [(abs_le.1 h1).1]
  let B : Opens (EuclideanHalfSpace 2) :=
    ⟨(𝓡∂ 2) ⁻¹' ball c 1, isOpen_ball.preimage (𝓡∂ 2).continuous⟩
  let U : Opens X := ⟨F, hF⟩
  -- both are planes
  have hB : Surface.IsOfType B 0 0 1 := by
    let toB : ball c 1 ≃ₜ B :=
      { toFun := fun z => ⟨(𝓡∂ 2).symm z,
          show (𝓡∂ 2) ((𝓡∂ 2).symm z) ∈ ball c 1 by rw [(𝓡∂ 2).right_inv (hball z.2)]; exact z.2⟩
        invFun := fun q => ⟨(𝓡∂ 2) q, q.2⟩
        left_inv := fun z => Subtype.ext ((𝓡∂ 2).right_inv (hball z.2))
        right_inv := fun q => Subtype.ext ((𝓡∂ 2).left_inv _)
        continuous_toFun :=
          ((𝓡∂ 2).continuous_symm.comp continuous_subtype_val).subtype_mk _
        continuous_invFun := ((𝓡∂ 2).continuous.comp continuous_subtype_val).subtype_mk _ }
    let toSource : Plane ≃ₜ (OpenPartialHomeomorph.univBall c 1).source :=
      (Homeomorph.Set.univ Plane).symm.trans
        (Homeomorph.setCongr (OpenPartialHomeomorph.univBall_source c 1).symm)
    let toBall : Plane ≃ₜ ball c 1 :=
      (toSource.trans (OpenPartialHomeomorph.univBall c 1).toHomeomorphSourceTarget).trans
        (Homeomorph.setCongr (OpenPartialHomeomorph.univBall_target c one_pos))
    exact Surface.isOfType_plane.of_homeomorph (toBall.trans toB)
  have hU : Surface.IsOfType U 0 0 1 :=
    Surface.isOfType_plane.of_homeomorph ((e.trans prodHomeomorphPlane).symm)
  obtain ⟨Φ, -⟩ := Surface.exists_diffeomorph_of_isOfType_punctured (o.restrictOpens U)
    ((Manifold.Orientation.ofModel (𝓡∂ 2) (Module.finBasis ℝ Plane).orientation).restrictOpens B)
    hU hB
  have hUn : Nonempty U := ⟨e.symm (0, 0)⟩
  have hBn : Nonempty B := hUn.map Φ
  let φ : OpenPartialHomeomorph X (EuclideanHalfSpace 2) :=
    ((U.openPartialHomeomorphSubtypeCoe hUn).symm ≫ₕ Φ.toHomeomorph.toOpenPartialHomeomorph) ≫ₕ
      B.openPartialHomeomorphSubtypeCoe hBn
  have hsrc : φ.source = F := by
    simp [φ, U]
  have htgt : φ.target = (𝓡∂ 2) ⁻¹' ball c 1 := by
    show φ.target = (B : Set (EuclideanHalfSpace 2))
    simp [φ]
  have hφ : ∀ p : U, φ (p : X) = (Φ p : EuclideanHalfSpace 2) := fun p => by
    show (Φ ((U.openPartialHomeomorphSubtypeCoe hUn).symm
      (U.openPartialHomeomorphSubtypeCoe hUn p)) : EuclideanHalfSpace 2) = Φ p
    rw [(U.openPartialHomeomorphSubtypeCoe hUn).left_inv (by simp)]
  have hφs : ∀ q : B, φ.symm (q : EuclideanHalfSpace 2) = (Φ.symm q : X) := fun q => by
    show (Φ.symm ((B.openPartialHomeomorphSubtypeCoe hBn).symm
      (B.openPartialHomeomorphSubtypeCoe hBn q)) : X) = Φ.symm q
    rw [(B.openPartialHomeomorphSubtypeCoe hBn).left_inv (by simp)]
  refine ⟨φ, c, ?_, by simp [hc], hsrc, ?_⟩
  · refine φ.mem_maximalAtlas_of_contMDiffOn (fun x hx => ?_) (fun y hy => ?_)
    · rw [hsrc] at hx
      refine ContMDiffAt.contMDiffWithinAt ((contMDiffAt_subtype_iff (x := (⟨x, hx⟩ : U))).1 ?_)
      exact ((contMDiff_subtype_val.comp Φ.contMDiff) _).congr_of_eventuallyEq
        (Eventually.of_forall hφ)
    · rw [htgt] at hy
      refine ContMDiffAt.contMDiffWithinAt ((contMDiffAt_subtype_iff (x := (⟨y, hy⟩ : B))).1 ?_)
      exact ((contMDiff_subtype_val.comp Φ.symm.contMDiff) _).congr_of_eventuallyEq
        (Eventually.of_forall hφs)
  · rw [OpenPartialHomeomorph.extend_target, htgt]
    ext z
    refine ⟨fun hz => ?_, fun hz => ⟨?_, hball hz⟩⟩
    · have h : (𝓡∂ 2) ((𝓡∂ 2).symm z) ∈ ball c 1 := hz.1
      rwa [(𝓡∂ 2).right_inv hz.2] at h
    · show (𝓡∂ 2) ((𝓡∂ 2).symm z) ∈ ball c 1
      rwa [(𝓡∂ 2).right_inv (hball hz)]

/-- **Independence of the decomposition.** Two nets through the marks whose faces are homeomorphic
to the plane are related by moves in discs without interior marks and by moves at the interior
marks in discs concentric with given ones. -/
theorem related_of_planeFaces [T2Space X] [CompactSpace X]
    (o : Manifold.Orientation (𝓡∂ 2) X) {Z : X → Disc X} {M T T' : Set X} (hM : M.Finite)
    (hZ : ∀ m ∈ M, m ∉ (𝓡∂ 2).boundary X → (Z m).centrePt = m) (hT : IsNet T) (hT' : IsNet T') (hMT : M ⊆ T) (hMT' : M ⊆ T')
    (hfaces : ∀ x ∉ T, Nonempty (connectedComponentIn Tᶜ x ≃ₜ ℝ × ℝ))
    (hfaces' : ∀ x ∉ T', Nonempty (connectedComponentIn T'ᶜ x ≃ₜ ℝ × ℝ)) :
    RelatedNear Z M T T' := by
  have : LocallyConnectedSpace X :=
    ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) X
  obtain ⟨T₁, T₁', B, O, O₀, ⟨hn, -, hBT, hTB, hr, hf⟩, ⟨hn', -, hBT', hTB', hr', hf'⟩,
    hB, hO, hO₀, hOO, hOB, hO₀B, hMO, hMB, hloc⟩ :=
    exists_commonCores hM hZ hT hT' hMT hMT' hfaces hfaces'
  have hMB' : M ⊆ B := fun m hm => by
    by_cases hb : m ∈ (𝓡∂ 2).boundary X
    exacts [hB.boundary_subset hb, hMB ⟨hm, hb⟩]
  refine (hr.trans _ _ _ (Related.relatedNear ?_)).trans _ _ _ (hr'.symm _ _)
  exact related_of_discFaces hM hn hn' hB hBT hBT' hMB' hTB hTB' hO hO₀ hOO hOB hO₀B hMO hloc
    (fun x hx => (hf x hx).elim
      (isDiscFace_of_homeomorph o hn.isClosed.isOpen_compl.connectedComponentIn))
    (fun x hx => (hf' x hx).elim
      (isDiscFace_of_homeomorph o hn'.isClosed.isOpen_compl.connectedComponentIn))

end

end DefectTQFT.Net
