/-
A drawing in a manifold pulled back to space through a surgery gluing.
-/
import Canon.Bridge.Proofs.CGP.PresentationLink
import Canon.Bridge.Proofs.Surgery.Gluing
import Canon.Lemmas.CGP.Modification.DiscWinding
import Canon.Lemmas.CGP.Union.Drawing
import Canon.Lemmas.Manifold.AvoidCurves
import Canon.Lemmas.Manifold.ImplantOn
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.RibbonGraph.DiagramMap
import Canon.Lemmas.RibbonGraph.HeightMaps
import Canon.Lemmas.RibbonGraph.InManifold
import Canon.Lemmas.RibbonGraph.Juxtaposition
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Existence

/-!
# Drawings pulled back to space

A drawing whose points are images of points off the link under the map of a surgery gluing is
carried back to space by a smooth map that is injective with positive determinant near the
drawing.

## Main results

* `RibbonGraphB.Figure.image_map_of_eventuallyEq`: the image of a moved figure.
* `RibbonGraphB.Diagram.support_mapSpace`
* `CGP.exists_pullback_chart`, `CGP.exists_pullback`: the map back to space.
-/

noncomputable section

open CategoryTheory Set Function Filter
open scoped Manifold ContDiff Topology

universe u

namespace RibbonGraphB

variable {C : Type*} [Category C] [MonoidalCategory C] [RightRigidCategory C]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

omit [MonoidalCategory C] [RightRigidCategory C] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- **The image of a moved figure** is the image of the figure under a map that agrees with the
composite near its ribbons and on its coupons, in any model. -/
theorem Figure.image_map_of_eventuallyEq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [ChartedSpace H M]
    {f h : ℝ × ℝ × ℝ → M} {Θ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (F : Figure C)
    (hΘ : ∀ z ∈ F.1, DifferentiableAt ℝ Θ z.1)
    (hf : ∀ z ∈ F.1, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) I f (Θ z.1))
    (heq : ∀ z ∈ F.1, (f ∘ Θ) =ᶠ[𝓝 z.1] h)
    (hsq : ∀ w ∈ F.2, ∀ q, f (Θ (w.1 q)) = h (w.1 q)) :
    Figure.image I f (F.map Θ) = Figure.image I h F := by
  refine Prod.ext ?_ ?_
  · show _ '' (_ '' F.1) = _ '' F.1
    rw [image_image]
    refine image_congr fun z hz => ?_
    have h1 : mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I h z.1 =
        (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I f (Θ z.1)).comp (fderiv ℝ Θ z.1) := by
      rw [← (heq z hz).mfderiv_eq, mfderiv_comp z.1 (hf z hz) (hΘ z hz).mdifferentiableAt,
        mfderiv_eq_fderiv]
      rfl
    have h2 : f (Θ z.1) = h z.1 := (heq z hz).self_of_nhds
    refine Sigma.ext h2 (heq_of_eq ?_)
    simp only [h1]
    rfl
  · ext w
    simp only [Figure.image, Figure.map, mem_ofPred_eq, exists_mem_image]
    constructor
    · rintro ⟨w₀, hw₀, h1, h2⟩
      refine ⟨w₀, hw₀, h1, ?_⟩
      rwa [show f ∘ (Θ ∘ w₀.1) = h ∘ w₀.1 from funext (hsq w₀ hw₀)] at h2
    · rintro ⟨w₀, hw₀, h1, h2⟩
      refine ⟨w₀, hw₀, h1, ?_⟩
      rwa [show f ∘ (Θ ∘ w₀.1) = h ∘ w₀.1 from funext (hsq w₀ hw₀)]

namespace Diagram

variable {A B A' B' X Y : Boundary C}

variable {Θ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}

/-- The points of a moved diagram are the moved points. -/
theorem support_mapSpace (D : Diagram A B) (hΘ : ContDiff ℝ ∞ Θ) (hinj : InjOn Θ D.support)
    (hcube : ∀ q ∈ D.support, q ∈ openCube → Θ q ∈ openCube)
    (hface : ∀ top, ∀ a ∈ (if top then B else A).pts,
      ∀ᶠ q in 𝓝 ((a.1.1, a.1.2, level top) : ℝ × ℝ × ℝ), Θ q = q)
    (hstrand : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, LinearIndependent ℝ
      ![fderiv ℝ Θ (D.strand r s) (deriv (D.strand r) s),
        fderiv ℝ Θ (D.strand r s) (D.framing r s)])
    (hdet : ∀ c, ∀ q ∈ unitSquare, 0 < det3 (fderiv ℝ Θ (D.plaque c q) (1, 0, 0))
      (fderiv ℝ Θ (D.plaque c q) (0, 1, 0)) (fderiv ℝ Θ (D.plaque c q) (0, 0, 1)))
    (hup : ∀ c, ∀ q ∈ unitSquare,
      0 < (fderiv ℝ Θ (D.plaque c q) (fderiv ℝ (D.plaque c) q (0, 1))).2.2) :
    (D.mapSpace hΘ hinj hcube hface hstrand hdet hup).support = Θ '' D.support := by
  simp only [support, image_union, image_iUnion, image_image]
  rfl

end Diagram

end RibbonGraphB

namespace CGP

open Canon RibbonGraphB Metric

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {X₀ : ClosedOrientedManifold 3}

/-- **A chart pulled back through a surgery gluing**: near a compact set of its domain, a smooth
map of space into the exterior of the link, injective with positive determinant, that the gluing
carries to the chart. -/
theorem exists_pullback_chart {e : X₀.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M}
    (he : IsOrientationPreserving X₀.orientation o.toOther e)
    {N : Set (ℝ × ℝ × ℝ)} (hN : IsOpen N) {χ : ℝ × ℝ × ℝ → M}
    (hχ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ∞ χ N) (hinj : InjOn χ N)
    (hor : ∀ p ∈ N, spaceManifoldOrientation.PreservesAt o χ p)
    {S₀ : Set (ℝ × ℝ × ℝ)} (hS₀ : IsCompact S₀) (hS₀N : S₀ ⊆ N) {L : Canon.Link}
    {τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}
    {ψ : SphereThree → X₀.carrier} {σ : Fin L.numComponents → ℝ × ℂ → X₀.carrier}
    (g : L.IsSurgeryGluing X₀.orientation τ ψ σ)
    (hcov : ∀ q ∈ S₀, ∃ x ∉ L.image, e (ψ (toSphereThree x)) = χ q) :
    ∃ (Θ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (V : Set (ℝ × ℝ × ℝ)), ContDiff ℝ ∞ Θ ∧ IsOpen V ∧
      S₀ ⊆ V ∧ InjOn Θ V ∧
      (∀ q ∈ V, 0 < det3 (fderiv ℝ Θ q (1, 0, 0)) (fderiv ℝ Θ q (0, 1, 0))
        (fderiv ℝ Θ q (0, 0, 1))) ∧
      ∀ q ∈ V, Skein.ofCoords3 (Θ q) ∉ L.image ∧
        e (ψ (toSphereThree (Skein.ofCoords3 (Θ q)))) = χ q := by
  classical
  set o₀ := Manifold.Orientation.ofOther X₀.orientation
  have he' : o₀.Preserves o e := (Manifold.Orientation.preserves_toOther_iff o₀ o e).1
    (by rwa [Manifold.Orientation.toOther_ofOther])
  set S : Set (ℝ × ℝ × ℝ) := Skein.ofCoords3 ⁻¹' L.imageᶜ
  have hS : IsOpen S :=
    L.isCompact_image.isClosed.isOpen_compl.preimage Skein.ofCoords3.continuous
  let j : ℝ × ℝ × ℝ → SphereThree := fun y => Knot.stereoInv (Skein.ofCoords3 y)
  let f : ℝ × ℝ × ℝ → M := fun y => e (ψ (j y))
  have hout : ∀ y ∈ S, j y ∉ L.sphereImage := fun y hy hm => hy <| by
    rw [show j y = toSphereThree (Skein.ofCoords3 y) from
      (congrFun Knot.toSphereThree_eq_stereoInv _).symm] at hm
    exact toSphereThree_injective.mem_set_image.1 hm
  have hfinj : InjOn f S := fun y hy y' hy' h => injective_stereoInv_ofCoords3
    (g.exterior_injective (hout y hy) (hout y' hy') (e.injective h))
  have hψd : ∀ y ∈ S, MDifferentiableAt (𝓡 3) (𝓡 3) ψ (j y) := fun y hy =>
    (g.exterior_localDiffeomorph _ (hout y hy)).mdifferentiableAt (by simp)
  have hjd : ∀ y, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) j y := fun y =>
    (contMDiff_stereoInv_ofCoords3 y).mdifferentiableAt (by simp)
  have hfp : ∀ y ∈ S, spaceManifoldOrientation.PreservesAt o f y := fun y hy =>
    (he' _).comp ((g.preservesAt_exterior (hout y hy)).comp (preserves_stereoInv_ofCoords3 y)
      (hψd y hy) (hjd y)) (e.mdifferentiable (by simp) _) ((hψd y hy).comp y (hjd y))
  have hfsmooth : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ∞ f S := fun y hy =>
    (e.contMDiff.contMDiffAt.comp y ((g.exterior_localDiffeomorph _ (hout y hy)).contMDiffAt.comp y
      (contMDiff_stereoInv_ofCoords3 y))).contMDiffWithinAt
  have hfl : ∀ y ∈ S, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ∞ f y := fun y hy => by
    obtain ⟨A, hA, -⟩ := hfp y hy
    refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint ?_ ?_
    · filter_upwards [hS.mem_nhds hy] with y' hy'
      exact hfsmooth.contMDiffAt (hS.mem_nhds hy')
    rw [show ⇑(mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) f y) = A from funext fun v => (hA v).symm]
    exact A.bijective
  -- the chart followed by the inverse
  set W := N ∩ χ ⁻¹' (f '' S)
  have hWo : IsOpen W := hχ.continuousOn.isOpen_inter_preimage hN
    (Manifold.isOpen_image_of_isLocalDiffeomorphAt hS hfl)
  have hsupp : S₀ ⊆ W := fun q hq => by
    obtain ⟨x, hx, hxq⟩ := hcov q hq
    refine ⟨hS₀N hq, Knot.coords3 x, ?_, ?_⟩
    · rwa [mem_preimage, Skein.ofCoords3_coords3]
    · show e (ψ (Knot.stereoInv _)) = _
      rw [Skein.ofCoords3_coords3, ← Knot.toSphereThree_eq_stereoInv, hxq]
  set inv := invFunOn f S
  set h := inv ∘ χ
  have hmem : ∀ q ∈ W, h q ∈ S ∧ f (h q) = χ q := fun q hq =>
    ⟨invFunOn_mem hq.2, invFunOn_eq hq.2⟩
  have hinv : ∀ q ∈ W, IsLocalDiffeomorphAt (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ inv (χ q) := fun q hq => by
    obtain ⟨y, hy, hyq⟩ := hq.2
    exact hyq ▸ Manifold.isLocalDiffeomorphAt_invFunOn hS hfinj hy (hfl y hy)
  have hchart : ∀ q ∈ W, ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ∞ χ q := fun q hq =>
    hχ.contMDiffAt (hN.mem_nhds hq.1)
  have hh : ∀ q ∈ W, ContDiffAt ℝ ∞ h q := fun q hq =>
    contMDiffAt_iff_contDiffAt.1 ((hinv q hq).contMDiffAt.comp q (hchart q hq))
  have hinvp : ∀ q ∈ W, o.PreservesAt spaceManifoldOrientation inv (χ q) := fun q hq => by
    obtain ⟨y, hy, hyq⟩ := hq.2
    have hid : (inv ∘ f) =ᶠ[𝓝 y] id := by
      filter_upwards [hS.mem_nhds hy] with y' hy'
      exact hfinj.leftInvOn_invFunOn hy'
    rw [← hyq]
    refine Manifold.Orientation.PreservesAt.of_comp_right (hfp y hy) ?_ ?_
      ((hfl y hy).mdifferentiableAt (by simp))
    · exact (Manifold.Orientation.preservesAt_id _ y).congr_of_eventuallyEq hid.symm
    · rw [hyq]
      exact (hinv q hq).mdifferentiableAt (by simp)
  have hdet : ∀ q ∈ W, 0 < det3 (fderiv ℝ h q (1, 0, 0)) (fderiv ℝ h q (0, 1, 0))
      (fderiv ℝ h q (0, 0, 1)) := fun q hq => by
    refine det3_fderiv_pos_of_preservesAt_space ?_
    exact (hinvp q hq).comp (hor q hq.1)
      ((hinv q hq).mdifferentiableAt (by simp)) ((hchart q hq).mdifferentiableAt (by simp))
  -- cut off
  obtain ⟨K, hK, hsK, hKW⟩ := exists_compact_between hS₀ hWo hsupp
  obtain ⟨ρ, C', hρ, hC', hC'W, hρ1, hρ0⟩ := Manifold.exists_cutoff_of_isCompact hK hWo hKW
  have heq : ∀ q ∈ interior K, (fun z => ρ z • h z) =ᶠ[𝓝 q] h := fun q hq => by
    filter_upwards [isOpen_interior.mem_nhds hq] with z hz
    rw [hρ1 z (interior_subset hz), one_smul]
  refine ⟨fun z => ρ z • h z, interior K, contDiff_iff_contDiffAt.2 fun z => ?_, isOpen_interior,
    hsK, ?_, ?_, ?_⟩
  · by_cases hz : z ∈ W
    · exact hρ.contDiffAt.smul (hh z hz)
    · refine (contDiffAt_const (c := (0 : ℝ × ℝ × ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hC'.isClosed.isOpen_compl.mem_nhds fun hz' => hz (hC'W hz')] with y hy
      rw [hρ0 y hy, zero_smul]
  · intro q hq q' hq' hqq
    simp only [hρ1 q (interior_subset hq), hρ1 q' (interior_subset hq'), one_smul] at hqq
    have hqW := hKW (interior_subset hq)
    have hq'W := hKW (interior_subset hq')
    exact hinj hqW.1 hq'W.1
      ((hmem q hqW).2.symm.trans ((congrArg f hqq).trans (hmem q' hq'W).2))
  · intro q hq
    rw [(heq q hq).fderiv_eq]
    exact hdet q (hKW (interior_subset hq))
  · intro q hq
    simp only [hρ1 q (interior_subset hq), one_smul]
    refine ⟨(hmem q (hKW (interior_subset hq))).1, ?_⟩
    rw [Knot.toSphereThree_eq_stereoInv]
    exact (hmem q (hKW (interior_subset hq))).2

/-- **A drawing pulled back through a surgery gluing**: near the drawing, a smooth map of space
into the exterior of the link, injective with positive determinant, that the gluing carries to
the chart of the drawing. -/
theorem exists_pullback {e : X₀.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M}
    (he : IsOrientationPreserving X₀.orientation o.toOther e)
    {C : Type*} [Category C] [MonoidalCategory C] [RightRigidCategory C]
    (P : InManifold.Drawing C o) {L : Canon.Link}
    {τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}
    {ψ : SphereThree → X₀.carrier} {σ : Fin L.numComponents → ℝ × ℂ → X₀.carrier}
    (g : L.IsSurgeryGluing X₀.orientation τ ψ σ)
    (hcov : ∀ q ∈ P.diagram.support,
      ∃ x ∉ L.image, e (ψ (toSphereThree x)) = P.chart q) :
    ∃ (Θ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (V : Set (ℝ × ℝ × ℝ)), ContDiff ℝ ∞ Θ ∧ IsOpen V ∧
      P.diagram.support ⊆ V ∧ InjOn Θ V ∧
      (∀ q ∈ V, 0 < det3 (fderiv ℝ Θ q (1, 0, 0)) (fderiv ℝ Θ q (0, 1, 0))
        (fderiv ℝ Θ q (0, 0, 1))) ∧
      ∀ q ∈ V, Skein.ofCoords3 (Θ q) ∉ L.image ∧
        e (ψ (toSphereThree (Skein.ofCoords3 (Θ q)))) = P.chart q :=
  exists_pullback_chart he P.isOpen_nhd P.contMDiffOn_chart P.injOn_chart P.preservesAt_chart
    P.diagram.isCompact_support P.support_subset_nhd g hcov

end CGP
