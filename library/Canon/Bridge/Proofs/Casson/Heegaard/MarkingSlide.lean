/-
Sliding the puncture of a Heegaard surface from one side chart to another.
-/
import Canon.Bridge.Proofs.Casson.Heegaard.MarkingPuncture
import Canon.Lemmas.FundamentalGroup.FreeLoopHomotopy
import Canon.Other.Proofs.Lemmas.Manifold.BasePointPath
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.MarkingUnique

/-!
# Sliding the puncture

An isotopy of the Heegaard surface carries any point to any other and preserves the sense. So the
groups of the surface less two points correspond, compatibly with the surface up to a path, and
the small circles of side charts about the points, of either sense, correspond.

## Main results

* `Bridge.isPositiveAt_comp_plane`: the image of the plane of a side chart under a map that
  preserves the sense is positive.
* `Bridge.exists_slide`
-/

noncomputable section

open Set Filter Topology Function
open scoped Manifold ContDiff ComplexConjugate unitInterval
open FundamentalGroup (RepresentsLoop fundamentalGroupMulEquivOfPath)
open Canon.CassonHeegaard (IsSideChart PreservesSense sideOrientation)

namespace Bridge

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {H₁ H₂ : Set M} {g : ℕ}
  [T2Space M] [ConnectedSpace M] {φ φ' : EuclideanSpace ℝ (Fin 3) → M}

/-- The image of the plane of a side chart under a map that preserves the sense is positive. -/
theorem isPositiveAt_comp_plane (hs : Canon.IsHeegaardSplitting g H₁ H₂)
    {f : ↥(H₁ ∩ H₂) → ↥(H₁ ∩ H₂)} (hf : Continuous f)
    (hp : PreservesSense o.toOther H₁ H₂ f) (h : IsSideChart o.toOther H₁ H₂ φ) (z : ℂ) :
    (sideOrientation o.toOther hs).IsPositiveAt (f ∘ h.plane) z := by
  refine ⟨(Canon.CassonHeegaard.isClosedTopologicalManifold_inter o.toOther hs).interior_eq_univ ▸
    mem_univ _, (hf.comp h.isOpenEmbedding_plane.continuous).continuousAt, ?_⟩
  rintro _ ⟨χ, k, rfl⟩ hz
  set c := Complex.orthonormalBasisOneI.repr
  have hc : ∀ {φ : EuclideanSpace ℝ (Fin 3) → M} (h : IsSideChart o.toOther H₁ H₂ φ) (w : ℂ),
      h.planeChart (c w) = h.plane w := @fun φ h w => by
    refine Subtype.ext (show φ _ = φ _ from congrArg φ ?_)
    simp [Canon.CassonHeegaard.planePoint, c, Complex.orthonormalBasisOneI_repr_apply]
  obtain ⟨w, hw⟩ : f (h.plane z) ∈ range k.plane := by simpa using hz
  have hrd : ∀ v, f (h.planeChart v) ∈ range k.plane →
      c ((k.isOpenEmbedding_plane.toOpenPartialHomeomorph k.plane).symm (f (h.plane (c.symm v)))) =
        k.surfaceChart.symm (f (h.planeChart v)) := by
    rintro v ⟨u, hu⟩
    rw [← hc h, c.apply_symm_apply, ← hu]
    nth_rw 2 [← hc k]
    rw [k.symm_planeChart, IsOpenEmbedding.toOpenPartialHomeomorph_left_inv]
  refine Canon.isOrientationPreservingAt_iff.2 ((Canon.isOrientationPreservingAt_iff.1
    (hp h k (v := c z) (v' := c w) (by rw [hc h, hc k, hw]))).congr ?_)
  filter_upwards [(hf.comp h.isOpenEmbedding_planeChart.continuous).continuousAt.preimage_mem_nhds
    (k.isOpenEmbedding_plane.isOpen_range.mem_nhds
      (show f (h.planeChart (c z)) ∈ range k.plane from ⟨w, hw.trans (congrArg f (hc h z).symm)⟩))]
    with v hv using (hrd v hv).symm

omit [T2Space M] [ConnectedSpace M] in
/-- The circle of the plane after conjugation is represented by the inverses of the
representatives of the circle of the plane. -/
theorem representsLoop_boundaryPlane_iff (h : IsSideChart o.toOther H₁ H₂ φ) {y : ↥(H₁ ∩ H₂)}
    (hy : h.plane 0 = y) (hy' : boundaryPlane h 0 = y) {x : ({y}ᶜ : Set ↥(H₁ ∩ H₂))}
    {u : FundamentalGroup ({y}ᶜ : Set ↥(H₁ ∩ H₂)) x} :
    RepresentsLoop u (planeCircle (isOpenEmbedding_boundaryPlane h) hy') ↔
      RepresentsLoop u⁻¹ (planeCircle h.isOpenEmbedding_plane hy) := by
  have hz : ∀ z : Circle, planeCircle (isOpenEmbedding_boundaryPlane h) hy' z =
      planeCircle h.isOpenEmbedding_plane hy z⁻¹ := fun z =>
    Subtype.ext (congrArg h.plane (Circle.coe_inv_eq_conj z).symm)
  refine ⟨fun hu => hu.inv fun z => by rw [hz, inv_inv], fun hu => ?_⟩
  rw [← inv_inv u]
  exact hu.inv hz

/-- Between the groups of the surface less the centres of two side charts there is an isomorphism
that follows a path in the surface and carries the circles of either sense about the one centre
to those about the other. -/
theorem exists_slide (hs : Canon.IsHeegaardSplitting g H₁ H₂)
    (h : IsSideChart o.toOther H₁ H₂ φ) (h' : IsSideChart o.toOther H₁ H₂ φ')
    {y y' : ↥(H₁ ∩ H₂)} (hy : h.plane 0 = y) (hy' : h'.plane 0 = y')
    (hb : boundaryPlane h 0 = y) (hb' : boundaryPlane h' 0 = y') (x : ({y}ᶜ : Set ↥(H₁ ∩ H₂))) :
    ∃ (x' : ({y'}ᶜ : Set ↥(H₁ ∩ H₂)))
      (E : FundamentalGroup ({y}ᶜ : Set ↥(H₁ ∩ H₂)) x ≃*
        FundamentalGroup ({y'}ᶜ : Set ↥(H₁ ∩ H₂)) x')
      (τ : Path (x : ↥(H₁ ∩ H₂)) (x' : ↥(H₁ ∩ H₂))),
      (∀ u, FundamentalGroup.map
          (⟨Subtype.val, continuous_subtype_val⟩ : C(({y'}ᶜ : Set ↥(H₁ ∩ H₂)), ↥(H₁ ∩ H₂))) x'
          (E u) = fundamentalGroupMulEquivOfPath τ (FundamentalGroup.map
            (⟨Subtype.val, continuous_subtype_val⟩ : C(({y}ᶜ : Set ↥(H₁ ∩ H₂)), ↥(H₁ ∩ H₂)))
            x u)) ∧
      (∀ u, RepresentsLoop u (planeCircle h.isOpenEmbedding_plane hy) →
        RepresentsLoop (E u) (planeCircle h'.isOpenEmbedding_plane hy')) ∧
      ∀ u, RepresentsLoop u (planeCircle (isOpenEmbedding_boundaryPlane h) hb) →
        RepresentsLoop (E u) (planeCircle (isOpenEmbedding_boundaryPlane h') hb') := by
  have : ConnectedSpace ↥(H₁ ∩ H₂) := isConnected_iff_connectedSpace.1 hs.isConnected_inter
  obtain ⟨H, f, hinj, hH0, hH1, hfy⟩ := Canon.CassonHeegaard.exists_isotopy_apply_eq
    (Canon.CassonHeegaard.isClosedTopologicalManifold_inter o.toOther hs) y y'
  have hfs : PreservesSense o.toOther H₁ H₂ f := by
    rw [show (f : ↥(H₁ ∩ H₂) → ↥(H₁ ∩ H₂)) = fun z => H (1, z) from funext fun z => (hH1 z).symm]
    exact PreservesSense.of_isotopy hs H hinj hH0
  -- the isotopy between the complements of the points
  let e : ({y}ᶜ : Set ↥(H₁ ∩ H₂)) ≃ₜ ({y'}ᶜ : Set ↥(H₁ ∩ H₂)) :=
    f.subtype fun z => by
      show z ≠ y ↔ f z ≠ y'
      rw [← hfy]
      exact f.injective.ne_iff.symm
  set Fc : C(({y}ᶜ : Set ↥(H₁ ∩ H₂)), ({y'}ᶜ : Set ↥(H₁ ∩ H₂))) := ⟨e, e.continuous⟩
  let E := MulEquiv.ofBijective _ (Canon.fundamentalGroup_map_bijective_of_homeomorph e x)
  let τ : Path (x : ↥(H₁ ∩ H₂)) (f x) :=
    (⟨H, hH0, hH1⟩ : (ContinuousMap.id ↥(H₁ ∩ H₂)).Homotopy
      (f : C(↥(H₁ ∩ H₂), ↥(H₁ ∩ H₂)))).evalAt _
  have hpos : ∀ u, RepresentsLoop u (planeCircle h.isOpenEmbedding_plane hy) →
      RepresentsLoop (E u) (planeCircle h'.isOpenEmbedding_plane hy') := fun u hu => by
    refine RepresentsLoop.of_homotopic ((congrArg (RepresentsLoop _) ?_).mp (hu.map Fc))
      (homotopic_planeCircle_of_isPositiveAt h'.isOpenEmbedding_plane
        (f.isOpenEmbedding.comp h.isOpenEmbedding_plane) hy'
        (show f (h.plane 0) = y' by rw [hy, hfy])
        (h'.isPositiveAt_plane hs 0) (isPositiveAt_comp_plane hs f.continuous hfs h 0))
    exact ContinuousMap.ext fun z => rfl
  refine ⟨e x, E, τ, fun u => ?_, hpos, fun u hu => ?_⟩
  · refine Eq.trans ?_ (Canon.CassonHeegaard.map_eq_equivOfPath_track H f hH0 hH1 _ _)
    let val : C(({y}ᶜ : Set ↥(H₁ ∩ H₂)), ↥(H₁ ∩ H₂)) := ⟨Subtype.val, continuous_subtype_val⟩
    let fc : C(↥(H₁ ∩ H₂), ↥(H₁ ∩ H₂)) := ⟨f, f.continuous⟩
    refine (Canon.fundamentalGroup_map_comp _ Fc u).symm.trans ?_
    exact Canon.fundamentalGroup_map_comp fc val u
  · rw [representsLoop_boundaryPlane_iff h' hy' hb', ← map_inv]
    exact hpos _ ((representsLoop_boundaryPlane_iff h hy hb).1 hu)

end Bridge
