/-
The Haken surface of a class in first cohomology, smoothly embedded.
-/
import Canon.Bridge.Proofs.Manifold.Orientable
import Canon.Bridge.Proofs.Manifold3.SurfaceClass
import Canon.Bridge.Proofs.Surface.OfType
import Canon.Lemmas.BordismPresentation.Markings.Proofs.CollaredType
import Canon.Lemmas.Hyperbolic.VirtualProperties.Haken.SliceSurface
import Canon.Lemmas.Knot.SpanBordismLink
import Canon.Lemmas.Surface.FirstHomology
import Canon.Manifold3.Haken
import Canon.Manifold3.SufficientlyLarge.Proofs.Witnesses
import Canon.Other.Proofs.Lemmas.Manifold.SufficientlyLarge.Closed
import Canon.Surface.Basic
import Canon.Surface.Basic.Witnesses.TorusNotSphere

/-!
# The smooth Haken surface of a closed manifold with first cohomology

A non-trivial homomorphism of the fundamental group of a closed, orientable, irreducible smooth
3-manifold onto translations of the line has a surface; reduced by compressions and deletions it
is π₁-injective without sphere components.  Any component is a smoothly embedded closed orientable
surface of positive genus, and shows that the manifold is Haken.

## Main results

* `Surface.exists_isOfType_closed`: a compact connected orientable surface with plane charts is of
  type `(g, 0, 0)`.
* `Manifold3.isHaken_and_exists_surface_of_hom`: the Haken manifold and its smooth surface.
-/

open Set Metric Topology
open scoped Manifold ContDiff

noncomputable section

namespace Surface

/-- A compact connected orientable surface covered by plane charts is a closed orientable surface
of some genus. -/
theorem exists_isOfType_closed {Y : Type} [TopologicalSpace Y] [T2Space Y]
    [SecondCountableTopology Y] [CompactSpace Y] [ConnectedSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y] (hY : Canon.IsOrientableManifold 2 Y) :
    ∃ g : ℕ, IsOfType Y g 0 0 := by
  have hplane : Canon.HasPlaneCharts Y := fun y =>
    ⟨(chartAt (EuclideanSpace ℝ (Fin 2)) y).transHomeomorph
      Complex.orthonormalBasisOneI.repr.symm.toHomeomorph, mem_chart_source _ y⟩
  obtain ⟨g, n, h, -⟩ := BordismPresentation.Markings.exists_isOfType_of_collars
    (ι := Empty) hplane hY (κ := fun i => i.elim) (fun i => i.elim) (fun i => i.elim)
    (Q := univ) isCompact_univ isConnected_univ (fun i => i.elim)
    fun y _ => Or.inl (by simp)
  have h' : IsOfType Y g n 0 := h.of_homeomorph (Homeomorph.Set.univ Y)
  obtain rfl : n = 0 := h'.eq_zero_of_forall_isPlanarAt fun y =>
    ⟨chartAt _ y, mem_chart_source _ y⟩
  exact ⟨g, h'⟩

end Surface

namespace Manifold3

/-- **A non-trivial map of the fundamental group to the integers makes a closed orientable
irreducible 3-manifold Haken**, with an incompressible surface that is a smoothly embedded closed
orientable surface of genus at least 1 and injects on fundamental groups. -/
theorem isHaken_and_exists_surface_of_hom {M : Type} [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [ConnectedSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] [BoundarylessManifold (𝓡∂ 3) M]
    (hor : Manifold.IsOrientableB (𝓡∂ 3) M) (hirr : IsIrreducible M) {x₀ : M}
    (ψ : FundamentalGroup M x₀ →* Multiplicative ℤ) (hψ : ψ ≠ 1) :
    IsHaken M ∧ ∃ (F : Type) (_ : TopologicalSpace F)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) F) (_ : IsManifold (𝓡 2) ∞ F) (g : ℕ)
      (f : F → M), Surface.IsOfType F g 0 0 ∧ 1 ≤ g ∧
        Manifold.IsSmoothEmbedding (𝓡 2) (𝓡∂ 3) ∞ f ∧ IsPi1Injective (Set.range f) := by
  have := (𝓡∂ 3).secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) M
  have hMt : TopManifold.IsTopologicalManifold 3 M := by
    refine ⟨inferInstance, inferInstance, fun x => ?_⟩
    let e := chartAt (EuclideanHalfSpace 3) x
    have hx : x ∈ e.source := mem_chart_source _ x
    by_cases h : (e x).val 0 = 0
    · exact Or.inr ⟨inferInstance, e, hx, h⟩
    have hpos : 0 < (e x).val 0 := lt_of_le_of_ne (e x).2 (Ne.symm h)
    -- the interior of the half-space is open in space
    let T : Set (EuclideanSpace ℝ (Fin 3)) := {v | 0 < v 0}
    have hc : Continuous fun v : EuclideanSpace ℝ (Fin 3) => v 0 := by fun_prop
    have hT : IsOpen T := isOpen_lt continuous_const hc
    have hr : ∀ v ∈ T, (𝓡∂ 3) ((𝓡∂ 3).symm v) = v := fun v hv => by
      have hv' : v ∈ range (𝓡∂ 3) := ⟨⟨v, le_of_lt hv⟩, rfl⟩
      exact (𝓡∂ 3).right_inv hv'
    let i : OpenPartialHomeomorph (EuclideanHalfSpace 3) (EuclideanSpace ℝ (Fin 3)) :=
      { toFun := fun p => (𝓡∂ 3) p
        invFun := fun v => (𝓡∂ 3).symm v
        source := (𝓡∂ 3) ⁻¹' T
        target := T
        map_source' := fun _ hp => hp
        map_target' := fun v hv => by
          show (𝓡∂ 3) ((𝓡∂ 3).symm v) ∈ T
          rw [hr v hv]
          exact hv
        left_inv' := fun p _ => (𝓡∂ 3).left_inv p
        right_inv' := fun v hv => hr v hv
        open_source := hT.preimage (𝓡∂ 3).continuous
        open_target := hT
        continuousOn_toFun := (𝓡∂ 3).continuous.continuousOn
        continuousOn_invFun := (𝓡∂ 3).continuous_symm.continuousOn }
    refine Or.inl ⟨e.trans i, ?_⟩
    rw [OpenPartialHomeomorph.trans_source]
    exact ⟨hx, hpos⟩
  have horO : Canon.IsOrientableManifold 3 M :=
    Bridge.isOrientableManifold_of_isOrientableB_halfSpace hor
  have hbd : Canon.manifoldBoundary 3 M = ∅ := by
    rw [Canon.manifoldBoundary_eq_boundary, ModelWithCorners.Boundaryless.boundary_eq_empty]
  have : LocallyPathConnectedSpace M :=
    Canon.locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ 3)
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  let act : MulAction (FundamentalGroup M x₀) ℤ := MulAction.compHom ℤ ψ
  have hsmul : ∀ (g : FundamentalGroup M x₀) (n : ℤ), g • n = (ψ g).toAdd + n := fun _ _ => rfl
  have hadj : Canon.TreeSplitting.PreservesAdj (FundamentalGroup M x₀) (SimpleGraph.hasse ℤ) :=
    fun g a b h => by
      rw [Canon.intLine_adj_iff] at h ⊢
      rw [hsmul, hsmul]
      omega
  have hinv : Canon.TreeSplitting.NoInversion (FundamentalGroup M x₀) (SimpleGraph.hasse ℤ) :=
    fun g a b h hab hba => by
      rw [Canon.intLine_adj_iff] at h
      rw [hsmul] at hab hba
      omega
  obtain ⟨S, hS, ⟨z, hz⟩, -, ⟨-, hinj⟩, hred⟩ := Canon.exists_reduced_surface_of_action
    Canon.isTree_intLine hadj hinv (W₀ := ∅)
    { toFun := fun x hx => hx.elim, map_loop := fun x hx => hx.elim,
      map_path := fun x _ hx => hx.elim }
    (Or.inl rfl) fun n => by
      by_contra! hall
      refine hψ (MonoidHom.ext fun g => Multiplicative.toAdd.injective ?_)
      have := hall g
      rw [hsmul] at this
      simpa using this
  set C := connectedComponentIn S z
  have hC := hS.smooth.component z
  have hno : IsEmpty (C ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := ⟨fun e => by
    obtain ⟨c, hc, hc0⟩ := hC.isTwoSided
    obtain ⟨φ, h0⟩ : ∃ φ : ℝ ≃ₜ Ioo (-1 : ℝ) 1, φ 0 = ⟨0, by norm_num⟩ :=
      ⟨(Homeomorph.addRight ((orderIsoIooNegOneOne ℝ).symm ⟨0, by norm_num⟩)).trans
        (orderIsoIooNegOneOne ℝ).toHomeomorph, by simp⟩
    have hr : (range fun x => c (e.symm x, φ 0)) = C := by
      rw [h0]
      ext y
      constructor
      · rintro ⟨x, rfl⟩
        simp [hc0]
      · exact fun hy => ⟨e ⟨y, hy⟩, by simp [hc0]⟩
    have hb := hirr (fun q => c (e.symm q.1, φ q.2))
      (hc.comp (e.symm.prodCongr φ).isOpenEmbedding)
    have hb' : BoundsBall C := by
      rw [← hr]
      exact hb
    refine (hred z hz).1 ⟨e⟩ ?_
    obtain ⟨f, hf, -, h⟩ := hb'
    exact ⟨f, hf, h⟩⟩
  have hsurf := hC.isProperlyEmbeddedSurface.isSurface
  have hproj := hC.isTwoSided.isEmpty_homeomorph_projectivePlane hsurf horO
  have hSbd : Canon.manifoldBoundary 2 S = ∅ := image_eq_empty.1
    (hS.smooth.isProperlyEmbeddedSurface.boundary_eq.trans (by rw [hbd, inter_empty]))
  refine ⟨⟨inferInstance, hor, hirr, ⟨C, isWitness_connectedComponentIn hMt hS.smooth.1.isCompact
    hS.smooth.isTwoSided hS.smooth.isProperlyEmbeddedSurface.isSurface hSbd hinj hz hno hproj⟩⟩,
    ?_⟩
  obtain ⟨_, _, hemb⟩ := Manifold.exists_isSmoothEmbedding_subtype_val_of_slice (S := C)
    fun x hx => by
      obtain ⟨e, he, hxe, hiff⟩ := hC.exists_chart hx
      refine ⟨e, he, hxe, lt_of_le_of_ne (e x).2 fun h => ?_, hiff⟩
      have hxb := (Canon.mem_boundary_iff_chart_zero e hxe).2 h.symm
      rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hxb
      exact hxb
  have : CompactSpace C := isCompact_iff_compactSpace.1 hC.1.isCompact
  have : ConnectedSpace C :=
    isConnected_iff_connectedSpace.1 ⟨⟨z, mem_connectedComponentIn hz⟩,
      isPreconnected_connectedComponentIn⟩
  have hCor : Canon.IsOrientableManifold 2 C := by
    obtain ⟨c, hc, -⟩ := hC.isTwoSided
    exact Canon.isOrientableManifold_two_of_prod_real hsurf (horO.of_isOpenEmbedding (hc.comp
      ((Homeomorph.refl C).prodCongr
        (orderIsoIooNegOneOne ℝ).toHomeomorph).isOpenEmbedding))
  obtain ⟨g, hg⟩ := Surface.exists_isOfType_closed hCor
  refine ⟨C, inferInstance, inferInstance, inferInstance, g, Subtype.val, hg, ?_, hemb, ?_⟩
  · refine Nat.one_le_iff_ne_zero.2 ?_
    rintro rfl
    obtain ⟨D, P, -, -, -, hP, ⟨Φ⟩⟩ := hg
    obtain rfl := Finset.card_eq_zero.1 hP
    have Ψ := (Φ.trans (Homeomorph.setCongr (by simp : _ = univ))).trans (Homeomorph.Set.univ _)
    exact hno.false (Ψ.trans (Homeomorph.setCongr Surface.standard_zero))
  · rw [Subtype.range_coe]
    exact hinj.connectedComponentIn z

end Manifold3

end
