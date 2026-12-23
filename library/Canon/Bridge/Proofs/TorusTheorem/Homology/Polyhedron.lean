/-
A bounded piece is a covered polyhedron with a fine triangulation.
-/
import Canon.Bridge.Proofs.TorusTheorem.Homology.Setting
import Canon.Other.Proofs.Lemmas.Manifold.IncompressibleTransport
import Canon.Other.Proofs.Lemmas.Manifold.Irreducible.Transport
import Canon.Other.Proofs.Lemmas.Manifold.Open.EuclideanSubset
import Canon.Other.Proofs.Lemmas.Manifold.PL.CollarLevel
import Canon.Other.Proofs.Lemmas.Manifold.PL.ManifoldAtlas
import Canon.Other.Proofs.Lemmas.Manifold.PL.SphereTheorem.Cover
import Canon.Other.Proofs.Lemmas.Manifold.PL.SphereTheorem.Exists
import Canon.Other.Proofs.Lemmas.Manifold.SufficientlyLarge.SmoothModel
import Canon.Other.Proofs.Lemmas.Manifold.TruncatedGluing.PolyhedralModel

/-!
# A bounded piece is a covered polyhedron

A bounded piece has a piecewise-linear structure.  Coordinates on all of it give a triangulation,
and a subdivision of small mesh in which the boundary is a full subcomplex is as fine as a given
open covering and puts the vertices over the boundary of each lifted tetrahedron on one plane.

## Main results

* `TorusTheorem.exists_isLiftedPiece`
-/

open Set Topology Geometry Canon
open scoped Manifold ContDiff

noncomputable section

namespace TorusTheorem

open Canon.SphereTheorem (IsCoveredPolyhedron outside tetrahedra)

/-- A space homeomorphic to a piecewise-linear manifold is one. -/
theorem exists_isPLManifold_of_homeomorph {H E : Type*} [TopologicalSpace H] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {I : ModelWithCorners ℝ E H} {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [ChartedSpace H Y] [IsPLManifold I Y] (e : X ≃ₜ Y) :
    ∃ _ : ChartedSpace H X, IsPLManifold I X := by
  have := IsPLManifold.toT2Space I (M := Y)
  have := IsPLManifold.toSecondCountableTopology I (M := Y)
  let _ : ChartedSpace H X :=
    { atlas := (e.toOpenPartialHomeomorph ≫ₕ ·) '' atlas H Y
      chartAt := fun x => e.toOpenPartialHomeomorph ≫ₕ chartAt H (e x)
      mem_chart_source := fun x => by simp
      chart_mem_atlas := fun x => mem_image_of_mem _ (chart_mem_atlas H _) }
  refine ⟨inferInstance, ?_⟩
  have := e.isEmbedding.t2Space
  have := e.isEmbedding.secondCountableTopology
  refine { compatible := ?_ }
  rintro _ _ ⟨c, hc, rfl⟩ ⟨c', hc', rfl⟩
  have he : (e.toOpenPartialHomeomorph ≫ₕ c).symm ≫ₕ (e.toOpenPartialHomeomorph ≫ₕ c') =
      c.symm ≫ₕ c' := by
    rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.trans_assoc,
      ← OpenPartialHomeomorph.trans_assoc e.toOpenPartialHomeomorph.symm,
      ← Homeomorph.symm_toOpenPartialHomeomorph, ← Homeomorph.trans_toOpenPartialHomeomorph,
      Homeomorph.symm_trans_self, Homeomorph.refl_toOpenPartialHomeomorph,
      OpenPartialHomeomorph.refl_trans]
  rw [he]
  exact HasGroupoid.compatible hc hc'

/-- A compact piecewise-linear bounded piece is a lifted piece for some triangulation and some
universal covering, and the closed simplices that meet those of one point lie in one set of a given
open covering. -/
theorem exists_isLiftedPiece_of_pl {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsPLManifold (𝓡∂ 3) M] (hM : IsBoundedPiece M)
    {ι : Type*} (V : ι → Set M) (hVo : ∀ i, IsOpen (V i)) (hV : ⋃ i, V i = univ) :
    ∃ (T : Type) (_ : TopologicalSpace T) (p : T → M) (κ : Type) (_ : Fintype κ)
      (K : SimplicialComplex ℝ (κ → ℝ)) (ρ : (κ → ℝ) → M) (coord : M → κ → ℝ),
      IsLiftedPiece p K ρ coord ∧ ∀ y ∈ K.space, ∃ i, ∀ s ∈ K.faces,
        y ∈ convexHull ℝ (s : Set (κ → ℝ)) → ∀ t ∈ K.faces, (s ∩ t).Nonempty →
          ρ '' convexHull ℝ (t : Set (κ → ℝ)) ⊆ V i := by
  classical
  have := hM.compactSpace
  have := hM.connectedSpace
  have := IsPLManifold.toT2Space (𝓡∂ 3) (M := M)
  obtain ⟨x₀⟩ := hM.connectedSpace.toNonempty
  obtain ⟨κ, hκ, Φ, N, P, h, hN⟩ := exists_isPLCoordinatesOn (M := M) isCompact_univ
  obtain rfl : N = univ := univ_subset_iff.1 (hN.trans interior_subset)
  set ρ := Function.invFunOn Φ univ
  have hρ : ∀ z, ρ (Φ z) = z := fun z => h.injOn.leftInvOn_invFunOn (mem_univ z)
  have hc : IsCompact (Φ '' univ) := isCompact_univ.image h.continuous
  let A : Finset ((κ → ℝ) →ᴬ[ℝ] ℝ) := h.finite.toFinset.biUnion id
  have hA : IsSignClosed A (⋃ Q ∈ P, halfSpaceInter Q) :=
    IsSignClosed.biUnion fun Q hQ => isSignClosed_halfSpaceInter fun ℓ hℓ =>
      Finset.mem_biUnion.2 ⟨Q, h.finite.mem_toFinset.2 hQ, hℓ⟩
  let K₀ := signComplex A (Φ '' univ)
  have hK₀ : K₀.faces.Finite := finite_faces_signComplex _ _
  have hK₀s : K₀.space = Φ '' univ :=
    IsSignClosed.space_signComplex (h.image_eq ▸ hA) hc.isBounded
  have hch : ∀ z : M, ∃ U f, IsPLChartOn 3 K₀.space U f ∧ Φ z ∈ U ∧
      (f (Φ z) 0 = 0 ↔ z ∈ manifoldBoundary 3 M) := fun z => by
    obtain ⟨U, f, hf, hz, -, h0⟩ := h.exists_chart (hN (mem_univ z))
    exact ⟨U, f, hK₀s ▸ hf, hz, by rw [manifoldBoundary_eq_boundary]; exact h0⟩
  have hX : IsPLManifoldSet 3 K₀.space := fun y hy => by
    obtain ⟨z, -, rfl⟩ := hK₀s.subset hy
    obtain ⟨U, f, hf, hz, -⟩ := hch z
    exact ⟨U, f, hf, hz⟩
  have hρc : ContinuousOn ρ K₀.space := hK₀s ▸ (h.isPLMapOn_invFunOn hc.isClosed
    (isPiecewiseAffineOn_continuousAffineMap (ContinuousAffineMap.id ℝ (κ → ℝ)) _)
    (mapsTo_id _)).1
  choose W hWo hW using fun i => continuousOn_iff'.1 hρc (V i) (hVo i)
  obtain ⟨μ, hμ, hball⟩ := lebesgue_number_lemma_of_metric (hK₀s ▸ hc) hWo fun y hy => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hV.symm ▸ mem_univ (ρ y))
    exact mem_iUnion.2 ⟨i, ((hW i).subset ⟨hi, hy⟩).1⟩
  -- a subdivision of small mesh
  have hKb : Bornology.IsBounded K₀.space := hK₀s ▸ hc.isBounded
  obtain ⟨L₀, hL₀⟩ := exists_isSignClosed_convexHull hK₀
  obtain ⟨L₁, hL₁⟩ := exists_dist_le_of_isSignFace hKb (show 0 < μ / 5 by positivity)
  let K₁ := signComplex (L₀ ∪ L₁) K₀.space
  have hK₁ : K₁.faces.Finite := finite_faces_signComplex _ _
  have hsub₁ : IsSubdivision K₁ K₀ :=
    isSubdivision_signComplex (fun t ht => (hL₀ t ht).mono Finset.subset_union_left) hKb
  have hmesh : ∀ u ∈ K₁.faces, ∀ x ∈ convexHull ℝ (u : Set (κ → ℝ)),
      ∀ x' ∈ convexHull ℝ (u : Set (κ → ℝ)), dist x x' ≤ 2 * (μ / 5) := fun u hu x hx x' hx' =>
    dist_le_of_mem_signComplex (fun y hy z hz => hL₁ y hy z (hz.anti Finset.subset_union_right))
      hu hx hx'
  have hX₁ : IsPLManifoldSet 3 K₁.space := hsub₁.space_eq ▸ hX
  have hB : IsCompact (plBoundary 3 K₁.space) := by
    rw [← biUnion_faces_plBoundary hK₁ hX₁]
    exact (hK₁.sep _).isCompact_biUnion fun t _ => t.finite_toSet.isCompact_convexHull (𝕜 := ℝ)
  obtain ⟨K, hsub₂, hK⟩ := exists_subdivision_isBoundaryPart hK₁ hX₁ subset_rfl hB
    ⟨univ, isOpen_univ, (univ_inter _).symm⟩
  rw [hsub₁.space_eq] at hK
  have hsub : K.space = K₀.space := hsub₂.space_eq.trans hsub₁.space_eq
  have hsmall : ∀ u ∈ K.faces, ∀ x ∈ convexHull ℝ (u : Set (κ → ℝ)),
      ∀ x' ∈ convexHull ℝ (u : Set (κ → ℝ)), dist x x' ≤ 2 * (μ / 5) := fun u hu x hx x' hx' => by
    obtain ⟨u', hu', hsubu⟩ := hsub₂.exists_face u hu
    have hh := convexHull_min hsubu (convex_convexHull ℝ _)
    exact hmesh u' hu' x (hh hx) x' (hh hx')
  have hKs : K.space = Φ '' univ := hsub.trans hK₀s
  have hbd : ∀ z, Φ z ∈ plBoundary 3 K₀.space ↔ z ∈ manifoldBoundary 3 M := fun z => by
    obtain ⟨U, f, hf, hz, h0⟩ := hch z
    rw [hf.mem_plBoundary_iff ⟨hK₀s ▸ mem_image_of_mem Φ (mem_univ z), hz⟩, h0]
  have hout : outside K ρ = manifoldBoundary 3 M := by
    ext z
    rw [outside, mem_compl_iff, ← not_iff_not, not_not, hsub]
    constructor
    · rintro ⟨y, ⟨hy, hyb⟩, rfl⟩
      obtain ⟨a, -, rfl⟩ := hK₀s.subset hy
      rwa [hρ, ← hbd]
    · exact fun hz => ⟨Φ z, ⟨hK₀s ▸ mem_image_of_mem Φ (mem_univ z), mt (hbd z).1 hz⟩, hρ z⟩
  have hspace : ρ '' K.space = univ := eq_univ_of_forall fun z =>
    ⟨Φ z, hKs ▸ mem_image_of_mem Φ (mem_univ z), hρ z⟩
  have hmemB : ∀ y ∈ K.space, ρ y ∈ outside K ρ ↔ y ∈ plBoundary 3 K₀.space := fun y hy => by
    obtain ⟨a, -, rfl⟩ := hKs.subset hy
    rw [hout, hρ, hbd]
  obtain ⟨T, _, p, hp, hrange, hT, -⟩ := SphereTheorem.exists_cover x₀
  have hsurj : Function.Surjective p := range_eq_univ.1
    (hrange.trans (PreconnectedSpace.connectedComponent_eq_univ x₀))
  have hcov : IsCoveredPolyhedron p K K ρ Φ :=
    { isCoveringMap := hp
      finite := hK.finite
      subset := subset_rfl
      manifold := hK.manifold
      isPLMapOn := by
        rw [hKs]
        exact h.isPLMapOn_invFunOn hc.isClosed
          (isPiecewiseAffineOn_continuousAffineMap (ContinuousAffineMap.id ℝ (κ → ℝ)) _)
          (mapsTo_id _)
      coord_apply := fun y hy => by
        obtain ⟨a, -, rfl⟩ := hKs.subset hy
        rw [hρ]
      continuous_coord := h.continuous
      nhds := fun y _ => by rw [hspace]; exact Filter.univ_mem
      isOpen_interior := by
        rw [← isClosed_compl_iff]
        show IsClosed (outside K ρ)
        rw [hout, manifoldBoundary_eq_boundary]
        exact SphereTheorem.isClosed_boundary
      image_subset_range := by rw [hsurj.range_eq]; exact subset_univ _
      interior_off_boundary := by
        rw [← manifoldBoundary_eq_boundary, ← hout]
        exact disjoint_compl_right
      exists_outer_face := fun y hy hyo => by
        obtain ⟨s, hs, hys⟩ := exists_face_mem_openFace K hy
        refine ⟨s, hs, openFace_subset_convexHull s hys, ?_⟩
        rintro _ ⟨w, hw, rfl⟩
        exact (hmemB w (K.convexHull_subset_space hs hw)).2
          (hK.full s hs (.inr ⟨y, hys, (hmemB y hy).1 hyo⟩) hw)
      inter_boundary_nonempty := fun x hx _ _ => by
        refine ⟨x, mem_connectedComponentIn hx, ?_⟩
        rwa [← manifoldBoundary_eq_boundary, ← hout] }
  refine ⟨T, inferInstance, p, κ, hκ, K, ρ, Φ, ⟨hcov, ⟨hp, hsurj, hT⟩, hM, hspace, hout, ?_⟩,
    fun y hy => ?_⟩
  rotate_left
  · obtain ⟨i, hi⟩ := hball y (hsub ▸ hy)
    refine ⟨i, fun s hs hys t ht ⟨v, hv⟩ => ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨hvs, hvt⟩ := Finset.mem_inter.1 hv
    have h₁ := hsmall t ht w hw v (subset_convexHull ℝ _ hvt)
    have h₂ := hsmall s hs v (subset_convexHull ℝ _ hvs) y hys
    have hwy : dist w y < μ := by linarith [dist_triangle w v y]
    exact ((hW i).symm.subset ⟨hi (Metric.mem_ball.2 hwy),
      hsub ▸ K.convexHull_subset_space ht hw⟩).1
  rintro q ⟨⟨s, hs, σ, hσ, rfl⟩, -⟩ v hv v' hv' hpv hpv'
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hv
  obtain ⟨u', hu', rfl⟩ := Finset.mem_image.1 hv'
  have hin : ∀ w ∈ s, p (σ w) ∈ outside K ρ → w ∈ plBoundary 3 K₀.space := fun w hw hpw => by
    have hw' := subset_convexHull ℝ (s : Set (κ → ℝ)) hw
    rw [hσ.2 w hw'] at hpw
    exact (hmemB w (K.convexHull_subset_space hs hw')).1 hpw
  have hus : ({u, u'} : Finset (κ → ℝ)) ⊆ s := by simp [Finset.subset_iff, hu, hu']
  have hface := K.down_closed hs hus (Finset.insert_nonempty _ _)
  have hhull := hK.full _ hface (.inl (by
    intro w hw
    rcases Finset.mem_insert.1 hw with rfl | hw
    · exact hin _ hu hpv
    · rw [Finset.mem_singleton] at hw
      exact hw ▸ hin _ hu' hpv'))
  have hconn : IsPreconnected (σ '' convexHull ℝ ((({u, u'} : Finset (κ → ℝ))) : Set (κ → ℝ))) :=
    (convex_convexHull ℝ _).isPreconnected.image σ
      (hσ.1.mono (convexHull_mono (Finset.coe_subset.2 hus)))
  refine hconn.subset_connectedComponentIn (mem_image_of_mem σ (subset_convexHull ℝ _ (by simp)))
    ?_ (mem_image_of_mem σ (subset_convexHull ℝ _ (by simp)))
  rintro _ ⟨w, hw, rfl⟩
  have hws := convexHull_mono (Finset.coe_subset.2 hus) hw
  rw [mem_preimage, hσ.2 w hws]
  exact (hmemB w (K.convexHull_subset_space hs hws)).2 (hhull hw)

/-- A bounded piece is a lifted piece for some piecewise-linear structure, some triangulation and
some universal covering, as fine as a given open covering. -/
theorem exists_isLiftedPiece {X : Type} [TopologicalSpace X] (hX : IsBoundedPiece X) {ι : Type*}
    (V : ι → Set X) (hVo : ∀ i, IsOpen (V i)) (hV : ⋃ i, V i = univ) :
    ∃ (_ : ChartedSpace (EuclideanHalfSpace 3) X) (_ : IsPLManifold (𝓡∂ 3) X) (T : Type)
      (_ : TopologicalSpace T) (p : T → X) (κ : Type) (_ : Fintype κ)
      (K : SimplicialComplex ℝ (κ → ℝ)) (ρ : (κ → ℝ) → X) (coord : X → κ → ℝ),
      IsLiftedPiece p K ρ coord ∧ ∀ y ∈ K.space, ∃ i, ∀ s ∈ K.faces,
        y ∈ convexHull ℝ (s : Set (κ → ℝ)) → ∀ t ∈ K.faces, (s ∩ t).Nonempty →
          ρ '' convexHull ℝ (t : Set (κ → ℝ)) ⊆ V i := by
  have := hX.compactSpace
  have := hX.connectedSpace
  obtain ⟨Y, _, _, _, ⟨e⟩⟩ := hX.isIrreducible.exists_halfSpaceModel hX.isOrientableManifold
  have := e.compactSpace
  have := hX.isOrientableManifold.1.t2Space
  have := e.symm.isEmbedding.t2Space
  have : Nonempty Y := hX.connectedSpace.toNonempty.map e
  obtain ⟨m, K₁, hK₁, hK₁m, ⟨e₁⟩⟩ := exists_isPLManifoldSet_homeomorph Y
  obtain ⟨_, _⟩ := hK₁m.exists_isPLManifold hK₁
  obtain ⟨hc, hpl⟩ := exists_isPLManifold_of_homeomorph (I := 𝓡∂ 3) (e.trans e₁.symm)
  exact ⟨hc, hpl, exists_isLiftedPiece_of_pl hX V hVo hV⟩

end TorusTheorem

end
