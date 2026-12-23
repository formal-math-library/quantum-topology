/-
Two incompressible surfaces in a closed 3-manifold are moved to cross in essential circles.
-/
import Canon.Bridge.Proofs.Manifold3.SeifertIsotopy.Large.Transverse
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.PositionClosed

/-!
# Position of two incompressible surfaces

In a closed orientable 3-manifold in which spheres bound balls, two surfaces that cross in
circles are moved by an isotopy of the second until the circles that are left are injective on
groups: an innermost circle that bounds a disc in the first bounds one in the second, as this is
injective on groups, and the two discs are pushed apart across a ball.

## Main results

* `Manifold3.SeifertIsotopy.exists_crossing_injective`
* `Manifold3.SeifertIsotopy.exists_position`
-/

open Set Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3.SeifertIsotopy

open Canon (manifoldBoundary manifoldInterior)

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]

omit [T2Space M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M] in
/-- A surface without boundary has plane charts, read inside everything. -/
private theorem hasPlaneCharts_inter_univ {S : Set M} (hint : manifoldInterior 2 S = univ) :
    Canon.HasPlaneCharts ↥(S ∩ univ) := fun z => by
  obtain ⟨c, hc⟩ := Canon.hasPlaneCharts_of_manifoldInterior_eq_univ hint ⟨z.1, z.2.1⟩
  exact ⟨(Homeomorph.setCongr (inter_univ S)).toOpenPartialHomeomorph.trans c, ⟨trivial, hc⟩⟩

/-- **Essential circles.** In a manifold in which spheres bound balls an isotopy of the second of
two crossing π₁-injective surfaces, no spheres, leaves only circles that are injective on
groups, in the manifold and so in both surfaces. -/
theorem exists_crossing_injective (hor : Canon.IsOrientableManifold 3 M)
    (hB : Canon.Chartwise.SpheresBoundBalls (univ : Set M))
    {S T : Set M} (hSts : Canon.IsTwoSided S) (hSc : IsCompact S)
    (hSi : manifoldInterior 2 S = univ) (hSn : IsConnected S) (hSinj : Canon.IsPi1Injective S)
    (hTts : Canon.IsTwoSided T) (hTc : IsCompact T)
    (hTi : manifoldInterior 2 T = univ) (hTn : IsConnected T) (hTinj : Canon.IsPi1Injective T)
    (hTs : IsEmpty (T ≃ₜ Metric.sphere (0 : E3) 1))
    (C : Canon.Crossing S T univ) (hcirc : ∀ p ∈ S ∩ T ∩ univ,
      ∃ γ : C(Circle, M), Injective γ ∧ p ∈ range γ ∧ range γ ⊆ S ∩ T ∩ univ) :
    ∃ ψ : M ≃ₜ M, Canon.IsIsotopicToIdRel ∅ ψ ∧ Nonempty (Canon.Crossing S (ψ '' T) univ) ∧
      (∀ p ∈ S ∩ ψ '' T, ∃ γ : C(Circle, M), Injective γ ∧ p ∈ range γ ∧
        range γ ⊆ S ∩ ψ '' T) ∧
      Canon.IsPi1Injective (S ∩ ψ '' T) := by
  have := hor.1.secondCountable
  obtain ⟨o⟩ := hor.isSmoothlyOrientable (n := 3) (M := M)
  obtain ⟨C₀, rfl⟩ := hSts.exists_twoSidedCut hSc
  obtain ⟨C₁, hC₁⟩ := hTts.exists_twoSidedCut hTc
  subst hC₁
  have : ConnectedSpace C₀.surface := isConnected_iff_connectedSpace.1 hSn
  have : ConnectedSpace C₁.surface := isConnected_iff_connectedSpace.1 hTn
  set S := C₀.surface
  set T := C₁.surface
  have hY := hasPlaneCharts_inter_univ hSi
  have hTY := hasPlaneCharts_inter_univ hTi
  have hTcl : IsClosed T := hTc.isClosed
  have hr : Canon.Chartwise.DiscsRetreat univ (T ∩ univ) := by
    refine Canon.Chartwise.discsRetreat_of_isPi1Injective
      (G := (Homeomorph.Set.univ M).symm '' T) ?_ (hTinj.image _)
    rw [← image_comp, inter_univ]
    exact (image_id _).symm
  have hns : ∀ x ∈ T ∩ univ, IsCompact (connectedComponentIn (T ∩ univ) x) →
      ¬ IsSimplyConnected (connectedComponentIn (T ∩ univ) x) := by
    rintro x hx - hsc
    rw [inter_univ, hTn.isPreconnected.connectedComponentIn hx.1] at hsc
    have hSs := hsc.simplyConnectedSpace
    have := C₁.infinite_fundamentalGroup hor hTi hTs ⟨x, hx.1⟩
    exact not_subsingleton (FundamentalGroup T ⟨x, hx.1⟩) inferInstance
  obtain ⟨K, ψ, -, -, hψ, ⟨X, -⟩, hcirc₁, hno⟩ := C.exists_push_circles o isOpen_univ isOpen_univ
    subset_rfl hB hY hTY (by rw [hTcl.closure_eq]; exact inter_subset_left) hcirc hr hns
  simp only [inter_univ] at hcirc₁
  refine ⟨ψ, hψ.mono (empty_subset _), ⟨X⟩, hcirc₁, ?_⟩
  refine Canon.IsPi1Injective.of_circles_of_no_disc hSinj
    (C₀.isMulTorsionFree_fundamentalGroup hor hSi) inter_subset_left (fun x hx => ?_)
    fun ⟨F, hF, hFm, hFi, hFe⟩ =>
      hno ⟨F, hF, fun z hz => ⟨hFm hz, trivial⟩, hFi, hFe.trans inter_subset_right⟩
  obtain ⟨γ, hγ, hxγ, hr'⟩ := hcirc₁ x hx
  refine ⟨γ, hγ, hxγ, hr', ?_⟩
  exact (X.isClopen_of_mem_circlesIn hY (c := range γ)
    ⟨γ, hγ, rfl, hr'.trans fun z hz => ⟨hz, trivial⟩⟩).preimage
    (f := fun w : ↥(S ∩ ψ '' T) => (⟨w.1, w.2, trivial⟩ : ↥(S ∩ ψ '' T ∩ univ))) (by fun_prop)

/-- A diffeomorphism onto a manifold without boundary carries smooth two-sided surfaces to smooth
two-sided surfaces. -/
theorem isSmoothTwoSidedSurface_image {X Y : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X] [TopologicalSpace Y]
    [ChartedSpace (EuclideanHalfSpace 3) Y] [IsManifold (𝓡∂ 3) ∞ Y]
    (hY : (𝓡∂ 3).boundary Y = ∅) (F : X ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ Y) {S : Set X}
    (hS : Canon.IsSmoothTwoSidedSurface S) : Canon.IsSmoothTwoSidedSurface (F '' S) := by
  obtain ⟨hcl, U, l, hU, hl, hSl, hreg⟩ := hS
  have himg : ∀ A : Set X, F '' A = F.symm ⁻¹' A := fun A => F.toEquiv.image_eq_preimage_symm A
  refine ⟨?_, F.symm ⁻¹' U, l ∘ F.symm, hU.preimage F.symm.continuous,
    hl.comp F.symm.contMDiff.contMDiffOn subset_rfl, ?_, ?_⟩
  · rw [himg]
    exact hcl.preimage F.symm.continuous
  · rw [himg, hSl]
    rfl
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨v, -, hv⟩ := hreg x hx
    refine ⟨(mfderiv (𝓡∂ 3) (𝓡∂ 3) F x : E3 →L[ℝ] E3) v, fun hb => ?_, fun h => ?_⟩
    · rw [hY] at hb
      exact hb.elim
    have hxU : F.symm (F x) ∈ U := by
      rw [F.symm_apply_apply]
      exact (hSl.subset hx).1
    have hls := (hl.comp F.symm.contMDiff.contMDiffOn subset_rfl).contMDiffAt
      ((hU.preimage F.symm.continuous).mem_nhds hxU)
    have hd := (hls.mdifferentiableAt (by simp)).hasMFDerivAt.comp x
      ((F.contMDiff x).mdifferentiableAt (by simp)).hasMFDerivAt
    rw [show (l ∘ F.symm) ∘ F = l from funext fun z => congrArg l (F.symm_apply_apply z)] at hd
    refine hv ?_
    rw [hd.mfderiv]
    exact h

omit [T2Space M] in
/-- An isotopy carries the image of a smooth surface under a homeomorphism of closed manifolds to
a smooth surface. -/
theorem exists_smooth_image [CompactSpace M] {M' : Type} [TopologicalSpace M'] [T2Space M']
    [ChartedSpace E3 M'] [IsManifold (𝓡 3) ∞ M'] [CompactSpace M'] (f : M' ≃ₜ M) {S : Set M'}
    (hS : letI := Canon.spaceHalfCharts M'
      haveI := Canon.isManifold_spaceHalfCharts M'
      Canon.IsSmoothTwoSidedSurface S) :
    ∃ ψ : M ≃ₜ M, Canon.IsIsotopicToIdRel ∅ ψ ∧
      (letI := Canon.spaceHalfCharts M
       haveI := Canon.isManifold_spaceHalfCharts M
       Canon.IsSmoothTwoSidedSurface (ψ '' (f '' S))) := by
  obtain ⟨φ, hφ, -, hreg⟩ := Canon.Smoothing.exists_isIsotopicToIdRel_regular f (K := ∅)
    isCompact_univ isClosed_empty (empty_subset _) isOpen_univ subset_rfl
  let := Canon.spaceHalfCharts M
  have := Canon.isManifold_spaceHalfCharts M
  let := Canon.spaceHalfCharts M'
  have := Canon.isManifold_spaceHalfCharts M'
  have hloc : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (φ.trans f) := fun x => hreg (.inl (mem_univ x))
  let G : M' ≃ₘ⟮𝓡 3, 𝓡 3⟯ M := hloc.diffeomorphOfBijective (φ.trans f).bijective
  let D : M' ≃ₘ⟮𝓡∂ 3, 𝓡 3⟯ M' :=
    { toEquiv := Equiv.refl M'
      contMDiff_toFun := Canon.contMDiff_id_of_halfSpace _ _
      contMDiff_invFun := Canon.contMDiff_id_to_halfSpace _ _ }
  let D' : M ≃ₘ⟮𝓡 3, 𝓡∂ 3⟯ M :=
    { toEquiv := Equiv.refl M
      contMDiff_toFun := Canon.contMDiff_id_to_halfSpace _ _
      contMDiff_invFun := Canon.contMDiff_id_of_halfSpace _ _ }
  have hbd : (𝓡∂ 3).boundary M = ∅ := by
    rw [← Canon.manifoldBoundary_eq_boundary]
    exact Canon.manifoldBoundary_eq_empty_iff.2 Canon.manifoldInterior_eq_univ_of_chartedSpace
  refine ⟨f.symm.trans (φ.trans f), (hφ.conj f).mono (empty_subset _), ?_⟩
  convert isSmoothTwoSidedSurface_image hbd ((D.trans G).trans D') hS using 1
  rw [← image_comp]
  refine congrArg (· '' S) (funext fun x => ?_)
  show f (φ (f.symm (f x))) = G x
  rw [f.symm_apply_apply]
  rfl

/-- **Position.** In a closed orientable manifold in which spheres bound balls, two connected
π₁-injective surfaces, no spheres, the first smooth and the second the image of a smooth one,
cross after an isotopy of the second in circles that are injective on groups. -/
theorem exists_position [CompactSpace M] (hor : Canon.IsOrientableManifold 3 M)
    (hB : Canon.Chartwise.SpheresBoundBalls (univ : Set M)) {M' : Type} [TopologicalSpace M']
    [T2Space M'] [ChartedSpace E3 M'] [IsManifold (𝓡 3) ∞ M'] [CompactSpace M'] (f : M' ≃ₜ M)
    {S : Set M} (hS : letI := Canon.spaceHalfCharts M
      haveI := Canon.isManifold_spaceHalfCharts M
      Canon.IsSmoothTwoSidedSurface S)
    (hSi : manifoldInterior 2 S = univ) (hSn : IsConnected S) (hSinj : Canon.IsPi1Injective S)
    {T : Set M'} (hT : letI := Canon.spaceHalfCharts M'
      haveI := Canon.isManifold_spaceHalfCharts M'
      Canon.IsSmoothTwoSidedSurface T)
    (hTi : manifoldInterior 2 T = univ) (hTn : IsConnected T) (hTinj : Canon.IsPi1Injective T)
    (hTs : IsEmpty (T ≃ₜ Metric.sphere (0 : E3) 1)) :
    ∃ ψ : M ≃ₜ M, Canon.IsIsotopicToIdRel ∅ ψ ∧
      Nonempty (Canon.Crossing S (ψ '' (f '' T)) univ) ∧
      (∀ p ∈ S ∩ ψ '' (f '' T), ∃ γ : C(Circle, M), Injective γ ∧ p ∈ range γ ∧
        range γ ⊆ S ∩ ψ '' (f '' T)) ∧
      Canon.IsPi1Injective (S ∩ ψ '' (f '' T)) := by
  obtain ⟨ψ₀, hψ₀, hT₀⟩ := exists_smooth_image f hT
  let := Canon.spaceHalfCharts M
  have := Canon.isManifold_spaceHalfCharts M
  have hint : manifoldInterior 3 M = univ := Canon.manifoldInterior_eq_univ_of_chartedSpace
  obtain ⟨φ, hφ, -, ⟨X⟩, hcirc⟩ := exists_transverse hT₀ hS
    (by rw [Canon.manifoldBoundary_eq_empty_iff.2 hint]; exact disjoint_empty _)
  rw [hint] at X hcirc
  set g : M' ≃ₜ M := (f.trans ψ₀).trans φ
  have hg : φ '' (ψ₀ '' (f '' T)) = g '' T := by
    rw [← image_comp, ← image_comp]
    rfl
  rw [hg] at X hcirc
  have hcomm : S ∩ g '' T = g '' T ∩ S := inter_comm _ _
  have e : (g '' T : Set M) ≃ₜ T := (g.image T).symm
  obtain ⟨ψ, hψ, hX, hcirc₁, hinj⟩ := exists_crossing_injective hor hB hS.isTwoSided
    hS.1.isCompact hSi hSn hSinj (hg ▸ (Canon.IsSmoothTwoSidedSurface.isTwoSided hT₀).image φ)
    (by rw [← hg]; exact ((hT₀.1.isCompact).image φ.continuous))
    (by rw [← Canon.image_manifoldInterior (g.image T), hTi,
      image_univ_of_surjective (g.image T).surjective])
    (hTn.image g g.continuous.continuousOn) (hTinj.image g)
    ⟨fun e' => hTs.false (e.symm.trans e')⟩ X.swap
    (by rw [hcomm]; exact hcirc)
  refine ⟨(ψ₀.trans φ).trans ψ, (hψ₀.trans (hφ.mono (empty_subset _))).trans hψ, ?_⟩
  have he : ((ψ₀.trans φ).trans ψ) '' (f '' T) = ψ '' (g '' T) := by
    rw [← image_comp, ← image_comp]
    rfl
  rw [he]
  exact ⟨hX, hcirc₁, hinj⟩

end Manifold3.SeifertIsotopy

end
