/-
A cut surface from a singular disc whose rim is essential for a map to the circle.
-/
import Canon.Bridge.Proofs.Manifold3.BandSurgery.Injective
import Canon.Bridge.Proofs.Manifold3.BandSurgery.PuncturedComponent
import Canon.Bridge.Proofs.Manifold3.CutSurfaceComplexity
import Canon.Manifold3.ThurstonNorm.Proofs.DoubleSum.DisjointUnion

/-!
# Cut surfaces from essential singular discs

On a connected surface of a map to the circle let another map be null on the boundary loops that
are null in the manifold, and let a singular disc on one side have a rim that is not null after
it. The loop theorem gives a compression with such a rim, which leaves no sphere and no disc
beside another component, so there is a cut surface whose `-χ` is smaller by two at least.

## Main results

* `NormalSurfaces.Haken.Hierarchy.exists_isCutSurface_neg_eulerChar_le_of_sideDisc`
* `NormalSurfaces.Haken.Hierarchy.exists_isCutSurface_surfaceComplexity_lt_of_sideDisc`
-/

noncomputable section

open Set Metric Function Filter Topology
open scoped Manifold ContDiff

namespace Canon

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] [CompactSpace M] {S : Set M}

/-- A singular disc on one side of a surface, in the interior, with rim not null after a map of
the surface, gives a compression with such a rim. -/
theorem IsSmoothTwoSidedSurface.exists_compressionChart_of_map (hS : IsSmoothTwoSidedSurface S)
    {W : Set M} {H : M → ℝ} (hW : IsOpen W) (hWI : W ⊆ (𝓡∂ 3).interior M)
    (hH : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ H W)
    (hzero : {x ∈ W | H x = 0} = S ∩ (𝓡∂ 3).interior M)
    (hreg : ∀ x ∈ S ∩ (𝓡∂ 3).interior M, ∃ v : EuclideanSpace ℝ (Fin 3),
      mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) H x v ≠ (0 : ℝ))
    (F : C(closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, M)) (hF : ∀ z, F z ∈ W ∧ 0 ≤ H (F z))
    (R : C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, S))
    (hR : ∀ z, (R z : M) = F ⟨z, sphere_subset_closedBall z.2⟩)
    {Y : Type*} [TopologicalSpace Y] (ρ : C(S, Y)) (hRn : ¬ (ρ.comp R).Nullhomotopic) :
    ∃ e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2) × ℝ) M, IsCompressionChart S e ∧
      IsSmoothTwoSidedSurface (compressed S e) ∧
      ∃ r : C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, S),
        (∀ z : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
          (r z : M) = e ((z : EuclideanSpace ℝ (Fin 2)), 0)) ∧ ¬ (ρ.comp r).Nullhomotopic := by
  classical
  obtain ⟨N, _, _, _, _, ι, hι, he, hrange⟩ := exists_interiorManifold (𝓡∂ 3) M
  have hFι : ∀ z, F z ∈ range ι := fun z => hrange ▸ hWI (hF z).1
  choose F' hF' using hFι
  have hF'c : Continuous F' := by
    rw [he.isInducing.continuous_iff, show ι ∘ F' = F from funext hF']
    exact F.continuous
  set W' : Set N := ι ⁻¹' W
  have hW' : IsOpen W' := hW.preimage he.continuous
  have hzero' : ∀ y, y ∈ W' ∧ H (ι y) = 0 ↔ ι y ∈ S := fun y => by
    rw [mem_preimage, ← Set.mem_ofPred_eq (p := fun x => x ∈ W ∧ H x = 0), hzero]
    exact and_iff_left (hrange ▸ mem_range_self y)
  have hH' : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ (H ∘ ι) W' := fun y hy =>
    (((hH _ hy).contMDiffAt (hW.mem_nhds hy)).comp y (hι y).contMDiffAt).contMDiffWithinAt
  -- the differentials move along the local diffeomorphism
  have hd : ∀ {O : Set M} {f : M → ℝ} {f₀ : N → ℝ}, IsOpen O →
      ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ f O → f ∘ ι = f₀ →
      ∀ y, ι y ∈ O → ∀ v : EuclideanSpace ℝ (Fin 3), (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f₀ y v : ℝ) =
        mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f (ι y) (hι.mfderivToContinuousLinearEquiv (by simp) y v) :=
    fun hO hf hf₀ y hy v => hf₀ ▸ hι.mfderiv_comp_eq
      ((hf.contMDiffAt (hO.mem_nhds hy)).mdifferentiableAt (by simp)) v
  have hreg' : ∀ y ∈ W', (H ∘ ι) y = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (H ∘ ι) y ≠ 0 := by
    intro y hy hy0 h0
    obtain ⟨v, hv⟩ := hreg (ι y) (hzero ▸ ⟨hy, hy0⟩)
    let E := hι.mfderivToContinuousLinearEquiv (by simp) y
    refine hv ?_
    have h := hd hW hH rfl y hy (E.symm v)
    rw [h0] at h
    exact (congrArg (mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) H (ι y)) (E.apply_symm_apply v)).symm.trans h.symm
  -- the data of the loop theorem
  have : Nonempty N := ⟨F' ⟨0, by simp⟩⟩
  let F₀ : EuclideanSpace ℝ (Fin 2) → N := fun p =>
    if h : p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 then F' ⟨p, h⟩ else Classical.arbitrary N
  have hF₀ : ∀ p (h : p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1), F₀ p = F' ⟨p, h⟩ :=
    fun p h => dif_pos h
  let toS : C({y // y ∈ W' ∧ (H ∘ ι) y = 0}, S) :=
    ⟨fun y => ⟨ι y.1, (hzero' y.1).1 y.2⟩, by fun_prop⟩
  have hγmem : ∀ z : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      F' ⟨z, sphere_subset_closedBall z.2⟩ ∈ W' ∧
        (H ∘ ι) (F' ⟨z, sphere_subset_closedBall z.2⟩) = 0 := fun z => by
    show _ ∧ H (ι _) = 0
    rw [hzero', hF', ← hR]
    exact (R z).2
  let γ : C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, {y // y ∈ W' ∧ (H ∘ ι) y = 0}) :=
    ⟨fun z => ⟨_, hγmem z⟩, (hF'c.comp (by fun_prop)).subtype_mk _⟩
  have hγn : ¬ ((ρ.comp toS).comp γ).Nullhomotopic := by
    rwa [ContinuousMap.comp_assoc, show toS.comp γ = R from
      ContinuousMap.ext fun z => Subtype.ext ((hF' _).trans (hR z).symm)]
  obtain ⟨O, G, φ, δ, hO, hOW, hG, hφ, hφi, hφr, hrim, hdG, hind, hδ, hδn⟩ :=
    exists_smooth_levelDisc_of_map hW' hH' hreg' (F := F₀)
      (by
        rw [continuousOn_iff_continuous_domRestrict]
        exact hF'c.congr fun p => (hF₀ _ p.2).symm)
      (fun p hp => by
        rw [mem_ofPred_eq, hF₀ p hp]
        show ι _ ∈ W ∧ 0 ≤ H (ι _)
        rw [hF']
        exact hF _)
      γ (fun z => (hF₀ _ _).symm) (ρ.comp toS) hγn
  -- carried into the manifold
  have hιO : IsOpen (ι '' O) := he.isOpenMap _ hO
  obtain ⟨G', hG', hGι⟩ := hι.exists_contMDiffOn_image he.injective hO hG
  have hιW : ι '' O ⊆ W := by
    rintro _ ⟨y, hy, rfl⟩
    exact hOW hy
  obtain ⟨e, Fe, hce, hFe, he₀, -, -⟩ := exists_compressionChart_of_levelDisc (S := S) hιO
    (hιW.trans hWI) hG' (hH.mono hιW) (φ₀ := ι ∘ φ) (by
      rintro _ ⟨y, hy, rfl⟩
      exact ⟨fun h => ((hzero' y).2 h).2, fun h => (hzero' y).1 ⟨hOW hy, h⟩⟩)
    (he.continuous.comp hφ) (he.injective.comp hφi) (by
      rw [range_comp, hφr]
      ext x
      constructor
      · rintro ⟨y, ⟨h1, h2, h3⟩, rfl⟩
        exact ⟨mem_image_of_mem ι h1, (congrFun hGι y).trans h2, h3⟩
      · rintro ⟨⟨y, hy, rfl⟩, h2, h3⟩
        exact ⟨y, ⟨hy, (congrFun hGι y).symm.trans h2, h3⟩, rfl⟩)
    hrim
    (by
      rintro _ ⟨p, rfl⟩
      obtain ⟨v, hv⟩ := hdG _ ⟨p, rfl⟩
      exact ⟨_, fun h => hv ((hd hιO hG' hGι _ ⟨_, (hφr.le ⟨p, rfl⟩).1, rfl⟩ v).trans h)⟩)
    (by
      rintro _ ⟨p, rfl⟩ h0
      exact hreg _ (hzero ▸ ⟨hOW (hφr.le ⟨p, rfl⟩).1, h0⟩))
    (by
      rintro _ ⟨p, rfl⟩ h0
      have hp : φ p ∈ O := (hφr.le ⟨p, rfl⟩).1
      obtain ⟨v, hv0, hv⟩ := hind _ ⟨p, rfl⟩ h0
      exact ⟨_, (hd hW hH rfl _ (hOW hp) v).symm.trans hv0,
        fun h => hv ((hd hιO hG' hGι _ ⟨_, hp, rfl⟩ v).trans h)⟩)
  refine ⟨e, hce, hce.isSmoothTwoSidedSurface hS hFe, toS.comp δ, fun z => ?_, ?_⟩
  · show ι (δ z).1 = _
    rw [hδ]
    exact (he₀ ⟨z, sphere_subset_closedBall z.2⟩).symm
  · rwa [← ContinuousMap.comp_assoc]

end Canon

namespace NormalSurfaces.Haken.Hierarchy

open Canon

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] [CompactSpace M] {S : Set M}

/-- **A cut surface from an essential disc.** A connected surface of Euler characteristic `a` with
a map to the circle lifting off it and not on the boundary, and with a singular disc on one side
whose rim is not null after a map that is null on the embedded boundary loops null in the
manifold, gives
a cut surface with `-χ` at most `-a - 2`. -/
theorem exists_isCutSurface_neg_eulerChar_le_of_sideDisc (o : Manifold.Orientation (𝓡∂ 3) M)
    (hS : IsSmoothTwoSidedSurface S) (hc : IsConnected S) {a : ℤ} (ha : HasEulerChar S a)
    (f : C(M, Circle)) {θ : M → ℝ} (hθ : ContinuousOn θ Sᶜ)
    (hθf : ∀ x ∉ S, Circle.exp (θ x) = f x)
    (hno : ¬ ∃ L : M → ℝ, ContinuousOn L (manifoldBoundary 3 M) ∧
      ∀ x ∈ manifoldBoundary 3 M, Circle.exp (L x) = f x)
    {W : Set M} {H : M → ℝ} (hW : IsOpen W) (hWI : W ⊆ (𝓡∂ 3).interior M)
    (hH : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ H W)
    (hzero : {x ∈ W | H x = 0} = S ∩ (𝓡∂ 3).interior M)
    (hreg : ∀ x ∈ S ∩ (𝓡∂ 3).interior M, ∃ v : EuclideanSpace ℝ (Fin 3),
      mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) H x v ≠ (0 : ℝ))
    (F : C(closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, M)) (hF : ∀ z, F z ∈ W ∧ 0 ≤ H (F z))
    (R : C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, S))
    (hR : ∀ z, (R z : M) = F ⟨z, sphere_subset_closedBall z.2⟩)
    {Y : Type*} [TopologicalSpace Y] (ρ : C(S, Y)) (hRn : ¬ (ρ.comp R).Nullhomotopic)
    (hρ : ∀ γ : C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, S), Injective γ →
      (∀ z, (γ z : M) ∈ manifoldBoundary 3 M) →
      ((⟨Subtype.val, continuous_subtype_val⟩ : C(S, M)).comp γ).Nullhomotopic →
        (ρ.comp γ).Nullhomotopic) :
    ∃ U : Set M, IsCutSurface U ∧ (∃ χ : ℤ, HasEulerChar U χ ∧ -χ ≤ -a - 2) ∧
      ∀ g : C(M, Circle), (∃ L : M → ℝ, ContinuousOn L S ∧ ∀ x ∈ S, Circle.exp (L x) = g x) →
        ∃ L : M → ℝ, ContinuousOn L U ∧ ∀ x ∈ U, Circle.exp (L x) = g x := by
  obtain ⟨e, he, hT, r, hr, hrn⟩ :=
    hS.exists_compressionChart_of_map hW hWI hH hzero hreg F hF R hR ρ hRn
  obtain ⟨θ', hθ', hθ'f⟩ := he.exists_lift_compressed hS.1 f hθ hθf
  have htot := he.hasEulerChar_add_two hT ha
  suffices hc' : ∀ x ∈ compressed S e, ∀ b : ℤ,
      HasEulerChar (connectedComponentIn (compressed S e) x) b → -b ≤ -a - 2 by
    obtain ⟨U, hU, hUa, hUl⟩ := exists_isCutSurface_neg_eulerChar_le o hT f hθ' hθ'f hno hc'
    exact ⟨U, hU, hUa, fun g ⟨L, hL, hLg⟩ => hUl g (he.exists_lift_on_compressed g hL hLg)⟩
  intro x hx b hb
  set T := compressed S e
  set C := connectedComponentIn T x
  by_cases hCT : C = T
  · have := (hb.of_homeomorph (Homeomorph.setCongr hCT)).unique htot
    omega
  -- the rest is one component without sphere and disc
  obtain ⟨t, ht, htC⟩ := he.exists_centre_mem_component hc hT hx
  obtain ⟨z, hzT, hzC⟩ := not_subset.1 fun h => hCT
    ((connectedComponentIn_subset T x).antisymm h)
  have hrest : T \ C = connectedComponentIn T z := by
    have hsame : ∀ w ∈ T \ C, e (0, -t) ∈ connectedComponentIn T w := by
      rintro w ⟨hw, hwC⟩
      obtain ⟨u, hu, huw⟩ := he.exists_centre_mem_component hc hT hw
      rcases abs_eq_abs.1 (hu.trans ht.symm) with rfl | rfl
      · refine absurd ?_ hwC
        show w ∈ connectedComponentIn T x
        rw [connectedComponentIn_eq htC, ← connectedComponentIn_eq huw]
        exact mem_connectedComponentIn hw
      · exact huw
    ext w
    refine ⟨fun hw => ?_, fun hw => ⟨connectedComponentIn_subset _ _ hw, fun hwC => hzC ?_⟩⟩
    · rw [connectedComponentIn_eq (hsame z ⟨hzT, hzC⟩), ← connectedComponentIn_eq (hsame w hw)]
      exact mem_connectedComponentIn hw.1
    · show z ∈ connectedComponentIn T x
      rw [connectedComponentIn_eq hwC, ← connectedComponentIn_eq hw]
      exact mem_connectedComponentIn hzT
  have hne : connectedComponentIn T z ≠ T := fun h =>
    ((hrest.trans h).symm.subset hx).2 (mem_connectedComponentIn hx)
  obtain ⟨d, hd, -⟩ := (hT.component z).exists_hasEulerChar o
    (isConnected_connectedComponentIn_iff.2 hzT)
  have hd0 := he.eulerChar_nonpos_of_rim o hc hT ρ hρ r hr hrn hzT hne hd
  have hu := Manifold3.DoubleSum.hasEulerChar_union_of_disjoint
    (hT.isClosed_component x).1.isCompact (hT.isClosed_component z).1.isCompact
    (hrest ▸ disjoint_sdiff_right) hb hd
  have := (hu.of_homeomorph (Homeomorph.setCongr (show C ∪ connectedComponentIn T z = T by
    rw [← hrest, union_sdiff_cancel (connectedComponentIn_subset T x)]))).unique htot
  omega

/-- **A surface of smaller complexity.** In the same setting, if the Euler characteristic is one
less than that of the type `(g, b)`, the cut surface has smaller complexity than this type; the
maps with a lift on the given surface keep one on it. -/
theorem exists_isCutSurface_surfaceComplexity_lt_of_sideDisc (o : Manifold.Orientation (𝓡∂ 3) M)
    (hS : IsSmoothTwoSidedSurface S) (hc : IsConnected S) {g b : ℕ}
    (ha : HasEulerChar S (surfaceEulerChar g b - 1))
    (f : C(M, Circle)) {θ : M → ℝ} (hθ : ContinuousOn θ Sᶜ)
    (hθf : ∀ x ∉ S, Circle.exp (θ x) = f x)
    (hno : ¬ ∃ L : M → ℝ, ContinuousOn L (manifoldBoundary 3 M) ∧
      ∀ x ∈ manifoldBoundary 3 M, Circle.exp (L x) = f x)
    {W : Set M} {H : M → ℝ} (hW : IsOpen W) (hWI : W ⊆ (𝓡∂ 3).interior M)
    (hH : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ H W)
    (hzero : {x ∈ W | H x = 0} = S ∩ (𝓡∂ 3).interior M)
    (hreg : ∀ x ∈ S ∩ (𝓡∂ 3).interior M, ∃ v : EuclideanSpace ℝ (Fin 3),
      mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) H x v ≠ (0 : ℝ))
    (F : C(closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, M)) (hF : ∀ z, F z ∈ W ∧ 0 ≤ H (F z))
    (R : C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, S))
    (hR : ∀ z, (R z : M) = F ⟨z, sphere_subset_closedBall z.2⟩)
    {Y : Type*} [TopologicalSpace Y] (ρ : C(S, Y)) (hRn : ¬ (ρ.comp R).Nullhomotopic)
    (hρ : ∀ γ : C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, S), Injective γ →
      (∀ z, (γ z : M) ∈ manifoldBoundary 3 M) →
      ((⟨Subtype.val, continuous_subtype_val⟩ : C(S, M)).comp γ).Nullhomotopic →
        (ρ.comp γ).Nullhomotopic) :
    ∃ U : Set M, IsCutSurface U ∧ surfaceComplexity U < toLex (2 * g + b, g) ∧
      ∀ h : C(M, Circle), (∃ L : M → ℝ, ContinuousOn L S ∧ ∀ x ∈ S, Circle.exp (L x) = h x) →
        ∃ L : M → ℝ, ContinuousOn L U ∧ ∀ x ∈ U, Circle.exp (L x) = h x := by
  obtain ⟨U, hU, ⟨χ, hχ, hle⟩, hUl⟩ := exists_isCutSurface_neg_eulerChar_le_of_sideDisc o hS hc ha
    f hθ hθf hno hW hWI hH hzero hreg F hF R hR ρ hRn hρ
  refine ⟨U, hU, ?_, hUl⟩
  obtain ⟨hUs, -, hUc, ⟨x, hxU, hxb⟩, -⟩ := hU
  obtain ⟨g₁, n₁, htype⟩ := hUs.exists_isOfType o hUc
  have := htype.compactSpace
  have := htype.connectedSpace
  obtain ⟨g', b', ht, -, -⟩ :=
    htype.isOrientableManifold_other.exists_isSurfaceOfType (⟨x, hxU⟩ : U)
  have hb' : 0 < b' := by
    obtain ⟨σ⟩ := ht.boundaryComponents
    exact Fin.pos (σ (ConnectedComponents.mk ⟨⟨x, hxU⟩, (hUs.mem_boundary_iff _).2 hxb⟩))
  obtain rfl := hχ.unique (ht.hasEulerChar hb')
  rw [surfaceComplexity_eq ht]
  simp only [surfaceEulerChar] at hle
  exact Prod.Lex.toLex_lt_toLex.2 (.inl (by omega))

end NormalSurfaces.Haken.Hierarchy

end
