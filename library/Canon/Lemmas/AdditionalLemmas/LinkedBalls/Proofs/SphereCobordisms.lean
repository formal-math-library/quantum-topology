/-
Every link cobordism between 3-spheres is the region of a morphism of linked balls.
-/
import Canon.Lemmas.AdditionalLemmas.LinkedBalls.CollaredEnds
import Canon.Lemmas.AdditionalLemmas.LinkedBalls.Proofs.BoundarySphere
import Canon.Lemmas.AdditionalLemmas.LinkedBalls.SphereRegions
import Canon.Lemmas.FurtherTheorems.LinksInSpheres.Marking
import Canon.Lemmas.FurtherTheorems.LinksInSpheres.ShellChange
import Canon.Lemmas.FurtherTheorems.LinksInSpheres.SlabExists

/-!
# Link cobordisms between 3-spheres

A link cobordism between links in two 3-spheres lies in an abstract oriented 4-manifold that is
diffeomorphic to `S³ × [0, 1]`.  If the 3-spheres are the boundaries of linked balls, it is the
region of a morphism of linked balls, which is unique up to equivalence.

## Main results

* `AdditionalLemmas.LinkedBalls.exists_isRegionOf`: every link cobordism is a region.
* `AdditionalLemmas.LinkedBalls.exists_forall_isRegionOf_iff_equivalent`: the morphisms with this region.
-/

open Set Function Metric Module Manifold FoamCat FloerLinks.Ball FurtherTheorems.LinksInSpheres
  FurtherNotions.LinkedBalls
open scoped Manifold ContDiff

noncomputable section

namespace AdditionalLemmas.LinkedBalls

variable {K L : LinkInSphere} {X Y : BallLink} {i : K.sphere.carrier → X.space}
  {j : L.sphere.carrier → Y.space}

/-- **Every link cobordism is a region.** -/
theorem exists_isRegionOf (hi : IsSphereOf K X i) (hj : IsSphereOf L Y j)
    (C : OrientedCobordism K L) :
    ∃ (f : BallCobordism X Y) (D : C.space.carrier → Y.space), IsRegionOf i j C f D := by
  obtain ⟨f₀, hf₀⟩ := exists_preserves K.isSphere'
  have : PreconnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    Subtype.preconnectedSpace (isPreconnected_sphere (by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
      norm_num) 0 1)
  have : PreconnectedSpace K.sphere.carrier :=
    f₀.surjective.denseRange.preconnectedSpace f₀.continuous
  have : PreconnectedSpace L.sphere.carrier := by
    obtain ⟨e, -⟩ := exists_preserves L.isSphere'
    exact e.surjective.denseRange.preconnectedSpace e.continuous
  obtain ⟨e⟩ := C.isProduct'
  obtain ⟨g, Θ, Φ, hg, hΘ, -, hΦ⟩ := exists_isSlabChart e f₀ hf₀
  obtain ⟨Q, hQ, hQi⟩ := exists_preserves_diffeomorph_retract (hi.contMDiff.comp f₀.contMDiff)
    (hi.isBoundary.comp_of_preserves (f₀.contMDiff.of_le (by simp)) f₀.toHomeomorph.isEmbedding
      f₀.surjective hf₀)
  obtain ⟨P, hP, hPj⟩ := exists_preserves_diffeomorph_retract (hj.contMDiff.comp g.contMDiff)
    (hj.isBoundary.comp_of_preserves (g.contMDiff.of_le (by simp)) g.toHomeomorph.isEmbedding
      g.surjective hg)
  -- the map of the 4-manifold and the inner ball
  have hnorm (w) : 1 / 2 ≤ ‖toShell Φ w‖ ∧ ‖toShell Φ w‖ ≤ 1 := (apply_toShell hΘ hΦ w).1
  let D : C.space.carrier → Y.space := fun w => point P (toShell Φ w)
  have hDc (w) : coord P (D w) = toShell Φ w := coord_point P (hnorm w).2
  have hD : ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ D := (contMDiffOn_point P).comp_contMDiff
    (contMDiff_toShell hΦ) fun w => mem_closedBall_zero_iff.2 (hnorm w).2
  have hDi : Injective D := fun w w' h => injective_toShell hΘ hΦ <| by rw [← hDc, h, hDc]
  have hDd (w) : Injective (mfderiv (𝓡∂ 4) (𝓡∂ 4) D w) := by
    have h := injective_mfderiv_toShell hΘ hΦ w
    rw [← show coord P ∘ D = toShell Φ from funext hDc, mfderiv_comp w
      ((contMDiff_coord P).mdifferentiableAt (by simp)) (hD.mdifferentiableAt (by simp))] at h
    exact Injective.of_comp (f := mfderiv (𝓡∂ 4) (𝓡 4) (coord P) (D w)) h
  let ι : X.space → Y.space := fun x => P (UnitBall.half (Q.symm x))
  have hι : ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ ι :=
    P.contMDiff.comp (UnitBall.contMDiff_half.comp Q.symm.contMDiff)
  have hιo : X.orientation.Preserves Y.orientation ι := fun x =>
    (hP _).comp ((UnitBall.preserves_half _).comp (hQ.diffeomorph_symm x)
      (UnitBall.contMDiff_half.mdifferentiableAt (by simp)) (Q.symm.mdifferentiable (by simp) x))
      (P.mdifferentiable (by simp) _)
      ((UnitBall.contMDiff_half.comp Q.symm.contMDiff).mdifferentiableAt (by simp))
  have hin (x) : D (C.space.inEnd x) = ι (i x) := by
    obtain ⟨p, rfl⟩ := EquivLike.surjective f₀ x
    have h1 : C.space.inEnd (f₀ p) = Θ (p, 0) := (hΘ.bottom p).symm
    have h2 : Q.symm (i (f₀ p)) = UnitBall.retract p := by
      rw [← Q.symm_apply_apply (UnitBall.retract p)]
      exact congrArg Q.symm (hQi p).symm
    show P (UnitBall.retract _) = P (UnitBall.half _)
    rw [h1, toShell_apply hΦ p ⟨le_rfl, zero_le_one⟩, h2, UnitBall.half,
      UnitBall.coe_retract (norm_eq_of_mem_sphere p).le, shellAt, mul_zero, add_zero]
  have hout (y) : D (C.space.outEnd y) = j y := by
    obtain ⟨p, rfl⟩ := EquivLike.surjective g y
    have h1 : C.space.outEnd (g p) = Θ (p, 1) := (hΘ.top p).symm
    refine Eq.trans ?_ (hPj p)
    show P (UnitBall.retract _) = _
    rw [h1, toShell_apply hΦ p ⟨zero_le_one, le_rfl⟩, shellAt, mul_one, add_halves, one_smul]
  have hint (y) : y ∈ ι '' (𝓡∂ 4).interior X.space ↔ ‖coord P y‖ < 1 / 2 := by
    have h1 := Set.ext_iff.1 UnitBall.image_half_interior (P.symm y)
    refine Iff.trans ?_ h1
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨Q.symm x, by rwa [← mem_preimage, Q.symm.preimage_interior (by simp)],
        (P.symm_apply_apply _).symm⟩
    · rintro ⟨q, hq, e⟩
      refine ⟨Q q, by rwa [← mem_preimage, Q.preimage_interior (by simp)], ?_⟩
      show P (UnitBall.half (Q.symm (Q q))) = y
      rw [Q.symm_apply_apply, e, P.apply_symm_apply]
  have hr : range D = (ι '' (𝓡∂ 4).interior X.space)ᶜ := by
    ext y
    rw [mem_compl_iff, hint, not_lt]
    constructor
    · rintro ⟨w, rfl⟩
      rw [hDc]
      exact (hnorm w).1
    · intro hy
      have hy' : coord P y ∈ FloerLinks.Ball.roundShell := ⟨hy, norm_coord_le P y⟩
      refine ⟨Θ (_, _), (congrArg (point P) ((toShell_apply hΦ _ (shellLevel_mem_Icc hy')).trans
        (shellAt_radialDir (FloerLinks.Ball.ne_zero_of_mem_roundShell hy')))).trans
          (point_coord P y)⟩
  let f : BallCobordism X Y :=
    { embedding := ι
      contMDiff_embedding' := hι
      injective_embedding' :=
        P.injective.comp (UnitBall.half_injective.comp Q.symm.injective)
      preserves_embedding' := hιo
      range_subset_interior' := by
        rintro _ ⟨x, rfl⟩
        rw [← mem_preimage (f := P), P.preimage_interior (by simp)]
        exact UnitBall.range_half_subset (mem_range_self _)
      surface := C.surface.mapImmersion D hD hDi hDd
      surface_subset' := hr ▸ image_subset_range D _
      boundary_eq' := by
        show D '' C.surface.boundary = _
        rw [C.boundary_surface', C.space.boundary_eq, inter_union_distrib_left,
          inter_image_eq_image_carrier C.incoming', inter_image_eq_image_carrier C.outgoing',
          image_union, union_comm, ← hj.image_carrier, ← hi.image_carrier, image_image, image_image,
          image_image]
        exact congrArg₂ _ (image_congr fun y _ => hout y) (image_congr fun x _ => hin x)
      collar_outer' := by
        have h := isCollaredAlong_mapImmersion C.space.isLocalDiffeomorph_outCollar
          C.space.injective_outCollar C.outgoing' hD hDi hDd g (γ := fun k t => Y.link k t)
          ((congrArg (tangentMap (𝓡 3) (𝓡∂ 4) · '' L.link.tangents) (funext hout)).trans
            hj.image_tangents)
        rwa [hr, show (fun y => D (C.space.outCollar (halfLineMk 0, y))) = j from funext hout,
          hj.isBoundary.2.2.1] at h
      collar_inner' := by
        have h := isCollaredAlong_mapImmersion C.space.isLocalDiffeomorph_inCollar
          C.space.injective_inCollar C.incoming' hD hDi hDd f₀ (γ := fun k t => ι (X.link k t))
          ((congrArg (tangentMap (𝓡 3) (𝓡∂ 4) · '' K.link.tangents) (funext hin)).trans
            (hi.image_tangents_comp hι))
        rwa [hr, show (fun x => D (C.space.inCollar (halfLineMk 0, x))) = ι ∘ i from funext hin,
          range_comp, hi.isBoundary.2.2.1] at h }
  exact ⟨f, D, hD, hDi, hDd, hr, hin, hout, rfl, rfl⟩

/-- **Link cobordisms between 3-spheres are regions of morphisms of linked balls.**  Let the
3-spheres of two links be the boundaries of linked balls.  Every link cobordism between the links is
the region of a morphism of the linked balls, and it is the region of exactly the morphisms that are
equivalent to this one. -/
theorem exists_forall_isRegionOf_iff_equivalent (hi : IsSphereOf K X i) (hj : IsSphereOf L Y j)
    (C : OrientedCobordism K L) : ∃ f : BallCobordism X Y, ∀ g : BallCobordism X Y,
      (∃ D, IsRegionOf i j C g D) ↔ f.Equivalent g :=
  let ⟨f, _, h⟩ := exists_isRegionOf hi hj C
  ⟨f, fun _ => h.exists_isRegionOf_iff_equivalent hi hj⟩

end AdditionalLemmas.LinkedBalls

end
