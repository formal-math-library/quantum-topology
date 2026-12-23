/-
Link cobordisms between 3-spheres as regions of morphisms of linked balls.
-/
import Canon.Bordism.Ends
import Canon.Lemmas.AdditionalLemmas.LinkedBalls.RegionDiffeomorph
import Canon.Lemmas.Bordism.EndsBoundary
import Canon.Lemmas.Manifold.InverseWithin
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold.OrientedBoundarySumMap
import Canon.Lemmas.Manifold.OrientedBoundaryTransfer
import Canon.FurtherTheorems.LinksInSpheres.Cobordism

/-!
# Link cobordisms as regions

A link cobordism between links in two 3-spheres lies in an abstract oriented 4-manifold.  If the
3-spheres are the boundaries of linked balls, this 4-manifold can be the region of a morphism of
linked balls.  It is then the region of exactly the equivalent morphisms.

## Main definitions and results

* `AdditionalLemmas.LinkedBalls.IsSphereOf`: a link in a 3-sphere is that of a linked ball.
* `AdditionalLemmas.LinkedBalls.IsRegionOf`: a link cobordism is the region of a morphism.
* `AdditionalLemmas.LinkedBalls.IsRegionOf.preserves`: the 4-manifold goes to it with its orientation.
* `AdditionalLemmas.LinkedBalls.IsRegionOf.exists_isRegionOf_iff_equivalent`: the other morphisms.
-/

open Set Function Metric Module Manifold FoamCat FurtherTheorems.LinksInSpheres FurtherNotions.LinkedBalls
open scoped Manifold ContDiff

noncomputable section

namespace AdditionalLemmas.LinkedBalls

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The map `i` places the 3-sphere of the link `K` as the oriented boundary of the linked ball `X`,
and `K`, with its orientation, as the link of `X`. -/
structure IsSphereOf (K : LinkInSphere) (X : BallLink) (i : K.sphere.carrier → X.space) : Prop where
  /-- The map is smooth. -/
  contMDiff : ContMDiff (𝓡 3) (𝓡∂ 4) ∞ i
  /-- The 3-sphere is the oriented boundary. -/
  isBoundary : K.sphere.orientation.IsBoundary i X.orientation
  /-- The vectors that point in the direction of the links correspond. -/
  image_tangents : tangentMap (𝓡 3) (𝓡∂ 4) i '' K.link.tangents =
    {v | ∃ k t, ∃ a : ℝ, 0 < a ∧
      v = ⟨X.link k t, a • mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 4) (X.link k) t (1 : ℝ)⟩}

variable {K L : LinkInSphere} {X Y : BallLink} {i : K.sphere.carrier → X.space}
  {j : L.sphere.carrier → Y.space}

/-- The map `D` is a diffeomorphism from the 4-manifold of the link cobordism `C` onto the region of
the morphism `f` of linked balls.  By the maps `i` and `j` it is the identity on the two 3-spheres,
and it carries the oriented surface of `C` to that of `f`. -/
structure IsRegionOf (i : K.sphere.carrier → X.space) (j : L.sphere.carrier → Y.space)
    (C : OrientedCobordism K L) (f : BallCobordism X Y) (D : C.space.carrier → Y.space) : Prop where
  /-- It is smooth. -/
  contMDiff : ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ D
  /-- It is injective. -/
  injective : Injective D
  /-- Its differentials are injective. -/
  injective_mfderiv : ∀ w, Injective (mfderiv (𝓡∂ 4) (𝓡∂ 4) D w)
  /-- It maps onto the region. -/
  range_eq : range D = region f
  /-- The incoming 3-sphere goes to the boundary of the inner ball. -/
  apply_inEnd : ∀ x, D (C.space.inEnd x) = f.embedding (i x)
  /-- The outgoing 3-sphere goes to the boundary of the outer ball. -/
  apply_outEnd : ∀ y, D (C.space.outEnd y) = j y
  /-- The surfaces correspond. -/
  image_carrier : D '' C.surface.carrier = f.surface.carrier
  /-- So do their orientations. -/
  mapFrames_eq : mapFrames D C.surface = f.surface.frames

/-- The points of the links correspond. -/
theorem IsSphereOf.image_carrier (h : IsSphereOf K X i) : i '' K.link.carrier = X.link.carrier := by
  ext y
  constructor
  · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    obtain ⟨k, t, a, -, e⟩ := h.image_tangents.le (mem_image_of_mem _ hv)
    exact mem_iUnion.2 ⟨k, t, (congrArg Bundle.TotalSpace.proj e).symm⟩
  · intro hy
    obtain ⟨k, t, rfl⟩ := mem_iUnion.1 hy
    obtain ⟨v, hv, e⟩ := h.image_tangents.ge ⟨k, t, 1, one_pos, rfl⟩
    exact ⟨v.proj, mem_image_of_mem _ hv, congrArg Bundle.TotalSpace.proj e⟩

/-- The directions of the link of a linked ball, in a manifold that contains the ball. -/
theorem IsSphereOf.image_tangents_comp (h : IsSphereOf K X i) {ι : X.space → Y.space}
    (hι : ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ ι) :
    tangentMap (𝓡 3) (𝓡∂ 4) (ι ∘ i) '' K.link.tangents =
      {v | ∃ k t, ∃ a : ℝ, 0 < a ∧
        v = ⟨ι (X.link k t), a • mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 4) (fun s => ι (X.link k s)) t (1 : ℝ)⟩} := by
  have hd {k t} (a : ℝ) : tangentMap (𝓡∂ 4) (𝓡∂ 4) ι
      ⟨X.link k t, a • mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 4) (X.link k) t (1 : ℝ)⟩ =
        ⟨ι (X.link k t), a • mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 4) (fun s => ι (X.link k s)) t (1 : ℝ)⟩ := by
    have h1 := mfderiv_comp t (hι.mdifferentiableAt (x := X.link k t) (by simp))
      ((X.link.contMDiff k).mdifferentiableAt (x := t) (by simp))
    refine congrArg (Bundle.TotalSpace.mk _) ?_
    exact ((mfderiv (𝓡∂ 4) (𝓡∂ 4) ι (X.link k t)).map_smul a _).trans
      (congrArg (a • ·) (DFunLike.congr_fun h1 (1 : ℝ)).symm)
  rw [tangentMap_comp (hι.mdifferentiable (by simp)) (h.contMDiff.mdifferentiable (by simp)),
    image_comp, h.image_tangents]
  ext v
  constructor
  · rintro ⟨_, ⟨k, t, a, ha, rfl⟩, rfl⟩
    exact ⟨k, t, a, ha, hd a⟩
  · rintro ⟨k, t, a, ha, rfl⟩
    exact ⟨_, ⟨k, t, a, ha, rfl⟩, hd a⟩

namespace IsRegionOf

variable {C : OrientedCobordism K L} {f g : BallCobordism X Y} {D D' : C.space.carrier → Y.space}

/-- Points of the 4-manifold go to the region. -/
theorem apply_mem_region (h : IsRegionOf i j C f D) (w : C.space.carrier) : D w ∈ region f :=
  h.range_eq ▸ mem_range_self w

/-- The placement of the 4-manifold preserves orientation, as it does so at the outgoing sphere. -/
theorem preserves (h : IsRegionOf i j C f D) (hj : IsSphereOf L Y j) :
    C.space.orientation.Preserves Y.orientation D := by
  obtain ⟨e⟩ := C.isProduct'
  obtain ⟨ν⟩ := L.isSphere'
  have : PreconnectedSpace (sphere (0 : E4) 1) := Subtype.preconnectedSpace (isPreconnected_sphere
    (by rw [← finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0 1)
  have : PreconnectedSpace C.space.carrier :=
    e.symm.surjective.denseRange.preconnectedSpace e.symm.continuous
  have hd (w) : Bijective (mfderiv (𝓡∂ 4) (𝓡∂ 4) D w) := by
    let A : E4 →L[ℝ] E4 := mfderiv (𝓡∂ 4) (𝓡∂ 4) D w
    exact ⟨h.injective_mfderiv w,
      LinearMap.surjective_of_injective (f := A.toLinearMap) (h.injective_mfderiv w)⟩
  let y₀ : L.sphere.carrier := ν.symm ⟨EuclideanSpace.single 0 1, by simp⟩
  have h0 : C.space.orientation.PreservesAt Y.orientation D (C.space.outEnd y₀) := by
    refine (Orientation.preservesAt_or_neg _ _ (hd _)).resolve_right fun hn => ?_
    have hφ : ContMDiff (𝓡 3) (𝓡 3) ∞
        (Sum.elim (fun _ => y₀) id : K.sphere.carrier ⊕ L.sphere.carrier → L.sphere.carrier) :=
      contMDiff_const.sumElim contMDiff_id
    have h1 := (BordismB.isBoundary_sumElim_ends C.space).preservesAt_of_comp_eventuallyEq
      hj.isBoundary.neg (π := D) (x := .inr y₀) (h.contMDiff.mdifferentiableAt (by simp)) hn
      (hφ.mdifferentiableAt (by simp)) (Filter.eventually_of_mem
        (isOpen_range_inr.mem_nhds (mem_range_self y₀)) (by
          rintro _ ⟨y, rfl⟩
          exact h.apply_outEnd y))
    have h2 := h1.comp (Orientation.preserves_inr (-K.sphere.orientation) L.sphere.orientation y₀)
      (hφ.mdifferentiableAt (by simp)) (ContMDiff.inr.mdifferentiableAt one_ne_zero)
    exact (L.sphere.orientation.preservesAt_id y₀).not_neg h2
  exact fun w => h0.of_isPreconnected isPreconnected_univ
    (fun _ _ => h.contMDiff.contMDiffAt.of_le (by simp)) (fun w _ => hd w) (mem_univ _) (mem_univ w)

/-- The differential of a composite with a map of the region. -/
theorem hasMFDerivAt_comp (h : IsRegionOf i j C f D) {G : Y.space → Y.space}
    (hG : ContMDiffOn (𝓡∂ 4) (𝓡∂ 4) ∞ G (region f)) (w : C.space.carrier) :
    HasMFDerivAt (𝓡∂ 4) (𝓡∂ 4) (G ∘ D) w
      ((mfderivWithin (𝓡∂ 4) (𝓡∂ 4) G (region f) (D w)).comp (mfderiv (𝓡∂ 4) (𝓡∂ 4) D w)) :=
  hasMFDerivWithinAt_univ.1 <|
    ((hG _ (h.apply_mem_region w)).mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt.comp w
      (h.contMDiff.mdifferentiableAt (x := w) (by simp)).hasMFDerivAt.hasMFDerivWithinAt
      fun z _ => h.apply_mem_region z

/-- The positive bases after a map of the region. -/
theorem mapFrames_comp (h : IsRegionOf i j C f D) {G : Y.space → Y.space}
    (hG : ContMDiffOn (𝓡∂ 4) (𝓡∂ 4) ∞ G (region f)) :
    mapFrames (G ∘ D) C.surface = Prod.map (tangentMapWithin (𝓡∂ 4) (𝓡∂ 4) G (region f))
      (tangentMapWithin (𝓡∂ 4) (𝓡∂ 4) G (region f)) '' f.surface.frames := by
  have hv (v) : tangentMap (𝓡∂ 4) (𝓡∂ 4) (G ∘ D) v =
      tangentMapWithin (𝓡∂ 4) (𝓡∂ 4) G (region f) (tangentMap (𝓡∂ 4) (𝓡∂ 4) D v) :=
    congrArg (Bundle.TotalSpace.mk _)
      (DFunLike.congr_fun (h.hasMFDerivAt_comp hG v.proj).mfderiv v.2)
  rw [← h.mapFrames_eq, mapFrames, mapFrames, image_image]
  exact image_congr fun v _ => Prod.ext (hv v.1) (hv v.2)

/-- A diffeomorphism of regions carries one placement of the 4-manifold to another. -/
theorem comp (h : IsRegionOf i j C f D) (hi : IsSphereOf K X i) (hj : IsSphereOf L Y j)
    {G : Y.space → Y.space} (hG : IsRegionDiffeomorph f g G) : IsRegionOf i j C g (G ∘ D) where
  contMDiff := hG.contMDiffOn.comp_contMDiff h.contMDiff h.apply_mem_region
  injective w w' e := h.injective (hG.injOn (h.apply_mem_region w) (h.apply_mem_region w') e)
  injective_mfderiv w := by
    rw [(h.hasMFDerivAt_comp hG.contMDiffOn w).mfderiv]
    exact (hG.bijective _ (h.apply_mem_region w)).1.comp (h.injective_mfderiv w)
  range_eq := by rw [range_comp, h.range_eq, hG.image_region]
  apply_inEnd x := (congrArg G (h.apply_inEnd x)).trans
    (hG.eq_inner _ (hi.isBoundary.2.2.1 ▸ mem_range_self x))
  apply_outEnd y := (congrArg G (h.apply_outEnd y)).trans
    (hG.eq_outer _ (hj.isBoundary.2.2.1 ▸ mem_range_self y))
  image_carrier := by rw [image_comp, h.image_carrier, hG.image_carrier]
  mapFrames_eq := by rw [h.mapFrames_comp hG.contMDiffOn, hG.image_frames]

/-- The inverse of a placement of the 4-manifold is smooth. -/
theorem exists_leftInverse (h : IsRegionOf i j C f D) : ∃ R : Y.space → C.space.carrier,
    ContMDiffOn (𝓡∂ 4) (𝓡∂ 4) ∞ R (region f) ∧ LeftInverse R D := by
  obtain ⟨P, Q, -, -, hPQ⟩ := FloerLinks.Ball.exists_nested_diffeomorph f
  obtain ⟨e⟩ := C.isProduct'
  have : Nonempty C.space.carrier := ⟨e.symm (⟨0, le_rfl, zero_le_one⟩,
    ⟨EuclideanSpace.single 0 1, by simp⟩)⟩
  have hc : ContMDiff (𝓡∂ 4) (𝓡 4) ∞ (coord P ∘ D) := (contMDiff_coord P).comp h.contMDiff
  have hi : Injective (coord P ∘ D) := (injective_coord P).comp h.injective
  have hr : (coord P ∘ D) '' univ = shell := by
    rw [image_univ, range_comp, h.range_eq, region_eq_image hPQ, image_image]
    exact (image_congr fun x hx => coord_point P hx.2).trans (image_id' _)
  have hd (w) : Bijective (mfderiv (𝓡∂ 4) (𝓡 4) (coord P ∘ D) w) := by
    have hw : Injective (mfderiv (𝓡∂ 4) (𝓡 4) (coord P ∘ D) w) := by
      rw [mfderiv_comp w ((contMDiff_coord P).mdifferentiableAt (by simp))
        (h.contMDiff.mdifferentiableAt (by simp))]
      exact (bijective_mfderiv_coord P _).1.comp (h.injective_mfderiv w)
    let A : E4 →L[ℝ] E4 := mfderiv (𝓡∂ 4) (𝓡 4) (coord P ∘ D) w
    exact ⟨hw, LinearMap.surjective_of_injective (f := A.toLinearMap) hw⟩
  have hR := contMDiffOn_invFunOn_of_bijective_mfderiv isOpen_univ isCompact_univ
    (fun w _ => hc w) hi.injOn (fun w _ => hd w) (hr ▸ uniqueDiffOn_shell)
  rw [hr] at hR
  refine ⟨invFunOn (coord P ∘ D) univ ∘ coord P,
    hR.comp (contMDiff_coord P).contMDiffOn fun y hy => ?_,
    fun w => hi.injOn.leftInvOn_invFunOn (mem_univ w)⟩
  obtain ⟨w, rfl⟩ := h.range_eq.ge hy
  exact hr ▸ mem_image_of_mem _ (mem_univ w)

/-- Two placements of one 4-manifold differ by a diffeomorphism of regions. -/
theorem exists_isRegionDiffeomorph (h : IsRegionOf i j C f D) (h' : IsRegionOf i j C g D')
    (hi : IsSphereOf K X i) (hj : IsSphereOf L Y j) : ∃ G, IsRegionDiffeomorph f g G := by
  obtain ⟨R, hR, hRD⟩ := h.exists_leftInverse
  have hG : ContMDiffOn (𝓡∂ 4) (𝓡∂ 4) ∞ (D' ∘ R) (region f) := h'.contMDiff.comp_contMDiffOn hR
  have hGD : (D' ∘ R) ∘ D = D' := funext fun w => congrArg D' (hRD w)
  have hv (w) : (D' ∘ R) (D w) = D' w := congrFun hGD w
  refine ⟨D' ∘ R, hG, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← h.range_eq]
    rintro _ ⟨w, rfl⟩ _ ⟨w', rfl⟩ e
    rw [hv, hv] at e
    rw [h'.injective e]
  · intro y hy
    obtain ⟨w, rfl⟩ := h.range_eq.ge hy
    let A : E4 →L[ℝ] E4 := mfderivWithin (𝓡∂ 4) (𝓡∂ 4) (D' ∘ R) (region f) (D w)
    let B : E4 →L[ℝ] E4 := mfderiv (𝓡∂ 4) (𝓡∂ 4) D w
    have hAB : Injective (A ∘ B) := by
      have e := h'.injective_mfderiv w
      rw [← hGD, (h.hasMFDerivAt_comp hG w).mfderiv] at e
      exact e
    have hA : Injective A := hAB.of_comp_right
      (LinearMap.surjective_of_injective (f := B.toLinearMap) (h.injective_mfderiv w))
    exact ⟨hA, LinearMap.surjective_of_injective (f := A.toLinearMap) hA⟩
  · rw [← h.range_eq, ← range_comp, hGD, h'.range_eq]
  · intro y hy
    obtain ⟨y, rfl⟩ := hj.isBoundary.2.2.1.ge hy
    rw [← h.apply_outEnd, hv, h'.apply_outEnd, h.apply_outEnd]
  · intro x hx
    obtain ⟨x, rfl⟩ := hi.isBoundary.2.2.1.ge hx
    rw [← h.apply_inEnd, hv, h'.apply_inEnd]
  · rw [← h.image_carrier, ← image_comp, hGD, h'.image_carrier]
  · rw [← h.mapFrames_comp hG, hGD, h'.mapFrames_eq]

/-- A link cobordism that is the region of a morphism is that of exactly the morphisms that are
equivalent to it. -/
theorem exists_isRegionOf_iff_equivalent (h : IsRegionOf i j C f D) (hi : IsSphereOf K X i)
    (hj : IsSphereOf L Y j) : (∃ D, IsRegionOf i j C g D) ↔ f.Equivalent g :=
  .trans ⟨fun ⟨_, h'⟩ => (h.exists_isRegionDiffeomorph h' hi hj).imp fun _ hG => ⟨hG, by simp⟩,
    fun ⟨_, hG, _⟩ => ⟨_, h.comp hi hj hG⟩⟩ equivalent_iff_exists_isRegionDiffeomorph.symm

end IsRegionOf

end AdditionalLemmas.LinkedBalls

end
