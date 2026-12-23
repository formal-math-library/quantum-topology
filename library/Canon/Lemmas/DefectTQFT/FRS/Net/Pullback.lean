/-
Discs pulled back along an embedding of a surface into itself.
-/
import Canon.Lemmas.DefectTQFT.FRS.Net.Star
import Canon.Lemmas.Manifold.HalfSpaceLocalInverse

/-!
# Discs pulled back along an embedding

An embedding of a compact surface with boundary into itself has a smooth inverse on its image.
So a disc which it meets in the part given, in the coordinates after an isometric involution of
the plane, by a half plane through or beside the centre pulls back to a disc.

## Main results

* `DefectTQFT.Net.contMDiffOn_invFun_range`: the inverse of an embedding is smooth on the image.
* `DefectTQFT.Net.Disc.exists_pullback`: the pulled back discs.
-/

open Set Filter Metric Topology
open scoped Manifold ContDiff

namespace DefectTQFT.Net

noncomputable section

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  [IsManifold (𝓡∂ 2) ∞ X] [T2Space X] [CompactSpace X] {f : X → X}

/-- The inverse of an embedding of a compact surface into itself is smooth on the image. -/
theorem contMDiffOn_invFun_range [Nonempty X] (hf : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ f)
    (hinj : Function.Injective f)
    (hd : ∀ x, Function.Injective (mfderiv (𝓡∂ 2) (𝓡∂ 2) f x)) :
    ContMDiffOn (𝓡∂ 2) (𝓡∂ 2) ∞ (Function.invFun f) (range f) := by
  rintro _ ⟨x, rfl⟩
  set L : Plane →L[ℝ] Plane := mfderiv (𝓡∂ 2) (𝓡∂ 2) f x
  have hL : Function.Injective L := hd x
  obtain ⟨U, g, hU, hxU, -, hg, hgs⟩ := Manifold.HalfSpace.exists_contMDiffOn_leftInverse hf
    (x := x) ⟨hL, (LinearMap.injective_iff_surjective (f := L.toLinearMap)).1 hL⟩ univ_mem
  have hcl : IsClosedEmbedding f := hf.continuous.isClosedEmbedding hinj
  obtain ⟨O, hO, hOU⟩ : ∃ O, IsOpen O ∧ f ⁻¹' O = U := hcl.isInducing.isOpen_iff.1 hU
  have hev : range f ∩ O ⊆ f '' U := by
    rintro _ ⟨⟨w, rfl⟩, hw⟩
    exact mem_image_of_mem f (hOU ▸ hw)
  have hm : f '' U ∈ 𝓝[range f] (f x) :=
    mem_of_superset (inter_mem_nhdsWithin _ (hO.mem_nhds (show x ∈ f ⁻¹' O from hOU ▸ hxU))) hev
  refine (ContMDiffOn.congr hgs ?_ (f x) (mem_image_of_mem f hxU)).mono_of_mem_nhdsWithin hm
  rintro _ ⟨w, hw, rfl⟩
  rw [Function.leftInverse_invFun hinj w, hg w hw]

namespace Disc

/-- **Pulled back discs.** If in the coordinates of an interior disc after the isometric
involution `A` the image of the embedding is the half plane, every smaller concentric disc pulls
back to a disc. -/
theorem exists_pullback (hf : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ f) (hinj : Function.Injective f)
    (hd : ∀ x, Function.Injective (mfderiv (𝓡∂ 2) (𝓡∂ 2) f x)) (U : Disc X)
    (hU : U.radius < U.centre 0) {A : Plane → Plane} (hA : Function.Involutive A)
    (hAd : ContDiff ℝ ∞ A) (hdist : ∀ z w, dist (A z) (A w) = dist z w)
    (hside : ∀ x ∈ U.openPart, x ∈ range f ↔ 0 ≤ A (U.coord x) 0)
    (hcentred : A U.centre 0 = 0 ∨ U.radius ≤ A U.centre 0) {r : ℝ} (hr : 0 < r)
    (hlt : r < U.radius) :
    ∃ D : Disc X, D.centre = A U.centre ∧ D.radius = r ∧ f D.centrePt = U.centrePt ∧
      (∀ x ∈ D.chart.source, D.coord x = A (U.coord (f x))) ∧
      D.carrier = f ⁻¹' (U.shrink r hr hlt.le).carrier ∧
      D.openPart = f ⁻¹' (U.shrink r hr hlt.le).openPart ∧
      D.rim = f ⁻¹' (U.shrink r hr hlt.le).rim := by
  classical
  have : Nonempty X := ⟨U.centrePt⟩
  set c := A U.centre with hc
  have hball : ∀ z, A z ∈ ball U.centre U.radius ↔ z ∈ ball c U.radius := fun z => by
    rw [mem_ball, mem_ball, ← hdist (A z), hA z]
  have hup : ∀ z ∈ ball U.centre U.radius, z ∈ upper := fun z hz => by
    have h1 : dist (z 0) (U.centre 0) ≤ dist z U.centre := PiLp.dist_apply_le z U.centre 0
    have h2 : dist z U.centre < U.radius := hz
    rw [Real.dist_eq] at h1
    show 0 ≤ z 0
    linarith [(abs_le.1 h1).1]
  set p : Plane → X := fun z => U.coord.symm (A z) with hp
  have hpU : ∀ z ∈ ball c U.radius, p z ∈ U.openPart ∧ U.coord (p z) = A z := by
    intro z hz
    have hz' := (hball z).2 hz
    have ht := U.mem_target (ball_subset_closedBall hz') (hup _ hz')
    refine ⟨⟨?_, ?_⟩, U.coord.right_inv ht⟩
    · rw [← U.coord_source]
      exact U.coord.map_target ht
    · rw [mem_preimage, hp, U.coord.right_inv ht]
      exact hz'
  have hcoord : ∀ x ∈ f ⁻¹' U.openPart,
      A (U.coord (f x)) ∈ ball c U.radius ∩ upper := fun x hx => by
    refine ⟨?_, (hside _ hx).1 (mem_range_self x)⟩
    rw [mem_ball, hdist]
    exact hx.2
  have hpf : ∀ z ∈ ball c U.radius ∩ upper, f (Function.invFun f (p z)) = p z := fun z hz =>
    Function.invFun_eq ((hside _ (hpU z hz.1).1).2 (by rw [(hpU z hz.1).2, hA]; exact hz.2))
  have hfwd : ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, Plane) ∞ (fun x => A (U.coord (f x)))
      (f ⁻¹' U.openPart) := fun x hx =>
    ((hAd.contMDiff.contMDiffAt).comp x
      ((U.chart.contMDiffAt_extend U.chart_mem hx.1).comp x hf.contMDiffAt)).contMDiffWithinAt
  have hbwd : ContMDiffOn 𝓘(ℝ, Plane) (𝓡∂ 2) ∞ (fun z => Function.invFun f (p z))
      (ball c U.radius ∩ upper) := by
    refine (contMDiffOn_invFun_range hf hinj hd).comp ?_ fun z hz => ?_
    · refine (contMDiffOn_extend_symm U.chart_mem).comp hAd.contMDiff.contMDiffOn fun z hz => ?_
      have h := U.mem_target (ball_subset_closedBall ((hball z).2 hz.1))
        (hup _ ((hball z).2 hz.1))
      rwa [coord, U.chart.extend_target, ← (𝓡∂ 2).image_eq] at h
    · exact ⟨_, hpf z hz⟩
  let φ : OpenPartialHomeomorph X (EuclideanHalfSpace 2) :=
    { toFun := fun x => (𝓡∂ 2).symm (A (U.coord (f x)))
      invFun := fun w => Function.invFun f (p ((𝓡∂ 2) w))
      source := f ⁻¹' U.openPart
      target := (𝓡∂ 2) ⁻¹' ball c U.radius
      map_source' := fun x hx => by
        show (𝓡∂ 2) ((𝓡∂ 2).symm (A (U.coord (f x)))) ∈ ball c U.radius
        rw [(𝓡∂ 2).right_inv (range_model ▸ (hcoord x hx).2)]
        exact (hcoord x hx).1
      map_target' := fun w hw => by
        show f (Function.invFun f (p ((𝓡∂ 2) w))) ∈ U.openPart
        rw [hpf _ ⟨hw, range_model ▸ mem_range_self w⟩]
        exact (hpU _ hw).1
      left_inv' := fun x hx => by
        show Function.invFun f (p ((𝓡∂ 2) ((𝓡∂ 2).symm (A (U.coord (f x)))))) = x
        rw [(𝓡∂ 2).right_inv (range_model ▸ (hcoord x hx).2), hp]
        show Function.invFun f (U.coord.symm (A (A (U.coord (f x))))) = x
        rw [hA, U.coord.left_inv (by rw [U.coord_source]; exact hx.1),
          Function.leftInverse_invFun hinj x]
      right_inv' := fun w hw => by
        show (𝓡∂ 2).symm (A (U.coord (f (Function.invFun f (p ((𝓡∂ 2) w)))))) = w
        rw [hpf _ ⟨hw, range_model ▸ mem_range_self w⟩, (hpU _ hw).2, hA, (𝓡∂ 2).left_inv]
      open_source := U.isOpen_openPart.preimage hf.continuous
      open_target := isOpen_ball.preimage (𝓡∂ 2).continuous
      continuousOn_toFun := (𝓡∂ 2).continuous_symm.comp_continuousOn hfwd.continuousOn
      continuousOn_invFun := hbwd.continuousOn.comp (𝓡∂ 2).continuous.continuousOn
        fun w hw => ⟨hw, range_model ▸ mem_range_self w⟩ }
  have hext : ∀ x ∈ φ.source, φ.extend (𝓡∂ 2) x = A (U.coord (f x)) := fun x hx =>
    (𝓡∂ 2).right_inv (range_model ▸ (hcoord x hx).2)
  have hφ : φ ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ X := by
    refine φ.mem_maximalAtlas_of_contMDiffOn ?_ ?_
    · refine (𝓡∂ 2).contMDiffOn_symm.comp hfwd fun x hx => ?_
      exact range_model ▸ (hcoord x hx).2
    · exact hbwd.comp (𝓡∂ 2).contMDiff.contMDiffOn fun w hw => ⟨hw, range_model ▸ mem_range_self w⟩
  have hcup : c ∈ upper := by
    rcases hcentred with h | h
    exacts [h.ge, (U.radius_pos.le.trans h)]
  have htgt : ∀ z, z ∈ closedBall c r ∩ upper → z ∈ (φ.extend (𝓡∂ 2)).target := fun z hz => by
    rw [φ.extend_target, range_model]
    refine ⟨?_, hz.2⟩
    show (𝓡∂ 2) ((𝓡∂ 2).symm z) ∈ ball c U.radius
    rw [(𝓡∂ 2).right_inv (range_model ▸ hz.2)]
    exact closedBall_subset_ball hlt hz.1
  let D : Disc X :=
    { chart := φ
      chart_mem := hφ
      centre := c
      centre_mem := hcup
      radius := r
      radius_pos := hr
      subset_target := fun z hz => htgt z hz
      centred := hcentred.imp id hlt.trans_le }
  have hset : ∀ S : Set Plane, S ⊆ closedBall U.centre r →
      {x | x ∈ φ.source ∧ φ.extend (𝓡∂ 2) x ∈ A ⁻¹' S} =
        f ⁻¹' (U.chart.source ∩ U.coord ⁻¹' S) := by
    intro S hS
    ext x
    constructor
    · rintro ⟨hx, hS'⟩
      rw [mem_preimage, hext x hx, hA] at hS'
      exact ⟨hx.1, hS'⟩
    · rintro ⟨hxs, hxS⟩
      have hx : x ∈ φ.source := ⟨hxs, closedBall_subset_ball hlt (hS hxS)⟩
      exact ⟨hx, by rw [mem_preimage, hext x hx, hA]; exact hxS⟩
  have hb : ∀ z, (A z ∈ closedBall U.centre r ↔ z ∈ closedBall c r) ∧
      (A z ∈ ball U.centre r ↔ z ∈ ball c r) ∧ (A z ∈ sphere U.centre r ↔ z ∈ sphere c r) :=
    fun z => by simp only [mem_closedBall, mem_ball, mem_sphere, ← hdist (A z), hA z, ← hc,
      and_self]
  refine ⟨D, rfl, rfl, ?_, hext, ?_, ?_, ?_⟩
  · show f (Function.invFun f (p ((𝓡∂ 2) ((𝓡∂ 2).symm c)))) = U.centrePt
    rw [(𝓡∂ 2).right_inv (range_model ▸ hcup), hpf c ⟨mem_ball_self U.radius_pos, hcup⟩, hp]
    show U.coord.symm (A (A U.centre)) = U.centrePt
    rw [hA]
    rfl
  · refine Eq.trans ?_ (hset _ Subset.rfl)
    ext x
    exact and_congr_right fun _ => (hb _).1.symm
  · refine Eq.trans ?_ (hset _ ball_subset_closedBall)
    ext x
    exact and_congr_right fun _ => (hb _).2.1.symm
  · refine Eq.trans ?_ (hset _ sphere_subset_closedBall)
    ext x
    exact and_congr_right fun _ => (hb _).2.2.symm

end Disc

end

end DefectTQFT.Net
