import Canon.Lemmas.CobordismLow.Glue

/-!
# Images of framed surfaces under maps with smooth left inverses

A smooth map with a smooth left inverse carries a framed surface to its image, framed by the
differential of the map.

## Main definitions

* `CobordismLow.Retractable V W`: smooth maps with smooth left inverses.
* `CobordismLow.FramedSurface.map`: the image of a framed surface, with the pushed forward frame.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace CobordismLow

variable {V V' W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup V']
  [NormedSpace ℝ V'] [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- A smooth map on an open set with a smooth left inverse on an open neighbourhood of its image:
what is needed to carry submanifolds forward. -/
structure Retractable (V W : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] where
  /-- The map. -/
  toFun : V → W
  /-- The left inverse. -/
  invFun : W → V
  /-- The open set on which the map is used. -/
  source : Set V
  /-- An open neighbourhood of the image. -/
  target : Set W
  isOpen_source : IsOpen source
  isOpen_target : IsOpen target
  contDiffOn_toFun : ContDiffOn ℝ ∞ toFun source
  contDiffOn_invFun : ContDiffOn ℝ ∞ invFun target
  map_source : ∀ x ∈ source, toFun x ∈ target
  left_inv : ∀ x ∈ source, invFun (toFun x) = x

namespace Retractable

variable (G : Retractable V V')

/-- The map is differentiable on its source. -/
theorem hasFDerivAt {x : V} (hx : x ∈ G.source) :
    HasFDerivAt G.toFun (fderiv ℝ G.toFun x) x :=
  (((G.contDiffOn_toFun.differentiableOn (by simp)) x hx).differentiableAt
    (G.isOpen_source.mem_nhds hx)).hasFDerivAt

/-- The left inverse is differentiable on its target. -/
theorem hasFDerivAt_inv {y : V'} (hy : y ∈ G.target) :
    HasFDerivAt G.invFun (fderiv ℝ G.invFun y) y :=
  (((G.contDiffOn_invFun.differentiableOn (by simp)) y hy).differentiableAt
    (G.isOpen_target.mem_nhds hy)).hasFDerivAt

/-- The differential of the left inverse inverts that of the map. -/
theorem fderiv_inv_fderiv {x : V} (hx : x ∈ G.source) (w : V) :
    fderiv ℝ G.invFun (G.toFun x) (fderiv ℝ G.toFun x w) = w := by
  have h := (G.hasFDerivAt_inv (G.map_source x hx)).comp x (G.hasFDerivAt hx)
  have h' : HasFDerivAt (G.invFun ∘ G.toFun) (ContinuousLinearMap.id ℝ V) x :=
    (hasFDerivAt_id x).congr_of_eventuallyEq
      (eventuallyEq_of_mem (G.isOpen_source.mem_nhds hx) G.left_inv)
  exact DFunLike.congr_fun (h.unique h') w

/-- The differential of the map is injective. -/
theorem injective_fderiv {x : V} (hx : x ∈ G.source) :
    Function.Injective (fderiv ℝ G.toFun x) := fun v w h ↦ by
  rw [← G.fderiv_inv_fderiv hx v, h, G.fderiv_inv_fderiv hx w]

variable {S : Set V} {d : ℕ}

/-- A point is in the image of a subset of the source if and only if the left inverse carries it
to a preimage in the subset. -/
theorem mem_image_iff (hS : S ⊆ G.source) {q : V'} :
    q ∈ G.toFun '' S ↔ G.toFun (G.invFun q) = q ∧ G.invFun q ∈ S := by
  refine ⟨?_, fun h ↦ ⟨_, h.2, h.1⟩⟩
  rintro ⟨x, hx, rfl⟩
  rw [G.left_inv x (hS hx)]
  exact ⟨rfl, hx⟩

/-- The image of a tangent frame is a tangent frame of the image. -/
theorem isTangentFrame_image (hS : S ⊆ G.source) {x : V} {v : Fin d → V}
    (hv : IsTangentFrame S x v) :
    IsTangentFrame (G.toFun '' S) (G.toFun x) fun i ↦ fderiv ℝ G.toFun x (v i) :=
  hv.map (G.hasFDerivAt (hS hv.1)).hasFDerivWithinAt (mapsTo_image _ _)
    (G.injective_fderiv (hS hv.1)).injOn

/-- The chart of the image given by a chart of a set. -/
def chart (hS : S ⊆ G.source) (c : SubmanifoldChart d S) :
    SubmanifoldChart d (G.toFun '' S) where
  domain := c.domain
  source := G.target ∩ G.invFun ⁻¹' c.source
  param := G.toFun ∘ c.param
  coord := c.coord ∘ G.invFun
  isOpen_domain := c.isOpen_domain
  isOpen_source := G.contDiffOn_invFun.continuousOn.isOpen_inter_preimage G.isOpen_target
    c.isOpen_source
  contDiffOn_param := G.contDiffOn_toFun.comp c.contDiffOn_param
    fun x hx ↦ hS (c.param_mem x hx).1
  contDiffOn_coord := c.contDiffOn_coord.comp (G.contDiffOn_invFun.mono inter_subset_left)
    fun _ hq ↦ hq.2
  param_mem x hx := by
    refine ⟨mem_image_of_mem _ (c.param_mem x hx).1, G.map_source _ (hS (c.param_mem x hx).1), ?_⟩
    simp [G.left_inv _ (hS (c.param_mem x hx).1), (c.param_mem x hx).2]
  coord_mem q hq := c.coord_mem _ hq.2
  coord_param x hx := by
    simp [G.left_inv _ (hS (c.param_mem x hx).1), c.coord_param x hx]
  param_coord := by
    rintro _ ⟨⟨p, hp, rfl⟩, -, hq⟩
    simp only [mem_preimage, G.left_inv p (hS hp)] at hq
    simp [G.left_inv p (hS hp), c.param_coord p ⟨hp, hq⟩]

/-- The image of a submanifold in the source is a submanifold. -/
theorem isSubmanifold_image (hS : S ⊆ G.source) (h : IsSubmanifold d S) :
    IsSubmanifold d (G.toFun '' S) := by
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨c, hc⟩ := h x hx
  exact ⟨G.chart hS c, G.map_source x (hS hx), by simpa [G.left_inv x (hS hx)] using hc⟩

/-- A diffeomorphism, as a map along which submanifolds can be carried. -/
def ofHomeomorph (e : V ≃ₜ V') (h : ContDiff ℝ ∞ e) (h' : ContDiff ℝ ∞ e.symm) :
    Retractable V V' where
  toFun := e
  invFun := e.symm
  source := univ
  target := univ
  isOpen_source := isOpen_univ
  isOpen_target := isOpen_univ
  contDiffOn_toFun := h.contDiffOn
  contDiffOn_invFun := h'.contDiffOn
  map_source _ _ := trivial
  left_inv x _ := e.symm_apply_apply x

end Retractable

namespace FramedSurface

variable {S T : FramedSurface} (G : Retractable SurfaceSpace SurfaceSpace)

open scoped Classical in
/-- The image of a framed surface under a map with a smooth left inverse, framed by the images of
its vectors under the differential of the map. -/
def map (S : FramedSurface) (hS : S.carrier ⊆ G.source) : FramedSurface where
  carrier := G.toFun '' S.carrier
  frame q := if q ∈ G.toFun '' S.carrier then
    fun i ↦ fderiv ℝ G.toFun (G.invFun q) (S.frame (G.invFun q) i) else 0
  isSubmanifold := G.isSubmanifold_image hS S.isSubmanifold
  contDiffOn_frame := by
    have hsub : G.toFun '' S.carrier ⊆ G.target :=
      image_subset_iff.2 fun x hx ↦ G.map_source x (hS hx)
    have hmaps : MapsTo G.invFun (G.toFun '' S.carrier) S.carrier :=
      fun q hq ↦ ((G.mem_image_iff hS).1 hq).2
    have hinv := G.contDiffOn_invFun.mono hsub
    refine ContDiffOn.congr (contDiffOn_pi.2 fun i ↦
      (((G.contDiffOn_toFun.fderiv_of_isOpen G.isOpen_source (by simp)).comp hinv
        fun q hq ↦ hS (hmaps hq)).clm_apply
          ((contDiffOn_pi.1 S.contDiffOn_frame i).comp hinv hmaps))) fun q hq ↦ ?_
    rw [if_pos hq]
    rfl
  isTangentFrame q hq := by
    rw [if_pos hq]
    obtain ⟨x, hx, rfl⟩ := hq
    rw [G.left_inv x (hS hx)]
    exact G.isTangentFrame_image hS (S.isTangentFrame x hx)
  frame_eq_zero q hq := if_neg hq

variable (hS : S.carrier ⊆ G.source)

/-- Membership in an image. -/
theorem mem_map_iff {q : SurfaceSpace} :
    q ∈ (S.map G hS).carrier ↔ G.toFun (G.invFun q) = q ∧ G.invFun q ∈ S.carrier :=
  G.mem_image_iff hS

/-- The frame of an image at a point of it. -/
theorem frame_map_of_mem {q : SurfaceSpace} (hq : q ∈ (S.map G hS).carrier) :
    (S.map G hS).frame q = fun i ↦ fderiv ℝ G.toFun (G.invFun q) (S.frame (G.invFun q) i) :=
  if_pos hq

/-- The frame of an image at the image of a point. -/
theorem frame_map_apply {x : SurfaceSpace} (hx : x ∈ S.carrier) (i : Fin 2) :
    (S.map G hS).frame (G.toFun x) i = fderiv ℝ G.toFun x (S.frame x i) := by
  rw [frame_map_of_mem G hS (mem_image_of_mem _ hx), G.left_inv x (hS hx)]

/-- A surface with the image points and the image frames is the image. -/
theorem eq_map {U : FramedSurface} (hU : U.carrier = G.toFun '' S.carrier)
    (hframe : ∀ x ∈ S.carrier, U.frame (G.toFun x) = fun i ↦ fderiv ℝ G.toFun x (S.frame x i)) :
    U = S.map G hS := by
  refine ext_of_eqOn hU fun q hq ↦ ?_
  rw [hU] at hq
  obtain ⟨x, hx, rfl⟩ := hq
  funext i
  rw [hframe x hx, frame_map_apply G hS hx]

/-- Images of surfaces agreeing on a set agree where the left inverse lands in that set. -/
theorem AgreeOn.map (hT : T.carrier ⊆ G.source) {U : Set SurfaceSpace} (h : AgreeOn U S T) :
    AgreeOn (G.invFun ⁻¹' U) (S.map G hS) (T.map G hT) := by
  refine agreeOn_of_eqOn (fun q hq ↦ ?_) fun q hq hqS ↦ ?_
  · simp only [mem_map_iff]
    exact and_congr_right fun _ ↦ (h _ hq).1
  · have hqT : q ∈ (T.map G hT).carrier := by
      rw [mem_map_iff] at hqS ⊢
      exact ⟨hqS.1, (h _ hq).1.1 hqS.2⟩
    rw [frame_map_of_mem G hS hqS, frame_map_of_mem G hT hqT, (h _ hq).2]

/-- An image agrees with the surface on an open set of points that the map and its left inverse
fix. -/
theorem agreeOn_map_self {U : Set SurfaceSpace} (hU : IsOpen U)
    (h : ∀ p ∈ U, G.toFun p = p) (h' : ∀ p ∈ U, G.invFun p = p) :
    AgreeOn U (S.map G hS) S := by
  refine agreeOn_of_eqOn (fun q hq ↦ ?_) fun q hq hqS ↦ ?_
  · rw [mem_map_iff, h' q hq, h q hq]
    exact and_iff_right rfl
  · rw [frame_map_of_mem G hS hqS, h' q hq]
    have hd : fderiv ℝ G.toFun q = ContinuousLinearMap.id ℝ SurfaceSpace :=
      ((hasFDerivAt_id q).congr_of_eventuallyEq (eventuallyEq_of_mem (hU.mem_nhds hq) h)).fderiv
    simp [hd]

end FramedSurface

end CobordismLow
