/-
A cobordism of the other part of the library read in space, with its ends on two faces of the cube.
-/
import Canon.Bridge.Proofs.CGP.State.StrandVector
import Canon.Bridge.Proofs.CGP.State.Thickening.Back.Reading
import Canon.Bridge.Proofs.Skein.Ribbon.SpaceFrame
import Canon.Lemmas.Skein.CubeChart
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.AdaptedCollar

/-!
# A cobordism read in space with its ends on two faces

Let the graph of a cobordism of the other part of the library between images of surfaces be read in space
so that the collars near the marked points become vertical lines over points of the bottom and
top faces of the cube.  If both collars are adapted to the graph, near every free end the curve
read in space is vertical and its band vector is a constant horizontal vector, which the
coordinates of the surface take to minus the vector of the marked point.

## Main definitions

* `CGP.FaceReading W`: the reading.
* `CGP.FaceReading.bottomBoundary`, `CGP.FaceReading.topBoundary`: the points on the two faces.

## Main results

* `CGP.FaceReading.eventually_bottom`, `CGP.FaceReading.eventually_top`: the ends read in space.
* `CGP.FaceReading.exists_free_of_boundary`: only free ends of the graph are on the boundary.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology
open Canon.EmbeddedRibbonGraph (readVec)
open QuantumGroup.UnrolledSl2

noncomputable section

namespace CGP

open Canon (collarModel differential)

/-- A curve of space near a collar line: if near `a` the collar of height `u` is read as the
horizontal plane of height `h`, the push of a tangent vector of the surface is read horizontally. -/
theorem readVec_horizontal {Y : Canon.ClosedOrientedManifold 2} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 2)) (EuclideanHalfSpace 1)) M]
    {f : M → ℝ × ℝ × ℝ} {D : Set M} (hD : IsOpen D)
    (hf : ContMDiffOn (collarModel 2) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ f D) {c : Y.Collar → M}
    (hc : IsLocalDiffeomorph (collarModel 2) (collarModel 2) ∞ c) {g : ℝ × ℝ → Y.carrier}
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) {a : ℝ × ℝ} (ha : a ∈ U)
    (hg : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ g U) {z : EuclideanHalfSpace 1} {h : ℝ}
    (hval : ∀ q ∈ U, c (g q, z) ∈ D ∧ f (c (g q, z)) = (q.1, q.2, h)) (v : ℝ × ℝ) :
    readVec f (collarModel 2) (c (g a, z))
        (differential (collarModel 2) (collarModel 2) c (g a, z)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) g a v, 0)) = (v.1, v.2, 0) := by
  have hgd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) g a :=
    (hg.contMDiffAt (hU.mem_nhds ha)).mdifferentiableAt (by simp)
  have hι : HasMFDerivAt (𝓡 2) (collarModel 2) (fun y : Y.carrier => ((y, z) : Y.Collar)) (g a)
      ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))).prod 0) :=
    (hasMFDerivAt_id _).prodMk (hasMFDerivAt_const z _)
  have hcomp : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun q => f (c (g q, z))) a
      ((mfderiv (collarModel 2) 𝓘(ℝ, ℝ × ℝ × ℝ) f (c (g a, z))).comp
        ((mfderiv (collarModel 2) (collarModel 2) c (g a, z)).comp
          ((((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))).prod 0)).comp
            (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) g a)))) :=
    ((hf.contMDiffAt (hD.mem_nhds (hval a ha).1)).mdifferentiableAt (by simp)).hasMFDerivAt.comp a
      ((hc.mdifferentiable (by simp) _).hasMFDerivAt.comp a (hι.comp a hgd.hasMFDerivAt))
  have hflat : HasFDerivAt (fun q : ℝ × ℝ => ((q.1, q.2, h) : ℝ × ℝ × ℝ))
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod 0)) a :=
    hasFDerivAt_fst.prodMk (hasFDerivAt_snd.prodMk (hasFDerivAt_const h a))
  have h2 := hcomp.congr_of_eventuallyEq (f₁ := fun q : ℝ × ℝ => ((q.1, q.2, h) : ℝ × ℝ × ℝ))
    (eventually_of_mem (hU.mem_nhds ha) fun q hq => (hval q hq).2.symm)
  exact (DFunLike.congr_fun (hasMFDerivAt_unique (hasMFDerivAt_iff_hasFDerivAt.2 hflat) h2) v).symm

variable {r : ℕ} [r.AtLeastTwo] {S S' : DecoratedSurface r}

/-- The graph of `W` read in space, with the collars at the marked points over points of the
bottom and the top face of the cube. -/
structure FaceReading (W : Canon.DecoratedCobordism S.toOther S'.toOther) where
  /-- The map to space. -/
  map : W.Carrier → ℝ × ℝ × ℝ
  /-- The open set where it matters. -/
  dom : Set W.Carrier
  isReading : W.graph.IsReading map dom
  preserves : ∀ x ∈ dom, (collarModel 2).IsInteriorPoint x →
    Canon.PreservesOrientationAt W.bordism.orientation (Canon.standardOrientation 3)
      (fun y => _root_.Skein.ofCoords3 (map y)) x
  upward : ∀ c, ∀ q ∈ RibbonGraphB.unitSquare, 0 < (readVec map (collarModel 2)
    (W.graph.coupon c q) (differential 𝓘(ℝ, ℝ × ℝ) (collarModel 2) (W.graph.coupon c) q
      (0, 1))).2.2
  mem_openCube : ∀ x ∈ W.graph.image, (collarModel 2).IsInteriorPoint x →
    map x ∈ RibbonGraphB.openCube
  /-- The points on the bottom face. -/
  bottom : Fin (Nat.card S.marks) → ℝ × ℝ
  /-- The points on the top face. -/
  top : Fin (Nat.card S'.marks) → ℝ × ℝ
  bottom_injective : Injective bottom
  top_injective : Injective top
  bottom_mem : ∀ j, bottom j ∈ RibbonGraphB.openSquare
  top_mem : ∀ j, top j ∈ RibbonGraphB.openSquare
  /-- The slope of the heights. -/
  scale : ℝ
  scale_pos : 0 < scale
  /-- The coordinates of the incoming surface near the marked points. -/
  bottomMap : Fin (Nat.card S.marks) → ℝ × ℝ → S.surface.carrier
  /-- Where they are defined. -/
  bottomSet : Fin (Nat.card S.marks) → Set (ℝ × ℝ)
  /-- The coordinates of the outgoing surface near the marked points. -/
  topMap : Fin (Nat.card S'.marks) → ℝ × ℝ → S'.surface.carrier
  /-- Where they are defined. -/
  topSet : Fin (Nat.card S'.marks) → Set (ℝ × ℝ)
  /-- The height up to which the products hold. -/
  width : ℝ
  width_pos : 0 < width
  scale_width : scale * width < 1
  bottomMap_spec : ∀ j, IsOpen (bottomSet j) ∧ bottom j ∈ bottomSet j ∧
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ (bottomMap j) (bottomSet j) ∧
    bottomMap j (bottom j) = (S.mark j).pt ∧
    Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (bottomMap j) (bottom j))
  bottom_product : ∀ j, ∀ q ∈ bottomSet j, ∀ u ∈ Ico (0 : ℝ) width,
    W.bordism.inCollar (bottomMap j q, Canon.Manifold.halfLineMk u) ∈ dom ∧
      map (W.bordism.inCollar (bottomMap j q, Canon.Manifold.halfLineMk u)) =
        (q.1, q.2, scale * u)
  topMap_spec : ∀ j, IsOpen (topSet j) ∧ top j ∈ topSet j ∧
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ (topMap j) (topSet j) ∧
    topMap j (top j) = (S'.mark j).pt ∧
    Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (topMap j) (top j))
  top_product : ∀ j, ∀ q ∈ topSet j, ∀ u ∈ Ico (0 : ℝ) width,
    W.bordism.outCollar (topMap j q, Canon.Manifold.halfLineMk u) ∈ dom ∧
      map (W.bordism.outCollar (topMap j q, Canon.Manifold.halfLineMk u)) =
        (q.1, q.2, 1 - scale * u)

namespace FaceReading

variable {W : Canon.DecoratedCobordism S.toOther S'.toOther} (F : FaceReading W)

/-- The framing vector over a point of the bottom face. -/
def bottomVec (j : Fin (Nat.card S.marks)) : ℝ × ℝ :=
  ((F.bottomMap_spec j).2.2.2.2.2 (-(S.mark j).vec)).choose

/-- It goes to minus the vector of the marked point. -/
theorem mfderiv_bottomVec (j : Fin (Nat.card S.marks)) :
    mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (F.bottomMap j) (F.bottom j) (F.bottomVec j) = -(S.mark j).vec :=
  ((F.bottomMap_spec j).2.2.2.2.2 (-(S.mark j).vec)).choose_spec

/-- The framing vector over a point of the top face. -/
def topVec (j : Fin (Nat.card S'.marks)) : ℝ × ℝ :=
  ((F.topMap_spec j).2.2.2.2.2 (-(S'.mark j).vec)).choose

/-- It goes to minus the vector of the marked point. -/
theorem mfderiv_topVec (j : Fin (Nat.card S'.marks)) :
    mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (F.topMap j) (F.top j) (F.topVec j) = -(S'.mark j).vec :=
  ((F.topMap_spec j).2.2.2.2.2 (-(S'.mark j).vec)).choose_spec

/-- The points of the bottom face. -/
def bottomBoundary : RibbonGraphB.Boundary (WeightModuleB r) where
  pts := range fun j => (F.bottom j, F.bottomVec j, (S.mark j).colour, (S.mark j).positive)
  finite := finite_range _
  mem_openSquare := by
    rintro _ ⟨j, rfl⟩
    exact F.bottom_mem j
  framing_ne_zero := by
    rintro _ ⟨j, rfl⟩ h
    have := F.mfderiv_bottomVec j
    rw [show F.bottomVec j = 0 from h] at this
    exact (S.mark j).vec_ne_zero (neg_eq_zero.1 ((this.symm.trans (map_zero _)) :))
  position_injective := by
    rintro _ ⟨j, rfl⟩ _ ⟨k, rfl⟩ h
    obtain rfl : j = k := F.bottom_injective h
    rfl

/-- The points of the top face. -/
def topBoundary : RibbonGraphB.Boundary (WeightModuleB r) where
  pts := range fun j => (F.top j, F.topVec j, (S'.mark j).colour, (S'.mark j).positive)
  finite := finite_range _
  mem_openSquare := by
    rintro _ ⟨j, rfl⟩
    exact F.top_mem j
  framing_ne_zero := by
    rintro _ ⟨j, rfl⟩ h
    have := F.mfderiv_topVec j
    rw [show F.topVec j = 0 from h] at this
    exact (S'.mark j).vec_ne_zero (neg_eq_zero.1 ((this.symm.trans (map_zero _)) :))
  position_injective := by
    rintro _ ⟨j, rfl⟩ _ ⟨k, rfl⟩ h
    obtain rfl : j = k := F.top_injective h
    rfl

/-- A product reads the height `0` at the parametrisation of the boundary. -/
theorem map_inFace (j : Fin (Nat.card S.marks)) :
    F.map (W.bordism.inFace (S.mark j).pt) = ((F.bottom j).1, (F.bottom j).2, 0) := by
  obtain ⟨-, hm, -, hp, -⟩ := F.bottomMap_spec j
  have h := (F.bottom_product j _ hm 0 ⟨le_rfl, F.width_pos⟩).2
  rwa [(show Canon.Manifold.halfLineMk 0 = (0 : EuclideanHalfSpace 1) by
    rw [← Canon.Manifold.halfLineCoord_zero, Canon.Manifold.halfLineMk_coord]), hp,
    mul_zero] at h

/-- The same on the other end. -/
theorem map_outFace (j : Fin (Nat.card S'.marks)) :
    F.map (W.bordism.outFace (S'.mark j).pt) = ((F.top j).1, (F.top j).2, 1) := by
  obtain ⟨-, hm, -, hp, -⟩ := F.topMap_spec j
  have h := (F.top_product j _ hm 0 ⟨le_rfl, F.width_pos⟩).2
  rwa [(show Canon.Manifold.halfLineMk 0 = (0 : EuclideanHalfSpace 1) by
    rw [← Canon.Manifold.halfLineCoord_zero, Canon.Manifold.halfLineMk_coord]), hp,
    mul_zero, sub_zero] at h

/-- **An incoming end read in space** is vertical and has a constant band vector. -/
theorem eventually_bottom (hI : W.HasAdaptedInCollar) {i : Fin W.graph.numEdges} {b : Fin 2}
    {e : Fin W.graph.numEnds} (he : W.graph.endpoint (i, b) = Sum.inr e)
    {j : Fin (Nat.card S.marks)} (hj : W.endEquiv e = Sum.inl j) :
    ∀ᶠ t in 𝓝[Icc 0 1] ((b : ℕ) : ℝ),
      (F.map (W.graph.edge i t).proj).1 = (F.bottom j).1 ∧
      (F.map (W.graph.edge i t).proj).2.1 = (F.bottom j).2 ∧
      readVec F.map (collarModel 2) (W.graph.edge i t).proj (W.graph.edge i t).2 =
        ((F.bottomVec j).1, (F.bottomVec j).2, 0) := by
  have : Nonempty S.toOther.surface.carrier := ⟨(S.mark j).pt⟩
  have hm := W.isMarkedEnd i b e he
  rw [hj, Sum.elim_inl] at hm
  have hb : ((b : ℕ) : ℝ) ∈ Icc (0 : ℝ) 1 := Canon.arcEnd_mem_Icc b
  have hstart : W.graph.curve (Sum.inr i) ((b : ℕ) : ℝ) =
      W.bordism.reverse.outCollar ((S.toOther.startPoints.point j), 0) := hm.1.2.1
  have hline := hI.toHasStraightEnds.eventually_line (e := Sum.inr i) hb hstart
  have hcont : ContinuousWithinAt (W.graph.curve (Sum.inr i)) (Icc 0 1) ((b : ℕ) : ℝ) :=
    ((Bundle.contMDiff_proj (n := ∞) (IB := collarModel 2)
      (TangentSpace (collarModel 2) : W.Carrier → Type)).continuous.continuousAt
        ).comp_continuousWithinAt ((W.graph.smooth_edge i _ hb).continuousWithinAt)
  obtain ⟨-, hmem, hsm, hpt, -⟩ := F.bottomMap_spec j
  -- the height along the collar is small
  have hlow : ∀ᶠ t in 𝓝[Icc 0 1] ((b : ℕ) : ℝ), W.graph.curve (Sum.inr i) t ∈
      W.bordism.inCollar '' (univ ×ˢ {z | Canon.Manifold.halfLineCoord z < F.width}) := by
    refine hcont.eventually ((W.bordism.isOpenEmbedding_inCollar.isOpenMap _ (isOpen_univ.prod
      (isOpen_lt Canon.Manifold.continuous_halfLineCoord continuous_const))).mem_nhds ?_)
    refine ⟨((S.mark j).pt, 0), ⟨mem_univ _, ?_⟩, hstart.symm⟩
    show Canon.Manifold.halfLineCoord (0 : EuclideanHalfSpace 1) < F.width
    rw [Canon.Manifold.halfLineCoord_zero]
    exact F.width_pos
  filter_upwards [hline, hlow, self_mem_nhdsWithin] with t ht hl htI
  obtain ⟨⟨q, hq⟩, hfst⟩ := ht
  obtain ⟨⟨y, z⟩, ⟨-, hz⟩, hyz⟩ := hl
  have hq' : q = (y, z) := W.bordism.isOpenEmbedding_inCollar.injective (hq.trans hyz.symm)
  subst hq'
  have hinv : Function.invFun W.bordism.reverse.outCollar
      (W.graph.curve (Sum.inr i) t) = (y, z) := by
    rw [← hyz]
    exact Function.leftInverse_invFun W.bordism.isOpenEmbedding_inCollar.injective (y, z)
  have hy := (congrArg Prod.fst hinv).symm.trans hfst
  obtain rfl : y = (S.mark j).pt := hy
  have hfr := hI.framing (Sum.inr i) t htI j z hyz.symm
  rw [← Canon.Manifold.halfLineMk_coord z] at hyz hfr
  set u := Canon.Manifold.halfLineCoord z
  have hu : u ∈ Ico (0 : ℝ) F.width := ⟨Canon.Manifold.halfLineCoord_nonneg z, hz⟩
  have hread := (F.bottom_product j _ hmem u hu).2
  rw [hpt] at hread
  have hvec := readVec_horizontal F.isReading.isOpen F.isReading.contMDiffOn
    W.bordism.isLocalDiffeomorph_inCollar (F.bottomMap_spec j).1 hmem hsm
    (fun q hq => F.bottom_product j q hq u hu) (F.bottomVec j)
  rw [F.mfderiv_bottomVec, hpt] at hvec
  refine ⟨?_, ?_, ?_⟩
  · show (F.map (W.graph.curve (Sum.inr i) t)).1 = _
    rw [← hyz, hread]
  · show (F.map (W.graph.curve (Sum.inr i) t)).2.1 = _
    rw [← hyz, hread]
  · refine Eq.trans ?_ hvec
    show readVec F.map (collarModel 2) (W.graph.curve (Sum.inr i) t) _ = _
    rw [← hyz]
    refine congrArg (readVec F.map (collarModel 2) _) (hfr.trans ?_)
    exact congrArg (differential (collarModel 2) (collarModel 2) W.bordism.inCollar _)
      (Prod.ext (DecoratedSurface.strandVector_toOther _ j) rfl)

/-- **An outgoing end read in space** is vertical and has a constant band vector. -/
theorem eventually_top (hO : W.HasAdaptedCollar) {i : Fin W.graph.numEdges} {b : Fin 2}
    {e : Fin W.graph.numEnds} (he : W.graph.endpoint (i, b) = Sum.inr e)
    {j : Fin (Nat.card S'.marks)} (hj : W.endEquiv e = Sum.inr j) :
    ∀ᶠ t in 𝓝[Icc 0 1] ((b : ℕ) : ℝ),
      (F.map (W.graph.edge i t).proj).1 = (F.top j).1 ∧
      (F.map (W.graph.edge i t).proj).2.1 = (F.top j).2 ∧
      readVec F.map (collarModel 2) (W.graph.edge i t).proj (W.graph.edge i t).2 =
        ((F.topVec j).1, (F.topVec j).2, 0) := by
  have : Nonempty S'.toOther.surface.carrier := ⟨(S'.mark j).pt⟩
  have hm := W.isMarkedEnd i b e he
  rw [hj, Sum.elim_inr] at hm
  have hb : ((b : ℕ) : ℝ) ∈ Icc (0 : ℝ) 1 := Canon.arcEnd_mem_Icc b
  have hstart : W.graph.curve (Sum.inr i) ((b : ℕ) : ℝ) =
      W.bordism.outCollar ((S'.toOther.endPoints.point j), 0) := hm.1.2.1
  have hline := hO.toHasStraightEnds.eventually_line (e := Sum.inr i) hb hstart
  have hcont : ContinuousWithinAt (W.graph.curve (Sum.inr i)) (Icc 0 1) ((b : ℕ) : ℝ) :=
    ((Bundle.contMDiff_proj (n := ∞) (IB := collarModel 2)
      (TangentSpace (collarModel 2) : W.Carrier → Type)).continuous.continuousAt
        ).comp_continuousWithinAt ((W.graph.smooth_edge i _ hb).continuousWithinAt)
  obtain ⟨-, hmem, hsm, hpt, -⟩ := F.topMap_spec j
  -- the height along the collar is small
  have hlow : ∀ᶠ t in 𝓝[Icc 0 1] ((b : ℕ) : ℝ), W.graph.curve (Sum.inr i) t ∈
      W.bordism.outCollar '' (univ ×ˢ {z | Canon.Manifold.halfLineCoord z < F.width}) := by
    refine hcont.eventually ((W.bordism.isOpenEmbedding_outCollar.isOpenMap _ (isOpen_univ.prod
      (isOpen_lt Canon.Manifold.continuous_halfLineCoord continuous_const))).mem_nhds ?_)
    refine ⟨((S'.mark j).pt, 0), ⟨mem_univ _, ?_⟩, hstart.symm⟩
    show Canon.Manifold.halfLineCoord (0 : EuclideanHalfSpace 1) < F.width
    rw [Canon.Manifold.halfLineCoord_zero]
    exact F.width_pos
  filter_upwards [hline, hlow, self_mem_nhdsWithin] with t ht hl htI
  obtain ⟨⟨q, hq⟩, hfst⟩ := ht
  obtain ⟨⟨y, z⟩, ⟨-, hz⟩, hyz⟩ := hl
  have hinv : Function.invFun W.bordism.outCollar
      (W.graph.curve (Sum.inr i) t) = (y, z) := by
    rw [← hyz]
    exact Function.leftInverse_invFun W.bordism.isOpenEmbedding_outCollar.injective (y, z)
  have hy := (congrArg Prod.fst hinv).symm.trans hfst
  obtain rfl : y = (S'.mark j).pt := hy
  have hfr := hO.framing (Sum.inr i) t htI j z hyz.symm
  rw [← Canon.Manifold.halfLineMk_coord z] at hyz hfr
  set u := Canon.Manifold.halfLineCoord z
  have hu : u ∈ Ico (0 : ℝ) F.width := ⟨Canon.Manifold.halfLineCoord_nonneg z, hz⟩
  have hread := (F.top_product j _ hmem u hu).2
  rw [hpt] at hread
  have hvec := readVec_horizontal F.isReading.isOpen F.isReading.contMDiffOn
    W.bordism.isLocalDiffeomorph_outCollar (F.topMap_spec j).1 hmem hsm
    (fun q hq => F.top_product j q hq u hu) (F.topVec j)
  rw [F.mfderiv_topVec, hpt] at hvec
  refine ⟨?_, ?_, ?_⟩
  · show (F.map (W.graph.curve (Sum.inr i) t)).1 = _
    rw [← hyz, hread]
  · show (F.map (W.graph.curve (Sum.inr i) t)).2.1 = _
    rw [← hyz, hread]
  · refine Eq.trans ?_ hvec
    show readVec F.map (collarModel 2) (W.graph.curve (Sum.inr i) t) _ = _
    rw [← hyz]
    refine congrArg (readVec F.map (collarModel 2) _) (hfr.trans ?_)
    exact congrArg (differential (collarModel 2) (collarModel 2) W.bordism.outCollar _)
      (Prod.ext (DecoratedSurface.strandVector_toOther _ j) rfl)

omit F in
/-- **Only free ends of the graph are on the boundary.** -/
theorem exists_free_of_boundary {e : W.graph.Strand} {t : ℝ} (ht : t ∈ W.graph.domain e)
    (hb : ¬(collarModel 2).IsInteriorPoint (W.graph.curve e t)) :
    ∃ (i : Fin W.graph.numEdges) (b : Fin 2) (k : Fin W.graph.numEnds),
      e = Sum.inr i ∧ t = ((b : ℕ) : ℝ) ∧ W.graph.endpoint (i, b) = Sum.inr k := by
  have hbd : W.graph.curve e t ∈ (collarModel 2).boundary W.Carrier := by
    rw [(collarModel 2).isInteriorPoint_iff_not_isBoundaryPoint, not_not] at hb
    exact hb
  obtain ⟨k, i, b, hk, hp⟩ : ∃ (k : Fin W.graph.numEnds) (i : Fin W.graph.numEdges) (b : Fin 2),
      W.graph.endpoint (i, b) = Sum.inr k ∧
        (W.graph.edge i ((b : ℕ) : ℝ)).proj = W.graph.curve e t := by
    rcases (Set.ext_iff.1 W.image_inter_boundary _).1
      ⟨W.graph.curve_mem e ht, hbd⟩ with ⟨_, ⟨j, rfl⟩, hj⟩ | ⟨_, ⟨j, rfl⟩, hj⟩
    · obtain ⟨⟨i, b⟩, hib⟩ := W.graph.endpoint.surjective (Sum.inr (W.endEquiv.symm (Sum.inl j)))
      have hm := W.isMarkedEnd i b _ hib
      rw [Equiv.apply_symm_apply, Sum.elim_inl] at hm
      exact ⟨_, i, b, hib, hm.1.2.1.trans hj⟩
    · obtain ⟨⟨i, b⟩, hib⟩ := W.graph.endpoint.surjective (Sum.inr (W.endEquiv.symm (Sum.inr j)))
      have hm := W.isMarkedEnd i b _ hib
      rw [Equiv.apply_symm_apply, Sum.elim_inr] at hm
      exact ⟨_, i, b, hib, hm.1.2.1.trans hj⟩
  rcases e with l | i'
  · exact absurd hp.symm (W.graph.loop_ne_edge l i t _ (Canon.arcEnd_mem_Icc b))
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (W.graph.injOn_edge (x₁ := (i', t))
    (x₂ := (i, ((b : ℕ) : ℝ))) ht (Canon.arcEnd_mem_Icc b) hp.symm)
  exact ⟨i', b, k, rfl, rfl, hk⟩

omit F in
/-- The points of coupons are interior points. -/
theorem isInteriorPoint_coupon (c : Fin W.graph.numCoupons) {q : ℝ × ℝ}
    (hq : q ∈ RibbonGraphB.unitSquare) :
    (collarModel 2).IsInteriorPoint (W.graph.coupon c q) := by
  by_contra hb
  rw [(collarModel 2).isInteriorPoint_iff_not_isBoundaryPoint, not_not] at hb
  have hq' : q ∈ Icc (0 : ℝ × ℝ) 1 := RibbonSkein.OtherBridge.unitSquare_eq ▸ hq
  rcases (Set.ext_iff.1 W.image_inter_boundary _).1
    ⟨W.graph.coupon_mem c hq, hb⟩ with ⟨_, ⟨j, rfl⟩, hj⟩ | ⟨_, ⟨j, rfl⟩, hj⟩
  · obtain ⟨⟨i, b⟩, hib⟩ := W.graph.endpoint.surjective (Sum.inr (W.endEquiv.symm (Sum.inl j)))
    have hm := W.isMarkedEnd i b _ hib
    rw [Equiv.apply_symm_apply, Sum.elim_inl] at hm
    exact W.graph.end_notMem_coupon i b _ hib c ⟨q, hq', (hm.1.2.1.trans hj).symm⟩
  · obtain ⟨⟨i, b⟩, hib⟩ := W.graph.endpoint.surjective (Sum.inr (W.endEquiv.symm (Sum.inr j)))
    have hm := W.isMarkedEnd i b _ hib
    rw [Equiv.apply_symm_apply, Sum.elim_inr] at hm
    exact W.graph.end_notMem_coupon i b _ hib c ⟨q, hq', (hm.1.2.1.trans hj).symm⟩

end FaceReading

end CGP

end
