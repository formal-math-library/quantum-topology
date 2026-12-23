/-
The changes between the coordinates of the glued cylinder.
-/
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.CapQuotient.Charts
import Canon.Lemmas.Manifold.Orientation.Descent
import Canon.Lemmas.Manifold.Orientation.Frame
import Canon.Lemmas.Manifold.Orientation.Interval
import Canon.Lemmas.Manifold.Orientation.Prod
import Canon.Lemmas.Manifold.Orientation.ProdMap
import Canon.Lemmas.Manifold.Orientation.UniformSign

/-!
# The changes between the coordinates of the glued cylinder

Off the glued disc the disc and seam coordinates are smooth coordinates of the cylinder, and next
to the rim the two are smooth coordinates of each other.  The disc coordinates reverse the
standard orientation, and the seam coordinates preserve a suitable one.

## Main results

* `DefectTQFT.FRS.CapCharts.isLocalDiffeomorphAt_discMap`,
  `DefectTQFT.FRS.CapCharts.isLocalDiffeomorphAt_seamMap`,
  `DefectTQFT.FRS.CapModel.isLocalDiffeomorphAt_seamToDisc`.
* `DefectTQFT.FRS.CapCharts.preservesAt_discMap`, `DefectTQFT.FRS.CapCharts.exists_seamOrientation`.
-/

open CategoryTheory DGGPR RibbonGraphB Set Filter Manifold Module
open scoped ContDiff Topology

noncomputable section

universe v u

namespace DefectTQFT.FRS

open CapModel HalfAngle

/-- A map with a smooth inverse between open sets is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_of_inverseOn {E E' H H' : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H]
    [TopologicalSpace H'] {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
    {M N : Type} [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace H' N]
    {f : M → N} {g : N → M} {U : Set M} {V : Set N} (hU : IsOpen U) (hV : IsOpen V)
    (hf : ∀ y ∈ U, f y ∈ V ∧ g (f y) = y ∧ ContMDiffAt I J ∞ f y)
    (hg : ∀ z ∈ V, g z ∈ U ∧ f (g z) = z ∧ ContMDiffAt J I ∞ g z) {x : M} (hx : x ∈ U) :
    IsLocalDiffeomorphAt I J ∞ f x :=
  ⟨{ toFun := f
     invFun := g
     source := U
     target := V
     map_source' := fun y hy => (hf y hy).1
     map_target' := fun z hz => (hg z hz).1
     left_inv' := fun y hy => (hf y hy).2.1
     right_inv' := fun z hz => (hg z hz).2.1
     open_source := hU
     open_target := hV
     contMDiffOn_toFun := fun y hy => (hf y hy).2.2.contMDiffWithinAt
     contMDiffOn_invFun := fun z hz => (hg z hz).2.2.contMDiffWithinAt }, hx, fun _ _ => rfl⟩

theorem contMDiffAt_topHeight {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M]
    [ChartedSpace H M] {f : M → ℝ} {x : M} (hf : ContMDiffAt I 𝓘(ℝ) ∞ f x)
    (h : ∀ᶠ y in 𝓝 x, f y ∈ Icc (0 : ℝ) 1) :
    ContMDiffAt I (𝓡∂ 1) ∞ (fun y => topHeight (f y)) x := by
  have h1 : ContMDiffWithinAt 𝓘(ℝ) (𝓡∂ 1) ∞ (projIcc (0 : ℝ) 1 zero_le_one) (Icc 0 1)
      (1 - f x) :=
    contMDiffOn_projIcc (n := ∞) (1 - f x)
      ⟨by linarith [h.self_of_nhds.2], by linarith [h.self_of_nhds.1]⟩
  refine (ContMDiffWithinAt.comp' x h1
    (contMDiffAt_const.sub hf).contMDiffWithinAt (s := univ)).contMDiffAt ?_
  filter_upwards [h] with y hy
  exact ⟨mem_univ _, by linarith [hy.2], by linarith [hy.1]⟩

theorem eq_zero_of_side_mul_eq_zero {b : Bool} {x : ℝ} (h : side b * x = 0) : x = 0 := by
  rw [← side_mul_side_mul b x, h, mul_zero]

namespace CapModel

/-- The standard orientation of the coordinate space. -/
def modelOrientation : Orientation ((𝓡∂ 1).prod (𝓡 2)) Model :=
  (Orientation.ofModel (𝓡∂ 1) Orientation.line).prod (Orientation.euclidean 2)

theorem isOpen_nearRim (η : ℝ) : IsOpen (nearRim η) :=
  (isOpen_lt continuous_snd.norm continuous_const).inter
    (isOpen_lt (continuous_radius.comp
      ((Real.continuous_sqrt.comp (continuous_const.sub (continuous_snd.norm.pow 2))).prodMk
        continuous_depth)) continuous_const)

theorem isLocalDiffeomorphAt_seamToDisc {η : ℝ} (hη : η ≤ 1 / 2) {x : Model}
    (hx : x ∈ overDisc η) :
    IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡 2)) ((𝓡∂ 1).prod (𝓡 2)) ∞ seamToDisc x := by
  refine isLocalDiffeomorphAt_of_inverseOn (g := discToSeam) (isOpen_overDisc η)
    (isOpen_nearRim η) (fun y hy => ⟨(seamToDisc_mem hη hy).1, discToSeam_seamToDisc hη hy,
      contMDiffAt_seamToDisc hη hy.1 (seamPair_ne_zero_of_overDisc hy)⟩)
    (fun z hz => ⟨(seamToDisc_discToSeam hη hz).1, (seamToDisc_discToSeam hη hz).2,
      contMDiffAt_discToSeam hz.1 fun h0 => ?_⟩) hx
  have h1 := (le_abs_self _).trans_lt
    ((abs_fst_le_radius (√(1 - ‖z.2‖ ^ 2), depth z)).trans_lt hz.2)
  simp only [h0, norm_zero] at h1
  norm_num at h1
  linarith

/-- A part of the seam coordinates given by a convex condition on the half-angle pair is
connected. -/
theorem isPreconnected_seamPair_preimage {η : ℝ} (hη : η ≤ 1 / 2) {R : Set (ℝ × ℝ)}
    (hR : Convex ℝ R) (hR0 : ∀ w ∈ R, 0 ≤ w.1) :
    IsPreconnected {x : Model | x ∈ seamDomain η ∧ seamPair x ∈ R} := by
  have hball : Convex ℝ {w : ℝ × ℝ | radius w < η} := by
    intro a ha b hb s t hs ht hst
    have ha' : ‖!₂[a.1, a.2]‖ < η := by
      simpa [EuclideanSpace.norm_eq, Fin.sum_univ_two, radius] using ha
    have hb' : ‖!₂[b.1, b.2]‖ < η := by
      simpa [EuclideanSpace.norm_eq, Fin.sum_univ_two, radius] using hb
    have := convex_ball (0 : Plane) η (mem_ball_zero_iff.2 ha') (mem_ball_zero_iff.2 hb') hs ht hst
    rw [mem_ball_zero_iff] at this
    simpa [EuclideanSpace.norm_eq, Fin.sum_univ_two, radius] using this
  have hS : IsPreconnected (Metric.sphere (0 : Plane) 1) :=
    (isConnected_sphere (by
      rw [← finrank_eq_rank, finrank_euclideanSpace_fin]
      norm_num) 0 zero_le_one).isPreconnected
  have e : {x : Model | x ∈ seamDomain η ∧ seamPair x ∈ R} =
      (fun a : (ℝ × ℝ) × Plane => seamCoord a.1 a.2) ''
        (({w | radius w < η} ∩ R) ×ˢ Metric.sphere (0 : Plane) 1) := by
    ext x
    constructor
    · rintro ⟨hx, hR'⟩
      have hx0 := norm_pos_iff.1 (norm_snd_pos hη hx)
      exact ⟨(seamPair x, seamDir x), ⟨⟨hx, hR'⟩, mem_sphere_zero_iff_norm.2 (norm_seamDir hx0)⟩,
        seamCoord_seamPair hx0⟩
    · rintro ⟨⟨w, v⟩, ⟨⟨hw, hwR⟩, hv⟩, rfl⟩
      have hw' : radius w < η := hw
      obtain ⟨e1, -⟩ := seamPair_seamCoord (hR0 w hwR)
        (by linarith [(abs_lt.1 ((abs_snd_le_radius w).trans_lt hw')).1])
        (mem_sphere_zero_iff_norm.1 hv)
      exact ⟨by show radius _ < η; rw [e1]; exact hw', by rw [e1]; exact hwR⟩
  rw [e]
  refine ((hball.inter hR).isPreconnected.prod hS).image _ (Continuous.continuousOn ?_)
  exact (continuous_halfLineMk.comp continuous_fst.fst).prodMk
    ((continuous_const.add continuous_fst.snd).smul continuous_snd)

theorem isPreconnected_overDisc {η : ℝ} (hη : η ≤ 1 / 2) : IsPreconnected (overDisc η) := by
  refine isPreconnected_seamPair_preimage hη (R := {w : ℝ × ℝ | |w.2| < w.1}) ?_
    fun w hw => (abs_nonneg _).trans hw.le
  intro a ha b hb s t hs ht hst
  simp only [mem_ofPred_eq, abs_lt, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
    smul_eq_mul] at ha hb ⊢
  rcases hs.eq_or_lt with rfl | hs'
  · simpa [show t = 1 by linarith] using hb
  · constructor <;> nlinarith [mul_pos hs' (sub_pos.2 ha.1), mul_pos hs' (sub_pos.2 ha.2)]

theorem isPreconnected_seamSide {η : ℝ} (hη : η ≤ 1 / 2) (b : Bool) :
    IsPreconnected {x : Model | x ∈ seamDomain η ∧ 0 < side b * (seamPair x).2} := by
  have h := isPreconnected_seamPair_preimage hη
    (R := {w : ℝ × ℝ | 0 ≤ w.1 ∧ 0 < side b * w.2}) ?_ fun w hw => hw.1
  · convert h using 1
    ext x
    exact ⟨fun h => ⟨h.1, halfLineCoord_nonneg x.1, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
  · intro a ha c hc s t hs ht hst
    simp only [mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
      smul_eq_mul] at ha hc ⊢
    refine ⟨by nlinarith [mul_nonneg hs ha.1, mul_nonneg ht hc.1], ?_⟩
    rcases hs.eq_or_lt with rfl | hs'
    · simpa [show t = 1 by linarith] using hc.2
    · nlinarith [mul_pos hs' ha.2, mul_nonneg ht hc.2.le]

/-- The two coordinates of the plane, read on the sphere, are tangent vectors of the side `b`. -/
theorem hasFDerivAt_discPoint (b : Bool) {v : Plane} (hv : ‖v‖ < 1) :
    ∃ L : Plane →L[ℝ] ℝ × ℝ × ℝ, HasFDerivAt (discPoint b) L v ∧ ∀ u : Plane,
      L u = (u 0, u 1, -(side b) * (v 0 * u 0 + v 1 * u 1) / √(1 - ‖v‖ ^ 2)) := by
  have hne : 1 - ‖v‖ ^ 2 ≠ 0 := by nlinarith [norm_nonneg v]
  have h2 := ((((hasStrictFDerivAt_norm_sq v).hasFDerivAt).const_sub 1).sqrt hne).const_mul
    (side b)
  refine ⟨_, (EuclideanSpace.proj (0 : Fin 2)).hasFDerivAt.prodMk
    ((EuclideanSpace.proj (1 : Fin 2)).hasFDerivAt.prodMk h2), fun u => ?_⟩
  simp [PiLp.inner_apply, Fin.sum_univ_two]
  ring

end CapModel

namespace CapCharts

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S T : DecoratedSurface C} {P : ArcPairs S} {glue : S.surface.carrier → T.surface.carrier}
  (K : CapCharts P glue)

theorem contMDiffAt_planePart_coord {i : Fin P.num} {b : Bool}
    {a : Icc (0 : ℝ) 1 × S.surface.carrier} (ha : a.2 ∈ K.region i b) :
    ContMDiffAt ((𝓡∂ 1).prod (𝓡 2)) (𝓡 2) ∞
      (fun c : Icc (0 : ℝ) 1 × S.surface.carrier => planePart (K.coord i b c.2)) a :=
  contMDiff_planePart.contMDiffAt.comp a
    ((K.contMDiffAt_coord i b a.2 ha).comp a contMDiffAt_snd)

theorem contMDiffAt_height {i : Fin P.num} {b : Bool}
    {a : Icc (0 : ℝ) 1 × S.surface.carrier} (ha : a.2 ∈ K.region i b) :
    ContMDiffAt ((𝓡∂ 1).prod (𝓡 2)) 𝓘(ℝ) ∞
      (fun c : Icc (0 : ℝ) 1 × S.surface.carrier => K.height i b c.2) a :=
  contMDiffAt_const.mul ((contDiff_snd.comp contDiff_snd).contMDiff.contMDiffAt.comp a
    ((K.contMDiffAt_coord i b a.2 ha).comp a contMDiffAt_snd))

theorem contMDiffAt_oneSub {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] (a : Icc (0 : ℝ) 1 × M) :
    ContMDiffAt ((𝓡∂ 1).prod (𝓡 2)) 𝓘(ℝ) ∞ (fun c : Icc (0 : ℝ) 1 × M => 1 - (c.1 : ℝ)) a :=
  contMDiffAt_const.sub
    ((contMDiff_subtypeVal_Icc (n := ∞) (x := (0 : ℝ)) (y := 1)).contMDiffAt.comp a contMDiffAt_fst)

/-- Off the identified disc a disc coordinate is a coordinate of the cylinder. -/
theorem isLocalDiffeomorphAt_discMap {i : Fin P.num} {b : Bool} {x : Model}
    (hx : x ∈ discDomain K.width) (hb : 0 < side b * depth x) :
    IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡 2)) ((𝓡∂ 1).prod (𝓡 2)) ∞ (discMap i b) x := by
  have hU : IsOpen {y | y ∈ discDomain K.width ∧ 0 < side b * depth y} :=
    (discDomain K.width).2.inter (isOpen_lt continuous_const
      (continuous_const.mul continuous_depth))
  have hV : IsOpen {a | a ∈ K.discZone i b ∧ (a.1 : ℝ) < 1} :=
    (K.isOpen_discZone i b).inter
      (isOpen_lt (continuous_subtype_val.comp continuous_fst) continuous_const)
  refine isLocalDiffeomorphAt_of_inverseOn (g := K.discInv i b) hU hV (fun y hy => ?_)
    (fun a ha => ?_) ⟨hx, hb⟩
  · obtain ⟨h1, h2⟩ := K.discMap_mem (i := i) hy.1 hy.2.le
    obtain ⟨ht, -⟩ := K.side_depth_mem hy.1 hy.2.le
    refine ⟨⟨h1, ?_⟩, h2, ?_⟩
    · show (topHeight (side b * depth y) : ℝ) < 1
      rw [coe_topHeight ht]
      linarith [hy.2]
    · refine ContMDiffAt.prodMk (contMDiffAt_topHeight
        (contMDiff_const.mul contMDiff_depth).contMDiffAt ?_) ?_
      · filter_upwards [hU.mem_nhds hy] with z hz
        exact (K.side_depth_mem hz.1 hz.2.le).1
      · exact (K.contMDiffAt_cap i b _ (K.discPoint_mem_sphereCap hy.1)).comp y
          ((contMDiffAt_discPoint b hy.1.2).comp y contMDiffAt_snd)
  · obtain ⟨h1, h2, h3⟩ := K.discInv_mem ha.1
    refine ⟨⟨h1, lt_of_le_of_ne h2 fun h0 => ?_⟩, h3, ?_⟩
    · have hlt : ((discMap i b (K.discInv i b a)).1 : ℝ) < 1 := by rw [h3]; exact ha.2
      simp [discMap, ← h0, coe_topHeight] at hlt
    · refine ContMDiffAt.prodMk ?_ (K.contMDiffAt_planePart_coord ha.1.1)
      rw [contMDiffAt_iff_halfLineCoord_comp]
      refine ((contMDiffAt_const (c := (2 : ℝ))).add
        ((contMDiffAt_const (c := side b)).mul (contMDiffAt_oneSub a))).congr_of_eventuallyEq ?_
      refine Eventually.of_forall fun c => halfLineCoord_mk_of_nonneg ?_
      cases b <;> simp [side] <;> linarith [c.1.2.1, c.1.2.2]

/-- The points of the seam zone off the identified disc. -/
theorem isOpen_seamZone_offDisc (i : Fin P.num) (b : Bool) :
    IsOpen {a | a ∈ K.seamZone i b ∧ ((a.1 : ℝ) < 1 ∨ K.height i b a.2 < 0)} := by
  have hc : ContinuousOn (fun a : Icc (0 : ℝ) 1 × S.surface.carrier =>
      ((a.1 : ℝ), K.height i b a.2)) (K.seamZone i b) :=
    (continuous_subtype_val.comp continuous_fst).continuousOn.prodMk
      ((K.continuousOn_height i b).comp continuousOn_snd fun a ha => ha.1)
  exact hc.isOpen_inter_preimage (K.isOpen_seamZone i b)
    ((isOpen_lt continuous_fst continuous_const).union
      (isOpen_lt continuous_snd continuous_const) :
      IsOpen {w : ℝ × ℝ | w.1 < 1 ∨ w.2 < 0})

theorem radius_sub_height_pos {i : Fin P.num} {b : Bool}
    {a : Icc (0 : ℝ) 1 × S.surface.carrier} (ha : (a.1 : ℝ) < 1 ∨ K.height i b a.2 < 0) :
    0 < radius (K.height i b a.2, 1 - (a.1 : ℝ)) - K.height i b a.2 := by
  rcases ha with h | h
  · rw [sub_pos]
    refine (le_abs_self _).trans_lt ?_
    rw [← Real.sqrt_sq_eq_abs, radius]
    exact Real.sqrt_lt_sqrt (sq_nonneg _)
      (lt_add_of_pos_right _ (pow_pos (sub_pos.2 h) 2))
  · linarith [radius_nonneg (K.height i b a.2, 1 - (a.1 : ℝ))]

theorem contMDiffAt_seamInv {i : Fin P.num} {b : Bool}
    {a : Icc (0 : ℝ) 1 × S.surface.carrier} (ha : a ∈ K.seamZone i b)
    (ha' : (a.1 : ℝ) < 1 ∨ K.height i b a.2 < 0) :
    ContMDiffAt ((𝓡∂ 1).prod (𝓡 2)) ((𝓡∂ 1).prod (𝓡 2)) ∞ (K.seamInv i b) a := by
  have hv := K.contMDiffAt_planePart_coord ha.1
  have hn : planePart (K.coord i b a.2) ≠ 0 := fun h => by
    have := norm_planePart_sq (K.coord_mem i b a.2 ha.1).1.1
    rw [h, norm_zero] at this
    linarith [K.sq_height_lt_one ha]
  refine contMDiffAt_seamCoord ?_
    ((((contDiffAt_norm ℝ hn).contMDiffAt.comp a hv).inv₀ (norm_ne_zero_iff.2 hn)).smul hv)
    (Eventually.of_forall fun c => halveAngle_fst_nonneg b _)
  refine ((contDiffAt_halveDeep b (K.radius_sub_height_pos ha')).contMDiffAt.comp a
    ((K.contMDiffAt_height ha.1).prodMk_space (contMDiffAt_oneSub a))).congr_of_eventuallyEq ?_
  filter_upwards [(K.isOpen_seamZone_offDisc i b).mem_nhds ⟨ha, ha'⟩] with c hc
  exact (halveDeep_eq b (K.radius_sub_height_pos hc.2) (by linarith [c.1.2.2])).symm

/-- Off the identified disc a seam coordinate is a coordinate of the cylinder. -/
theorem isLocalDiffeomorphAt_seamMap {i : Fin P.num} {b : Bool} {x : Model}
    (hx : x ∈ seamDomain K.width) (hb : 0 < side b * (seamPair x).2) :
    IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡 2)) ((𝓡∂ 1).prod (𝓡 2)) ∞ (seamMap i b) x := by
  have hU : IsOpen {y | y ∈ seamDomain K.width ∧ 0 < side b * (seamPair y).2} :=
    (seamDomain K.width).2.inter (isOpen_lt continuous_const
      (continuous_const.mul continuous_seamPair.snd))
  refine isLocalDiffeomorphAt_of_inverseOn (g := K.seamInv i b) hU
    (K.isOpen_seamZone_offDisc i b) (fun y hy => ?_) (fun a ha => ?_) ⟨hx, hb⟩
  · obtain ⟨h1, h2, h3, h4⟩ := K.seamMap_mem (i := i) hy.1 hy.2.le
    have hY : (seamPair y).2 ≠ 0 := fun h => by simp [h] at hy
    have hp : seamPair y ≠ 0 := fun h => hY (by simp [h])
    have hw := K.width_le_half
    refine ⟨⟨h1, ?_⟩, h2, ?_⟩
    · by_contra hn
      rw [not_or, not_lt, not_lt] at hn
      have hs : (seamHeight y).2 = 0 := abs_eq_zero.1
        (le_antisymm (by rw [← h4]; linarith [hn.1]) (abs_nonneg _))
      have hz : 0 ≤ (seamHeight y).1 := h3 ▸ hn.2
      have e := seamPair_eq_halveAngle y hy.2.le
      rw [hs, abs_zero] at e
      exact hY (by rw [← e]; simp [halveAngle, radius, Real.sqrt_sq hz])
    · have hy0 := norm_pos_iff.1 (norm_snd_pos hw hy.1)
      refine ContMDiffAt.prodMk (contMDiffAt_topHeight (contMDiffAt_const.mul
        (contDiff_snd.contMDiff.contMDiffAt.comp y (contMDiffAt_seamHeight hy0 hp))) ?_) ?_
      · filter_upwards [hU.mem_nhds hy] with z hz
        have hz' := side_mul_seamHeight_nonneg z hz.2.le
        have hr : radius (seamPair z) < K.width := hz.1
        refine ⟨hz', ?_⟩
        show side b * (seamHeight z).2 ≤ 1
        rw [← abs_of_nonneg hz', abs_side_mul]
        linarith [(abs_snd_le_radius (seamHeight z)).trans_lt
          ((radius_seamHeight z).trans_lt hr)]
      · exact (K.contMDiffAt_cap i b _ (K.seamPoint_mem_sphereCap hy.1)).comp y
          (contMDiffAt_seamPoint b hw hy.1 hp)
  · obtain ⟨h1, h2, h3, h4⟩ := K.seamInv_mem ha.1
    refine ⟨⟨h1, lt_of_le_of_ne h2 fun h0 => ?_⟩, h3, K.contMDiffAt_seamInv ha.1 ha.2⟩
    have hY := eq_zero_of_side_mul_eq_zero h0.symm
    rw [h4] at hY
    have hrz := K.radius_sub_height_pos ha.2
    have hr : 0 < radius (K.height i b a.2, 1 - (a.1 : ℝ)) := by
      refine lt_of_le_of_ne (radius_nonneg _) fun h => ?_
      have hh := abs_fst_le_radius (K.height i b a.2, 1 - (a.1 : ℝ))
      rw [← h] at hh hrz
      linarith [(abs_nonpos_iff.1 hh : K.height i b a.2 = 0)]
    have hpos : 0 < √(radius (K.height i b a.2, 1 - (a.1 : ℝ)) *
        (radius (K.height i b a.2, 1 - (a.1 : ℝ)) - K.height i b a.2) / 2) :=
      Real.sqrt_pos.2 (div_pos (mul_pos hr hrz) two_pos)
    exact hpos.ne' (eq_zero_of_side_mul_eq_zero (b := b) hY)

/-- On the side `b` a cap, read through the coordinates of the plane, preserves or reverses
orientation with the sign of the side. -/
theorem preservesAt_cap_discPoint {i : Fin P.num} {b : Bool} {v : Plane} (hv : ‖v‖ < 1) :
    (Orientation.euclidean 2).PreservesAt
      (if b then S.surface.orientation else -S.surface.orientation)
      (P.cap i b ∘ discPoint b) v := by
  obtain ⟨hp, hp0⟩ := discPoint_mem b hv.le
  obtain ⟨L, hL, hLe⟩ := hasFDerivAt_discPoint b hv
  have hs : 0 < √(1 - ‖v‖ ^ 2) := Real.sqrt_pos.2 (by nlinarith [norm_nonneg v])
  have hcap : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) (P.cap i b) (discPoint b v) := by
    obtain ⟨O, hO, hOh, h⟩ := P.contMDiffOn_cap i b
    exact (h.contMDiffAt (hO.mem_nhds (hOh ⟨hp, hp0⟩))).mdifferentiableAt (by simp)
  have hd : ∀ u : Plane, mfderiv (𝓡 2) (𝓡 2) (P.cap i b ∘ discPoint b) v u =
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) (P.cap i b) (discPoint b v) (L u) := fun u => by
    refine (mfderiv_comp_apply v hcap hL.differentiableAt.mdifferentiableAt u).trans ?_
    rw [mfderiv_eq_fderiv, hL.fderiv]
    rfl
  let e : Basis (Fin 2) ℝ (TangentSpace (𝓡 2) v) := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  have he : (Orientation.euclidean 2).toFun v =
      (e.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation :=
    ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation_reindex _).symm
  have he0 : ∀ k, e k = EuclideanSpace.single k (1 : ℝ) := fun k =>
    (congrFun (EuclideanSpace.basisFun (Fin 2) ℝ).coe_toBasis k).trans
      (EuclideanSpace.basisFun_apply _ _ k)
  set d : Fin 2 → ℝ × ℝ × ℝ := fun k => L (EuclideanSpace.single k (1 : ℝ))
  have ht : ∀ k, (discPoint b v).1 * (d k).1 + (discPoint b v).2.1 * (d k).2.1 +
      (discPoint b v).2.2 * (d k).2.2 = 0 := fun k => by
    fin_cases k <;> simp [d, hLe, discPoint] <;> field_simp <;> cases b <;> simp [side]
  cases b
  · obtain ⟨h, β, hβ, ho⟩ := P.cap_positive i false _ ⟨hp, hp0⟩ (d 1) (d 0) (ht 1) (ht 0) (by
      simp only [d, hLe, discPoint, det3, side, PiLp.single_apply]
      have hn : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
        simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      have hpos : 0 < 1 / √(1 - ‖v‖ ^ 2) := by positivity
      convert hpos using 1
      simp
      field_simp
      linear_combination Real.sq_sqrt (by nlinarith [norm_nonneg v] : 0 ≤ 1 - ‖v‖ ^ 2) - hn)
    simp only [Bool.false_eq_true, if_false]
    refine Orientation.preservesAt_neg_of_basis_det_neg finrank_euclideanSpace_fin
      finrank_euclideanSpace_fin e (β.reindex (finCongr h)) he ?_ ?_
    · refine ho.symm.trans ?_
      congr 1
      ext l : 1
      simp
    · have hl : ∀ k, mfderiv (𝓡 2) (𝓡 2) (P.cap i false ∘ discPoint false) v (e k) =
          β.reindex (finCongr h) ((Equiv.swap 0 1) k) := fun k => by
        rw [Basis.reindex_apply, hβ, he0]
        refine (hd _).trans ?_
        fin_cases k <;> simp [d]
      rw [funext hl, show (fun k => β.reindex (finCongr h) ((Equiv.swap 0 1) k)) =
        β.reindex (finCongr h) ∘ Equiv.swap (0 : Fin 2) 1 from rfl, AlternatingMap.map_perm,
        Basis.det_self]
      simp
  · obtain ⟨h, β, hβ, ho⟩ := P.cap_positive i true _ ⟨hp, hp0⟩ (d 0) (d 1) (ht 0) (ht 1) (by
      simp only [d, hLe, discPoint, det3, side, PiLp.single_apply]
      have hn : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
        simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      have hpos : 0 < 1 / √(1 - ‖v‖ ^ 2) := by positivity
      convert hpos using 1
      simp
      field_simp
      linear_combination Real.sq_sqrt (by nlinarith [norm_nonneg v] : 0 ≤ 1 - ‖v‖ ^ 2) - hn)
    simp only [if_true]
    refine Orientation.preservesAt_of_basis_det_pos finrank_euclideanSpace_fin
      finrank_euclideanSpace_fin e (β.reindex (finCongr h)) he ?_ ?_
    · refine ho.symm.trans ?_
      congr 1
      ext l : 1
      simp
    · have hl : ∀ k, mfderiv (𝓡 2) (𝓡 2) (P.cap i true ∘ discPoint true) v (e k) =
          β.reindex (finCongr h) k := fun k => by
        rw [Basis.reindex_apply, hβ, he0]
        refine (hd _).trans ?_
        fin_cases k <;> simp [d]
      rw [funext hl, Basis.det_self]
      exact one_pos

include K in
/-- The disc coordinates reverse the standard orientation, at every depth short of the bottom. -/
theorem preservesAt_discMap_of_lt {i : Fin P.num} {b : Bool} {x : Model}
    (hv : ‖x.2‖ < 1) (hb : 0 < side b * depth x) (hw : side b * depth x < 1) :
    (-modelOrientation).PreservesAt ((Orientation.icc 0 1).prod S.surface.orientation)
      (discMap i b) x := by
  set f : EuclideanHalfSpace 1 → Icc (0 : ℝ) 1 :=
    fun p => topHeight (side b * (halfLineCoord p - 2)) with hf
  set φ : ℝ → ℝ := fun t => (projIcc (0 : ℝ) 1 zero_le_one (1 - side b * (t - 2)) : ℝ)
  have hφ : HasDerivAt φ (-(side b)) (halfLineCoord x.1) := by
    have h1 : HasDerivAt (fun t : ℝ => 1 - side b * (t - 2)) (-(side b)) (halfLineCoord x.1) := by
      simpa using (((hasDerivAt_id _).sub_const (2 : ℝ)).const_mul (side b)).const_sub 1
    refine h1.congr_of_eventuallyEq ?_
    have hmem : 1 - side b * (halfLineCoord x.1 - 2) ∈ Ioo (0 : ℝ) 1 := by
      simp only [depth] at hb hw
      constructor <;> linarith
    filter_upwards [(by fun_prop : Continuous fun t : ℝ => 1 - side b * (t - 2)).continuousAt.eventually
      (isOpen_Ioo.eventually_mem hmem)] with t ht'
    exact congrArg Subtype.val (projIcc_of_mem zero_le_one (Ioo_subset_Icc_self ht'))
  have hfd : MDifferentiableAt (𝓡∂ 1) (𝓡∂ 1) f x.1 :=
    mdifferentiableAt_halfLine_icc (φ := φ) (fun p => rfl) hφ
  have hgd : MDifferentiableAt (𝓡 2) (𝓡 2) (P.cap i b ∘ discPoint b) x.2 :=
    ((K.contMDiffAt_cap i b _ ⟨(discPoint_mem b hv.le).1,
      (neg_neg_of_pos K.width_mem.1).trans_le (discPoint_mem b hv.le).2⟩).comp x.2
      (contMDiffAt_discPoint b hv)).mdifferentiableAt (by simp)
  have hg := preservesAt_cap_discPoint (P := P) (i := i) (b := b) (v := x.2) hv
  cases b
  · have h1 := Orientation.PreservesAt.prodMap
      (Orientation.preservesAt_icc_of_hasDerivAt_pos (f := f) (φ := φ) (fun p => rfl) hφ
        (by simp [side])) hg hfd hgd
    simp only [Bool.false_eq_true, if_false, Orientation.prod_neg] at h1
    exact h1.of_neg_right
  · have h1 := Orientation.PreservesAt.prodMap
      (Orientation.preservesAt_neg_icc_of_hasDerivAt_neg (f := f) (φ := φ) (fun p => rfl) hφ
        (by simp [side])) hg hfd hgd
    simp only [if_true, Orientation.neg_prod] at h1
    exact h1.of_neg_right

/-- The disc coordinates reverse the standard orientation. -/
theorem preservesAt_discMap {i : Fin P.num} {b : Bool} {x : Model}
    (hx : x ∈ discDomain K.width) (hb : 0 < side b * depth x) :
    (-modelOrientation).PreservesAt ((Orientation.icc 0 1).prod S.surface.orientation)
      (discMap i b) x :=
  K.preservesAt_discMap_of_lt hx.2 hb
    ((K.side_depth_mem hx hb.le).2.trans_le (K.width_le_half.trans (by norm_num)))

/-- The reading of a disc coordinate of a point next to the rim. -/
theorem discMap_seamToDisc {i : Fin P.num} {b : Bool} {x : Model} (hx : x ∈ overDisc K.width) :
    discMap i b (seamToDisc x) = seamMap i b x := by
  have hw := K.width_le_half
  refine Prod.ext (by rw [discMap, depth_seamToDisc hw hx.1]; rfl) ?_
  show P.cap i b (discPoint b (seamToDisc x).2) = P.cap i b (seamPoint b x)
  rw [show discPoint b (seamToDisc x).2 = ((seamToDisc x).2 0, (seamToDisc x).2 1,
    side b * √(1 - ‖(seamToDisc x).2‖ ^ 2)) from rfl, sqrt_one_sub_norm_seamToDisc hw hx]
  simp [seamPoint, rimPoint, seamToDisc]

/-- An orientation of the coordinates for which all seam coordinates preserve orientation. -/
theorem exists_seamOrientation :
    ∃ o : Orientation ((𝓡∂ 1).prod (𝓡 2)) Model,
      (∀ x ∈ overDisc K.width, o.PreservesAt (-modelOrientation) seamToDisc x) ∧
      ∀ (i : Fin P.num) b, ∀ x ∈ seamDomain K.width, 0 < side b * (seamPair x).2 →
        o.PreservesAt ((Orientation.icc 0 1).prod S.surface.orientation) (seamMap i b) x := by
  have hw := K.width_le_half
  have hR : ∀ x ∈ overDisc K.width,
      IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡 2)) ((𝓡∂ 1).prod (𝓡 2)) ∞ seamToDisc x :=
    fun x hx => isLocalDiffeomorphAt_seamToDisc hw hx
  obtain ⟨o, ho⟩ : ∃ o : Orientation ((𝓡∂ 1).prod (𝓡 2)) Model,
      ∀ x ∈ overDisc K.width, o.PreservesAt (-modelOrientation) seamToDisc x := by
    rcases Orientation.forall_preservesAt_or_forall_neg modelOrientation modelOrientation
        (by simp : (1 : WithTop ℕ∞) ≤ ∞) (isPreconnected_overDisc hw) hR with h | h
    · exact ⟨-modelOrientation, fun x hx => (h x hx).neg_neg⟩
    · exact ⟨modelOrientation, h⟩
  refine ⟨o, ho, fun i b x hx hb => ?_⟩
  obtain ⟨c, hc, hcX⟩ : ∃ c > (0 : ℝ), c + c / 2 < K.width :=
    ⟨K.width / 2, by linarith [K.width_mem.1], by linarith [K.width_mem.1]⟩
  set ω₀ : Plane := EuclideanSpace.single 0 1
  have hω₀ : ‖ω₀‖ = 1 := by simp [ω₀]
  obtain ⟨e1, -⟩ := seamPair_seamCoord (w := (c, side b * (c / 2))) (u := ω₀) hc.le
    (by cases b <;> simp [side] <;> linarith [K.width_le_half]) hω₀
  set x₀ := seamCoord (c, side b * (c / 2)) ω₀
  have hb₀ : 0 < side b * (seamPair x₀).2 := by
    rw [e1]
    show 0 < side b * (side b * (c / 2))
    rw [side_mul_side_mul]
    positivity
  have hx₀ : x₀ ∈ overDisc K.width := by
    refine ⟨?_, ?_⟩
    · show radius (seamPair x₀) < K.width
      rw [e1, radius, Real.sqrt_lt' (by linarith [K.width_mem.1]), mul_pow, sq (side b),
        side_mul_self]
      nlinarith
    · rw [e1]
      show |side b * (c / 2)| < c
      rw [abs_side_mul, abs_of_pos (by linarith)]
      linarith
  have hs : ∀ y ∈ {y | y ∈ seamDomain K.width ∧ 0 < side b * (seamPair y).2},
      IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡 2)) ((𝓡∂ 1).prod (𝓡 2)) ∞ (seamMap i b) y :=
    fun y hy => K.isLocalDiffeomorphAt_seamMap hy.1 hy.2
  have hmem := (seamToDisc_mem hw hx₀).2
  have hd : 0 < side b * depth (seamToDisc x₀) := by
    rw [depth_seamToDisc hw hx₀.1]
    refine lt_of_le_of_ne (side_mul_seamHeight_nonneg _ hb₀.le) fun h0 => ?_
    have h2 := eq_zero_of_side_mul_eq_zero h0.symm
    simp only [seamHeight, doubleAngle, e1] at h2
    rcases div_eq_zero_iff.1 h2 with h | h
    · have := eq_zero_of_side_mul_eq_zero
        ((mul_eq_zero.1 h).resolve_left (by linarith : 2 * c ≠ 0))
      linarith
    · exact absurd (radius_eq_zero_iff.1 h) (by simp [Prod.ext_iff, hc.ne'])
  have h₀ : o.PreservesAt ((Orientation.icc 0 1).prod S.surface.orientation) (seamMap i b) x₀ := by
    refine Orientation.PreservesAt.congr_of_eventuallyEq
      ((K.preservesAt_discMap (i := i) hmem hd).comp (ho x₀ hx₀)
      ((K.isLocalDiffeomorphAt_discMap (i := i) hmem hd).contMDiffAt.mdifferentiableAt (by simp))
      ((hR x₀ hx₀).contMDiffAt.mdifferentiableAt (by simp))) ?_
    filter_upwards [(isOpen_overDisc K.width).mem_nhds hx₀] with y hy
    exact K.discMap_seamToDisc hy
  exact h₀.of_isPreconnected_of_isLocalDiffeomorphAt (by simp) (isPreconnected_seamSide hw b)
    hs ⟨hx₀.1, hb₀⟩ ⟨hx, hb⟩

end CapCharts

end DefectTQFT.FRS

end
