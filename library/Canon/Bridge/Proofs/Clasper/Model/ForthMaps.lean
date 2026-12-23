/-
The maps of the box models as maps for the translation of star-chart claspers.
-/
import Canon.Bridge.Proofs.Clasper.Assemble.Atlas
import Canon.Bridge.Proofs.Clasper.Model.Edge
import Canon.Bridge.Proofs.Clasper.Model.ForthData
import Canon.Bridge.Proofs.Clasper.Model.NodeEmbedding
import Canon.Lemmas.Clasper.TreeCount
import Canon.Lemmas.Manifold.Orientation.Frame
import Canon.Lemmas.Manifold3.SolidTorusOrientation

/-!
# The laws of the maps of the box models away from the hairpins

The maps `Clasper.ModelBridge.nodeMap`, `Clasper.ModelBridge.endMap` and
`Clasper.ModelBridge.edgeMap` satisfy the laws of `Clasper.ForthModel` about domains, orientation,
joints and the vertical lines of a disk-leaf.

## Main definitions and results

* `Clasper.ModelBridge.kindMap`, `Clasper.ModelBridge.kindNhd`: the map at a constituent.
* `Clasper.ModelBridge.preservesAt_kindMap`, `Clasper.ModelBridge.preservesAt_edgeMap`.
* `Clasper.ModelBridge.kindMap_joined`, `Clasper.ModelBridge.mem_joint_of_kindMap_eq`.
* `Clasper.ModelBridge.endMap_snd`, `Clasper.ModelBridge.ball_subset_endPlane`.
-/

noncomputable section

open Set Filter Topology Function Module Metric
open scoped Manifold ContDiff

namespace Clasper.ModelBridge

open Canon.UnknotTube (V contDiff_coord)
open Canon.Clasper (Constituent nodeTurn edgeTurn joinMap joint slab edgeRegion)

/-! ### The maps -/

/-- The map of the box model of a constituent into its star chart. -/
def kindMap : Constituent → V → ℝ × ℂ
  | .node => nodeMap
  | _ => endMap

/-- The neighbourhood of the model on which it is used. -/
def kindNhd : Constituent → Set V
  | .node => nodeNhd
  | .leaf => leafNhd
  | .diskLeaf => endNhd

/-- The plane coordinates of a disk-leaf. -/
def endPlane (a : ℝ × ℝ) : ℂ := ⟨endU a.1, breadth * squeeze a.2⟩

theorem isOpen_kindNhd (k : Constituent) : IsOpen (kindNhd k) := by
  cases k
  exacts [isOpen_nodeNhd, isOpen_leafNhd, isOpen_endNhd]

theorem region_subset_kindNhd (k : Constituent) : k.region ⊆ kindNhd k := by
  cases k
  exacts [region_subset_nodeNhd, region_subset_leafNhd, slab_subset_endNhd]

theorem mapsTo_kindMap (k : Constituent) : MapsTo (kindMap k) (kindNhd k) (starDomain k) := by
  cases k
  exacts [fun _ => nodeMap_mem, fun _ => endMap_mem_leafDomain, fun _ => endMap_mem]

theorem contDiff_kindMap (k : Constituent) : ContDiff ℝ ∞ (kindMap k) := by
  cases k
  exacts [contDiff_nodeMap, contDiff_endMap, contDiff_endMap]

theorem injOn_kindMap (k : Constituent) : InjOn (kindMap k) (kindNhd k) := by
  cases k
  exacts [injOn_nodeMap, injective_endMap.injOn, injective_endMap.injOn]

/-! ### Orientation -/

/-- A map of space of positive Jacobian, read in the coordinates `(u, v, h)`, preserves
orientation. -/
theorem preservesAt_planeChart_comp {g : V → V} {p : V} (hg : PosDerivAt g p) :
    (Manifold.Orientation.euclidean 3).PreservesAt
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex)
      (planeChart ∘ g) p := by
  obtain ⟨L, hL, hd⟩ := hg
  refine Manifold.Orientation.preservesAt_of_basis_det_pos (n := 3) finrank_euclideanSpace_fin
    Manifold3.finrank_real_prod_complex (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
    Manifold3.realComplexBasis (Basis.orientation_reindex _ _).symm
    Manifold3.stdOrientationRealComplex_eq ?_
  have hfun : (fun i => mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℂ) (planeChart ∘ g) p
      ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis i)) =
      fun i => planeChart (L ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis i)) := by
    funext i
    rw [mfderiv_eq_fderiv, (planeChart.hasFDerivAt.comp p hL).fderiv]
    rfl
  suffices h : 0 < Manifold3.realComplexBasis.det
      fun i => planeChart (L ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis i)) from
    lt_of_lt_of_eq h (congrArg Manifold3.realComplexBasis.det hfun.symm)
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis,
    Matrix.det_fin_three] at hd
  rw [Basis.det_apply, Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply, Basis.toMatrix_apply, Manifold3.realComplexBasis_repr_zero,
    Manifold3.realComplexBasis_repr_one, Manifold3.realComplexBasis_repr_two] at hd ⊢
  linarith

/-- The coordinates `(u, v, h)` of the projection of a node. -/
theorem nodeMap_eq_planeChart (p : V) :
    nodeMap p = (planeChart ∘ (fun q : V => !₂[reach * along q, breadth * across q,
      (q 0 + q 1 + q 2) / 100]) ∘ nodeStages) p := by
  simp [nodeMap, starOf]

theorem preservesAt_kindMap (k : Constituent) {p : V} (hp : p ∈ kindNhd k) :
    (Manifold.Orientation.euclidean 3).PreservesAt
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex)
      (kindMap k) p := by
  cases k
  case node =>
    let L : V →L[ℝ] V := LinearMap.toContinuousLinearMap
      { toFun := fun q => !₂[reach * along q, breadth * across q, (q 0 + q 1 + q 2) / 100]
        map_add' := fun q r => by
          ext i; fin_cases i <;> simp [along, across] <;> ring
        map_smul' := fun c q => by
          ext i; fin_cases i <;> simp [along, across] <;> ring }
    have hL : 0 < LinearMap.det L.toLinearMap := by
      rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis,
        Matrix.det_fin_three]
      simp [L, LinearMap.toMatrix_apply, along, across, breadth]
      nlinarith [reach_pos]
    exact (preservesAt_planeChart_comp
      ((PosDerivAt.of_linear hL _).comp (posDerivAt_nodeStages hp))).congr_of_eventuallyEq
        (Eventually.of_forall fun q => (nodeMap_eq_planeChart q).symm)
  all_goals exact preservesAt_planeChart_comp (posDerivAt_endStages p)

theorem preservesAt_edgeMap (b : Bool) (p : V) :
    (Manifold.Orientation.euclidean 3).PreservesAt
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex)
      (edgeMap b) p :=
  preservesAt_planeChart_comp (posDerivAt_edgeStages b p)

/-! ### Positions along the band -/

theorem along_patch_armShear_lt {P : V} (hP : IsSpread P) (h0 : P 0 < 7) :
    along (patch armShear P) < 12 := by
  by_cases h : ∀ i, P i ≤ 21 / 10
  · rw [patch_armShear_eq_self h]
    simp only [along]
    linarith [h 0, hP.1 1, hP.1 2]
  · obtain ⟨k, hk⟩ := not_forall.1 h
    rw [not_le] at hk
    rw [patch_armShear_eq hP (k := k) (by linarith)]
    have hs : ∀ j, j ≠ k → -101 / 100 < P j ∧ P j < 101 / 100 := fun j hj =>
      ⟨hP.1 j, (hP.2 j k hj).resolve_right (by linarith)⟩
    have ht0 : 0 ≤ ramp (P k) := step_nonneg
    have ht1 : ramp (P k) ≤ 1 := step_le_one
    have hm : ∀ x y, -101 / 100 < x → x < 101 / 100 → -101 / 100 < y → y < 101 / 100 →
        0 ≤ ramp (P k) * ((x + ramp (P k) * y + y) / 2 + 2) ∧
          ramp (P k) * ((x + ramp (P k) * y + y) / 2 + 2) ≤ (x + ramp (P k) * y + y) / 2 + 2 ∧
            -101 / 100 ≤ ramp (P k) * y ∧ ramp (P k) * y ≤ 101 / 100 :=
      fun x y x1 x2 y1 y2 => by
        have e1 : -101 / 100 ≤ ramp (P k) * y := by nlinarith
        have e2 : ramp (P k) * y ≤ 101 / 100 := by nlinarith
        exact ⟨mul_nonneg ht0 (by linarith), mul_le_of_le_one_left (by linarith) ht1, e1, e2⟩
    fin_cases k <;>
      simp [along, nodeTurn, armShear, show (0 : Fin 3) - 1 = 2 from rfl,
        show (0 : Fin 3) - 2 = 1 from rfl, show (1 : Fin 3) - 2 = 2 from rfl,
        show (2 : Fin 3) + 2 = 1 from rfl] at hk ht0 ht1 hm ⊢
    · obtain ⟨a1, a2⟩ := hs 1 (by decide)
      obtain ⟨b1, b2⟩ := hs 2 (by decide)
      obtain ⟨c1, c2, c3, c4⟩ := hm _ _ a1 a2 b1 b2
      linarith
    · obtain ⟨a1, a2⟩ := hs 2 (by decide)
      obtain ⟨b1, b2⟩ := hs 0 (by decide)
      obtain ⟨c1, c2, c3, c4⟩ := hm _ _ a1 a2 b1 b2
      linarith
    · obtain ⟨a1, a2⟩ := hs 0 (by decide)
      obtain ⟨b1, b2⟩ := hs 1 (by decide)
      obtain ⟨c1, c2, c3, c4⟩ := hm _ _ a1 a2 b1 b2
      linarith

/-- The position along the first slot of the image of a point of the model of a node: it stays
short of the middle of the band, and of the far part of the arm unless the point is on it. -/
theorem nodeMap_re_bounds {p : V} (hp : p ∈ nodeNhd) :
    (nodeMap p).2.re < 13 / 5 ∧ (p 0 < 4 → (nodeMap p).2.re < 423 / 200) := by
  rcases le_or_gt (5 / 2) (p 0) with h5 | h5
  · have hb : ∀ i : Fin 3, i ≠ 0 → p i < 103 / 50 := fun i hi =>
      ((hp.2 i 0 hi)).resolve_right (by linarith)
    rw [nodeMap_arm h5 (hb 1 (by decide)) (hb 2 (by decide))]
    show (419 / 200 + p 0 / 200 < 13 / 5 ∧ (p 0 < 4 → 419 / 200 + p 0 / 200 < 423 / 200))
    exact ⟨by linarith [hp.1 0], fun h => by linarith⟩
  suffices h : (nodeMap p).2.re < 423 / 200 from ⟨by linarith, fun _ => h⟩
  show reach * along (nodeStages p) < 423 / 200
  have hs := isSpread_stretchAll hp
  have hb := isBalanced_patch_armShear hs
  have h7 : stretchAll p 0 < 7 := by
    have := strictMono_stretch h5
    rw [stretch_eq_line le_rfl] at this
    simp [stretchAll]
    linarith
  have hR := along_patch_armShear_lt hs h7
  have hlow : ∀ x, x ≤ 26 / 25 → reach * x < 423 / 200 := fun x hx => by
    nlinarith [reach_bounds.2, reach_pos]
  rw [nodeStages]
  set R := patch armShear (stretchAll p)
  by_cases h : ∃ k, 26 / 25 < along (nodeTurn (-k) R)
  · obtain ⟨k, hk⟩ := h
    set q := nodeTurn (-k) R with hq
    have ev : patch compress R = nodeTurn k (compress q) :=
      patch_eq_turn k fun j hj => compress_eq_self (not_lt.1 fun hlt =>
        hj (hb.eq (by linarith) hk))
    rw [ev]
    by_cases h0 : k = 0
    · subst h0
      have hqR : q = R := by ext i; simp [hq, nodeTurn]
      have : nodeTurn 0 (compress q) = compress q := by ext i; simp [nodeTurn]
      rw [this, along_compress, hqR]
      have h12 := mul_lt_mul_of_pos_left (strictMono_nodeU hR) reach_pos
      rw [reach_mul_nodeU (x := 12) (by norm_num)] at h12
      linarith
    · have ha : 26 / 25 < along (compress q) := by
        rw [along_compress]
        have := strictMono_nodeU hk
        rwa [nodeU_eq_self (by norm_num : (26 : ℝ) / 25 ≤ 213 / 200)] at this
      have hc : |across (compress q)| < 207 / 100 := by
        rw [across_compress]
        exact abs_narrow_lt (hb k hk)
      refine hlow _ ?_
      have := along_turn_le ha hc (k := -k) (neg_ne_zero.2 h0)
      rw [neg_neg] at this
      exact this.le
  · rw [not_exists] at h
    have h' : ∀ k, along (nodeTurn (-k) R) ≤ 26 / 25 := fun k => not_lt.1 (h k)
    rw [patch_eq_self fun k => compress_eq_self (by linarith [h' k])]
    refine hlow _ ?_
    simpa [nodeTurn_zero_vec, show -(0 : Fin 3) = 0 from rfl, along, nodeTurn] using h' 0

theorem slotRot_eq_of_nodeMap {p : V} {j : Fin 3} {q : ℝ × ℂ} (h : nodeMap p = slotRot j q) :
    q = nodeMap (nodeTurn (-j) p) := by
  refine slotRot_injective j ?_
  rw [← h, ← nodeMap_nodeTurn]
  congr 1
  ext i; simp [nodeTurn]

theorem norm_endMap_lt {p : V} (hp : p ∈ endNhd) : ‖(endMap p).2‖ < 13 / 5 := by
  have hU := endU_bounds (p 0) hp
  have hs := abs_lt.1 (abs_squeeze_lt (p 1))
  have e : ‖(endMap p).2‖ ^ 2 = endU (p 0) ^ 2 + (breadth * squeeze (p 1)) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [endMap, endStages]
    ring
  rw [breadth] at e
  nlinarith [norm_nonneg (endMap p).2]

/-- The map at a constituent stays in the near halves of the boxes of the bands. -/
theorem kindMap_re_lt (k : Constituent) {p : V} (hp : p ∈ kindNhd k) (j : Fin 3) {q : ℝ × ℂ}
    (h : kindMap k p = slotRot j q) : q.2.re < 13 / 5 := by
  have hend : ∀ {p}, p ∈ endNhd → endMap p = slotRot j q → q.2.re < 13 / 5 := fun {p} hp h => by
    have hn := norm_endMap_lt hp
    rw [h] at hn
    simp only [slotRot, norm_mul, slotDir, Complex.norm_exp_ofReal_mul_I, one_mul] at hn
    linarith [Complex.re_le_norm q.2]
  cases k
  · rw [slotRot_eq_of_nodeMap h]
    exact (nodeMap_re_bounds (nodeTurn_mem_nodeNhd hp _)).1
  exacts [hend hp.1 h, hend hp h]

/-! ### Joints -/

/-- The maps agree on the joints. -/
theorem kindMap_joined (k : Constituent) (j : Fin k.numEnds) (b tw : Bool) :
    ∃ s, ∀ p ∈ joint, kindMap k (k.turn j p) = slotRot (endSlotOf k j)
      (endFlip b tw (edgeMap tw (edgeTurn b (joinMap s p)))) := by
  refine ⟨joinSense tw b, fun p hp => ?_⟩
  have hflip : endFlip b tw (edgeMap tw (edgeTurn b (joinMap (joinSense tw b) p))) = armPoint
      p := by
    cases b
    · exact edgeMap_join_false tw hp
    · show stdFlip tw _ = _
      rw [edgeMap_join_true tw hp, stdFlip_stdFlip]
  obtain ⟨⟨h4, h6⟩, ⟨-, h1⟩, -, h2⟩ := hp
  rw [hflip]
  cases k
  · show nodeMap (nodeTurn _ p) = _
    rw [nodeMap_nodeTurn, nodeMap_arm (by linarith) (by linarith) (by linarith)]
    rfl
  all_goals
    have hj : endSlotOf _ j = 0 := Fin.ext (Nat.lt_one_iff.1 j.isLt)
    rw [hj, slotRot_zero]
    show endMap (nodeTurn (endSlotOf _ j) p) = _
    rw [hj, show nodeTurn 0 p = p by ext i; simp [nodeTurn], endMap_arm (by linarith)]
    rfl

/-- The box of an edge keeps its bounds under the half turns of the box. -/
theorem edgeRegion_bounds {r : V} (hr : r ∈ edgeRegion) : -6 ≤ r 0 ∧ r 0 ≤ 6 := by
  simp only [edgeRegion, mem_iUnion] at hr
  obtain ⟨b, q, ⟨⟨a1, a2⟩, -, -⟩, rfl⟩ := hr
  cases b <;> simp [edgeTurn] <;> constructor <;> linarith

/-- A point of an edge seen from an end before the middle of the band is on the far part of the
arm or beyond. -/
theorem le_re_endFlip_edgeMap (b tw : Bool) {r : V} (hr : r ∈ edgeRegion) :
    423 / 200 ≤ (endFlip b tw (edgeMap tw r)).2.re := by
  obtain ⟨h1, h2⟩ := edgeRegion_bounds hr
  have key : ∀ s : V, -6 ≤ s 0 → 423 / 200 ≤ halfStages s 0 := fun s hs => by
    have h : halfStages s 0 = edgeU (s 0) := by simp [halfStages, halfShear, halfScale]
    have := strictMono_edgeU.monotone hs
    rw [edgeU_eq_outer (by norm_num : (-6 : ℝ) ≤ -17 / 10)] at this
    linarith
  have e0 : boxFlip tw r 0 = -r 0 := by simp [boxFlip]
  have hhi : ∀ s : V, s 0 ≤ 0 → halfStages s 0 ≤ 13 / 5 := fun s hs => halfStages_zero_iff.2 hs
  have hfl : ∀ s, halfStages s 0 ≤ 13 / 5 → 423 / 200 ≤ planeFlip tw (halfStages s) 0 :=
    fun s hs => by simp [planeFlip]; linarith
  have e : (edgeMap tw r).2.re = edgeStages tw r 0 := by simp [edgeMap]
  have e' : (stdFlip tw (edgeMap tw r)).2.re = planeFlip tw (edgeStages tw r) 0 := by
    rw [edgeMap, ← planeChart_planeFlip, planeChart_apply]
  cases b <;> simp only [endFlip, cond_false, cond_true, id, e, e', edgeStages] <;> split_ifs with h
  · exact key _ h1
  · exact hfl _ (hhi _ (by rw [e0]; linarith))
  · exact hfl _ (hhi _ h)
  · rw [planeFlip_planeFlip]
    exact key _ (by rw [e0]; linarith)

/-- Apart from the joints the images of the regions of constituents and of edges are disjoint. -/
theorem mem_joint_of_kindMap_eq (k : Constituent) (j : Fin k.numEnds) (b tw : Bool) {p r : V}
    (hp : p ∈ k.region) (hr : r ∈ edgeRegion)
    (h : kindMap k p = slotRot (endSlotOf k j) (endFlip b tw (edgeMap tw r))) :
    p ∈ k.turn j '' joint := by
  have hu := le_re_endFlip_edgeMap b tw hr
  cases k
  · obtain ⟨q, hq⟩ : ∃ q, q = nodeTurn (-(endSlotOf .node j)) p := ⟨_, rfl⟩
    rw [slotRot_eq_of_nodeMap h, ← hq] at hu
    have hqN : q ∈ nodeNhd := hq ▸ nodeTurn_mem_nodeNhd (region_subset_nodeNhd hp) _
    have h4 : 4 ≤ q 0 := not_lt.1 fun hlt => (((nodeMap_re_bounds hqN).2 hlt).trans_le hu).false
    refine ⟨q, ?_, ?_⟩
    · simp only [Constituent.region, mem_iUnion] at hp
      obtain ⟨i, s, hs, rfl⟩ := hp
      have hqi : ∀ l, q l = s (l + endSlotOf .node j - i) := fun l => by
        rw [hq]; simp [nodeTurn]
      have hi : i = endSlotOf .node j := by
        by_contra hne
        have h0 := hqi 0
        rw [zero_add] at h0
        have : endSlotOf .node j - i ≠ 0 := sub_ne_zero.2 (Ne.symm hne)
        obtain e | e : endSlotOf .node j - i = 1 ∨ endSlotOf .node j - i = 2 := by omega
        · rw [e] at h0; linarith [hs.2.1.2]
        · rw [e] at h0; linarith [hs.2.2.2]
      obtain rfl : q = s := by
        ext l; rw [hqi, hi, add_sub_cancel_right]
      exact ⟨⟨h4, hs.1.2⟩, hs.2⟩
    · show nodeTurn _ q = p
      rw [hq]; ext l; simp [nodeTurn]
  all_goals
    have hj : endSlotOf _ j = 0 := Fin.ext (Nat.lt_one_iff.1 j.isLt)
    rw [hj, slotRot_zero] at h
    rw [← h] at hu
    have hU : 423 / 200 ≤ endU (p 0) := hu
    have h4 : 4 ≤ p 0 := by
      by_contra hlt
      have := strictMono_endU (not_le.1 hlt)
      rw [endU_eq_line (x := 4) (by norm_num)] at this
      linarith
    refine ⟨p, ?_, ?_⟩
  case leaf.refine_1 => exact ⟨⟨h4, hp.1.1.2⟩, hp.1.2⟩
  case diskLeaf.refine_1 => exact ⟨⟨h4, hp.1.2⟩, hp.2⟩
  all_goals
    show nodeTurn (endSlotOf _ j) p = p
    rw [hj]; ext i; simp [nodeTurn]

/-! ### The vertical lines of a disk-leaf -/

/-- The map at a disk-leaf carries vertical lines to vertical lines. -/
theorem endMap_snd (p : V) : (endMap p).2 = endPlane (p 0, p 1) := by
  simp [endMap, endStages, endPlane]

theorem injective_endPlane : Injective endPlane := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  simp only [endPlane, Complex.ext_iff] at h
  exact Prod.ext (strictMono_endU.injective h.1)
    (strictMono_squeeze.injective (mul_left_cancel₀ (by norm_num [breadth]) h.2))

/-- The middle of a disk-leaf is covered. -/
theorem ball_subset_endPlane :
    ball (0 : ℂ) (1 / 2) ⊆ endPlane '' (Ioo (-1 / 2) 4 ×ˢ Ioo (-1 / 2) (1 / 2)) := by
  intro ζ hζ
  rw [mem_ball_zero_iff] at hζ
  have hr := abs_lt.1 ((Complex.abs_re_le_norm ζ).trans_lt hζ)
  have hi := abs_lt.1 ((Complex.abs_im_le_norm ζ).trans_lt hζ)
  have hb : (breadth : ℝ) = 249 / 200 := rfl
  have h1 : -1 / 2 < ζ.im / breadth ∧ ζ.im / breadth < 1 / 2 := by
    rw [hb, lt_div_iff₀ (by norm_num), div_lt_iff₀ (by norm_num)]
    constructor <;> linarith
  refine ⟨(ζ.re, ζ.im / breadth), ⟨⟨by linarith, by linarith⟩, h1⟩, Complex.ext ?_ ?_⟩
  · show endU ζ.re = ζ.re
    rw [endU_eq_squeeze (by linarith), squeeze_eq_self (abs_le.2 ⟨by linarith, by linarith⟩)]
  · show breadth * squeeze (ζ.im / breadth) = ζ.im
    rw [squeeze_eq_self (abs_le.2 ⟨by linarith [h1.1], by linarith [h1.2]⟩),
      mul_div_cancel₀ _ (by norm_num [hb])]

end Clasper.ModelBridge
