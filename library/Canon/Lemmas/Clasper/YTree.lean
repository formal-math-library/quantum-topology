/-
The Y-tree: a tree clasper with one node and three disk-leaves in `ℝ × ℂ`, the link of three
loops through its disk-leaves, and surgery on it.
-/
import Canon.Lemmas.Clasper.ClaspSupport
import Canon.Lemmas.Clasper.EdgeTree
import Canon.Lemmas.Clasper.HexLattice

/-!
# The Y-tree

The Y-tree is the flat graph clasper in `ℝ × ℂ` with one node, the standard disc, three edges,
the three rotated standard bands, and a disk-leaf at the far end of each band.  Its framed link
has six components: three circles at the node, which form Borromean rings, and around each
disk-leaf a circle clasped with one of the three.

## Main definitions and results

* `Clasper.yLoops`: the link of three loops, one through each disk-leaf; the `d`-th loop is the
  image of `Clasper.leafLoop` under the chart of the `d`-th disk-leaf.
* `Clasper.yTree γ hn hd`: the Y-tree, as a graph clasper for every set `γ` that misses the
  chart of the node and meets the chart of each disk-leaf in vertical segments.
* `Clasper.yLoops_notMem_nodeDomain`, `Clasper.slotRot_stdFlip_mem_carrier_yLoops_iff`: the
  link of three loops is such a set, and it meets each disk-leaf once.
* `Clasper.isConnected_yTree_carrier`, `Clasper.yTree_diskLeaf_inter`: the surface is connected,
  and a disk-leaf whose chart meets `γ` in the vertical segment over its centre meets `γ` in one
  point.
* `Clasper.isSurgeryTube_yTree`: the six solid tori `Clasper.slotTube x` of the Y-tree.
* `Clasper.exists_isSurgeryMap_yTree`: the surgery maps of the three clasps, performed
  together (`Clasper.exists_slotSurgery`), realise surgery on the Y-tree; so the Y-tree, a graph
  clasper with a node, is tame.
-/

open scoped Manifold ContDiff Topology

noncomputable section

namespace Clasper

/-! ### Three loops -/

/-- The `d`-th of three loops: the image of `leafLoop` under the half turn of the band followed
by the rotation to slot `d`.  It runs through the point `26/5 e^{2πid/3}` and closes up on the
far side of it. -/
def yLoop (d : Fin 3) (t : ℝ) : ℝ × ℂ := slotRot d (stdFlip false (leafLoop t))

/-- The distance `26/5 + 10 e(1/2 - cos t)` of the point `yLoop d t` from the vertical axis. -/
def yLoopRadius (t : ℝ) : ℝ := 26 / 5 + 10 * expNegInvGlue (1 / 2 - Real.cos t)

/-- The loops stay at the distance at least `26/5` from the vertical axis. -/
theorem le_yLoopRadius (t : ℝ) : 26 / 5 ≤ yLoopRadius t := by
  have := expNegInvGlue.nonneg (1 / 2 - Real.cos t)
  unfold yLoopRadius
  linarith

/-- The point `yLoop d t` has height `2 sin t` and lies over the point `slotDir d * r` of the
plane, with `r = yLoopRadius t` real and at least `26/5`. -/
theorem yLoop_eq (d : Fin 3) (t : ℝ) :
    yLoop d t = (2 * Real.sin t, slotDir d * (yLoopRadius t : ℂ)) := by
  unfold yLoop yLoopRadius
  rw [stdFlip_false_apply, leafLoop_fst, leafLoop_snd]
  unfold slotRot
  refine Prod.ext rfl ?_
  show slotDir d * (26 / 5 - ((-(10 * expNegInvGlue (1 / 2 - Real.cos t)) : ℝ) : ℂ)) = _
  push_cast
  ring

/-- If a point `z` of the plane, turned to the slot `k`, lies on the ray of another slot `k'` at
the distance `r` from the origin, then `z` has real part `-r/2`. -/
theorem re_eq_of_slotDir_mul_eq {k k' : Fin 3} (h : k ≠ k') {z : ℂ} {r : ℝ}
    (hz : slotDir k * z = slotDir k' * (r : ℂ)) : z.re = -r / 2 ∧ (z.im = 0 → r = 0) := by
  rcases slotDir_eq_mul_of_ne h with hk | hk
  · rw [hk, mul_assoc] at hz
    have hz' := mul_left_cancel₀ (Complex.exp_ne_zero _) hz
    rw [hz']
    constructor
    · simp
      ring
    · intro him
      simpa using him
  · rw [hk, mul_assoc] at hz
    have hz' := mul_left_cancel₀ (Complex.exp_ne_zero _) hz
    rw [hz']
    constructor
    · simp
      ring
    · intro him
      simpa using him

/-- Each of the three loops is smooth. -/
theorem contDiff_yLoop (d : Fin 3) : ContDiff ℝ ∞ (yLoop d) := by
  have h : yLoop d = fun t => slotRot d ((leafLoop t).1, 26 / 5 - (leafLoop t).2) := by
    funext t
    rw [yLoop, stdFlip_false_apply]
  rw [h]
  exact (contDiff_slotRot d).comp
    (contDiff_leafLoop.fst.prodMk (contDiff_const.sub contDiff_leafLoop.snd))

/-- Each of the three loops has period `2π`. -/
theorem yLoop_periodic (d : Fin 3) : Function.Periodic (yLoop d) (2 * Real.pi) := by
  intro t
  rw [yLoop, yLoop, leafLoop_periodic t]

/-- The velocity of `yLoop d` does not vanish. -/
theorem fderiv_yLoop_ne_zero (d : Fin 3) (t : ℝ) : fderiv ℝ (yLoop d) t ≠ 0 := by
  have hX := hasDerivAt_leafLoop_fst t
  have hZ := hasDerivAt_leafLoop_snd t
  have hy : yLoop d = fun t : ℝ => (2 * Real.sin t, slotDir d *
      (26 / 5 - ((-(10 * expNegInvGlue (1 / 2 - Real.cos t)) : ℝ) : ℂ))) := by
    funext t
    rw [yLoop, stdFlip_false_apply]
    rfl
  have hD := hX.prodMk ((hZ.const_sub (26 / 5)).const_mul (slotDir d))
  rw [← hy] at hD
  have key : ∀ (g : ℝ → ℝ × ℂ) (v : ℝ × ℂ), HasDerivAt g v t → v ≠ 0 → fderiv ℝ g t ≠ 0 := by
    intro g v hg hv h0
    have h1 := hg.hasFDerivAt.fderiv
    rw [h0] at h1
    apply hv
    have h2 := congrArg (fun L : ℝ →L[ℝ] ℝ × ℂ => L 1) h1
    simpa using h2.symm
  refine key _ _ hD ?_
  intro h0
  rw [Prod.mk_eq_zero] at h0
  rcases leafLoop_velocity_ne_zero t with hv | hv
  · exact hv h0.1
  · have h4 := h0.2
    rw [mul_eq_zero, neg_eq_zero] at h4
    rcases h4 with h4 | h4
    · exact Complex.exp_ne_zero _ h4
    · exact hv h4

/-- Two parameters of the loops with the same point belong to the same loop and differ by a
multiple of `2π`. -/
theorem yLoop_injective {i j : Fin 3} {s t : ℝ} (h : yLoop i s = yLoop j t) :
    i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  have hij : i = j := by
    by_contra hne
    rw [yLoop_eq, yLoop_eq] at h
    have h2 : slotDir i * (yLoopRadius s : ℂ) = slotDir j * (yLoopRadius t : ℂ) :=
      congrArg Prod.snd h
    have h3 := (re_eq_of_slotDir_mul_eq hne h2).2 (Complex.ofReal_im _)
    have := le_yLoopRadius t
    linarith
  subst hij
  refine ⟨rfl, exists_int_of_leafLoop_eq ?_⟩
  have h1 := slotRot_injective i h
  have h2 := congrArg (stdFlip false) h1
  rwa [stdFlip_false_involutive, stdFlip_false_involutive] at h2

/-- The link of the three loops. -/
def yLoops : Knot.Link 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ) 3 where
  toFun := yLoop
  contMDiff' := fun d => contMDiff_iff_contDiff.2 (contDiff_yLoop d)
  periodic' := yLoop_periodic
  mfderiv_ne_zero' := fun d t => by
    rw [mfderiv_eq_fderiv]
    exact fderiv_yLoop_ne_zero d t
  injective' := fun _ _ _ _ h => yLoop_injective h

/-! ### The charts -/

/-- The incidences of the Y-tree: the edge `e` joins slot `e` of the node, at its end `false`,
with the disk-leaf `e`, at its end `true`. -/
def yEnds : Fin 0 ⊕ Fin 3 ⊕ Fin 1 × Fin 3 ≃ Fin 3 × Bool where
  toFun := Sum.elim (fun l => l.elim0) (Sum.elim (fun d => (d, true)) (fun vs => (vs.2, false)))
  invFun eb := if eb.2 then Sum.inr (Sum.inl eb.1) else Sum.inr (Sum.inr (0, eb.1))
  left_inv := by decide
  right_inv := by decide

/-- The directions of the charts of the Y-tree: the node is in standard position, and the
disk-leaf `d` faces slot `d` of the node. -/
def yDir : Fin 0 ⊕ Fin 3 ⊕ Fin 1 → ℤ :=
  Sum.elim (fun l => l.elim0) (Sum.elim (fun d => 2 * ((d : ℕ) : ℤ) + 3) (fun _ => 0))

/-- The first lattice coordinate of the centres of the charts of the Y-tree: the node lies at
the origin and the disk-leaf `d` at `26/5 e^{2πid/3}`. -/
def yRe : Fin 0 ⊕ Fin 3 ⊕ Fin 1 → ℤ :=
  Sum.elim (fun l => l.elim0) (Sum.elim (fun d => hexRe (2 * ((d : ℕ) : ℤ))) (fun _ => 0))

/-- The second lattice coordinate of the centres of the charts of the Y-tree. -/
def yIm : Fin 0 ⊕ Fin 3 ⊕ Fin 1 → ℤ :=
  Sum.elim (fun l => l.elim0) (Sum.elim (fun d => hexIm (2 * ((d : ℕ) : ℤ))) (fun _ => 0))

/-- The chart of the disk-leaf `d` of the Y-tree is the half turn of the band followed by the
rotation to slot `d`. -/
theorem yChart_diskLeaf (d : Fin 3) (p : ℝ × ℂ) :
    hexChart (yDir (Sum.inr (Sum.inl d))) (yRe (Sum.inr (Sum.inl d))) (yIm (Sum.inr (Sum.inl d)))
      p = slotRot d (stdFlip false p) := by
  show (p.1, hexDir (2 * ((d : ℕ) : ℤ) + 3) * p.2 +
    hexPoint (hexRe (2 * ((d : ℕ) : ℤ))) (hexIm (2 * ((d : ℕ) : ℤ)))) = _
  rw [hexPoint_hexRe_hexIm, hexDir_add, hexDir_three, hexDir_two_mul, stdFlip_false_apply]
  refine Prod.ext rfl ?_
  show slotDir d * -1 * p.2 + 26 / 5 * slotDir d = slotDir d * (26 / 5 - p.2)
  ring

/-- The chart of the node of the Y-tree is the identity. -/
theorem yChart_node (v : Fin 1) (p : ℝ × ℂ) :
    hexChart (yDir (Sum.inr (Sum.inr v))) (yRe (Sum.inr (Sum.inr v))) (yIm (Sum.inr (Sum.inr v)))
      p = p := by
  show hexChart 0 0 0 p = p
  rw [hexChart_zero]
  rfl

/-- A point of the three loops, as a point of the link. -/
theorem mem_carrier_yLoops_iff (p : ℝ × ℂ) : p ∈ yLoops.carrier ↔ ∃ d t, yLoop d t = p := by
  simp [Knot.Link.carrier, yLoops]

/-- The three loops do not meet the chart domain of a node in standard position. -/
theorem yLoops_notMem_nodeDomain {p : ℝ × ℂ} (hp : p ∈ nodeDomain) : p ∉ yLoops.carrier := by
  rw [mem_carrier_yLoops_iff]
  rintro ⟨d, t, rfl⟩
  have hr := le_yLoopRadius t
  rw [yLoop_eq] at hp
  rcases hp with ⟨-, h2⟩ | hp
  · have h3 : ‖slotDir d * (yLoopRadius t : ℂ)‖ < 3 := h2
    rw [norm_mul, slotDir, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (by linarith)] at h3
    linarith
  · obtain ⟨k, hk⟩ := Set.mem_iUnion.1 hp
    obtain ⟨q, ⟨-, h2, h3, -⟩, hq⟩ := hk
    have h4 : slotDir k * q.2 = slotDir d * (yLoopRadius t : ℂ) := congrArg Prod.snd hq
    by_cases hkd : k = d
    · subst hkd
      have h5 := mul_left_cancel₀ (Complex.exp_ne_zero _) h4
      rw [h5, Complex.ofReal_re] at h3
      linarith
    · have h5 := (re_eq_of_slotDir_mul_eq hkd h4).1
      linarith

/-- The three loops meet the image of the chart domain of a disk-leaf under the half turn of the
band followed by the rotation to slot `d` exactly in the vertical segment over its centre. -/
theorem slotRot_stdFlip_mem_carrier_yLoops_iff (d : Fin 3) {p : ℝ × ℂ} (hp : p ∈ diskLeafDomain) :
    slotRot d (stdFlip false p) ∈ yLoops.carrier ↔ p.2 = 0 := by
  rw [mem_carrier_yLoops_iff]
  constructor
  · rintro ⟨d', t, h⟩
    by_cases hdd : d' = d
    · subst hdd
      have h1 := slotRot_injective d' h
      have h2 := congrArg (stdFlip false) h1
      rw [stdFlip_false_involutive, stdFlip_false_involutive] at h2
      rw [← h2] at hp ⊢
      exact leafLoop_snd_eq_zero_of_mem hp
    · exfalso
      have hr := le_yLoopRadius t
      rw [yLoop_eq, stdFlip_false_apply] at h
      have h4 : slotDir d * (26 / 5 - p.2) = slotDir d' * (yLoopRadius t : ℂ) :=
        (congrArg Prod.snd h).symm
      have h5 := (re_eq_of_slotDir_mul_eq (Ne.symm hdd) h4).1
      have h6 : p.2.re = 26 / 5 + yLoopRadius t / 2 := by
        have : (26 / 5 - p.2 : ℂ).re = 26 / 5 - p.2.re := by simp
        rw [this] at h5
        linarith
      rcases hp with ⟨-, h2⟩ | ⟨-, -, h3, -⟩
      · have := Complex.re_le_norm p.2
        linarith
      · linarith
  · intro h0
    have hh : |p.1| < 1 := by
      rcases hp with ⟨h1, -⟩ | ⟨h1, -⟩
      · exact h1
      · exact h1
    obtain ⟨t, ht⟩ := exists_leafLoop_eq hh
    refine ⟨d, t, ?_⟩
    rw [yLoop, ht]
    congr 2
    exact Prod.ext rfl h0.symm

/-! ### The standard pieces -/

/-- The points of the plane of height `0` within the distance `2` from the vertical axis lie in
the standard disc. -/
theorem stdDisc_mem_of_norm_le_two {z : ℂ} (hz : ‖z‖ ≤ 2) : ((0 : ℝ), z) ∈ stdDisc := by
  refine ⟨rfl, hz.trans (by norm_num), fun k => ?_⟩
  calc ((starRingEnd ℂ) (slotDir k) * z).re ≤ ‖(starRingEnd ℂ) (slotDir k) * z‖ :=
        Complex.re_le_norm _
    _ = ‖z‖ := by
        rw [norm_mul, RCLike.norm_conj, slotDir, Complex.norm_exp_ofReal_mul_I, one_mul]
    _ ≤ 2 := hz

/-- The half turn of the band followed by the rotation to a slot is continuous. -/
theorem continuous_slotRot_stdFlip (k : Fin 3) :
    Continuous fun p : ℝ × ℂ => slotRot k (stdFlip false p) := by
  have h : (fun p : ℝ × ℂ => slotRot k (stdFlip false p)) =
      fun p : ℝ × ℂ => (p.1, slotDir k * ((26 / 5 : ℂ) - p.2)) := by
    funext p
    rw [stdFlip_false_apply]
    rfl
  rw [h]
  exact continuous_fst.prodMk (continuous_const.mul (continuous_const.sub continuous_snd))

/-! ### The clasper -/

/-- The union of the chart of the node and of the charts of the three disk-leaves of the
Y-tree. -/
theorem yTree_nhd :
    nodeDomain ∪ ⋃ d : Fin 3, (fun p => slotRot d (stdFlip false p)) '' diskLeafDomain =
      ⋃ c : Fin 0 ⊕ Fin 3 ⊕ Fin 1, hexChart (yDir c) (yRe c) (yIm c) '' chartDomain c := by
  ext p
  simp only [Set.mem_union, Set.mem_iUnion]
  constructor
  · rintro (h | ⟨d, q, hq, rfl⟩)
    · exact ⟨Sum.inr (Sum.inr 0), p, h, yChart_node 0 p⟩
    · exact ⟨Sum.inr (Sum.inl d), q, hq, yChart_diskLeaf d q⟩
  · rintro ⟨(l | d | v), q, hq, rfl⟩
    · exact l.elim0
    · exact Or.inr ⟨d, q, hq, (yChart_diskLeaf d q).symm⟩
    · left
      rw [yChart_node]
      exact hq

/-- The standard solid tori in the charts of the Y-tree: at a slot of the node the rotated
standard solid torus, at a disk-leaf its image under the half turn of the band, rotated. -/
theorem yTube_eq (x : Fin 0 ⊕ Fin 3 ⊕ Fin 1 × Fin 3) (t : ℝ) (w : ℂ) :
    slotTube (yEnds x) (t, w) =
      hexChart (yDir (endConstituent x)) (yRe (endConstituent x)) (yIm (endConstituent x))
        (slotRot (endSlot x) (stdTube (t, w))) := by
  rcases x with l | d | ⟨v, s⟩
  · exact l.elim0
  · refine Eq.trans ?_ (yChart_diskLeaf d (slotRot 0 (stdTube (t, w)))).symm
    rw [slotRot_zero]
    rfl
  · exact (yChart_node v (slotRot s (stdTube (t, w)))).symm

/-- The Y-tree: the flat graph clasper in `ℝ × ℂ` with one node, the standard disc, three edges,
the three rotated standard bands, and three disk-leaves at their far ends, the images of the
standard disc under the half turn of the band followed by the rotation to the slot.  It is a
graph clasper for every set `γ` which misses the chart of the node and meets the chart of each
disk-leaf in vertical segments. -/
def yTree (γ : Set (ℝ × ℂ)) (hn : ∀ p ∈ nodeDomain, p ∉ γ)
    (hd : ∀ d : Fin 3, ∃ F : Finset ℂ, (∀ ζ ∈ F, ‖ζ‖ < 1 / 2) ∧
      ∀ p ∈ diskLeafDomain, slotRot d (stdFlip false p) ∈ γ ↔ p.2 ∈ F) :
    GraphClasper (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex)
      γ :=
  hexLatticeClasper γ yEnds yDir yRe yIm (by decide) (fun l => l.elim0)
    (fun v p hp => by rw [yChart_node]; exact hn p hp)
    (fun d => by simp only [yChart_diskLeaf]; exact hd d)

section

variable {γ : Set (ℝ × ℂ)} {hn : ∀ p ∈ nodeDomain, p ∉ γ}
  {hd : ∀ d : Fin 3, ∃ F : Finset ℂ, (∀ ζ ∈ F, ‖ζ‖ < 1 / 2) ∧
    ∀ p ∈ diskLeafDomain, slotRot d (stdFlip false p) ∈ γ ↔ p.2 ∈ F}

/-- The disk-leaves of the Y-tree. -/
theorem yTree_diskLeaf (d : Fin 3) :
    (yTree γ hn hd).diskLeaf d = (fun p => slotRot d (stdFlip false p)) '' stdDisc :=
  Set.image_congr fun p _ => yChart_diskLeaf d p

/-- The node of the Y-tree is the standard disc. -/
theorem yTree_node (v : Fin 1) : (yTree γ hn hd).node v = stdDisc :=
  (Set.image_congr fun p _ => yChart_node v p).trans (Set.image_id' _)

/-- The edges of the Y-tree are the three rotated standard bands. -/
theorem yTree_edge (e : Fin 3) : (yTree γ hn hd).edge e = slotRot e '' stdBand :=
  (Set.image_congr fun p _ => yChart_node 0 p).trans (Set.image_id' _)

/-- The solid tori of the Y-tree: at the end `false` of the edge `e` the standard solid torus at
the slot `e` of the node, and at its end `true` the image of the standard solid torus under the
chart of the disk-leaf `e`.  They lie in the union of the chart of the node and of the charts
of the three disk-leaves. -/
theorem isSurgeryTube_yTree :
    (yTree γ hn hd).IsSurgeryTube
      (nodeDomain ∪ ⋃ d : Fin 3, (fun p => slotRot d (stdFlip false p)) '' diskLeafDomain)
      slotTube :=
  ⟨yEnds, fun _ => false, fun c => hexChart (yDir c) (yRe c) (yIm c),
    isAtlas_hexLattice γ yEnds yDir yRe yIm (by decide) (fun l => l.elim0)
      (fun v p hp => by rw [yChart_node]; exact hn p hp)
      (fun d => by simp only [yChart_diskLeaf]; exact hd d), yTree_nhd,
    fun x t w _ => yTube_eq x t w⟩

/-- The surface of the Y-tree: the standard disc, the three bands and the three discs at their
far ends. -/
theorem yTree_carrier : (yTree γ hn hd).carrier = ⋃ k : Fin 3,
    (stdDisc ∪ slotRot k '' stdBand ∪ (fun p => slotRot k (stdFlip false p)) '' stdDisc) := by
  unfold GraphClasper.carrier
  ext p
  simp only [Set.mem_union, Set.mem_iUnion]
  constructor
  · rintro (((⟨l, -⟩ | ⟨d, h⟩) | ⟨v, h⟩) | ⟨e, h⟩)
    · exact l.elim0
    · exact ⟨d, Or.inr ((yTree_diskLeaf d).subset h)⟩
    · exact ⟨(0 : Fin 3), Or.inl (Or.inl ((yTree_node v).subset h))⟩
    · exact ⟨e, Or.inl (Or.inr ((yTree_edge e).subset h))⟩
  · rintro ⟨k, (h | h) | h⟩
    · exact Or.inl (Or.inr ⟨(0 : Fin 1), (yTree_node 0).superset h⟩)
    · exact Or.inr ⟨k, (yTree_edge k).superset h⟩
    · exact Or.inl (Or.inl (Or.inr ⟨k, (yTree_diskLeaf k).superset h⟩))

/-- The surface of the Y-tree is connected. -/
theorem isConnected_yTree_carrier : IsConnected (yTree γ hn hd).carrier := by
  have h0 : ((0 : ℝ), (0 : ℂ)) ∈ stdDisc := stdDisc_mem_of_norm_le_two (by simp)
  have h2 : ((0 : ℝ), (2 : ℂ)) ∈ stdDisc := stdDisc_mem_of_norm_le_two (by simp)
  have hb : ((0 : ℝ), (2 : ℂ)) ∈ stdBand := by
    refine ⟨rfl, ?_, ?_, ?_⟩ <;> norm_num
  have hb' : stdFlip false ((0 : ℝ), (2 : ℂ)) ∈ stdBand := by
    rw [stdFlip_false_apply]
    refine ⟨rfl, ?_, ?_, ?_⟩ <;> norm_num
  have hU : ∀ k : Fin 3, IsPreconnected
      (stdDisc ∪ slotRot k '' stdBand ∪ (fun p => slotRot k (stdFlip false p)) '' stdDisc) := by
    intro k
    have hB : IsPreconnected (slotRot k '' stdBand) :=
      convex_stdBand.isPreconnected.image _ (contDiff_slotRot k).continuous.continuousOn
    have hL : IsPreconnected ((fun p => slotRot k (stdFlip false p)) '' stdDisc) :=
      convex_stdDisc.isPreconnected.image _ (continuous_slotRot_stdFlip k).continuousOn
    have hDB : IsPreconnected (stdDisc ∪ slotRot k '' stdBand) := by
      refine IsPreconnected.union (slotRot k (0, 2)) ?_ ⟨_, hb, rfl⟩
        convex_stdDisc.isPreconnected hB
      refine stdDisc_mem_of_norm_le_two ?_
      rw [norm_mul, slotDir, Complex.norm_exp_ofReal_mul_I]
      simp
    exact IsPreconnected.union (slotRot k (stdFlip false (0, 2))) (Or.inr ⟨_, hb', rfl⟩)
      ⟨_, h2, rfl⟩ hDB hL
  have hpre : IsPreconnected (⋃ k : Fin 3,
      (stdDisc ∪ slotRot k '' stdBand ∪ (fun p => slotRot k (stdFlip false p)) '' stdDisc)) :=
    isPreconnected_iUnion ⟨(0, 0), Set.mem_iInter.2 fun k => Or.inl (Or.inl h0)⟩ hU
  rw [yTree_carrier]
  exact ⟨⟨(0, 0), Set.mem_iUnion.2 ⟨0, Or.inl (Or.inl h0)⟩⟩, hpre⟩

/-- A disk-leaf of the Y-tree whose chart meets `γ` exactly in the vertical segment over its
centre meets `γ` in exactly one point, its centre. -/
theorem yTree_diskLeaf_inter (d : Fin 3)
    (h : ∀ p ∈ diskLeafDomain, slotRot d (stdFlip false p) ∈ γ ↔ p.2 = 0) :
    (yTree γ hn hd).diskLeaf d ∩ γ = {slotRot d (stdFlip false (0, 0))} := by
  rw [yTree_diskLeaf]
  ext p
  simp only [Set.mem_inter_iff, Set.mem_image, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨q, hq, rfl⟩, hp⟩
    have h0 := (h q (stdDisc_subset_diskLeafDomain hq)).1 hp
    have hq' : q = (0, 0) := Prod.ext hq.1 h0
    rw [hq']
  · rintro rfl
    have h0 : ((0 : ℝ), (0 : ℂ)) ∈ stdDisc := stdDisc_mem_of_norm_le_two (by simp)
    exact ⟨⟨_, h0, rfl⟩, (h _ (stdDisc_subset_diskLeafDomain h0)).2 rfl⟩

end

/-! ### Surgery on the Y-tree -/

/-- The rotated neighbourhood of the clasp at the slot `k` lies in the neighbourhood of the
Y-tree. -/
theorem slotRot_image_subset_yTree_nhd (k : Fin 3) :
    slotRot k '' (diskLeafDomain ∪ stdFlip false '' diskLeafDomain) ⊆
      nodeDomain ∪ ⋃ d : Fin 3, (fun p => slotRot d (stdFlip false p)) '' diskLeafDomain := by
  rintro _ ⟨p, hp | ⟨q, hq, rfl⟩, rfl⟩
  · left
    rcases hp with ⟨h1, h2⟩ | hp
    · left
      refine ⟨h1, ?_⟩
      show ‖slotDir k * p.2‖ < 3
      rw [norm_mul]
      unfold slotDir
      rw [Complex.norm_exp_ofReal_mul_I, one_mul]
      exact h2
    · exact Or.inr (Set.mem_iUnion.2 ⟨k, p, hp, rfl⟩)
  · exact Or.inr (Set.mem_iUnion.2 ⟨k, q, hq, rfl⟩)

/-- **Surgery on the Y-tree.**  The map of `Clasper.exists_slotSurgery` realises surgery on the
Y-tree: on the closed set `slotRot k '' claspSupport` around the clasp of the edge `k` it is the
surgery map `slotSurgery k` of that clasp, and it is the identity outside these three sets.  So
the Y-tree, a graph clasper with a node, is tame. -/
theorem exists_isSurgeryMap_yTree (γ : Set (ℝ × ℂ)) (hn : ∀ p ∈ nodeDomain, p ∉ γ)
    (hd : ∀ d : Fin 3, ∃ F : Finset ℂ, (∀ ζ ∈ F, ‖ζ‖ < 1 / 2) ∧
      ∀ p ∈ diskLeafDomain, slotRot d (stdFlip false p) ∈ γ ↔ p.2 ∈ F) :
    ∃ f : ℝ × ℂ → ℝ × ℂ, (yTree γ hn hd).IsSurgeryMap f ∧
      (∀ k, ∀ p ∈ slotRot k '' claspSupport, f p = slotSurgery k p) ∧
      ∀ p, (∀ k, p ∉ slotRot k '' claspSupport) → f p = p := by
  obtain ⟨f, hfS, hfout, h⟩ := exists_slotSurgery
  obtain ⟨K, hK, hKN, hKid⟩ := exists_isCompact_slotSurgery
  refine ⟨f, ⟨_, slotTube, slotNu, isSurgeryTube_yTree, ⟨⋃ k : Fin 3, slotRot k '' K,
    isCompact_iUnion fun k => hK.image
      (continuous_iff_continuousAt.2 fun z => (smoothPosAt_slotRot k z).continuousAt),
    ?_, ?_⟩, isSurgeryTube_yTree.isFramedTubes, isTubeRegluing_of_t2 h⟩, hfS, hfout⟩
  · intro p hp
    obtain ⟨k, hk⟩ := Set.mem_iUnion.1 hp
    exact slotRot_image_subset_yTree_nhd k (Set.image_mono hKN hk)
  · intro p hp
    by_cases h : ∃ k, p ∈ slotRot k '' claspSupport
    · obtain ⟨k, hk⟩ := h
      rw [hfS k p hk]
      exact hKid k p fun h' => hp (Set.mem_iUnion.2 ⟨k, h'⟩)
    · exact hfout p fun k hk => h ⟨k, hk⟩

end Clasper
