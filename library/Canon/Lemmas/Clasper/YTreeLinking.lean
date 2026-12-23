/-
Surgery on the Y-tree does not change the linking numbers of the link of three loops.
-/
import Canon.Lemmas.Clasper.CoreLinking
import Canon.Lemmas.Clasper.YTree

/-!
# Surgery on the Y-tree and linking numbers

The surgery map of the Y-tree carries the loop through the `d`-th disk-leaf to the image, under
the rotation to the slot `d`, of the curve `s ↦ claspSurgery (stdFlip false (leafLoop s))`.  Any
two of the three image curves have linking integral `0`, as have any two of the three loops: a
`C_2`-move does not change linking numbers.

* `Clasper.modelLinking_yLoop`: two of the three loops have linking integral `0`.
* `Clasper.eq_slotRot_claspSurgery_of_yLoop`: the image of a loop under the surgery map.
* `Clasper.modelLinking_slotRot_claspSurgery_leafLoop`: two of the three image curves have
  linking integral `0`.

Each image curve is moved, inside the neighbourhood of its own clasp, onto a parallel of the core
at its slot of the node and then onto that core; the cores at two slots of a node have linking
integral `0` (`Clasper.modelLinking_slotRot_stdTube`).
-/

open scoped Manifold ContDiff Topology

noncomputable section

namespace Clasper

/-! ### The zone of a clasp -/

/-- The zone of the clasp: the closed set `claspSupport` together with the half plane `Im ζ = 0`,
`26/5 ≤ Re ζ` beyond the second disk-leaf.  The loop through the second disk-leaf moves in it. -/
def claspZone : Set (ℝ × ℂ) := claspSupport ∪ {a | a.2.im = 0 ∧ 26 / 5 ≤ a.2.re}

/-- The points of `claspSupport` have `-21/20 ≤ Re ζ`. -/
theorem neg_le_re_of_mem_claspSupport {a : ℝ × ℂ} (ha : a ∈ claspSupport) :
    -(21 / 20) ≤ a.2.re := by
  rcases ha with ⟨⟨t, w⟩, ⟨-, hw⟩, rfl⟩ | ha
  · have hw' : ‖w‖ ≤ 1 := mem_closedBall_zero_iff.1 hw
    rw [(stdTube_coords t w).2.1]
    have hre := abs_le.1 ((Complex.abs_re_le_norm w).trans hw')
    have hc := Real.neg_one_le_cos t
    have hc' := Real.cos_le_one t
    nlinarith
  · linarith [ha.2.1]

/-- The zones of the clasps at two distinct slots of a node are disjoint. -/
theorem slotRot_claspZone_ne {d d' : Fin 3} (h : d ≠ d') {a b : ℝ × ℂ} (ha : a ∈ claspZone)
    (hb : b ∈ claspZone) : slotRot d a ≠ slotRot d' b := by
  intro heq
  have h2 : slotDir d * a.2 = slotDir d' * b.2 := congrArg Prod.snd heq
  have key : ∀ {k k' : Fin 3}, k ≠ k' → ∀ {x y : ℝ × ℂ}, x ∈ claspZone →
      y.2.im = 0 → 26 / 5 ≤ y.2.re → slotDir k * x.2 = slotDir k' * y.2 → False := by
    intro k k' hk x y hx hy1 hy2 hxy
    have hy : y.2 = ((y.2.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [hy1])
    rw [hy] at hxy
    obtain ⟨e1, e2⟩ := re_eq_of_slotDir_mul_eq hk hxy
    rcases hx with hx | ⟨hx1, hx2⟩
    · have := neg_le_re_of_mem_claspSupport hx
      linarith
    · have := e2 hx1
      linarith
  rcases hb with hb | ⟨hb1, hb2⟩
  · rcases ha with ha | ⟨ha1, ha2⟩
    · exact Set.disjoint_left.1 (disjoint_slotRot_claspSupport h) ⟨a, ha, rfl⟩ ⟨b, hb, heq.symm⟩
    · exact key (Ne.symm h) (Or.inl hb) ha1 ha2 h2.symm
  · exact key h ha hb1 hb2 h2

/-- The surgery map of the clasp maps `claspSupport`, without the two cores, into itself. -/
theorem claspSurgery_mem_claspSupport {q : ℝ × ℂ} (hq : q ∈ claspSupport)
    (hc : q ∉ claspCores) : claspSurgery q ∈ claspSupport := by
  by_contra hy
  have h1 : claspSurgery (claspSurgery q) = claspSurgery q :=
    claspSurgery_of_not_mem_claspSupport hy
  have hyc : claspSurgery q ∉ claspCores := by
    rw [mem_claspCores]
    rintro (⟨t, ht⟩ | ⟨t, ht⟩)
    · exact hy (ht ▸ stdTube_mem_claspSupport t (by simp))
    · exact hy (ht ▸ stdFlip_stdTube_mem_claspSupport t (by simp))
  have e : claspSurgery q = q := injOn_claspSurgery hyc hc h1
  rw [e] at hy
  exact hy hq

/-! ### The loop through the second disk-leaf under the surgery map -/

/-- The image under the surgery map of the clasp of the loop through the second disk-leaf, on
its way to a small meridian circle of the second core: for `b = 0` it is the image of the loop,
and for `b = 1` a parallel of the first core. -/
def claspLoopFamily (b t : ℝ) : ℝ × ℂ :=
  claspSurgery (stdFlip false (loopHomotopy b (1 / 8000) t))

theorem claspLoopFamily_zero (t : ℝ) :
    claspLoopFamily 0 t = claspSurgery (stdFlip false (leafLoop t)) := by
  rw [claspLoopFamily, loopHomotopy_zero]

theorem claspLoopFamily_one (t : ℝ) : claspLoopFamily 1 t = claspParallel (1 / 80) t :=
  claspSurgery_stdFlip_loopHomotopy_one t

theorem claspLoopFamily_periodic (b : ℝ) :
    Function.Periodic (claspLoopFamily b) (2 * Real.pi) := by
  intro t
  rw [claspLoopFamily, claspLoopFamily, loopHomotopy_periodic _ _ t]

/-- The family `claspLoopFamily` stays in the zone of the clasp. -/
theorem claspLoopFamily_mem_claspZone {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (t : ℝ) :
    claspLoopFamily b t ∈ claspZone := by
  have hc := stdFlip_loopHomotopy_notMem_claspCores (ρ := 1 / 8000) hb0 hb1 (by norm_num)
    (by norm_num) t
  by_cases hx : stdFlip false (loopHomotopy b (1 / 8000) t) ∈ claspSupport
  · exact Or.inl (claspSurgery_mem_claspSupport hx hc)
  · right
    rw [claspLoopFamily, claspSurgery_of_not_mem_claspSupport hx]
    refine ⟨?_, le_stdFlip_loopHomotopy_snd_re hb0 hb1 (by norm_num) (by norm_num) t⟩
    rw [stdFlip_false_apply]
    show (26 / 5 - (loopHomotopy b (1 / 8000) t).2 : ℂ).im = 0
    rw [Complex.sub_im, loopHomotopy_snd_im]
    norm_num

/-- The family `claspLoopFamily` is twice continuously differentiable in both variables. -/
theorem contDiff_claspLoopFamily :
    ContDiff ℝ 2 fun p : ℝ × ℝ => claspLoopFamily (Real.smoothTransition p.1) p.2 := by
  have hin : ContDiff ℝ ∞ fun p : ℝ × ℝ =>
      stdFlip false (loopHomotopy (Real.smoothTransition p.1) (1 / 8000) p.2) :=
    contDiff_stdFlip_false.comp (contDiff_loopHomotopy contDiff_smoothTransition_fst _)
  refine contDiff_iff_contDiffAt.2 fun p => ?_
  have h1 := (smoothPosAt_claspSurgery (stdFlip_loopHomotopy_notMem_claspCores
    (ρ := 1 / 8000) (Real.smoothTransition.nonneg p.1) (Real.smoothTransition.le_one p.1)
    (by norm_num) (by norm_num) p.2)).1
  have h2 := ContDiffAt.comp (g := claspSurgery) (f := fun p : ℝ × ℝ => stdFlip false
    (loopHomotopy (Real.smoothTransition p.1) (1 / 8000) p.2)) p h1 hin.contDiffAt
  have h3 : ContDiffAt ℝ 2 (claspSurgery ∘ fun p : ℝ × ℝ => stdFlip false
      (loopHomotopy (Real.smoothTransition p.1) (1 / 8000) p.2)) p :=
    h2.of_le (by norm_cast)
  exact h3

/-! ### The linking integrals -/

/-- **Surgery on the Y-tree keeps the loops unlinked.**  The images of the loop through the
second disk-leaf of the clasp under the surgery map, rotated to two distinct slots of a node,
have linking integral `0`.  Each of the two curves is moved in the zone of its clasp onto a
parallel of the first core, then onto that core; the cores at two slots of a node have linking
integral `0`. -/
theorem modelLinking_slotRot_claspSurgery_leafLoop {d d' : Fin 3} (h : d ≠ d') :
    modelLinking (fun s => slotRot d (claspSurgery (stdFlip false (leafLoop s))))
      (fun t => slotRot d' (claspSurgery (stdFlip false (leafLoop t)))) = 0 := by
  have hσ : ∀ u, 0 ≤ Real.smoothTransition u ∧ Real.smoothTransition u ≤ 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  have hrot : ∀ k : Fin 3, ContDiff ℝ 2 (slotRot k) := fun k =>
    (contDiff_slotRot k).of_le (by norm_cast)
  -- from the image curves to parallels of the cores
  have key1 := modelLinking_eq_of_family
    (g₁ := fun u s => slotRot d (claspLoopFamily (Real.smoothTransition u) s))
    (g₂ := fun u t => slotRot d' (claspLoopFamily (Real.smoothTransition u) t))
    ((hrot d).comp contDiff_claspLoopFamily) ((hrot d').comp contDiff_claspLoopFamily)
    (fun u s => congrArg (slotRot d) (claspLoopFamily_periodic _ s))
    (fun u t => congrArg (slotRot d') (claspLoopFamily_periodic _ t))
    (fun u s t => slotRot_claspZone_ne h
      (claspLoopFamily_mem_claspZone (hσ u).1 (hσ u).2 s)
      (claspLoopFamily_mem_claspZone (hσ u).1 (hσ u).2 t)) 0 1
  simp only [Real.smoothTransition.zero, Real.smoothTransition.one, claspLoopFamily_zero,
    claspLoopFamily_one] at key1
  -- from the parallels to the cores
  have hpar : ContDiff ℝ 2 fun p : ℝ × ℝ =>
      claspParallel ((1 - Real.smoothTransition p.1) / 80) p.2 :=
    (contDiff_claspParallel (c := fun p => (1 - Real.smoothTransition p.1) / 80)
      ((contDiff_const.sub contDiff_smoothTransition_fst).div_const _)).of_le (by norm_cast)
  have hn : ∀ u : ℝ, ‖(((1 - Real.smoothTransition u) / 80 : ℝ) : ℂ)‖ ≤ 2 := by
    intro u
    rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith [(hσ u).1, (hσ u).2]
  have key2 := modelLinking_eq_of_family
    (g₁ := fun u s => slotRot d (claspParallel ((1 - Real.smoothTransition u) / 80) s))
    (g₂ := fun u t => slotRot d' (claspParallel ((1 - Real.smoothTransition u) / 80) t))
    ((hrot d).comp hpar) ((hrot d').comp hpar)
    (fun u s => congrArg (slotRot d) (claspParallel_periodic _ s))
    (fun u t => congrArg (slotRot d') (claspParallel_periodic _ t))
    (fun u s t => slotRot_stdTube_ne_of_ne h _ _ (hn u) (hn u)) 0 1
  simp only [Real.smoothTransition.zero, Real.smoothTransition.one, sub_zero, sub_self,
    zero_div] at key2
  -- the change of the parameter of the cores by a half turn
  have hshift : ContDiff ℝ 2 fun p : ℝ × ℝ =>
      stdTube (p.2 + (1 - Real.smoothTransition p.1) * Real.pi, 0) :=
    (contDiff_stdTube.comp ((contDiff_snd.add ((contDiff_const.sub
      contDiff_smoothTransition_fst).mul contDiff_const)).prodMk contDiff_const)).of_le
      (by norm_cast)
  have hper : ∀ (k : Fin 3) (u s : ℝ),
      slotRot k (stdTube (s + 2 * Real.pi + (1 - Real.smoothTransition u) * Real.pi, 0)) =
        slotRot k (stdTube (s + (1 - Real.smoothTransition u) * Real.pi, 0)) := by
    intro k u s
    rw [show s + 2 * Real.pi + (1 - Real.smoothTransition u) * Real.pi =
      s + (1 - Real.smoothTransition u) * Real.pi + 2 * Real.pi by ring, stdTube_add_two_pi]
  have key3 := modelLinking_eq_of_family
    (g₁ := fun u s => slotRot d (stdTube (s + (1 - Real.smoothTransition u) * Real.pi, 0)))
    (g₂ := fun u t => slotRot d' (stdTube (t + (1 - Real.smoothTransition u) * Real.pi, 0)))
    ((hrot d).comp hshift) ((hrot d').comp hshift) (hper d) (hper d')
    (fun u s t => slotRot_stdTube_ne_of_ne h _ _ (by simp) (by simp)) 0 1
  simp only [Real.smoothTransition.zero, Real.smoothTransition.one, sub_zero, sub_self, one_mul,
    zero_mul, add_zero] at key3
  have e : ∀ k : Fin 3, (fun s : ℝ => slotRot k (claspParallel 0 s)) =
      fun s : ℝ => slotRot k (stdTube (s + Real.pi, 0)) := by
    intro k
    funext s
    rw [claspParallel, Complex.ofReal_zero]
  rw [key1, key2, e d, e d', key3]
  exact modelLinking_slotRot_stdTube h

/-! ### The three loops -/

/-- Two of the three loops through the disk-leaves of the Y-tree have linking integral `0`: the
second shrinks to a point of its own half plane, which the first does not meet. -/
theorem modelLinking_yLoop {d d' : Fin 3} (h : d ≠ d') :
    modelLinking (yLoop d) (yLoop d') = 0 := by
  refine modelLinking_eq_zero_of_shrink ((contDiff_yLoop d).of_le (by norm_cast))
    ((contDiff_yLoop d').of_le (by norm_cast)) (yLoop_periodic d) (yLoop_periodic d')
    (0, slotDir d' * ((10 : ℝ) : ℂ)) ?_
  intro a ha0 ha1 s t heq
  rw [yLoop_eq, yLoop_eq] at heq
  have h2 : slotDir d * (yLoopRadius s : ℂ) =
      slotDir d' * (((1 - a) * yLoopRadius t + a * 10 : ℝ) : ℂ) := by
    have := congrArg Prod.snd heq
    simp only [Prod.snd_add, Prod.smul_snd, Complex.real_smul] at this
    rw [this]
    push_cast
    ring
  have h3 := (re_eq_of_slotDir_mul_eq h h2).2 (Complex.ofReal_im _)
  have := le_yLoopRadius t
  nlinarith

/-- The image of the loop through the `d`-th disk-leaf of the Y-tree under a map which is the
surgery map `slotSurgery k` on the neighbourhood of the clasp at each slot `k` and the identity
elsewhere: the image, rotated to the slot `d`, of the loop through the second disk-leaf of the
clasp under the surgery map of the clasp. -/
theorem eq_slotRot_claspSurgery_of_yLoop {f : ℝ × ℂ → ℝ × ℂ}
    (hS : ∀ k, ∀ p ∈ slotRot k '' claspSupport, f p = slotSurgery k p)
    (hout : ∀ p, (∀ k, p ∉ slotRot k '' claspSupport) → f p = p) (d : Fin 3) (t : ℝ) :
    f (yLoop d t) = slotRot d (claspSurgery (stdFlip false (leafLoop t))) := by
  have e : slotSurgery d (yLoop d t) = slotRot d (claspSurgery (stdFlip false (leafLoop t))) := by
    rw [slotSurgery, yLoop, slotRotInv_slotRot]
  rw [← e]
  have hz : stdFlip false (leafLoop t) ∈ claspZone := by
    have h1 := le_stdFlip_loopHomotopy_snd_re (b := 0) (ρ := 1) le_rfl zero_le_one one_pos le_rfl t
    rw [loopHomotopy_zero] at h1
    refine Or.inr ⟨?_, h1⟩
    rw [stdFlip_false_apply]
    show (26 / 5 - (leafLoop t).2 : ℂ).im = 0
    rw [Complex.sub_im, leafLoop_snd_im]
    norm_num
  by_cases hk : ∃ k, yLoop d t ∈ slotRot k '' claspSupport
  · obtain ⟨k, hk⟩ := hk
    by_cases hkd : k = d
    · subst hkd
      exact hS k _ hk
    · obtain ⟨a, ha, hak⟩ := hk
      exact absurd hak (slotRot_claspZone_ne hkd (Or.inl ha) hz)
  · rw [hout _ fun k hk' => hk ⟨k, hk'⟩, slotSurgery_of_not_mem d fun h' => hk ⟨d, h'⟩]

end Clasper
