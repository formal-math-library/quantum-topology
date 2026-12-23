/-
The drawn bands along the link of a presentation and their places beside the drawn strands.
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Present.DrawnTube
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Extend.PushLift
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Extend.PushRadial
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Sphere.BandLayout
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Sphere.LayoutGraph
import Canon.Lemmas.Knot.LinkingNumber

/-!
# Drawn bands of a presentation

For each component of the link the drawn coupon of one slot at its base slot and the drawn arc
through its turns form a band along the component.  Page by page the points of the bands are
within `2 / 5` of the strands of the link, those of the drawn graph at least `1 / 2` away, and
the push-off within a band is the blackboard one.

## Main definitions

* `ShortProofs.SurgeryHQFT.bandCouponBox`, `bandArcBox`: the boxes of the drawn bands.
* `ShortProofs.SurgeryHQFT.linkSlots`: the slots on the link.
* `ShortProofs.SurgeryHQFT.IsApartFrom`: apart from the strands of the link, page by page.
-/

open Set Function CategoryTheory TensorCat DefectTQFT HQFT Braid Braid.ClosedBraid
open FieldTheoryResults.SurgeryHQFT
open scoped Manifold ContDiff Topology

universe w w' v' v u

noncomputable section

namespace ShortProofs.SurgeryHQFT

/-- A smooth map of space that is a box of the sphere is a box of space. -/
theorem isSpaceBox_of_spaceSphere {e : ℝ × ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hs : ContDiff ℝ ∞ e)
    (he : IsBoxEmbedding sphereBare.toCobordism fun q => spaceSphere (e q)) : IsSpaceBox e := by
  obtain ⟨U, hU, hbox, -, hi, -, ho⟩ := he
  refine ⟨U, hU, hbox, hs.contDiffOn, fun q hq q' hq' h => hi hq hq' (congrArg spaceSphere h),
    fun p hp => ?_⟩
  have h := ho p hp
  change Manifold.Orientation.PreservesAt _
    (SphereCobordism.ofOrientation SphereCobordism.orientation).toOrientation _ p at h
  rw [SphereCobordism.toOrientation_ofOrientation] at h
  exact (preserves_spaceSphere _).of_comp_left h (contMDiff_spaceSphere.mdifferentiableAt (by simp))
    (hs.contMDiff.mdifferentiableAt (by simp))

variable {n : ℕ} (w : List (Fin (n - 1) × Bool))

/-- Within less than a half of two strands on one page, a point determines the strand. -/
theorem exists_zpow_of_near {p p' : ℂ} {θ θ' : ℝ} {k k' : Fin n}
    (h : ‖p - drawnPoint w k θ‖ < 1 / 2) (h' : ‖p' - drawnPoint w k' θ'‖ < 1 / 2)
    (e : spacePoint n p θ = spacePoint n p' θ') : ∃ j : ℤ, (strandPerm w ^ j) k = k' := by
  obtain ⟨rfl, j, rfl⟩ := eq_of_spacePoint_eq (re_lt_of_near w (k := k) (by linarith)).le
    (re_lt_of_near w (k := k') (by linarith)) e
  refine ⟨j, by_contra fun hk => ?_⟩
  rw [Exact.drawnPoint_add_int_mul] at h
  have h1 := Exact.one_le_norm_drawnPoint_sub w hk θ'
  have h2 := norm_sub_le_norm_sub_add_norm_sub (drawnPoint w ((strandPerm w ^ j) k) θ') p
    (drawnPoint w k' θ')
  rw [norm_sub_rev _ p] at h2
  linarith

/-- A drawn coupon is smooth. -/
theorem contDiff_drawnCoupon (n p r : ℕ) : ContDiff ℝ ∞ (drawnCoupon n p r) := by
  rw [show drawnCoupon n p r = _ from funext (drawnCoupon_eq_cyl n p r)]
  exact contDiff_cyl ((by fun_prop : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ =>
    (n : ℝ) - p + 3 / 8 - ((r : ℝ) - 1 / 4) * q.1).prodMk (by fun_prop)) (by fun_prop)

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G} {P : Filling S φ}
  (Q : SurgeryPresentation P)

/-- The slots on the link of a presentation. -/
def linkSlots : Finset (Fin Q.slots) :=
  open Classical in
  Finset.univ.filter fun i => ∃ c, (strandPerm Q.word).SameCycle (Q.componentSlot c) i

/-- The coupon of a drawn band. -/
def bandCouponBox (c : Fin Q.components) : ℝ × ℝ × ℝ → EuclideanSpace ℝ (Fin 3) :=
  drawnCoupon Q.slots (Q.componentSlot c) 1

/-- The arc of a drawn band. -/
def bandArcBox (c : Fin Q.components) : ℝ × ℝ × ℝ → EuclideanSpace ℝ (Fin 3) :=
  drawnArc Q.word (Q.componentSlot c) (period Q c)

/-- A point is at least `d` away from all strands of the link on its page. -/
def IsApartFrom (d : ℝ) (y : EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∀ p θ, ∀ i ∈ linkSlots Q, y = spacePoint Q.slots p θ → d ≤ ‖p - drawnPoint Q.word i θ‖

/-- The slots on the link, by their components. -/
theorem mem_linkSlots {i : Fin Q.slots} :
    i ∈ linkSlots Q ↔ ∃ c, (strandPerm Q.word).SameCycle (Q.componentSlot c) i := by
  simp [linkSlots]

/-- The slots on the link are closed under the permutation of the word. -/
theorem zpow_mem_linkSlots (j : ℤ) (i : Fin Q.slots) :
    (strandPerm Q.word ^ j) i ∈ linkSlots Q ↔ i ∈ linkSlots Q := by
  simp [mem_linkSlots]

/-- The slot of an arc is not on the link. -/
theorem slot_notMem_linkSlots (a : P.graph.Arc) : Q.slot a ∉ linkSlots Q := fun h => by
  obtain ⟨c, hc⟩ := (mem_linkSlots Q).1 h
  exact not_sameCycle_slot Q c a hc

/-- Each point of a strand of the link is on the link. -/
theorem exists_link_eq {i : Fin Q.slots} (hi : i ∈ linkSlots Q) (θ : ℝ) :
    ∃ c s, Q.link c s = spacePoint Q.slots (drawnPoint Q.word i θ) θ := by
  obtain ⟨c, j, hj⟩ := (mem_linkSlots Q).1 hi
  have hper : (period Q c : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (period_pos Q c).ne'
  refine ⟨c, (θ + j * (2 * Real.pi)) / period Q c, ?_⟩
  rw [Q.link_eq]
  change spacePoint _ (drawnPoint _ _ ((period Q c : ℝ) * _)) ((period Q c : ℝ) * _) = _
  rw [mul_div_cancel₀ _ hper, Exact.drawnPoint_add_int_mul, hj, spacePoint_add_int_mul]

/-- The strands within the punctured tubes about the link are off it. -/
theorem strandTubes_subset_offLink : strandTubes Q.word (linkSlots Q) ⊆ offLink Q := by
  rintro _ ⟨p, θ, i, -, rfl, h0, h1⟩ c s e
  rw [Q.link_eq] at e
  obtain ⟨rfl, j, hj⟩ := eq_of_spacePoint_eq (re_lt_of_near Q.word (k := i) (by linarith)).le
    (by linarith [(Exact.drawnPoint_re_mem Q.word (Q.componentSlot c)
      (Function.minimalPeriod (strandPerm Q.word) (Q.componentSlot c) * s)).2]) e.symm
  rw [show Function.minimalPeriod (strandPerm Q.word) (Q.componentSlot c) * s =
    θ + ((-j : ℤ) : ℝ) * (2 * Real.pi) by push_cast; linarith,
    Exact.drawnPoint_add_int_mul] at h0 h1
  rcases eq_or_ne ((strandPerm Q.word ^ (-j)) (Q.componentSlot c)) i with hk | hk
  · rw [hk, sub_self, norm_zero] at h0
    exact lt_irrefl _ h0
  · linarith [Exact.one_le_norm_drawnPoint_sub Q.word hk θ]

/-- A point apart from the strands of the link is off it. -/
theorem IsApartFrom.mem_offLink {d : ℝ} (hd : 0 < d) {y : EuclideanSpace ℝ (Fin 3)}
    (h : IsApartFrom Q d y) : y ∈ offLink Q := fun c s e => by
  have hi : Q.componentSlot c ∈ linkSlots Q :=
    (mem_linkSlots Q).2 ⟨c, Equiv.Perm.SameCycle.refl _ _⟩
  rw [Q.link_eq] at e
  have := h _ _ _ hi e.symm
  rw [sub_self, norm_zero] at this
  linarith

/-- A point apart from the strands of the link is outside the tubes about it. -/
theorem IsApartFrom.notMem_strandTubes {y : EuclideanSpace ℝ (Fin 3)}
    (h : IsApartFrom Q (1 / 2) y) : y ∉ strandTubes Q.word (linkSlots Q) := by
  rintro ⟨p, θ, i, hi, e, -, h1⟩
  linarith [h p θ i hi e]

/-- **The drawn coupons of a presentation keep apart from the link.** -/
theorem isApartFrom_drawnCoupon (c : Fin P.graph.coupons) {q : ℝ × ℝ × ℝ} (hq : q ∈ box) :
    IsApartFrom Q (1 / 2)
      (drawnCoupon Q.slots (P.firstSlot Q.segments c) (P.graph.size c) q) := by
  intro p θ i hi e
  refine le_of_not_gt fun hlt => ?_
  have hpi := Real.pi_pos
  obtain ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩, -⟩ := hq
  have h1 : (1 : ℝ) ≤ P.graph.size c := by exact_mod_cast P.graph.size_pos c
  set first := P.firstSlot Q.segments c
  set r := P.graph.size c
  have hpr : first + r ≤ Q.slots := by
    have := (Q.slot ⟨c, r - 1, Nat.sub_lt (P.graph.size_pos c) one_pos⟩).isLt
    rw [Q.slot_eq] at this
    have := P.graph.size_pos c
    simp only at *
    omega
  have h2 : (first : ℝ) + r ≤ Q.slots := by exact_mod_cast hpr
  set φ₀ := Real.pi / 4 * (1 - 2 * q.2.1) with hφ₀
  set a := (first : ℝ) - 3 / 8 + q.1 * ((r : ℝ) - 1 / 4) with ha
  have ha1 : a ≤ (first : ℝ) + r - 5 / 8 := by rw [ha]; nlinarith
  have ha0 : (first : ℝ) - 3 / 8 ≤ a := by rw [ha]; nlinarith
  rw [drawnCoupon] at e
  obtain ⟨rfl, j, hj⟩ := eq_of_spacePoint_eq (re_lt_of_near Q.word (k := i) (by linarith)).le
    (show ((a : ℂ) - (q.2.2 / 8 : ℝ) * Complex.I).re < Q.slots by simp; linarith) e.symm
  have habs : |φ₀| ≤ Real.pi / 2 := abs_le.2 ⟨by rw [hφ₀]; nlinarith, by rw [hφ₀]; nlinarith⟩
  rw [hj, Exact.drawnPoint_add_int_mul, Exact.drawnPoint_of_abs_le Q.word _ habs] at hlt
  have hre := (Complex.abs_re_le_norm _).trans_lt hlt
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, Complex.natCast_re] at hre
  obtain ⟨hl, hr⟩ := abs_lt.1 hre
  set k₀ := (strandPerm Q.word ^ j) i
  have hlo : first ≤ k₀.val := by
    have : (first : ℝ) < k₀.val + 1 := by linarith
    exact Nat.lt_succ_iff.1 (by exact_mod_cast this)
  have hhi : k₀.val < first + r := by
    have : (k₀.val : ℝ) < first + r := by linarith
    exact_mod_cast this
  refine slot_notMem_linkSlots Q ⟨c, k₀.val - first, by omega⟩ ?_
  rw [show Q.slot ⟨c, k₀.val - first, _⟩ = k₀ from Fin.ext (by rw [Q.slot_eq]; simp only; omega)]
  exact (zpow_mem_linkSlots Q j i).2 hi

/-- The thickening of a drawn arc is narrow. -/
theorem norm_drawnArc_offset {q : ℝ × ℝ × ℝ} (hq : q ∈ box) :
    ‖(((q.1 - 1 / 2) / 4 : ℝ) : ℂ) - (q.2.2 / 8 : ℝ) * Complex.I‖ < 2 / 5 := by
  obtain ⟨⟨hx0, hx1⟩, -, hz0, hz1⟩ := hq
  rw [Complex.norm_def, Real.sqrt_lt' (by norm_num), Complex.normSq_apply]
  simp
  nlinarith

/-- **The drawn arcs of a presentation keep apart from the link.** -/
theorem isApartFrom_drawnArc (a : P.graph.Arc) {q : ℝ × ℝ × ℝ} (hq : q ∈ box) :
    IsApartFrom Q (1 / 2) (drawnArc Q.word (Q.slot a) (Q.turns a) q) := by
  intro p θ i hi e
  refine le_of_not_gt fun hlt => ?_
  obtain ⟨j, hj⟩ := exists_zpow_of_near Q.word hlt (k' := Q.slot a)
    (p' := drawnPoint Q.word (Q.slot a) (drawnAngle (Q.turns a) (1 - q.2.1)) +
      (((q.1 - 1 / 2) / 4 : ℝ) : ℂ) - (q.2.2 / 8 : ℝ) * Complex.I)
    (θ' := drawnAngle (Q.turns a) (1 - q.2.1))
    (by rw [add_sub_assoc, add_sub_cancel_left]; linarith [norm_drawnArc_offset hq]) e.symm
  exact slot_notMem_linkSlots Q a (hj ▸ (zpow_mem_linkSlots Q j i).2 hi)

/-- The points of a drawn band are near the strands of its component. -/
theorem exists_near_of_mem_band {c : Fin Q.components} {y : EuclideanSpace ℝ (Fin 3)}
    (hy : y ∈ bandCouponBox Q c '' box ∪ bandArcBox Q c '' box) :
    ∃ p θ, y = spacePoint Q.slots p θ ∧
      ‖p - drawnPoint Q.word (Q.componentSlot c) θ‖ < 2 / 5 := by
  have hpi := Real.pi_pos
  rcases hy with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
  · obtain ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩, hz0, hz1⟩ := hq
    refine ⟨_, _, rfl, ?_⟩
    rw [Exact.drawnPoint_of_abs_le Q.word _ (abs_le.2 ⟨by nlinarith, by nlinarith⟩),
      Complex.norm_def, Real.sqrt_lt' (by norm_num), Complex.normSq_apply]
    simp
    nlinarith
  · exact ⟨_, _, rfl, by rw [add_sub_assoc, add_sub_cancel_left]; exact norm_drawnArc_offset hq⟩

/-- A point apart from the link by `2 / 5` is on no band. -/
theorem IsApartFrom.notMem_band {d : ℝ} (hd : 2 / 5 ≤ d) {y : EuclideanSpace ℝ (Fin 3)}
    (h : IsApartFrom Q d y) (c : Fin Q.components) :
    y ∉ bandCouponBox Q c '' box ∪ bandArcBox Q c '' box := fun hy => by
  obtain ⟨p, θ, e, hp⟩ := exists_near_of_mem_band Q hy
  linarith [h p θ _ ((mem_linkSlots Q).2 ⟨c, Equiv.Perm.SameCycle.refl _ _⟩) e]

/-- The bands of different components are disjoint. -/
theorem disjoint_bands {c c' : Fin Q.components} (hc : c ≠ c') :
    Disjoint (bandCouponBox Q c '' box ∪ bandArcBox Q c '' box)
      (bandCouponBox Q c' '' box ∪ bandArcBox Q c' '' box) := by
  refine disjoint_left.2 fun y hy hy' => hc ?_
  obtain ⟨p, θ, rfl, hp⟩ := exists_near_of_mem_band Q hy
  obtain ⟨p', θ', e, hp'⟩ := exists_near_of_mem_band Q hy'
  obtain ⟨j, hj⟩ := exists_zpow_of_near Q.word (k := Q.componentSlot c) (k' := Q.componentSlot c')
    (hp.trans (by norm_num)) (hp'.trans (by norm_num)) e
  exact Q.componentSlot_unique c c' ⟨j, hj⟩

/-- The coupon of a band is a box of space. -/
theorem isSpaceBox_bandCouponBox (c : Fin Q.components) : IsSpaceBox (bandCouponBox Q c) :=
  isSpaceBox_of_spaceSphere (contDiff_drawnCoupon _ _ _)
    (isBoxEmbedding_drawnCoupon Nat.one_pos (Q.componentSlot c).isLt)

/-- The arc of a band is a box of space. -/
theorem isSpaceBox_bandArcBox (c : Fin Q.components) : IsSpaceBox (bandArcBox Q c) :=
  isSpaceBox_of_spaceSphere (Exact.contDiff_drawnArc _ _ _)
    (isBoxEmbedding_drawnArc Q.word _ (period_pos Q c) fun _ h h' =>
      pow_ne_of_lt_period Q c h h')

/-- The coupon of a band in the layout with bands. -/
theorem bandLayout_coupon (c : Fin Q.components) :
    drawnCoupon Q.slots ((bandLayout Q).first (bandArc Q (.inr c)).1)
      ((bandLayout Q).size (bandArc Q (.inr c)).1) = bandCouponBox Q c := by
  show drawnCoupon Q.slots (bandFirst Q _) (bandSize Q _) = _
  simp only [bandArc, bandFirst, bandSize, Fin.append_right]
  rfl

/-- The arc of a band in the layout with bands. -/
theorem bandLayout_arc (c : Fin Q.components) :
    drawnArc Q.word ((bandLayout Q).slot (bandArc Q (.inr c)))
      ((bandLayout Q).turns (bandArc Q (.inr c))) = bandArcBox Q c := by
  rw [bandLayout_slot, bandLayout_turns]
  rfl

/-- The place of the arc of a band on its coupon. -/
theorem bandLayout_portPlace (c : Fin Q.components) (s : ℝ) :
    portPlace ((bandLayout Q).size (bandArc Q (.inr c)).1) (bandArc Q (.inr c)).2 s =
      portPlace 1 0 s := by
  show portPlace (bandSize Q _) _ s = _
  simp [bandArc, bandSize]

/-- The arc of a band starts at its coupon. -/
theorem bandArcBox_start (c : Fin Q.components) :
    ∃ δ > 0, ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ Icc (-1 : ℝ) 1, ∀ t : ℝ, |t| < δ →
      bandArcBox Q c (s, 1 + t, z) = bandCouponBox Q c (portPlace 1 0 s, 3 * t, z) :=
  ⟨1 / 12, by norm_num, fun s _ z _ t ht => by
    refine (congrFun (bandLayout_arc Q c).symm _).trans
      ((drawnArc_start (bandLayout Q) (bandArc Q (.inr c)) s z ht).trans ?_)
    rw [bandLayout_coupon, bandLayout_portPlace]⟩

/-- The arc of a band ends at its coupon. -/
theorem bandArcBox_end (c : Fin Q.components) :
    ∃ δ > 0, ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ Icc (-1 : ℝ) 1, ∀ t : ℝ, |t| < δ →
      bandArcBox Q c (s, t, z) = bandCouponBox Q c (portPlace 1 0 s, 1 + 3 * t, z) :=
  ⟨1 / 12, by norm_num, fun s _ z _ t ht => by
    have hnext : (bandLayout Q).next (bandArc Q (.inr c)) = bandArc Q (.inr c) :=
      bandLayout_next Q (.inr c)
    refine (congrFun (bandLayout_arc Q c).symm _).trans
      ((drawnArc_end (bandLayout Q) (bandArc Q (.inr c)) s z ht).trans ?_)
    rw [hnext, bandLayout_coupon, bandLayout_portPlace]⟩

/-- The arc and the coupon of a band meet only at the ends of the arc. -/
theorem bandArcBox_coupon (c : Fin Q.components) {p q : ℝ × ℝ × ℝ} (hp : p ∈ box) (hq : q ∈ box)
    (e : bandArcBox Q c p = bandCouponBox Q c q) : p.2.1 = 1 ∨ p.2.1 = 0 := by
  rw [← bandLayout_arc, ← bandLayout_coupon] at e
  exact (drawnArc_coupon _ hp hq e).imp And.left And.left

/-- The middle line of the coupon of a band, on the link. -/
theorem bandCouponBox_middle (c : Fin Q.components) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    bandCouponBox Q c (1 / 2, τ, 0) =
      Q.link c (Real.pi / 4 * (1 - 2 * τ) / period Q c) := by
  have hpi := Real.pi_pos
  have hper : (period Q c : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (period_pos Q c).ne'
  rw [Q.link_eq]
  change _ = spacePoint _ (drawnPoint _ _ ((period Q c : ℝ) * _)) ((period Q c : ℝ) * _)
  rw [mul_div_cancel₀ _ hper, Exact.drawnPoint_of_abs_le Q.word _
    (abs_le.2 ⟨by nlinarith [hτ.2], by nlinarith [hτ.1]⟩)]
  simp [bandCouponBox, drawnCoupon]
  norm_num

/-- The middle line of the arc of a band, on the link. -/
theorem bandArcBox_middle (c : Fin Q.components) (τ : ℝ) :
    bandArcBox Q c (1 / 2, τ, 0) =
      Q.link c (drawnAngle (period Q c) (1 - τ) / period Q c) := by
  have hper : (period Q c : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (period_pos Q c).ne'
  rw [Q.link_eq]
  change _ = spacePoint _ (drawnPoint _ _ ((period Q c : ℝ) * _)) ((period Q c : ℝ) * _)
  rw [mul_div_cancel₀ _ hper]
  simp [bandArcBox, drawnArc]

/-- **The link lies along the middle lines of the bands.** -/
theorem exists_band_eq_link (c : Fin Q.components) (s : ℝ) :
    ∃ τ ∈ Icc (0 : ℝ) 1, Q.link c s = bandCouponBox Q c (1 / 2, τ, 0) ∨
      Q.link c s = bandArcBox Q c (1 / 2, τ, 0) := by
  have hpi := Real.pi_pos
  set per := period Q c
  have hper : (1 : ℝ) ≤ per := by exact_mod_cast period_pos Q c
  set L : ℝ := per * (2 * Real.pi)
  have hL : 0 < L := by positivity
  set ψ : ℝ := (per : ℝ) * s
  set θ := ψ - ⌊(ψ + Real.pi / 4) / L⌋ * L
  have hθ : θ ∈ Ico (-(Real.pi / 4)) (L - Real.pi / 4) := by
    have h1 := Int.floor_le ((ψ + Real.pi / 4) / L)
    have h2 := Int.lt_floor_add_one ((ψ + Real.pi / 4) / L)
    rw [le_div_iff₀ hL] at h1
    rw [div_lt_iff₀ hL] at h2
    constructor <;> simp only [θ] <;> nlinarith
  have hs : Q.link c s = Q.link c (θ / per) := by
    rw [show θ / per = s + ((-⌊(ψ + Real.pi / 4) / L⌋ : ℤ) : ℝ) * (2 * Real.pi) by
      simp only [θ, ψ, L]; push_cast; field_simp; ring]
    exact ((Q.link.periodic c).int_mul _ s).symm
  rcases le_or_gt θ (Real.pi / 4) with h | h
  · refine ⟨(1 - θ / (Real.pi / 4)) / 2, ⟨?_, ?_⟩, Or.inl ?_⟩
    · have : θ / (Real.pi / 4) ≤ 1 := (div_le_one (by positivity)).2 h
      linarith
    · have : -1 ≤ θ / (Real.pi / 4) := (le_div_iff₀ (by positivity)).2 (by linarith [hθ.1])
      linarith
    · rw [bandCouponBox_middle Q c, hs]
      · congr 1
        show θ / per = _
        congr 1
        field_simp
        ring
      · constructor
        · have : θ / (Real.pi / 4) ≤ 1 := (div_le_one (by positivity)).2 h
          linarith
        · have : -1 ≤ θ / (Real.pi / 4) := (le_div_iff₀ (by positivity)).2 (by linarith [hθ.1])
          linarith
  · have hend : drawnAngle per 1 = L - Real.pi / 4 := by
      rw [(Exact.drawnAngle_near_ends per).2 1 (by norm_num)]
      ring
    obtain ⟨u, hu, hue⟩ := intermediate_value_Icc (zero_le_one (α := ℝ))
      (Exact.contDiff_drawnAngle per).continuous.continuousOn
      (show θ ∈ Icc (drawnAngle per 0) (drawnAngle per 1) by
        rw [hend, (Exact.drawnAngle_near_ends per).1 0 (by norm_num)]
        exact ⟨by linarith, hθ.2.le⟩)
    exact ⟨1 - u, ⟨by linarith [hu.2], by linarith [hu.1]⟩,
      Or.inr (by rw [bandArcBox_middle, sub_sub_cancel, hue, hs])⟩

/-- The arc of a band runs against the component. -/
theorem exists_deriv_link (c : Fin Q.components) :
    ∃ t : ℝ, ∃ τ ∈ Ioo (0 : ℝ) 1, Q.link c t = bandArcBox Q c (1 / 2, τ, 0) ∧
      ∃ l : ℝ, 0 < l ∧
        deriv (Q.link c) t = -l • deriv (fun u => bandArcBox Q c (1 / 2, u, 0)) τ := by
  have hper : (0 : ℝ) < period Q c := Nat.cast_pos.2 (period_pos Q c)
  set g : ℝ → ℝ := fun u => drawnAngle (period Q c) (1 - u) / period Q c
  set a := deriv (drawnAngle (period Q c)) (1 - 1 / 2) with hadef
  have ha : 0 < a := Exact.deriv_drawnAngle_pos (period_pos Q c) _
  have hg : HasDerivAt g (-a / period Q c) (1 / 2) := by
    simpa [g, a, mul_neg] using
      ((((Exact.contDiff_drawnAngle (period Q c)).differentiable (by simp) _).hasDerivAt.comp
        (1 / 2 : ℝ) ((hasDerivAt_id (1 / 2 : ℝ)).const_sub 1)).div_const (period Q c : ℝ))
  refine ⟨g (1 / 2), 1 / 2, by norm_num, (bandArcBox_middle Q c _).symm, period Q c / a,
    div_pos hper ha, ?_⟩
  have hl : HasDerivAt (Q.link c) (deriv (Q.link c) (g (1 / 2))) (g (1 / 2)) :=
    ((Q.link.contDiff c).differentiable (by simp) _).hasDerivAt
  rw [show (fun u => bandArcBox Q c (1 / 2, u, 0)) = Q.link c ∘ g from
    funext fun u => bandArcBox_middle Q c u, (hl.scomp (1 / 2 : ℝ) hg).deriv, smul_smul]
  rw [show -(period Q c / a) * (-a / period Q c : ℝ) = 1 by field_simp, one_smul]

/-- **The framing of a band.**  The push-off within a band has the linking number of the
framing. -/
theorem exists_band_framing (c : Fin Q.components) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      ∃ K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2, (∀ t, K 0 t = Q.link c t) ∧
        (∀ t, ∃ τ ∈ Icc (0 : ℝ) 1,
          (K 0 t = bandCouponBox Q c (1 / 2, τ, 0) ∧ K 1 t = bandCouponBox Q c (1 / 2, τ, ε)) ∨
            (K 0 t = bandArcBox Q c (1 / 2, τ, 0) ∧ K 1 t = bandArcBox Q c (1 / 2, τ, ε))) ∧
        (Q.tube.corePair c).sphereLinkingNumber 0 1 = K.linkingNumber 0 1 := by
  obtain ⟨ε₁, hε₁, hlk⟩ :=
    exists_linkingIntegral_drawn_pushoff Q.componentSlot_unique Q.link_eq c
  refine ⟨min (8 * ε₁) 1, lt_min (by linarith) one_pos, fun ε hε hle => ?_⟩
  have hε1 : ε ≤ 1 := hle.trans (min_le_right _ _)
  set e₂ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1
  have hup : ∀ (p : ℂ) (θ : ℝ), spacePoint Q.slots (p - (ε / 8 : ℝ) * Complex.I) θ =
      spacePoint Q.slots p θ + (ε / 8) • e₂ := fun p θ => by
    ext i
    fin_cases i <;> simp [spacePoint, pagePos, cyl, e₂]
    ring
  have hne : ∀ s t, Q.link c s ≠ Q.link c t + (ε / 8) • e₂ := fun s t e => by
    rw [Q.link_eq, Q.link_eq] at e
    set θ := (Function.minimalPeriod (strandPerm Q.word) (Q.componentSlot c) : ℝ) * t
    rw [← hup] at e
    obtain ⟨e', j, hj⟩ := eq_of_spacePoint_eq
      (by linarith [(Exact.drawnPoint_re_mem Q.word (Q.componentSlot c)
        (Function.minimalPeriod (strandPerm Q.word) (Q.componentSlot c) * s)).2])
      (by simp; linarith [(Exact.drawnPoint_re_mem Q.word (Q.componentSlot c) θ).2]) e
    rw [hj, Exact.drawnPoint_add_int_mul] at e'
    refine add_ne_drawnPoint Q.word (o := -((ε / 8 : ℝ) * Complex.I)) ?_ ?_ (Q.componentSlot c)
      _ θ (by rw [← sub_eq_add_neg]; exact e'.symm)
    · simp [hε.ne']
    · simp [abs_of_pos hε]
      linarith
  let γ : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 3) :=
    ![Q.link c, fun t => Q.link c t + (ε / 8) • e₂]
  let K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2 := Knot.Link.ofContDiff γ
    (fun i => by
      fin_cases i
      exacts [Q.link.contDiff c, (Q.link.contDiff c).add contDiff_const])
    (fun i t => by
      fin_cases i
      · exact Q.link.periodic c t
      · exact congrArg (· + (ε / 8) • e₂) (Q.link.periodic c t))
    (fun i t => by
      fin_cases i
      · exact Q.link.deriv_ne_zero c t
      · show deriv (fun t => Q.link c t + (ε / 8) • e₂) t ≠ 0
        rw [deriv_add_const]
        exact Q.link.deriv_ne_zero c t)
    (fun i j s t e => by
      fin_cases i <;> fin_cases j
      · exact ⟨rfl, (Q.link.injective e).2⟩
      · exact absurd e (hne s t)
      · exact absurd e.symm (hne t s)
      · exact ⟨rfl, (Q.link.injective (add_right_cancel e)).2⟩)
  refine ⟨K, fun t => rfl, fun t => ?_, ?_⟩
  · obtain ⟨τ, hτ, h | h⟩ := exists_band_eq_link Q c t
    · refine ⟨τ, hτ, Or.inl ⟨h, ?_⟩⟩
      show Q.link c t + _ = _
      rw [h]
      simp only [bandCouponBox, drawnCoupon, zero_div, Complex.ofReal_zero, zero_mul, sub_zero]
      exact (hup _ _).symm
    · refine ⟨τ, hτ, Or.inr ⟨h, ?_⟩⟩
      show Q.link c t + _ = _
      rw [h]
      simp only [bandArcBox, drawnArc, zero_div, Complex.ofReal_zero, zero_mul, sub_zero]
      exact (hup _ _).symm
  · rw [Q.framing_eq c]
    refine (K.linkingNumber_eq_of_linkingIntegral_eq zero_ne_one ?_).symm
    exact hlk (ε / 8) (by linarith) (by linarith [hle.trans (min_le_left _ _)])

end ShortProofs.SurgeryHQFT

end
