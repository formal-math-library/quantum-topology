import Canon.Knot.StateSurface.Proofs.CodeBridge
import Canon.Knot.StateSurface
import Canon.Lemmas.SkeinStructure.StateSurface.UpperRegion
import Canon.Other.Proofs.Lemmas.Knot.StateSurface.FaceLabel
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Convex.Topology

/-!
# State surfaces in coordinates fitted to a code

An all-`A` state surface comes with boxes about the crossings in which the overcrossing arc lies
over the first axis.  Turned by a half turn where necessary, the open quadrants of a box carry
the labels of the faces at the slots between them, so the boxes can be numbered by the crossings
of the code and used in place of the frames of its visits.

## Main definitions

* `SkeinStructure.StateSurface.Drawing`: boxes and discs of a state surface, fitted to a code.

## Main results

* `SkeinStructure.StateSurface.exists_drawing_of_boxes`: given boxes, cans and bands make a
  drawing with those boxes up to half turns.
* `SkeinStructure.StateSurface.nonempty_drawing`: every state surface has a drawing.
-/

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff
open Canon (planeHeightHomeomorph groundPoint)
open Canon.LinkDiagram.Visits (quarterSlot)

namespace SkeinStructure.StateSurface

/-- The square of the model box. -/
abbrev square : Set (ℝ × ℝ) := Diagram.PlaneDiagram.square

/-- The inside of the square of the model box. -/
abbrev openSquare : Set (ℝ × ℝ) := Ioo (-1) 1 ×ˢ Ioo (-1) 1

/-- The point with band coordinates `(s, u)`: it lies over the segment from `(s, 0)` to
`(0, -s)`. -/
def bandBase (s u : ℝ) : ℝ × ℝ := ((1 - u) * s, -(u * s))

variable {n : ℕ}

/-- The boxes and discs of a state surface `F` of the link `L`, numbered by the crossings of a
code drawn on `L`, with the open quadrants of each box labelled as the slots of the code are. -/
structure Drawing (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (F : Set (EuclideanSpace ℝ (Fin 3))) {C : Canon.LinkDiagram}
    (V : C.Visits L.toPeriodOne) where
  /-- The box about a crossing, from the model square to the plane. -/
  box : Fin C.numCrossings → ℝ × ℝ → ℝ × ℝ
  /-- The height of the arc over the first axis of a box. -/
  hi : Fin C.numCrossings → ℝ → ℝ
  /-- The height of the arc over the second axis of a box. -/
  lo : Fin C.numCrossings → ℝ → ℝ
  continuous_box : ∀ c, Continuous (box c)
  injOn_box : ∀ c, InjOn (box c) square
  isOpen_image_box : ∀ c, IsOpen (box c '' openSquare)
  box_zero : ∀ c, box c (0, 0) = L.toPeriodOne.shadow (V.comp (c, true)) (V.time (c, true))
  continuous_hi : ∀ c, Continuous (hi c)
  continuous_lo : ∀ c, Continuous (lo c)
  hi_end : ∀ c s, (s = -1 ∨ s = 1) → hi c s = 0
  lo_end : ∀ c s, (s = -1 ∨ s = 1) → lo c s = 0
  hi_pos : ∀ c, ∀ s ∈ Ioo (-1 : ℝ) 1, 0 < hi c s
  lo_neg : ∀ c, ∀ s ∈ Ioo (-1 : ℝ) 1, lo c s < 0
  mem_carrier_iff : ∀ c, ∀ u ∈ square, ∀ z, planeHeightHomeomorph (box c u, z) ∈ L.carrier ↔
    u.2 = 0 ∧ z = hi c u.1 ∨ u.1 = 0 ∧ z = lo c u.2
  height_eq_zero : ∀ p ∈ L.carrier, (∀ c, groundPoint p ∉ box c '' square) → p 2 = 0
  disjoint_box : Pairwise fun c d => Disjoint (box c '' square) (box d '' square)
  axis_direction : ∀ c, (∀ᶠ t in 𝓝[>] V.time (c, true), ∀ u ∈ square,
      box c u = L.toPeriodOne.shadow (V.comp (c, true)) t → 0 < C.realSign c * u.1) ∧
    ∀ᶠ t in 𝓝[>] V.time (c, false), ∀ u ∈ square,
      box c u = L.toPeriodOne.shadow (V.comp (c, false)) t → 0 < u.2
  quarter : ∀ {G : Type} (R : Fin C.numCrossings × Fin 4 → G) (φ : ℝ × ℝ → G),
    V.IsFaceLabel R φ → ∀ c, ∀ u ∈ openSquare, u.1 ≠ 0 → u.2 ≠ 0 →
      φ (box c u) = R (c, quarterSlot (decide (0 < u.1)) (decide (0 < u.2)))
  /-- The number of the discs. -/
  numDiscs : ℕ
  /-- A disc. -/
  disc : Fin numDiscs → Metric.closedBall (0 : ℂ) 1 → EuclideanSpace ℝ (Fin 3)
  isEmbedding_disc : ∀ j, IsEmbedding (disc j)
  disjoint_disc : Pairwise fun j k => Disjoint (range (disc j)) (range (disc k))
  finBox : ∀ c, ∃ ψ : ℝ × ℝ → EuclideanSpace ℝ (Fin 2),
    (∀ u, box c u = Diagram.coordPairL (ψ u)) ∧ IsFinBox ψ (hi c) (lo c)
  flat_disc : ∀ j, ∃ e : ℂ × ℝ → EuclideanSpace ℝ (Fin 3), IsOpenEmbedding e ∧
    ∀ z : Metric.closedBall (0 : ℂ) 1, e ((z : ℂ), 0) = disc j z
  disc_height : ∀ j z, disc j z 2 ≤ 0 ∧ (disc j z 2 = 0 ↔ ‖(z : ℂ)‖ = 1)
  rims : (⋃ j, disc j '' {z | ‖(z : ℂ)‖ = 1}) = (fun q => planeHeightHomeomorph (q, (0 : ℝ))) ''
    ((groundPoint '' L.carrier \ ⋃ c, box c '' square) ∪
      ⋃ c, box c '' Diagram.PlaneDiagram.cornerSegments)
  disc_inter_band : ∀ j c, ∀ s ∈ Icc (-1 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1,
    planeHeightHomeomorph (box c (bandBase s u), (1 - u) * hi c s + u * lo c (-s)) ∈
      range (disc j) → s = -1 ∨ s = 1
  surface_eq : F = (⋃ j, range (disc j)) ∪ ⋃ c, (fun w : ℝ × ℝ => planeHeightHomeomorph
    (box c (bandBase w.1 w.2), (1 - w.2) * hi c w.1 + w.2 * lo c (-w.1))) ''
      (Icc (-1) 1 ×ˢ Icc 0 1)

variable {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {F : Set (EuclideanSpace ℝ (Fin 3))} {D : Diagram.PlaneDiagram n} {C : Canon.LinkDiagram}

/-- The pair of coordinates of a point of the plane is that of the point below its lift. -/
theorem planeHeightHomeomorph_coordPairL (q : EuclideanSpace ℝ (Fin 2)) (z : ℝ) :
    planeHeightHomeomorph (Diagram.coordPairL q, z) = Diagram.PlaneDiagram.lift q z := rfl

/-- The coordinates of the vertical projection of a point are its ground point. -/
theorem coordPairL_vertProj (p : EuclideanSpace ℝ (Fin 3)) :
    Diagram.coordPairL (Diagram.vertProj p) = groundPoint p := by
  simp [Diagram.vertProj, groundPoint]

/-- In coordinates the curves of a projection of `L` cover the ground points of `L`. -/
theorem image_coordPairL_range (h : D.IsProjectionOf L) :
    Diagram.coordPairL '' (⋃ i, range (D i)) = groundPoint '' L.carrier := by
  ext q
  simp only [mem_image, mem_iUnion, mem_range, Knot.Link.carrier]
  constructor
  · rintro ⟨_, ⟨i, t, rfl⟩, rfl⟩
    exact ⟨L i t, ⟨i, t, rfl⟩, by rw [h.1, coordPairL_vertProj]⟩
  · rintro ⟨_, ⟨i, t, rfl⟩, rfl⟩
    exact ⟨D i t, ⟨i, t, rfl⟩, by rw [h.1, coordPairL_vertProj]⟩

/-- A function that vanishes at `0` with positive derivative there is positive just after `0`. -/
theorem eventually_pos_of_hasDerivAt {g : ℝ → ℝ} {d : ℝ} (hg : HasDerivAt g d 0) (h0 : g 0 = 0)
    (hd : 0 < d) : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < g t := by
  have h := hg.tendsto_slope_zero_right
  filter_upwards [h.eventually (eventually_gt_nhds hd), self_mem_nhdsWithin] with t ht (htp : 0 < t)
  rw [zero_add, h0, sub_zero, smul_eq_mul] at ht
  exact (mul_pos_iff_of_pos_left (inv_pos.2 htp)).1 ht

section HalfTurn

variable {V : C.Visits L.toPeriodOne} {c : Fin C.numCrossings} {q : ℝ × ℝ → ℝ × ℝ}
  {a b : ℝ → ℝ}

/-- In a box about the crossing `c` each visit runs along its axis, the upper one along the
first, and the velocities have the coordinates `(α, 0)` and `(0, β)` with `0 < sign c * α * β`. -/
theorem exists_axis_coords (hq : ContDiff ℝ ∞ q) (hq0 : q (0, 0) =
      L.toPeriodOne.shadow (V.comp (c, true)) (V.time (c, true)))
    (hdet : 0 < Canon.Link.planeCross (fderiv ℝ q 0 (1, 0)) (fderiv ℝ q 0 (0, 1)))
    (hab : ∀ s ∈ Ioo (-1 : ℝ) 1, 0 < a s ∧ b s < 0)
    (harc : ∀ u ∈ square, ∀ z, planeHeightHomeomorph (q u, z) ∈ L.carrier ↔
      u.2 = 0 ∧ z = a u.1 ∨ u.1 = 0 ∧ z = b u.2) :
    ∃ (G : ℝ × ℝ → ℝ × ℝ) (J : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ) (α β : ℝ),
      (∀ w, J w = fderiv ℝ q 0 w) ∧ HasFDerivAt G (J.symm : ℝ × ℝ →L[ℝ] ℝ × ℝ) (q 0) ∧
      G (q 0) = 0 ∧ (∀ᶠ y in 𝓝 (q 0), q (G y) = y) ∧
      fderiv ℝ q 0 (α, 0) = deriv (L.toPeriodOne.shadow (V.comp (c, true))) (V.time (c, true)) ∧
      fderiv ℝ q 0 (0, β) = deriv (L.toPeriodOne.shadow (V.comp (c, false))) (V.time (c, false)) ∧
      0 < C.realSign c * α * β := by
  set j := fderiv ℝ q 0
  have hj : ∀ w : ℝ × ℝ, j w = w.1 • j (1, 0) + w.2 • j (0, 1) := fun w => by
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    ext <;> simp
  have hinj : Function.Injective j := by
    refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
    rw [hj] at hw
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hw
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      Prod.fst_zero, Prod.snd_zero] at h1 h2
    unfold Canon.Link.planeCross at hdet
    refine Prod.ext (show w.1 = 0 from
      mul_right_cancel₀ hdet.ne' (by linear_combination (j (0, 1)).2 * h1 - (j (0, 1)).1 * h2))
      (show w.2 = 0 from mul_right_cancel₀ hdet.ne'
        (by linear_combination (j (1, 0)).1 * h2 - (j (1, 0)).2 * h1))
  let J : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ :=
    (LinearEquiv.ofInjectiveEndo (j : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) hinj).toContinuousLinearEquiv
  have hJ : (J : ℝ × ℝ →L[ℝ] ℝ × ℝ) = j := ContinuousLinearMap.ext fun w => rfl
  have hstrict : HasStrictFDerivAt q (J : ℝ × ℝ →L[ℝ] ℝ × ℝ) 0 :=
    hJ ▸ hq.contDiffAt.hasStrictFDerivAt (by simp)
  set G := hstrict.localInverse q J 0
  have hG : HasFDerivAt G (J.symm : ℝ × ℝ →L[ℝ] ℝ × ℝ) (q 0) :=
    hstrict.to_localInverse.hasFDerivAt
  have hG0 : G (q 0) = 0 := hstrict.localInverse_apply_image
  have hqG : ∀ᶠ y in 𝓝 (q 0), q (G y) = y := hstrict.eventually_right_inverse
  have hsq : ∀ᶠ y in 𝓝 (q 0), G y ∈ openSquare := by
    refine hG.continuousAt.eventually ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds ?_)
    rw [hG0]
    norm_num
  let γ : Bool → ℝ → ℝ × ℝ := fun e => L.toPeriodOne.shadow (V.comp (c, e))
  have hγ : ∀ e, γ e (V.time (c, e)) = q 0 := fun e => by
    cases e
    exacts [(V.meets c).symm.trans hq0.symm, hq0.symm]
  have hcar : ∀ i t, L.toPeriodOne.curve i t ∈ L.carrier := fun i t => by
    rw [← Knot.Link.image_toPeriodOne]
    exact mem_iUnion.2 ⟨i, t, rfl⟩
  have hpt : ∀ i t, planeHeightHomeomorph (L.toPeriodOne.shadow i t, L.toPeriodOne.curve i t 2) =
      L.toPeriodOne.curve i t := fun i t =>
    planeHeightHomeomorph.apply_symm_apply _
  -- at the crossing the upper visit has the height of the first arc
  have hsq0 : ((0 : ℝ × ℝ)) ∈ square := ⟨⟨by simp, by simp⟩, by simp, by simp⟩
  have hcases : ∀ e, L.toPeriodOne.curve (V.comp (c, e)) (V.time (c, e)) 2 = a 0 ∨
      L.toPeriodOne.curve (V.comp (c, e)) (V.time (c, e)) 2 = b 0 := fun e => by
    have h := hcar (V.comp (c, e)) (V.time (c, e))
    rw [← hpt, show L.toPeriodOne.shadow (V.comp (c, e)) (V.time (c, e)) = q 0 from hγ e] at h
    rcases (harc 0 hsq0 _).1 h with ⟨-, h⟩ | ⟨-, h⟩
    exacts [Or.inl h, Or.inr h]
  obtain ⟨ha0, hb0⟩ := hab 0 (by norm_num)
  have hhigh := V.higher c
  have htop : L.toPeriodOne.curve (V.comp (c, true)) (V.time (c, true)) 2 = a 0 ∧
      L.toPeriodOne.curve (V.comp (c, false)) (V.time (c, false)) 2 = b 0 := by
    rcases hcases true with h | h <;> rcases hcases false with h' | h'
    · exact absurd (h.trans h'.symm) hhigh.ne'
    · exact ⟨h, h'⟩
    · linarith
    · exact absurd (h.trans h'.symm) hhigh.ne'
  -- so near the crossing each visit stays over its axis
  have haxis : ∀ e, ∀ᶠ t in 𝓝 (V.time (c, e)),
      (if e then (G (γ e t)).2 else (G (γ e t)).1) = 0 := fun e => by
    have hc : Continuous (γ e) := (L.toPeriodOne.contDiff_shadow _).continuous
    have hz : ∀ᶠ t in 𝓝 (V.time (c, e)),
        if e then 0 < L.toPeriodOne.curve (V.comp (c, e)) t 2
        else L.toPeriodOne.curve (V.comp (c, e)) t 2 < 0 := by
      have hh : Continuous fun t => L.toPeriodOne.curve (V.comp (c, e)) t 2 := by
        have := (L.toPeriodOne.smooth (V.comp (c, e))).continuous
        fun_prop
      cases e
      · simpa using hh.continuousAt.eventually (eventually_lt_nhds (htop.2.le.trans_lt hb0))
      · simpa using hh.continuousAt.eventually (eventually_gt_nhds (ha0.trans_le htop.1.ge))
    have h1 := (hc.tendsto (V.time (c, e))).eventually (hγ e ▸ hqG)
    have h2 := (hc.tendsto (V.time (c, e))).eventually (hγ e ▸ hsq)
    filter_upwards [hz, h1, h2] with t htz htq htu
    have h := hcar (V.comp (c, e)) t
    rw [← hpt, show L.toPeriodOne.shadow (V.comp (c, e)) t = q (G (γ e t)) from htq.symm] at h
    rcases (harc _ ⟨Ioo_subset_Icc_self htu.1, Ioo_subset_Icc_self htu.2⟩ _).1 h with
      ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> cases e <;>
      simp only [if_true, Bool.false_eq_true, if_false] at htz ⊢
    · have := (hab _ htu.1).1; linarith
    · exact h1
    · exact h1
    · have := (hab _ htu.2).2; linarith
  have hderiv : ∀ e, HasDerivAt (fun t => G (γ e t))
      (J.symm (deriv (γ e) (V.time (c, e)))) (V.time (c, e)) := fun e =>
    (hγ e ▸ hG).comp_hasDerivAt _
      (((L.toPeriodOne.contDiff_shadow _).differentiable one_ne_zero _).hasDerivAt)
  have hzero : ∀ e : Bool, (if e then (J.symm (deriv (γ e) (V.time (c, e)))).2
      else (J.symm (deriv (γ e) (V.time (c, e)))).1) = 0 := fun e => by
    have h1 := ((hasFDerivAt_fst (p := G (γ e (V.time (c, e))))).comp_hasDerivAt _ (hderiv e))
    have h2 := ((hasFDerivAt_snd (p := G (γ e (V.time (c, e))))).comp_hasDerivAt _ (hderiv e))
    have h0 := haxis e
    cases e <;> simp only [if_true, Bool.false_eq_true, if_false] at h0 ⊢
    · exact h1.unique ((hasDerivAt_const _ _).congr_of_eventuallyEq h0)
    · exact h2.unique ((hasDerivAt_const _ _).congr_of_eventuallyEq h0)
  set v := J.symm (deriv (γ true) (V.time (c, true)))
  set w := J.symm (deriv (γ false) (V.time (c, false)))
  have hv : v.2 = 0 := by simpa using hzero true
  have hw : w.1 = 0 := by simpa using hzero false
  have ev : j v = deriv (γ true) (V.time (c, true)) := J.apply_symm_apply _
  have ew : j w = deriv (γ false) (V.time (c, false)) := J.apply_symm_apply _
  rw [show v = (v.1, 0) from Prod.ext rfl hv] at ev
  rw [show w = (0, w.2) from Prod.ext hw rfl] at ew
  refine ⟨G, J, v.1, w.2, fun u => rfl, hG, hG0, hqG, ev, ew, ?_⟩
  have hpos := V.realSign_mul_pos c
  rw [show deriv (L.toPeriodOne.shadow (V.comp (c, true))) (V.time (c, true)) = j (v.1, 0) from
      ev.symm, show deriv (L.toPeriodOne.shadow (V.comp (c, false))) (V.time (c, false)) =
      j (0, w.2) from ew.symm, hj (v.1, 0), hj (0, w.2)] at hpos
  refine pos_of_mul_pos_left ?_ hdet.le
  refine lt_of_lt_of_eq hpos ?_
  simp only [Canon.Link.planeCross, zero_smul, add_zero, zero_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul]
  ring

/-- A box about the crossing `c`, turned by a half turn if necessary, has in each open quadrant
the label of the face at the slots on either side, and just after the crossing the lower visit is
over the positive half of its axis and the upper one over that half which the sign gives. -/
theorem exists_halfTurn (hq : ContDiff ℝ ∞ q) (hinj : InjOn q square) (hq0 : q (0, 0) =
      L.toPeriodOne.shadow (V.comp (c, true)) (V.time (c, true)))
    (hdet : 0 < Canon.Link.planeCross (fderiv ℝ q 0 (1, 0)) (fderiv ℝ q 0 (0, 1)))
    (hab : ∀ s ∈ Ioo (-1 : ℝ) 1, 0 < a s ∧ b s < 0)
    (harc : ∀ u ∈ square, ∀ z, planeHeightHomeomorph (q u, z) ∈ L.carrier ↔
      u.2 = 0 ∧ z = a u.1 ∨ u.1 = 0 ∧ z = b u.2) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ (∀ {G : Type} (R : Fin C.numCrossings × Fin 4 → G)
      (φ : ℝ × ℝ → G), V.IsFaceLabel R φ → ∀ u ∈ openSquare, u.1 ≠ 0 → u.2 ≠ 0 →
        φ (q (ε * u.1, ε * u.2)) =
          R (c, quarterSlot (decide (0 < u.1)) (decide (0 < u.2)))) ∧
      (∀ᶠ t in 𝓝[>] V.time (c, true), ∀ u ∈ square,
        q (ε * u.1, ε * u.2) = L.toPeriodOne.shadow (V.comp (c, true)) t →
          0 < C.realSign c * u.1) ∧
      ∀ᶠ t in 𝓝[>] V.time (c, false), ∀ u ∈ square,
        q (ε * u.1, ε * u.2) = L.toPeriodOne.shadow (V.comp (c, false)) t → 0 < u.2 := by
  obtain ⟨G, J, α, β, hJ, hG, hG0, hqG, hα, hβ, hαβ⟩ :=
    exists_axis_coords hq hq0 hdet hab harc
  set ε : ℝ := if 0 < C.realSign c * α then 1 else -1 with hεdef
  have hε : ε = 1 ∨ ε = -1 := by by_cases h : 0 < C.realSign c * α <;> simp [ε, h]
  have hεε : ε * ε = 1 := by rcases hε with h | h <;> simp [h]
  have hεα : 0 < ε * (C.realSign c * α) := by
    by_cases h : 0 < C.realSign c * α
    · simpa [ε, if_pos h] using h
    · have : C.realSign c * α ≠ 0 := left_ne_zero_of_mul hαβ.ne'
      have := lt_of_le_of_ne (not_lt.1 h) this
      simp [ε, h]; linarith
  have hεβ : 0 < ε * β := by nlinarith
  -- just after its time each visit has the sign of its velocity along its axis
  have hdir : ∀ (e : Bool) (k : ℝ) (π : (ℝ × ℝ) →L[ℝ] ℝ),
      0 < k * π (J.symm (deriv (L.toPeriodOne.shadow (V.comp (c, e))) (V.time (c, e)))) →
      ∀ᶠ t in 𝓝[>] V.time (c, e), ∀ u ∈ square,
        q (ε * u.1, ε * u.2) = L.toPeriodOne.shadow (V.comp (c, e)) t →
          0 < k * π (ε * u.1, ε * u.2) := fun e k π hk => by
    set γ := L.toPeriodOne.shadow (V.comp (c, e))
    set t₀ := V.time (c, e)
    have h0 : γ t₀ = q 0 := by
      cases e
      exacts [(V.meets c).symm.trans hq0.symm, hq0.symm]
    have hγ : HasDerivAt γ (deriv γ t₀) t₀ :=
      ((L.toPeriodOne.contDiff_shadow _).differentiable one_ne_zero t₀).hasDerivAt
    have hd := (π.hasFDerivAt.comp_hasDerivAt t₀
      ((h0 ▸ hG).comp_hasDerivAt t₀ hγ)).const_mul k
    have hpos := hd.tendsto_slope_zero_right.eventually (eventually_gt_nhds hk)
    have hto : Tendsto (fun t => t - t₀) (𝓝[>] t₀) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨((continuous_sub_right t₀).tendsto' t₀ 0 (sub_self t₀)).mono_left
        nhdsWithin_le_nhds, eventually_nhdsWithin_of_forall fun t (ht : t₀ < t) => sub_pos.2 ht⟩
    have hnear : Tendsto γ (𝓝[>] t₀) (𝓝 (q 0)) :=
      h0 ▸ hγ.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hsq : ∀ᶠ y in 𝓝 (q 0), G y ∈ openSquare := by
      refine hG.continuousAt.eventually ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds ?_)
      rw [hG0]
      norm_num
    filter_upwards [hto.eventually hpos, self_mem_nhdsWithin, hnear.eventually hqG,
      hnear.eventually hsq] with t ht htp htq hts u hu he
    have hu' : (ε * u.1, ε * u.2) ∈ square := by
      obtain ⟨⟨a1, a2⟩, b1, b2⟩ := hu
      rcases hε with e' | e' <;> rw [e'] <;>
        exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    rw [hinj hu' (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self hts) (he.trans htq.symm)]
    simp only [Function.comp_apply, add_sub_cancel, smul_eq_mul, h0, hG0, map_zero, mul_zero,
      sub_zero] at ht
    exact (mul_pos_iff_of_pos_left (inv_pos.2 (sub_pos.2 htp))).1 ht
  have hvel : ∀ (w v : ℝ × ℝ), fderiv ℝ q 0 w = v → J.symm v = w := fun w v h => by
    rw [← h, ← hJ]
    exact J.symm_apply_apply w
  refine ⟨ε, hε, fun R φ hφ u hu h1 h2 => ?_, ?_, ?_⟩
  rotate_left
  · refine (hdir true (ε * C.realSign c) (ContinuousLinearMap.fst ℝ ℝ ℝ) ?_).mono
      fun t ht u hu he => ?_
    · rw [hvel _ _ hα]
      simpa [mul_assoc] using hεα
    · refine (ht u hu he).trans_eq ?_
      simp [← mul_assoc, mul_right_comm ε (C.realSign c) ε, hεε]
  · refine (hdir false ε (ContinuousLinearMap.snd ℝ ℝ ℝ) ?_).mono fun t ht u hu he => ?_
    · rw [hvel _ _ hβ]
      simpa using hεβ
    · refine (ht u hu he).trans_eq ?_
      simp [← mul_assoc, hεε]
  -- one quadrant of the box
  set σ : ℝ := if 0 < u.1 then 1 else -1 with hσdef
  set τ : ℝ := if 0 < u.2 then 1 else -1 with hτdef
  have hσ : (0 < σ * u.1 ∧ σ * σ = 1) ∧ (0 < σ ↔ 0 < u.1) := by
    rcases lt_or_gt_of_ne h1 with h | h <;> simp [σ, h, h.not_gt]
  have hτ : (0 < τ * u.2 ∧ τ * τ = 1) ∧ (0 < τ ↔ 0 < u.2) := by
    rcases lt_or_gt_of_ne h2 with h | h <;> simp [τ, h, h.not_gt]
  let Q : Set (ℝ × ℝ) := {v | v ∈ openSquare ∧ 0 < σ * v.1 ∧ 0 < τ * v.2}
  have hmemQ : ∀ v ∈ Q, (ε * v.1, ε * v.2) ∈ square ∧ ε * v.1 ≠ 0 ∧ ε * v.2 ≠ 0 := by
    rintro v ⟨⟨⟨a1, a2⟩, b1, b2⟩, hv1, hv2⟩
    have h1' : v.1 ≠ 0 := right_ne_zero_of_mul hv1.ne'
    have h2' : v.2 ≠ 0 := right_ne_zero_of_mul hv2.ne'
    rcases hε with e | e <;> rw [e] <;>
      exact ⟨⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩, by simpa, by simpa⟩
  have hQ : IsPreconnected Q := by
    refine (((convex_Ioo (-1 : ℝ) 1).prod (convex_Ioo (-1 : ℝ) 1)).inter
      ((convex_halfSpace_gt (f := fun v : ℝ × ℝ => σ * v.1)
        ⟨fun _ _ => mul_add _ _ _, fun _ _ => by simp; ring⟩ 0).inter
      (convex_halfSpace_gt (f := fun v : ℝ × ℝ => τ * v.2)
        ⟨fun _ _ => mul_add _ _ _, fun _ _ => by simp; ring⟩ 0))).isPreconnected
  have hoff : ∀ v ∈ Q, ∀ i t, L.toPeriodOne.shadow i t ≠ q (ε * v.1, ε * v.2) := by
    intro v hv i t he
    obtain ⟨hsq, hv1, hv2⟩ := hmemQ v hv
    have hcar : L.toPeriodOne.curve i t ∈ L.carrier := by
      rw [← Knot.Link.image_toPeriodOne]
      exact mem_iUnion.2 ⟨i, t, rfl⟩
    rw [← planeHeightHomeomorph.apply_symm_apply (L.toPeriodOne.curve i t),
      show planeHeightHomeomorph.symm (L.toPeriodOne.curve i t) =
        (q (ε * v.1, ε * v.2), L.toPeriodOne.curve i t 2) from Prod.ext he rfl] at hcar
    rcases (harc _ hsq _).1 hcar with ⟨h, -⟩ | ⟨h, -⟩
    exacts [hv2 h, hv1 h]
  have := Subtype.preconnectedSpace hQ
  have hconst : IsLocallyConstant fun v : Q => φ (q (ε * v.1.1, ε * v.1.2)) := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun v => ?_
    have hcont : Continuous fun v : Q => q (ε * v.1.1, ε * v.1.2) :=
      hq.continuous.comp (by fun_prop)
    exact hcont.continuousAt.eventually (hφ.eventually_eq _ (hoff _ v.2))
  -- a point of it on a line of the frame
  obtain ⟨η, hη, hquart⟩ := hφ.quarter c
  let k : ℝ → ℝ × ℝ := fun t => (V.crossFrame c).map
    (V.time (c, true) + t * (C.realSign c * σ), V.time (c, false) + t * τ)
  have hk : HasDerivAt k ((C.realSign c * σ) •
      deriv (L.toPeriodOne.shadow (V.comp (c, true))) (V.time (c, true)) +
      τ • deriv (L.toPeriodOne.shadow (V.comp (c, false))) (V.time (c, false))) 0 := by
    have hlin : ∀ x d : ℝ, HasDerivAt (fun t : ℝ => x + t * d) d 0 := fun x d => by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const d).const_add x
    have hsh : ∀ i (x : ℝ), HasDerivAt (L.toPeriodOne.shadow i)
        (deriv (L.toPeriodOne.shadow i) x) x := fun i x =>
      ((L.toPeriodOne.contDiff_shadow i).differentiable one_ne_zero x).hasDerivAt
    have e1 := HasDerivAt.scomp_of_eq (0 : ℝ) (hsh (V.comp (c, true)) (V.time (c, true)))
      (hlin (V.time (c, true)) (C.realSign c * σ)) (by simp)
    have e2 := HasDerivAt.scomp_of_eq (0 : ℝ) (hsh (V.comp (c, false)) (V.time (c, false)))
      (hlin (V.time (c, false)) τ) (by simp)
    exact (e1.add e2).sub_const _
  have hk0 : k 0 = q 0 := by
    simp only [k, zero_mul, add_zero]
    exact ((V.crossFrame c).map_fst_axis _).trans hq0.symm
  have hd := (hk0.symm ▸ hG).comp_hasDerivAt (0 : ℝ) hk
  rw [ContinuousLinearEquiv.coe_coe, show J.symm ((C.realSign c * σ) •
      deriv (L.toPeriodOne.shadow (V.comp (c, true))) (V.time (c, true)) +
      τ • deriv (L.toPeriodOne.shadow (V.comp (c, false))) (V.time (c, false))) =
      (C.realSign c * σ * α, τ * β) by
    rw [← hα, ← hβ, ← hJ, ← hJ, ← map_smul J, ← map_smul J, ← map_add J,
      ContinuousLinearEquiv.symm_apply_apply]
    ext <;> simp] at hd
  have d1 := ((hasFDerivAt_fst (p := G (k 0))).comp_hasDerivAt (0 : ℝ) hd).const_mul (ε * σ)
  have d2 := ((hasFDerivAt_snd (p := G (k 0))).comp_hasDerivAt (0 : ℝ) hd).const_mul (ε * τ)
  have p1 := eventually_pos_of_hasDerivAt d1 (by simp [hk0, hG0]) (by
    simp only [ContinuousLinearMap.coe_fst']; nlinarith [hσ.1.2])
  have p2 := eventually_pos_of_hasDerivAt d2 (by simp [hk0, hG0]) (by
    simp only [ContinuousLinearMap.coe_snd']; nlinarith [hτ.1.2])
  have hkc : Tendsto k (𝓝[>] (0 : ℝ)) (𝓝 (q 0)) :=
    hk0 ▸ hk.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hbox : ∀ᶠ t in 𝓝[>] (0 : ℝ), G (k t) ∈ openSquare := by
    refine (hG.continuousAt.tendsto.comp hkc).eventually
      ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds ?_)
    rw [hG0]
    norm_num
  have hsmall : ∀ᶠ t in 𝓝[>] (0 : ℝ), |t| < η :=
    ((continuous_abs.tendsto (0 : ℝ)).eventually (eventually_lt_nhds (by simpa))).filter_mono
      nhdsWithin_le_nhds
  obtain ⟨t, ⟨⟨⟨⟨hp1, hp2⟩, htq⟩, hts⟩, htη⟩, htpos⟩ :=
    (((((p1.and p2).and (hkc.eventually hqG)).and hbox).and hsmall).and
      (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] (0 : ℝ))).exists
  replace htpos : 0 < t := htpos
  set v : ℝ × ℝ := (ε * (G (k t)).1, ε * (G (k t)).2)
  have hvQ : v ∈ Q := by
    obtain ⟨⟨a1, a2⟩, b1, b2⟩ := hts
    refine ⟨?_, ?_, ?_⟩
    · rcases hε with e | e <;> simp only [v, e] <;>
        exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    · exact lt_of_lt_of_eq hp1 (by simp [v]; ring)
    · exact lt_of_lt_of_eq hp2 (by simp [v]; ring)
  have huQ : u ∈ Q := ⟨hu, hσ.1.1, hτ.1.1⟩
  refine (hconst.apply_eq_of_preconnectedSpace ⟨u, huQ⟩ ⟨v, hvQ⟩).trans ?_
  rw [show q (ε * v.1, ε * v.2) = k t by
    rw [← htq]; congr 1
    ext <;> simp [v, ← mul_assoc, hεε]]
  have hs : C.realSign c = 1 ∨ C.realSign c = -1 := by
    unfold Canon.LinkDiagram.realSign; split_ifs <;> simp
  have hne : ∀ r : ℝ, r * r = 1 → r ≠ 0 ∧ |r| = 1 := fun r hr =>
    ⟨fun h => by simp [h] at hr, (abs_eq zero_le_one).2 (mul_self_eq_one_iff.1 hr)⟩
  have hss : C.realSign c * C.realSign c = 1 := by rcases hs with h | h <;> simp [h]
  have hcσ : C.realSign c * σ ≠ 0 ∧ |C.realSign c * σ| = 1 := hne _ (by
    rw [mul_mul_mul_comm, hss, hσ.1.2, one_mul])
  rw [hquart _ _ (by rw [abs_mul, hcσ.2, mul_one]; exact htη)
    (by rw [abs_mul, (hne τ hτ.1.2).2, mul_one]; exact htη)
    (mul_ne_zero htpos.ne' hcσ.1) (mul_ne_zero htpos.ne' (hne τ hτ.1.2).1)]
  refine congrArg R (Prod.ext rfl (congrArg₂ quarterSlot (decide_eq_decide.2 ?_)
    (decide_eq_decide.2 ?_)))
  · rw [← mul_assoc, mul_comm (C.realSign c) t, mul_assoc, ← mul_assoc (C.realSign c), hss,
      one_mul, mul_pos_iff_of_pos_left htpos, hσ.2]
  · rw [mul_pos_iff_of_pos_left htpos, hτ.2]

end HalfTurn

/-- A half turn keeps the open square, the square and the corner segments. -/
theorem image_halfTurn {ε : ℝ} (hε : ε = 1 ∨ ε = -1) :
    (fun u : ℝ × ℝ => (ε * u.1, ε * u.2)) '' openSquare = openSquare ∧
      (fun u : ℝ × ℝ => (ε * u.1, ε * u.2)) '' square = square ∧
      (fun u : ℝ × ℝ => (ε * u.1, ε * u.2)) '' Diagram.PlaneDiagram.cornerSegments =
        Diagram.PlaneDiagram.cornerSegments := by
  rcases hε with rfl | rfl
  · simp
  have hinv : Function.Involutive fun u : ℝ × ℝ => ((-1 : ℝ) * u.1, (-1 : ℝ) * u.2) := fun u => by
    simp
  simp only [hinv.image_eq_preimage_symm]
  refine ⟨?_, ?_, ?_⟩ <;> ext ⟨x, y⟩
  · simp only [mem_preimage, mem_prod, mem_Ioo]
    constructor <;> rintro ⟨⟨a1, a2⟩, b1, b2⟩ <;> exact ⟨⟨by linarith, by linarith⟩, by linarith,
      by linarith⟩
  · simp only [mem_preimage, mem_prod, mem_Icc]
    constructor <;> rintro ⟨⟨a1, a2⟩, b1, b2⟩ <;> exact ⟨⟨by linarith, by linarith⟩, by linarith,
      by linarith⟩
  · constructor <;> rintro ⟨s, u, hs, hu, h⟩ <;>
      refine ⟨-s, u, hs.symm.imp (fun e => by linarith) (fun e => by linarith), hu, ?_⟩ <;>
      simp only [Prod.ext_iff] at h ⊢ <;> constructor <;> linarith [h.1, h.2]

/-- A point of the band over a box lies over the box. -/
theorem bandBase_mem_square {s u : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) (hu : u ∈ Icc (0 : ℝ) 1) :
    bandBase s u ∈ square :=
  model_mem_square hs hu

variable {P : Diagram.PD} {o : P.Orientation}

/-- Boxes, cans and bands that make an all-`A` state surface make a drawing fitted to each code
presented by its diagram, for some visits of the code, with the same boxes up to half turns. -/
theorem exists_drawing_of_boxes (hP : P.Presents o D) (hD : D.IsProjectionOf L)
    {φ : D.crossings → ℝ × ℝ → EuclideanSpace ℝ (Fin 2)} {a b : D.crossings → ℝ → ℝ}
    (hbox : ∀ x : D.crossings,
      Diagram.PlaneDiagram.IsCrossingBox L.carrier x (φ x) (a x) (b x))
    (hdisj : Pairwise fun x y => Disjoint (φ x '' Diagram.PlaneDiagram.square)
      (φ y '' Diagram.PlaneDiagram.square))
    (hflat : ∀ p ∈ L.carrier,
      (∀ x, Diagram.vertProj p ∉ φ x '' Diagram.PlaneDiagram.square) → p 2 = 0)
    {m : ℕ} {Δ : Fin m → Metric.closedBall (0 : ℂ) 1 → EuclideanSpace ℝ (Fin 3)}
    (hemb : ∀ j, IsEmbedding (Δ j))
    (hflatΔ : ∀ j, ∃ e : ℂ × ℝ → EuclideanSpace ℝ (Fin 3), IsOpenEmbedding e ∧
      ∀ z : Metric.closedBall (0 : ℂ) 1, e ((z : ℂ), 0) = Δ j z)
    (hdd : Pairwise fun j k => Disjoint (range (Δ j)) (range (Δ k)))
    (hheight : ∀ j z, Δ j z 2 ≤ 0 ∧ (Δ j z 2 = 0 ↔ ‖(z : ℂ)‖ = 1))
    (hrim : (⋃ j, Δ j '' {z | ‖(z : ℂ)‖ = 1}) = (fun q => Diagram.PlaneDiagram.lift q 0) ''
      (((⋃ i, range (D i)) \ ⋃ x, φ x '' Diagram.PlaneDiagram.square) ∪
        ⋃ x, φ x '' Diagram.PlaneDiagram.cornerSegments))
    (hband : ∀ j x, range (Δ j) ∩ Diagram.PlaneDiagram.band (φ x) (a x) (b x) ⊆
      (fun q => Diagram.PlaneDiagram.lift q 0) '' (φ x '' Diagram.PlaneDiagram.cornerSegments))
    (hF : F = (⋃ j, range (Δ j)) ∪ ⋃ x, Diagram.PlaneDiagram.band (φ x) (a x) (b x)) :
    ∃ (V : (P.toLinkDiagram o).Visits L.toPeriodOne) (d : Drawing L F V)
      (x : Fin (P.toLinkDiagram o).numCrossings → D.crossings), Function.Bijective x ∧
      ∀ c, ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
        ∀ u, d.box c u = Diagram.coordPairL (φ (x c) (ε * u.1, ε * u.2)) := by
  obtain ⟨V, pt, hpt, hptV⟩ := exists_visits_of_presents hP hD
  suffices h : ∀ x : Fin (P.toLinkDiagram o).numCrossings → D.crossings, Function.Bijective x →
      (∀ c, (x c : EuclideanSpace ℝ (Fin 2)) = pt c) → ∃ d : Drawing L F V,
      ∀ c, ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
        ∀ u, d.box c u = Diagram.coordPairL (φ (x c) (ε * u.1, ε * u.2)) by
    let x : Fin (P.toLinkDiagram o).numCrossings → D.crossings :=
      fun c => ⟨pt c, hpt.mapsTo (mem_univ _)⟩
    have hx : Function.Bijective x := ⟨fun c d e => hpt.injOn (mem_univ _) (mem_univ _)
      (congrArg Subtype.val e), fun y => by
        obtain ⟨c, -, hc⟩ := hpt.surjOn y.2
        exact ⟨c, Subtype.ext hc⟩⟩
    obtain ⟨d, hd⟩ := h x hx fun c => rfl
    exact ⟨V, d, x, hx, hd⟩
  intro x hx hxpt
  let Q : Fin (P.toLinkDiagram o).numCrossings → ℝ × ℝ → ℝ × ℝ :=
    fun c u => Diagram.coordPairL (φ (x c) u)
  have hφsq : Diagram.PlaneDiagram.square = square := rfl
  have hQ : ∀ c, ContDiff ℝ ∞ (Q c) := fun c => Diagram.coordPairL.contDiff.comp (hbox (x c)).2.1
  have hQd : ∀ c, ∀ p ∈ square,
      0 < Canon.Link.planeCross (fderiv ℝ (Q c) p (1, 0)) (fderiv ℝ (Q c) p (0, 1)) := by
    intro c p hp
    rw [show fderiv ℝ (Q c) p = Diagram.coordPairL.comp (fderiv ℝ (φ (x c)) p) from
      (Diagram.coordPairL.hasFDerivAt.comp p
        (((hbox (x c)).2.1.differentiable (by simp)) p).hasFDerivAt).fderiv]
    have := Diagram.planeCross_smul_coordPairL 1 1 (fderiv ℝ (φ (x c)) p (1, 0))
      (fderiv ℝ (φ (x c)) p (0, 1))
    simp only [one_smul, one_mul] at this
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, this]
    exact (hbox (x c)).2.2.2.1 p hp
  have harc : ∀ c, ∀ u ∈ square, ∀ z, planeHeightHomeomorph (Q c u, z) ∈ L.carrier ↔
      u.2 = 0 ∧ z = a (x c) u.1 ∨ u.1 = 0 ∧ z = b (x c) u.2 := by
    intro c u hu z
    have hinj : InjOn (φ (x c)) square := (hbox (x c)).2.2.1
    have hset := (hbox (x c)).2.2.2.2.2.2.2.2.2.2.2
    have hlift : ∀ v ∈ square, ∀ w, Diagram.PlaneDiagram.lift (φ (x c) v) w =
        planeHeightHomeomorph (Q c u, z) → v = u ∧ w = z := by
      intro v hv w e
      rw [← planeHeightHomeomorph_coordPairL] at e
      obtain ⟨e1, e2⟩ := Prod.ext_iff.1 (planeHeightHomeomorph.injective e)
      exact ⟨hinj hv hu (Diagram.coordPairL_injective e1), e2⟩
    constructor
    · intro hmem
      have h' : planeHeightHomeomorph (Q c u, z) ∈
          L.carrier ∩ Diagram.vertProj ⁻¹' (φ (x c) '' Diagram.PlaneDiagram.square) := by
        refine ⟨hmem, u, hu, Diagram.coordPairL_injective ?_⟩
        rw [coordPairL_vertProj, (Canon.groundPoint_planeHeightHomeomorph _).1]
      rw [hset] at h'
      rcases h' with ⟨s, hs, e⟩ | ⟨s, hs, e⟩
      · obtain ⟨rfl, rfl⟩ := hlift (s, 0) ⟨hs, by norm_num⟩ _ e
        exact Or.inl ⟨rfl, rfl⟩
      · obtain ⟨rfl, rfl⟩ := hlift (0, s) ⟨by norm_num, hs⟩ _ e
        exact Or.inr ⟨rfl, rfl⟩
    · intro hu'
      rw [planeHeightHomeomorph_coordPairL]
      refine (hset.ge ?_).1
      rcases hu' with ⟨h2, rfl⟩ | ⟨h1, rfl⟩
      · exact Or.inl ⟨u.1, hu.1, by simp [show (u.1, (0 : ℝ)) = u from Prod.ext rfl h2.symm]⟩
      · exact Or.inr ⟨u.2, hu.2, by simp [show ((0 : ℝ), u.2) = u from Prod.ext h1.symm rfl]⟩
  have hQ0 : ∀ c, Q c (0, 0) =
      L.toPeriodOne.shadow (V.comp (c, true)) (V.time (c, true)) := fun c => by
    simp only [Q, (hbox (x c)).1, hxpt]
    exact (hptV c true).symm
  have hab : ∀ c, ∀ s ∈ Ioo (-1 : ℝ) 1, 0 < a (x c) s ∧ b (x c) s < 0 :=
    fun c => (hbox (x c)).2.2.2.2.2.2.2.2.2.2.1
  choose ε hε hquart hdir using fun c =>
    exists_halfTurn (hQ c) (Diagram.coordPairL_injective.injOn.comp (hbox (x c)).2.2.1
      (mapsTo_univ _ _)) (hQ0 c) (hQd c _ ⟨⟨by simp, by simp⟩, by simp, by simp⟩) (hab c)
      (harc c)
  let τ : Fin (P.toLinkDiagram o).numCrossings → ℝ × ℝ → ℝ × ℝ :=
    fun c u => (ε c * u.1, ε c * u.2)
  have hεε : ∀ c, ε c * ε c = 1 := fun c => by rcases hε c with e | e <;> simp [e]
  have hεI : ∀ c, ∀ s ∈ Icc (-1 : ℝ) 1, ε c * s ∈ Icc (-1 : ℝ) 1 := fun c s hs => by
    rcases hε c with e | e <;> rw [e] <;> exact ⟨by linarith [hs.1, hs.2],
      by linarith [hs.1, hs.2]⟩
  have hεO : ∀ c, ∀ s ∈ Ioo (-1 : ℝ) 1, ε c * s ∈ Ioo (-1 : ℝ) 1 := fun c s hs => by
    rcases hε c with e | e <;> rw [e] <;> exact ⟨by linarith [hs.1, hs.2],
      by linarith [hs.1, hs.2]⟩
  have hεE : ∀ c s, (s = -1 ∨ s = (1 : ℝ)) → (ε c * s = -1 ∨ ε c * s = 1) := fun c s hs => by
    rcases hε c with e | e <;> rcases hs with rfl | rfl <;> simp [e]
  have hτsq : ∀ c, ∀ u ∈ square, τ c u ∈ square := fun c u hu =>
    (image_halfTurn (hε c)).2.1.le ⟨u, hu, rfl⟩
  have hsq : ∀ c, (fun u => Q c (τ c u)) '' square =
      Diagram.coordPairL '' (φ (x c) '' Diagram.PlaneDiagram.square) := fun c => by
    rw [← Function.comp_def (Q c) (τ c), image_comp, (image_halfTurn (hε c)).2.1, ← image_comp]
    rfl
  have hτ0 : ∀ c, τ c (0, 0) = (0, 0) := fun c => by simp [τ]
  have hbase : ∀ c s u, τ c (bandBase s u) = bandBase (ε c * s) u := fun c s u => by
    simp only [τ, bandBase]; ext <;> ring
  have hpoint : ∀ c s u, planeHeightHomeomorph (Q c (τ c (bandBase s u)),
      (1 - u) * a (x c) (ε c * s) + u * b (x c) (ε c * -s)) =
      Diagram.PlaneDiagram.lift (φ (x c) ((1 - u) * (ε c * s), -(u * (ε c * s))))
        ((1 - u) * a (x c) (ε c * s) + u * b (x c) (-(ε c * s))) := fun c s u => by
    rw [hbase, mul_neg, ← planeHeightHomeomorph_coordPairL]
    rfl
  exact ⟨{
    box := fun c u => Q c (τ c u)
    hi := fun c s => a (x c) (ε c * s)
    lo := fun c s => b (x c) (ε c * s)
    continuous_box := fun c => (hQ c).continuous.comp (by fun_prop)
    injOn_box := fun c u hu v hv e => by
      have := (hbox (x c)).2.2.1 (hτsq c u hu) (hτsq c v hv) (Diagram.coordPairL_injective e)
      simp only [τ, Prod.mk.injEq] at this
      have hne : ε c ≠ 0 := left_ne_zero_of_mul_eq_one (hεε c)
      exact Prod.ext (mul_left_cancel₀ hne this.1) (mul_left_cancel₀ hne this.2)
    isOpen_image_box := fun c => by
      rw [← Function.comp_def (Q c) (τ c), image_comp, (image_halfTurn (hε c)).1]
      refine isOpen_iff_mem_nhds.2 ?_
      rintro _ ⟨p, hp, rfl⟩
      have hpd := hQd c p ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2⟩
      set j := fderiv ℝ (Q c) p
      have hj : ∀ w : ℝ × ℝ, j w = w.1 • j (1, 0) + w.2 • j (0, 1) := fun w => by
        rw [← map_smul, ← map_smul, ← map_add]
        congr 1
        ext <;> simp
      have hinj : Function.Injective (j : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) := by
        refine (injective_iff_map_eq_zero _).2 fun w (hw : j w = 0) => ?_
        rw [hj] at hw
        obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hw
        simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
          Prod.fst_zero, Prod.snd_zero] at h1 h2
        unfold Canon.Link.planeCross at hpd
        refine Prod.ext (show w.1 = 0 from mul_right_cancel₀ hpd.ne'
          (by linear_combination (j (0, 1)).2 * h1 - (j (0, 1)).1 * h2))
          (show w.2 = 0 from mul_right_cancel₀ hpd.ne'
            (by linear_combination (j (1, 0)).1 * h2 - (j (1, 0)).2 * h1))
      let J : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ :=
        (LinearEquiv.ofInjectiveEndo (j : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) hinj).toContinuousLinearEquiv
      have hd : HasStrictFDerivAt (Q c) (J : ℝ × ℝ →L[ℝ] ℝ × ℝ) p :=
        (show (J : ℝ × ℝ →L[ℝ] ℝ × ℝ) = j from ContinuousLinearMap.ext fun w => rfl) ▸
          (hQ c).contDiffAt.hasStrictFDerivAt (by simp)
      rw [← hd.map_nhds_eq_of_equiv]
      exact image_mem_map ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hp)
    box_zero := fun c => by rw [hτ0]; exact hQ0 c
    continuous_hi := fun c => (hbox (x c)).2.2.2.2.1.comp (by fun_prop)
    continuous_lo := fun c => (hbox (x c)).2.2.2.2.2.1.comp (by fun_prop)
    hi_end := fun c s hs => by
      rcases hεE c s hs with e | e <;> rw [e]
      exacts [(hbox (x c)).2.2.2.2.2.2.1, (hbox (x c)).2.2.2.2.2.2.2.1]
    lo_end := fun c s hs => by
      rcases hεE c s hs with e | e <;> rw [e]
      exacts [(hbox (x c)).2.2.2.2.2.2.2.2.1, (hbox (x c)).2.2.2.2.2.2.2.2.2.1]
    hi_pos := fun c s hs => (hab c _ (hεO c s hs)).1
    lo_neg := fun c s hs => (hab c _ (hεO c s hs)).2
    mem_carrier_iff := fun c u hu z => by
      rw [harc c (τ c u) (hτsq c u hu)]
      simp [τ, left_ne_zero_of_mul_eq_one (hεε c)]
    height_eq_zero := fun p hp hout => hflat p hp fun y hy => by
      obtain ⟨c, rfl⟩ := hx.2 y
      refine hout c ?_
      rw [hsq, ← coordPairL_vertProj]
      exact ⟨_, hy, rfl⟩
    disjoint_box := fun c d hcd => by
      dsimp only
      rw [hsq, hsq, disjoint_image_iff Diagram.coordPairL_injective]
      exact hdisj (fun e => hcd (hx.1 e))
    axis_direction := hdir
    quarter := fun R ψ hψ c u hu h1 h2 => hquart c R ψ hψ u hu h1 h2
    numDiscs := m
    disc := Δ
    isEmbedding_disc := hemb
    disjoint_disc := hdd
    finBox := fun c => by
      obtain ⟨-, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, -⟩ := hbox (x c)
      have hbase : IsFinBox (φ (x c)) (a (x c)) (b (x c)) :=
        ⟨h0, h1, fun p hp => (h2 p hp).ne', h3, h4, h5, h6, h7, h8, h9⟩
      refine ⟨fun u => φ (x c) (τ c u), fun u => rfl, ?_⟩
      rcases hε c with e | e
      · simpa [τ, e] using hbase
      · convert hbase.neg using 1 <;> funext w <;> simp [τ, e] <;> rfl
    flat_disc := hflatΔ
    disc_height := hheight
    rims := by
      rw [hrim, show (fun q => planeHeightHomeomorph (q, (0 : ℝ))) '' _ =
        (fun q => planeHeightHomeomorph (q, (0 : ℝ))) '' (Diagram.coordPairL ''
          (((⋃ i, range (D i)) \ ⋃ y, φ y '' Diagram.PlaneDiagram.square) ∪
            ⋃ y, φ y '' Diagram.PlaneDiagram.cornerSegments)) from ?_]
      · rw [← image_comp]
        exact image_congr fun q _ => (planeHeightHomeomorph_coordPairL q 0).symm
      congr 1
      rw [image_union, image_sdiff Diagram.coordPairL_injective, image_coordPairL_range hD,
        image_iUnion, image_iUnion, ← hx.2.iUnion_comp, ← hx.2.iUnion_comp]
      congr 1
      · simp only [hsq]
      · refine iUnion_congr fun c => ?_
        rw [← Function.comp_def (Q c) (τ c), image_comp, (image_halfTurn (hε c)).2.2, ← image_comp]
        rfl
    disc_inter_band := fun j c s hs u hu hmem => by
      rw [hpoint] at hmem
      have hmem' : Diagram.PlaneDiagram.lift (φ (x c) ((1 - u) * (ε c * s), -(u * (ε c * s))))
          ((1 - u) * a (x c) (ε c * s) + u * b (x c) (-(ε c * s))) ∈
          (fun q => Diagram.PlaneDiagram.lift q 0) ''
            (φ (x c) '' Diagram.PlaneDiagram.cornerSegments) :=
        hband j (x c) ⟨hmem, _, hεI c s hs, u, hu, rfl⟩
      obtain ⟨_, ⟨v, ⟨σ, w, hσ, hw, rfl⟩, rfl⟩, e⟩ := hmem'
      simp only [← planeHeightHomeomorph_coordPairL] at e
      have hcs : ((1 - w) * σ, -(w * σ)) ∈ square :=
        bandBase_mem_square (by rcases hσ with rfl | rfl <;> norm_num) hw
      have e' := (hbox (x c)).2.2.1 hcs (bandBase_mem_square (hεI c s hs) hu)
        (Diagram.coordPairL_injective (Prod.ext_iff.1 (planeHeightHomeomorph.injective e)).1)
      simp only [bandBase, Prod.mk.injEq] at e'
      obtain ⟨e1, e2⟩ := e'
      have : ε c * s = σ := by linarith
      rcases hε c with h | h <;> rw [h] at this <;> rcases hσ with rfl | rfl <;>
        first | (left; linarith) | (right; linarith)
    surface_eq := by
      rw [hF, ← hx.2.iUnion_comp]
      congr 1
      refine iUnion_congr fun c => ?_
      ext p
      constructor
      · rintro ⟨s, hs, u, hu, rfl⟩
        refine ⟨(ε c * s, u), ⟨hεI c s hs, hu⟩, ?_⟩
        dsimp only
        rw [hpoint]
        simp [← mul_assoc, hεε]
      · rintro ⟨⟨s, u⟩, ⟨hs, hu⟩, rfl⟩
        exact ⟨ε c * s, hεI c s hs, u, hu, hpoint c s u⟩ },
    fun c => ⟨ε c, hε c, fun u => rfl⟩⟩

/-- An all-`A` state surface of a link has a drawing fitted to each code presented by its diagram,
for some visits of the code. -/
theorem nonempty_drawing (hP : P.Presents o D) (h : D.IsAllAStateSurface L F) :
    ∃ V : (P.toLinkDiagram o).Visits L.toPeriodOne, Nonempty (Drawing L F V) := by
  obtain ⟨hD, φ, a, b, hbox, hdisj, hflat, m, Δ, hemb, hflatΔ, hdd, hheight, hrim, hband, hF⟩ := h
  obtain ⟨V, d, -⟩ := exists_drawing_of_boxes hP hD hbox hdisj hflat hemb hflatΔ hdd hheight hrim
    hband hF
  exact ⟨V, ⟨d⟩⟩

end SkeinStructure.StateSurface
