/-
The segments of the bands in the third of a rim round a corner.
-/
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.RowGleam.EdgeIsotopy
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.RowTori.Charts

/-!
# The bands of a corner

In a triangle listed as `a v c` along its rim the segments of the bands at `v` cover the third
round `v`.  An end of a band lies at the finger of an edge exactly where the third ends: the near
end at the edge to `a` and the far end at that to `c`, the places there being those of the bottoms
of the cones.

## Main definitions

* `Canon.ShadowRow.IsCornerRim`: the third round a corner in a chart.

## Main results

* `Canon.ShadowRow.IsCornerRim.exists_shift`: a band at `v` lies in one third.
* `Canon.ShadowRow.IsCornerRim.exists_band`: they cover it.
* `Canon.ShadowRow.IsCornerRim.edge_end`, `Canon.ShadowRow.IsCornerRim.exists_edge_end`: the ends
  at edges.
-/

open Set Metric Function Geometry Geometry.SimplicialComplex
open Canon Canon.Ends Canon.GluingSpines Canon.CraneYetter
open Geometry.SimplicialComplex.ShadowPicture (BlockPattern)
open scoped Real

noncomputable section

namespace Canon.ShadowRow

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {K : SimplicialComplex ℝ E} {X : Set E}

/-- In `chart` the parameters from `τ + 1 / 6` to `τ + 1 / 2` run round the corner `v` of `Δ`,
from the side to `a` to that to `c`. -/
structure IsCornerRim (chart : Triangle (restrict K X) → ℂ × Circle → E)
    (φ : Triangle (restrict K X) → Circle → E) (Δ : Triangle (restrict K X)) (a v c : E) (τ : ℝ) :
    Prop where
  ne₁ : a ≠ v
  ne₂ : a ≠ c
  ne₃ : v ≠ c
  eq : ({v, a, c} : Finset E) = Δ.1
  chart_eq : ∀ (s : ℝ) w, chart Δ (Circle.exp (2 * π * (s + τ)), w) =
    piecePoint K Δ.1 (triangleRim a v c s) (φ Δ w)

namespace IsCornerRim

variable {chart : Triangle (restrict K X) → ℂ × Circle → E}
  {φ : Triangle (restrict K X) → Circle → E} {Δ : Triangle (restrict K X)} {a v c : E} {τ : ℝ}
  (hr : IsCornerRim chart φ Δ a v c τ) (hcard : ∀ r ∈ (restrict K X).faces, r.card ≤ 3)
  (hφ' : BijOn (φ Δ) univ (levelFibre K X Δ.1))
include hr

theorem set_eq : ({a, v, c} : Finset E) = Δ.1 := (Finset.insert_comm a v {c}).trans hr.eq

theorem mem_facesAt : ({v, a, c} : Finset E) ∈ facesAt K X v 3 :=
  ⟨hr.eq ▸ Δ.2.1, by simp, hr.eq ▸ Δ.2.2⟩

include hcard hφ'

/-- A point of the third is in the corner at its place over its point of the fibre. -/
theorem point_spec {s : ℝ} (hs : s ∈ Icc (1 / 6) (1 / 2)) (w : Circle) :
    chart Δ (Circle.exp (2 * π * (s + τ)), w) ∈ cornerPiece K X v ∩ levelPiece K X {v, a, c} ∧
      pathPlace K {v, a, c} {v, a} {v, c} (chart Δ (Circle.exp (2 * π * (s + τ)), w)) =
        3 * s - 1 / 2 ∧
      fibrePoint K {v, a, c} (chart Δ (Circle.exp (2 * π * (s + τ)), w)) = φ Δ w := by
  have h := rimPoint_spec hcard (hr.set_eq ▸ Δ.2.1) hr.ne₁ hr.ne₂ hr.ne₃ hs
    (hr.set_eq.symm ▸ hφ'.mapsTo (mem_univ w))
  rw [hr.set_eq, ← hr.chart_eq, ← hr.eq] at h
  exact h

/-- A point of the rim in the corner has its parameter in a translate of the third. -/
theorem exists_int_of_mem_cornerPiece
    (hb : InjOn (chart Δ) (closedBall 0 1 ×ˢ univ)) (hmaps : MapsTo (chart Δ)
      (closedBall 0 1 ×ˢ univ) (levelPiece K X Δ.1)) {t : ℝ} {w : Circle}
    (hy : chart Δ (Circle.exp (2 * π * t), w) ∈ cornerPiece K X v) :
    ∃ k : ℤ, t - τ - k ∈ Icc (1 / 6 : ℝ) (1 / 2) := by
  have hmem : ∀ (r : ℝ) (u : Circle), ((Circle.exp (2 * π * r) : ℂ), u) ∈
      closedBall (0 : ℂ) 1 ×ˢ (univ : Set Circle) := fun r u =>
    ⟨mem_closedBall_zero_iff.2 (Circle.norm_coe _).le, trivial⟩
  obtain ⟨⟨s, z⟩, ⟨hs, hz⟩, e⟩ := (cornerPiece_inter_levelPiece_triangle hcard
    (hr.set_eq ▸ Δ.2.1) hr.ne₁ hr.ne₂ hr.ne₃).subset ⟨hy, hr.set_eq ▸ hmaps (hmem t w)⟩
  obtain ⟨u, -, rfl⟩ := hφ'.surjOn (hr.set_eq ▸ hz)
  simp only [hr.set_eq, ← hr.chart_eq] at e
  obtain ⟨k, hk⟩ := exists_int_of_exp_turns_eq
    (Subtype.ext (Prod.ext_iff.1 (hb (hmem _ _) (hmem _ _) e)).1)
  exact ⟨-k, by push_cast; rw [show t - τ - -(k : ℝ) = s by linarith]; exact hs⟩

variable [Nonempty (Triangle (restrict K X))] {ε : (restrict K X).RegionOrientation} {F : (restrict K X).GermFrame}
  {A : E → Bool → Set E} {ends : ∀ v, facesAt K X v 3 → Bool → facesAt K X v 2}
  {reg : RowBlock ε F → Set E} {face : RowJoint ε F → Set E}
  {coord : RowBlock ε F → Fin 5 → E → ℂ × ℝ} {rim : RowBlock ε F → Fin 10 → Set E}
  {angle : RowBlock ε F → Fin 10 → E → Circle}
  {P : ∀ ξ, UsedPicture (blockPattern ε F ξ).arcs (blockFingers ε F ξ) (blockArcSet ε F ξ)
    (reg ξ) (fun k => face (blockSide ε F ξ k).1) (coord ξ) (rim ξ) (angle ξ)}
  {lo hi : RowBlock ε F → Fin 10 → ℝ} {place turn : RowBlock ε F → Fin 10 → ℝ → ℝ}
  {base : RowBlock ε F → Fin 10 → E → Circle}
  (hC : IsRowCharts P A φ chart lo hi place turn base)
  (h : IsCornerPictures K X ε F A ends reg face coord rim angle P)
include hC h

/-- **A band at the corner lies in one third.** -/
theorem exists_shift {ξ : RowBlock ε F} (hv : blockVertex ε F ξ = v) {j : Fin 10}
    (hj : j ∈ blockArcSet ε F ξ) (hΔ : (arcStrand ε F ξ j).1 = Δ) :
    ∃ k : ℤ, lo ξ j < hi ξ j ∧ lo ξ j - τ - k ∈ Icc (1 / 6 : ℝ) (1 / 2) ∧
      hi ξ j - τ - k ∈ Icc (1 / 6 : ℝ) (1 / 2) := by
  obtain ⟨hle, -, -, hp₀, hp₁⟩ := hC.segment ξ j hj
  have hlt : lo ξ j < hi ξ j := hle.lt_of_ne fun e => by rw [e] at hp₀; linarith
  have hat : ∀ t ∈ Icc (lo ξ j) (hi ξ j), ∃ k : ℤ, t - τ - k ∈ Icc (1 / 6 : ℝ) (1 / 2) :=
    fun t ht => hr.exists_int_of_mem_cornerPiece hcard hφ' (hC.bijOn_chart Δ).injOn
      (hC.bijOn_chart Δ).mapsTo (w := 1)
      (hv ▸ h.reg_subset ξ (hΔ ▸ (hC.mem_rim ξ j hj t ht 1 _ rfl).1))
  obtain ⟨k, hk⟩ := hat _ (left_mem_Icc.2 hle)
  refine ⟨k, hlt, hk, ⟨by linarith [hk.1], not_lt.1 fun hgt => ?_⟩⟩
  have h0 : lo ξ j - τ - k ≤ min (hi ξ j - τ - k) (2 / 3) :=
    le_min (by linarith) (by linarith [hk.2])
  obtain ⟨m, hm₁, hm₂⟩ := hat (τ + k + min (hi ξ j - τ - k) (2 / 3))
    ⟨by linarith,
     by linarith [min_le_left (hi ξ j - τ - k) (2 / 3)]⟩
  have h1 : (1 / 2 : ℝ) < min (hi ξ j - τ - k) (2 / 3) := lt_min hgt (by norm_num)
  have h2 := min_le_right (hi ξ j - τ - k) (2 / 3)
  have e1 : ((k : ℝ) < m) := by linarith
  have e2 : ((m : ℝ) < k + 1) := by linarith
  norm_cast at e1 e2
  omega

/-- **The bands at the corner cover the third.** -/
theorem exists_band {s : ℝ} (hs : s ∈ Icc (1 / 6 : ℝ) (1 / 2)) :
    ∃ ξ, blockVertex ε F ξ = v ∧ ∃ j ∈ blockArcSet ε F ξ, (arcStrand ε F ξ j).1 = Δ ∧
      ∃ k : ℤ, lo ξ j - τ - k ∈ Icc (1 / 6 : ℝ) (1 / 2) ∧
        hi ξ j - τ - k ∈ Icc (1 / 6 : ℝ) (1 / 2) ∧ s ∈ Icc (lo ξ j - τ - k) (hi ξ j - τ - k) := by
  obtain ⟨hy, -, -⟩ := hr.point_spec hcard hφ' hs 1
  obtain ⟨ξ, hv, hξ⟩ := h.cover v
    ((restrict K X).down_closed Δ.2.1 (hr.eq ▸ Finset.singleton_subset_iff.2 (by simp))
      (Finset.singleton_nonempty v)) _ hy.1
  obtain ⟨j, hj, hΔ, t, ht, e⟩ := hC.chart_region ξ Δ _ 1 (Circle.norm_coe _).le hξ
  obtain ⟨k, -, hk₀, hk₁⟩ := hr.exists_shift hcard hφ' hC h hv hj hΔ
  obtain ⟨m, hm⟩ := exists_int_of_exp_turns_eq (Subtype.ext e)
  obtain rfl : k = -m := by
    have e1 : ((k : ℝ) < -m + 1) := by linarith [hk₀.1, ht.1, hs.2]
    have e2 : (-(m : ℝ) < k + 1) := by linarith [hk₁.2, ht.2, hs.1]
    norm_cast at e1 e2
    omega
  refine ⟨ξ, hv, j, hj, hΔ, -m, hk₀, hk₁, ?_⟩
  push_cast
  constructor <;> linarith [ht.1, ht.2]

variable (hK : IsSpineComplex (restrict K X))
include hK

/-- **An end of a band at the finger of an edge**: the near end at the start of the third, at the
edge to `a`, the far one at its end, at the edge to `c`. -/
theorem edge_end {ξ : RowBlock ε F} (hv : blockVertex ε F ξ = v) {j : Fin 10}
    (hj : j ∈ blockArcSet ε F ξ) (hΔ : (arcStrand ε F ξ j).1 = Δ) {up : Bool} {y : E}
    (hk : ((blockPattern ε F ξ).endAt j up).1 ∈ blockFingers ε F ξ)
    (e : fingerKey ε F ξ ((blockPattern ε F ξ).endAt j up).1 = .inr (v, y)) {k : ℤ}
    (hlo : lo ξ j - τ - k ∈ Icc (1 / 6 : ℝ) (1 / 2))
    (hhi : hi ξ j - τ - k ∈ Icc (1 / 6 : ℝ) (1 / 2)) :
    (up = false ∧ y = a ∧ lo ξ j - τ - k = 1 / 6) ∨
      (up = true ∧ y = c ∧ hi ξ j - τ - k = 1 / 2) := by
  set l := ((blockPattern ε F ξ).endAt j up).1 with hl
  set m := ((blockPattern ε F ξ).endAt j up).2 with hm
  have hface := h.face_eq_levelFibre hk e
  -- a point of the face on the circle of the slot
  obtain ⟨z, hz, hcz⟩ := h.slotHoles_subset_image hk e
    (slotCircle_subset_holes m (mem_slotCircle_iff.2 ⟨1, norm_one, rfl⟩) :
      (slotPoint m 1, (-1 : ℝ)) ∈ slotHoles (trueSlots K X ε F ξ l))
  have hzr := h.face_subset ξ l hk hz
  have hzj : z ∈ rim ξ j := (P ξ).mem_rim_of_slotCircle hk hj (up := up) (m := m)
    (by rw [BlockPattern.arcs_endAt]) ⟨hzr, hz⟩
    (hcz ▸ mem_slotCircle_iff.2 ⟨1, norm_one, rfl⟩)
  obtain ⟨_, _, _, _, -, -, -, -, -, -, -, -, hiff, -⟩ :=
    h.segment ξ ⟨j, (mem_blockArcSet ε F ξ).1 hj⟩ ⟨Δ.1, Δ.2.1, hv ▸ hr.eq ▸ by simp, Δ.2.2⟩
      (congrArg Subtype.val hΔ).symm
  have hzΔ : z ∈ levelPiece K X Δ.1 := ((hiff z).1 hzj).1.2
  obtain ⟨⟨p, w⟩, hp, rfl⟩ := (hC.bijOn_chart Δ).surjOn hzΔ
  obtain ⟨j', hj', hΔ', t, ht, rfl⟩ :=
    hC.chart_region ξ Δ p w (mem_closedBall_zero_iff.1 hp.1) hzr
  subst hΔ'
  obtain ⟨-, hzj', hpic⟩ := hC.mem_rim ξ j' hj' t ht w _ rfl
  obtain rfl : j = j' := (P ξ).eq_of_mem_rim hj hj' hzr hzj hzj'
  obtain ⟨up', m', hend, -, hs⟩ := (P ξ).exists_slot_place hk hj hzr hzj hz hpic
  rw [BlockPattern.arcs_endAt] at hend
  obtain rfl : up' = up := by
    by_contra hne
    refine (blockPattern ε F ξ).finger_ne j ?_
    cases up <;> cases up' <;> first | exact absurd rfl hne |
      exact hl.symm.trans (congrArg Prod.fst hend).symm |
      exact (congrArg Prod.fst hend).trans hl
  -- its parameter is at an end of the third
  have hs' : t - k - τ ∈ Icc (1 / 6 : ℝ) (1 / 2) :=
    ⟨by linarith [hlo.1, ht.1], by linarith [hhi.2, ht.2]⟩
  obtain ⟨hy', hpl, -⟩ := hr.point_spec hcard hφ' hs' w
  rw [show Circle.exp (2 * π * (t - k - τ + τ)) = Circle.exp (2 * π * t) from
    Circle.exp_eq_exp.2 ⟨-k, by push_cast; ring⟩] at hy' hpl
  obtain ⟨hA, hB, -, hu⟩ := pair_mem_facesAt hr.mem_facesAt
  have hvy : ({v, y} : Finset E) ∈ (restrict K X).faces :=
    (isNode_of_fingerKey ε F hK hk e).elim
      (fun hs => by
        obtain ⟨s, hs', hv', hy''⟩ := exists_face_of_isSingularEdge hs
        exact (restrict K X).down_closed hs' (by simp [Finset.insert_subset_iff, hv', hy''])
          ⟨v, by simp⟩)
      fun hreg => hreg.2.1
  have hzf := hface ▸ hz
  have hne := (isNode_of_fingerKey ε F hK hk e).ne
  have hye : y = a ∨ y = c := by
    have := subset_of_mem_levelFibre hvy hcard ⟨hzf, hy'.2⟩ (show y ∈ ({v, y} : Finset E) by simp)
    simpa [hne.symm] using this
  obtain ⟨-, -, -, hp₀, hp₁⟩ := hC.segment ξ j hj
  rcases hye with rfl | rfl
  · have h0 := (mem_levelFibre_iff_pathPlace hcard hr.mem_facesAt hA hB hu hy').1 hzf
    rw [hpl] at h0
    have hts : t = lo ξ j := by linarith [ht.1, hlo.1]
    refine .inl ⟨?_, rfl, by linarith⟩
    rw [hts] at hs
    cases up'
    · rfl
    · norm_num [uprightParam] at hs; linarith
  · have h1 := (mem_levelFibre_iff_pathPlace hcard hr.mem_facesAt hB hA
      (by rw [Finset.union_comm, hu]) hy').1 hzf
    rw [pathPlace_swap, hpl] at h1
    have hts : t = hi ξ j := by linarith [ht.2, hhi.2]
    refine .inr ⟨?_, rfl, by linarith⟩
    rw [hts] at hs
    cases up'
    · norm_num [uprightParam] at hs; linarith
    · rfl

/-- **At an end of the third a band has an end at the finger of the edge**, with the place of the
bottom of the cone. -/
theorem exists_edge_end {ξ : RowBlock ε F} (hv : blockVertex ε F ξ = v) {j : Fin 10}
    (hj : j ∈ blockArcSet ε F ξ) (hΔ : (arcStrand ε F ξ j).1 = Δ) {k : ℤ} (up : Bool)
    (ht : cond up (hi ξ j) (lo ξ j) - τ - k = cond up (1 / 2) (1 / 6)) :
    ((blockPattern ε F ξ).endAt j up).1 ∈ blockFingers ε F ξ ∧
      fingerKey ε F ξ ((blockPattern ε F ξ).endAt j up).1 = .inr (v, cond up c a) ∧
      place ξ j (cond up (hi ξ j) (lo ξ j)) = uprightParam up faceHeight := by
  set t := cond up (hi ξ j) (lo ξ j)
  obtain ⟨hle, -, -, hp₀, hp₁⟩ := hC.segment ξ j hj
  have htI : t ∈ Icc (lo ξ j) (hi ξ j) := by cases up <;> simp [t, hle]
  set s := (cond up (1 / 2) (1 / 6) : ℝ)
  have hsI : s ∈ Icc (1 / 6 : ℝ) (1 / 2) := by cases up <;> norm_num [s]
  obtain ⟨hy, hpl, -⟩ := hr.point_spec hcard hφ' hsI 1
  rw [show Circle.exp (2 * π * (s + τ)) = Circle.exp (2 * π * t) from
    Circle.exp_eq_exp.2 ⟨-k, by push_cast; linear_combination (2 * π) * (-ht)⟩] at hy hpl
  subst hΔ
  obtain ⟨hreg, hzj, hpic⟩ := hC.mem_rim ξ j hj t htI 1 _ rfl
  obtain ⟨hA, hB, -, hu⟩ := pair_mem_facesAt hr.mem_facesAt
  set z := chart (arcStrand ε F ξ j).1 ((Circle.exp (2 * π * t) : ℂ), 1)
  have hzf : z ∈ levelFibre K X {v, cond up c a} := by
    cases up
    · exact (mem_levelFibre_iff_pathPlace hcard hr.mem_facesAt hA hB hu hy).2
        (by rw [hpl]; norm_num [s])
    · exact (mem_levelFibre_iff_pathPlace hcard hr.mem_facesAt hB hA
        (by rw [Finset.union_comm, hu]) hy).2 (by rw [pathPlace_swap, hpl]; norm_num [s])
  have hn : IsNode (restrict K X) v (cond up c a) := by
    have hf : ({v, cond up c a} : Finset E) ∈ (restrict K X).faces := by
      cases up
      exacts [hA.1, hB.1]
    have hne : v ≠ cond up c a := by
      cases up
      exacts [hr.ne₁.symm, hr.ne₃]
    by_cases hs : (restrict K X).IsSingularEdge v (cond up c a)
    exacts [.inl hs, .inr ⟨hne, hf, hs⟩]
  obtain ⟨⟨η, l⟩, hl, e⟩ := (existsUnique_fingerKey_node ε F hK hn).exists
  have hη := (fst_eq_blockVertex ε F hl e).symm
  have hzη : z ∈ face (blockSide ε F η l).1 := h.face_eq_levelFibre hl e ▸ hzf
  -- the face of the edge is that of a finger of this block
  obtain ⟨i, hi', hic⟩ : ∃ i ∈ blockFingers ε F ξ,
      (blockSide ε F ξ i).1 = (blockSide ε F η l).1 := by
    by_cases hne : ξ = η
    · subst hne; exact ⟨l, hl, rfl⟩
    obtain ⟨c', hzc, ⟨i, hi', hic⟩, i', hi'', hic'⟩ := h.meet ξ η hne (hv.trans hη.symm) z
      ⟨hreg, h.face_subset η l hl hzη⟩
    refine ⟨i, hi', hic.trans ?_⟩
    rw [← hic', show l = i' from (P η).eq_of_mem_faces hl hi'' (h.face_subset η l hl hzη) hzη
      (show z ∈ face (blockSide ε F η i').1 by rw [hic']; exact hzc)]
  obtain ⟨up', m', hend, -, hs⟩ := (P ξ).exists_slot_place hi' hj hreg hzj
    (show z ∈ face (blockSide ε F ξ i).1 by rw [hic]; exact hzη) hpic
  rw [BlockPattern.arcs_endAt] at hend
  obtain rfl : up' = up := by
    cases up <;> cases up' <;> simp only [t, cond_true, cond_false] at hs <;> first | rfl |
      (norm_num [uprightParam] at hs; linarith)
  have hieq : ((blockPattern ε F ξ).endAt j up').1 = i := congrArg Prod.fst hend
  rw [hieq]
  refine ⟨hi', ?_, hs⟩
  -- both fingers have the face of the edge, so one is the other
  by_cases hb : (blockSide ε F ξ i).2 = (blockSide ε F η l).2
  · have := (existsUnique_blockSide ε F hK _).unique (y₁ := (ξ, i)) (y₂ := (η, l))
      ⟨hi', Prod.ext hic hb⟩ ⟨hl, rfl⟩
    rw [Prod.mk.injEq] at this
    rw [this.1, this.2]
    exact e
  · have hside : blockSide ε F ξ i = ((blockSide ε F η l).1, !(blockSide ε F η l).2) :=
      Prod.ext hic (by cases h₁ : (blockSide ε F ξ i).2 <;> cases h₂ : (blockSide ε F η l).2 <;>
        simp_all)
    have e' : fingerKey ε F ξ i = .inr (cond up' c a, v) := by
      rw [← sideKey_blockSide ε F hK hi', hside]
      exact sideKey_other ε F ((sideKey_blockSide ε F hK hl).trans e)
    exact absurd ((fst_eq_blockVertex ε F hi' e').trans hv) hn.ne.symm

end IsCornerRim

end Canon.ShadowRow

end
