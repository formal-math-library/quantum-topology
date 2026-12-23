import Canon.CobordismSingularities.Structured.Proofs.Excision.Comparison.MovedPoints
import Canon.CobordismSingularities.Structured.Proofs.Excision.Comparison.MovedWallValues

/-!
# Walls of moved configurations over their points

Over a folded point of a family of configurations the moves of the strata are products at the
points of its walls, injective on them and on the vectors there.  So the walls composed with the
moves are wall maps and moved values over points of links are values over the moved point.

## Main results

* `IsConfigMove.isMovedAt`: moves at a folded point.
* `IsConfigMove.isWalls_moveRep`: moved walls are wall maps.
* `IsConfigMove.isOver_moveRep`: moved values over points of links.
-/

open Set Canon Canon.Bordism HigherBord CobordismLow
open CobordismSingularities.Excision (timeBox)
open scoped Topology

noncomputable section

namespace CobordismSingularities.Structured.Excision

variable {n k m : ℕ} {X : ConfigShape n k} {K : Fin n → ℕ} {Q : Type} [TopologicalSpace Q]
  {v : Q → ConfigMember X m K} {q : Q} {β : Fin m}

/-- A point of a wall has the radial coordinate of the wall zero. -/
theorem IsConfigFamily.wallPoint_radial (hv : IsConfigFamily v) (hk : k ≤ n) {i : Fin k}
    {x : Ambient n} {r : StratumRep X i.succ} (hz : (x, mkValue i.succ r) ∈ memberStrata (v q) β)
    {j : ℕ} {w : ((ℕ → ℝ) × Ambient n) × ((ℕ → ℝ) × (ℕ → ℝ))} (hw : w ∈ r.walls j) :
    w.2.1 (radialCoord k i) + x.1 (radialCoord k i) = 0 := by
  rw [((hv.walls_memberStrata hk hz).1.support j w hw _
      fun ⟨p, hp⟩ ↦ linkCoord_ne_radialCoord i.isLt p hp).1,
    hv.memberStrata_support hz (CobordismSingularities.Excision.radialCoord_notMem i), add_zero]

/-- The vector of a wall over a folded point is in the span of the vectors at the point of the
wall. -/
theorem IsConfigFamily.exists_span_wallVector (hv : IsConfigFamily v) (hk : k ≤ n) {i : Fin k}
    {x : Ambient n} {r : StratumRep X i.succ} (hz : (x, mkValue i.succ r) ∈ memberStrata (v q) β)
    {j : Fin ((i : ℕ) + 1)} {e pt W : ℕ → ℝ} {U : Ambient n}
    {rL r' : StratumRep X (j.castLE (Nat.succ_le_succ i.isLt.le))}
    (hover : IsOver (r.addRadial k) e rL pt r') (hw : ((e, U), (pt, W)) ∈ r.walls j)
    (hU : U ∈ Submodule.span ℝ (range rL.vec)) :
    wallVector r W U ∈ Submodule.span ℝ (range r'.vec) := by
  obtain ⟨hwalls, -⟩ := hv.walls_memberStrata hk hz
  obtain ⟨c, hc⟩ := Submodule.mem_span_range_iff_exists_fun ℝ |>.1 hU
  obtain ⟨W', hW', hsum⟩ := (hwalls.addRadial k).exists_sum hover.offset Finset.univ c
    (U := rL.vec) (E := r'.vec) fun d _ ↦ hover.vec d
  rw [hc] at hW' hsum
  obtain rfl : W = W' := congrArg Prod.snd (hwalls.unique j _ hw _ hW' rfl)
  rw [show wallVector r W U = ∑ d, c d • r'.vec d from hsum.symm]
  exact Submodule.sum_mem _ fun d _ ↦ Submodule.smul_mem _ _
    (Submodule.subset_span (mem_range_self d))

namespace IsConfigMove

variable {b : Q → FamilyMember n m K} {foot : Ambient n → Q → Ambient n}
  {ψ : Q → ℕ → Ambient n → Ambient n} {D : Q → ℕ → Ambient n → Ambient n →ₗ[ℝ] Ambient n}
  (h : IsConfigMove v b foot ψ D) (hv : IsConfigFamily v)
include h hv

/-- **Moves at a folded point** are products at the points of its walls and stay in the
coordinates of the strata. -/
theorem isMovedAt (hk : k ≤ n) {i : Fin k} {x : Ambient n} {r : StratumRep X i.succ}
    (hz : (x, mkValue i.succ r) ∈ memberStrata (v q) β) {ε : ℝ}
    (he : HasMoveWidth v ψ D q x.2 ε) : IsMovedAt r (ψ q) (D q) ε x where
  vec_zero d hd := ((hv.frame_memberStrata hk hz).2.1 d).2 hd
  point_support p hp := hv.memberStrata_support hz hp
  vec_support d p hp := hv.vec_eq_zero hk hz d hp
  move_support p hp := h.support β q _ hz p hp
  wall_support j w hw p hp := by
    obtain ⟨⟨e, U⟩, pt, V⟩ := w
    have hj : j ≤ i := not_lt.1 fun hlt ↦ by
      simp [(hv.walls_memberStrata hk hz).1.empty j hlt] at hw
    obtain ⟨rL, r', -, -, -, hy⟩ :=
      hv.exists_wallPoint hk hz (j := ⟨j, Nat.lt_succ_of_le hj⟩) hw
    exact h.support β q _ hy p hp
  product j w hw := by
    have h0 := hv.wallPoint_radial hk hz hw
    obtain ⟨⟨e, U⟩, pt, V⟩ := w
    have hj : j ≤ i := not_lt.1 fun hlt ↦ by
      simp [(hv.walls_memberStrata hk hz).1.empty j hlt] at hw
    obtain ⟨rL, r', -, -, -, hy⟩ :=
      hv.exists_wallPoint hk hz (j := ⟨j, Nat.lt_succ_of_le hj⟩) hw
    exact (he.band β i _ hy rfl hj).2 h0

/-- The linear maps are injective on the vectors of a folded point. -/
theorem injOn_span (hk : k ≤ n) {j : Fin (k + 1)} {x : Ambient n} {r : StratumRep X j}
    (hz : (x, mkValue j r) ∈ memberStrata (v q) β) :
    InjOn (D q j x) (Submodule.span ℝ (range r.vec) : Submodule ℝ (Ambient n)) := by
  intro u hu u' hu' he
  obtain ⟨c, hc⟩ := Submodule.mem_span_range_iff_exists_fun ℝ |>.1
    (Submodule.sub_mem _ hu hu')
  have hvec : ∀ d : Fin n, n - (j : ℕ) ≤ d → r.vec d = 0 := fun d hd ↦
    ((hv.frame_memberStrata hk hz).2.1 d).2 hd
  have hsum : ∀ f : Ambient n →ₗ[ℝ] Ambient n,
      ∑ d : Fin (n - (j : ℕ)), c (d.castLE (Nat.sub_le _ _)) •
        f (r.vec (d.castLE (Nat.sub_le _ _))) = f (u - u') := fun f ↦ by
    rw [← hc, map_sum]
    refine Fintype.sum_of_injective (Fin.castLE (Nat.sub_le n (j : ℕ))) (Fin.castLE_injective _)
      _ _ (fun d hd ↦ ?_) fun _ ↦ (map_smul f _ _).symm
    rw [hvec d (le_of_not_gt fun hlt ↦ hd ⟨⟨d, hlt⟩, rfl⟩), smul_zero, map_zero]
  have hli := h.linearIndependent β q _ hz j r rfl
  have hzero := Fintype.linearIndependent_iff.1 hli
    (fun d ↦ c (d.castLE (Nat.sub_le _ _)))
    ((hsum (D q j x)).trans (by rw [map_sub, he, sub_self]))
  refine sub_eq_zero.1 ((hsum LinearMap.id).symm.trans (Finset.sum_eq_zero fun d _ ↦ ?_))
  rw [hzero d, zero_smul]

/-- **Moved walls are wall maps.** -/
theorem isWalls_moveRep (hX : IsLinkData X) (hk : k ≤ n) {i : Fin k} {x : Ambient n}
    {r : StratumRep X i.succ} (hz : (x, mkValue i.succ r) ∈ memberStrata (v q) β) :
    IsWalls i (moveRep k (ψ q) (D q) x r) := by
  obtain ⟨ε, -, hev⟩ := h.exists_moveWidth hv (q₀ := (x.2, q))
    (hv.mem_timeBox_of_mem_memberStrata hz)
  obtain ⟨hwalls, -⟩ := hv.walls_memberStrata hk hz
  have hjle : ∀ {j : ℕ} {w}, w ∈ r.walls j → j < (i : ℕ) + 1 := fun {j w} hw ↦
    Nat.lt_succ_of_le (not_lt.1 fun hlt ↦ by simp [hwalls.empty j hlt] at hw)
  refine Excision.isWalls_moveRep hwalls (h.isMovedAt hv hk hz hev.self_of_nhds)
    (fun j w hw w' hw' he ↦ ?_) fun j w hw w' hw' hpt he ↦ ?_
  · obtain ⟨⟨e, U⟩, pt, V⟩ := w
    obtain ⟨⟨e', U'⟩, pt', V'⟩ := w'
    obtain ⟨rL, r', -, -, -, hy⟩ := hv.exists_wallPoint hk hz (j := ⟨j, hjle hw⟩) hw
    obtain ⟨rL', r'', -, -, -, hy'⟩ := hv.exists_wallPoint hk hz (j := ⟨j, hjle hw⟩) hw'
    exact add_right_cancel (congrArg Prod.fst (h.inj β q _ hy _ hy' rfl he) :)
  · obtain ⟨⟨e, U⟩, pt, V⟩ := w
    obtain ⟨⟨e', U'⟩, pt', V'⟩ := w'
    obtain rfl : pt = pt' := hpt
    obtain ⟨rL, r', hrL, hU, hover, hy⟩ := hv.exists_wallPoint hk hz (j := ⟨j, hjle hw⟩) hw
    obtain ⟨rL', r'', hrL', hU', hover', -⟩ := hv.exists_wallPoint hk hz (j := ⟨j, hjle hw⟩) hw'
    have hee : e' = e :=
      congrArg Prod.fst (hwalls.injective j _ hover'.offset _ hover.offset rfl rfl :)
    subst hee
    obtain ⟨g, rfl⟩ := hX.exists_smul i r.frame _ _ rL rL' hrL hrL'
    exact h.injOn_span hv hk hy (hv.exists_span_wallVector hk hz hover hw hU)
      (hv.exists_span_wallVector hk hz hover hw' (span_range_padSMul_le g rL.vec hU')) he

/-- At the points of walls over a point of a positive codimension the moves fix its radial
vector. -/
theorem map_radial_wallPoint (hk : k ≤ n) {j : Fin (k + 1)} (hj : 0 < (j : ℕ)) {x : Ambient n}
    {r : StratumRep X j} (hz : (x, mkValue j r) ∈ memberStrata (v q) β) {j' : ℕ}
    {w : ((ℕ → ℝ) × Ambient n) × ((ℕ → ℝ) × (ℕ → ℝ))} (hw : w ∈ r.walls j') :
    D q j' (w.2.1 + x.1, x.2) ((Pi.single (radialCoord k ((j : ℕ) - 1)) 1, 0) : Ambient n) =
      (Pi.single (radialCoord k ((j : ℕ) - 1)) 1, 0) := by
  obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.2 (show j ≠ 0 from fun e ↦ by simp [e] at hj)
  have h0 := hv.wallPoint_radial hk hz hw
  obtain ⟨⟨e, U⟩, pt, V⟩ := w
  have hj' : j' ≤ i := not_lt.1 fun hlt ↦ by
    simp [(hv.walls_memberStrata hk hz).1.empty j' hlt] at hw
  obtain ⟨rL, r', -, -, -, hy⟩ :=
    hv.exists_wallPoint hk hz (j := ⟨j', Nat.lt_succ_of_le hj'⟩) hw
  obtain ⟨ε, -, hp⟩ := h.exists_isProductMove hv hy (i := i) hj' h0
  rw [show ((i.succ : Fin (k + 1)) : ℕ) - 1 = i by simp]
  exact hp.map_radial

/-- **Moved values over points of links.** Below the width a value over a point of a link at a
height moves to the value over the moved point. -/
theorem isOver_moveRep (hX : IsLinkData X) (hk : k ≤ n) {i : Fin k} {x : Ambient n}
    {r : StratumRep X i.succ} (hz : (x, mkValue i.succ r) ∈ memberStrata (v q) β) {ε : ℝ}
    (he : HasMoveWidth v ψ D q x.2 ε) {j : Fin ((i : ℕ) + 1)} {e pt : ℕ → ℝ}
    {rL r' : StratumRep X (j.castLE (Nat.succ_le_succ i.isLt.le))}
    (hover : IsOver (r.addRadial k) e rL pt r') (hrL : (e, rL) ∈ X.link i r.frame j) {a : ℝ}
    (ha : 0 ≤ a) (haε : a < ε) :
    IsOver ((moveRep k (ψ q) (D q) x r).addRadial k) e rL
      ((ψ q j (pt + x.1, x.2)).1 - (ψ q ((i : ℕ) + 1) x).1)
      (moveRep k (ψ q) (D q) (pt + (Pi.single (radialCoord k i) a + x.1), x.2) r') := by
  have hm := h.isMovedAt hv hk hz he
  obtain ⟨hwalls, -⟩ := hv.walls_memberStrata hk hz
  refine Excision.isOver_moveRep hwalls hm hover (hX.vec_eq_zero i r.frame j e rL hrL) ha haε
    fun hj j' w hw ↦ ?_
  -- the point at the height is a point of the stratum
  have hmem : ((pt + (Pi.single (radialCoord k i) a + x.1), x.2),
      mkValue (j.castLE (Nat.succ_le_succ i.isLt.le)) r') ∈ memberStrata (v q) β := by
    refine (he.collar β i ((pt + (Pi.single (radialCoord k i) a + x.1), x.2),
      mkValue (j.castLE (Nat.succ_le_succ i.isLt.le)) r') rfl
      (show (j : ℕ) ≤ i from Nat.lt_succ_iff.1 j.isLt) ?_).2
      ⟨_, hz, r, rfl, a, ha, j, e, rL, hrL, pt, r', hover, rfl, rfl⟩
    have h0 := hv.wallPoint_radial hk hz (j := (j : ℕ)) (w := ((e, 0), (pt, 0))) hover.offset
    show pt (radialCoord k i) + ((Pi.single (radialCoord k i) a : ℕ → ℝ) (radialCoord k i) +
      x.1 (radialCoord k i)) < ε
    rw [Pi.single_eq_same]
    simp only at h0
    linarith
  exact h.map_radial_wallPoint hv hk hj hmem hw

end IsConfigMove

end CobordismSingularities.Structured.Excision
