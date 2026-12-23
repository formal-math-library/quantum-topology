import Canon.Bridge.Proofs.Skein.Ribbon.SliceMove.TurningPlan

/-!
# The pieces of the move of a cup or a cap

A plan gives pieces of the strands with displacements: graphs over the heights away from the turning
point and one piece over the horizontal coordinate around it. Where two pieces share points their
displacements agree, and every point is carried to the point of the target at its new height.

## Main results

* `RibbonSkein.OtherBridge.TurnPlan.exists_assoc`, `RibbonSkein.OtherBridge.TurnPlan.exists_piece`:
  pieces and strands.
* `RibbonSkein.OtherBridge.TurnPlan.agree`: the displacements agree on common points.
-/

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace RibbonSkein.OtherBridge

open Canon (TangleEnd ClosedEmbeddedRibbonGraph SlicedTangle)
open Canon.Skein (RibbonPicture RibbonPoint SpacePicture columnBox coord openColumn)
open SliceIndex

universe u v w

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type w} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {φ : EuclideanSpace ℝ (Fin 3) → M} {T : ClosedEmbeddedRibbonGraph κ Coupon I M}
  {x : SlicedTangle.Slice κ Coupon} {a b η : ℝ} {Q : SpacePicture κ Coupon}

namespace TurnPlan

variable (D : TurnPlan φ T x a b η Q)

/-- The maps of the heights of the strands. -/
abbrev G : SliceIndex x 2 → ℝ → ℝ := strandMaps D.g D.G₀

/-- The changes of height of the graphs over the heights. -/
abbrev change : SliceIndex x 2 → ℝ → ℝ := strandMaps D.g D.g₀

/-- The straight ends. -/
def band (_D : TurnPlan φ T x a b η Q) : Set ℝ := Icc a (a + η) ∪ Icc (b - η) b

/-- The heights of a graph over the heights. -/
def graphRange (i : SliceIndex x 2) : Set ℝ :=
  armRange a b D.f (armHeight D.Hp D.x₀ (D.reach / 8)) i

/-- The first coordinate of a piece: none stands for the piece at the turning point. -/
def lo (n : Option (SliceIndex x 2)) : ℝ :=
  n.elim (D.x₀ - D.reach / 2)
    (bound a fun j => min (armHeight D.Hp D.x₀ (D.reach / 4) j) D.f)

/-- The last coordinate of a piece. -/
def hi (n : Option (SliceIndex x 2)) : ℝ :=
  n.elim (D.x₀ + D.reach / 2)
    (bound b fun j => max (armHeight D.Hp D.x₀ (D.reach / 4) j) D.f)

/-- The pieces as curves. -/
def path (n : Option (SliceIndex x 2)) : ℝ → EuclideanSpace ℝ (Fin 3) :=
  n.elim (turnPath D.Hp D.Zp) D.P

/-- The displacement of the piece at the turning point. -/
def turnDisp (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  turnPath D.Hq D.Zq (t + (D.xs - D.x₀)) - turnPath D.Hp D.Zp t

/-- The displacement of a graph over the heights. -/
def armDisp (i : SliceIndex x 2) : ℝ → EuclideanSpace ℝ (Fin 3) :=
  strandDisp D.ψ (D.change i) (D.P i) (D.R i)

/-- The displacements of the pieces. -/
def disp (n : Option (SliceIndex x 2)) : ℝ → EuclideanSpace ℝ (Fin 3) :=
  n.elim D.turnDisp D.armDisp

/-- The slab is not empty and the turning values are inside. -/
theorem mem_slab : D.m ∈ Ioo a b ∧ D.m' ∈ Ioo a b := by
  have := D.target.eta_pos
  have := D.width_pos
  obtain ⟨h1, h2⟩ := D.below
  obtain ⟨h3, h4⟩ := D.above
  exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-- The direction is a sign. -/
theorem sign : (D.σ = 1 ∨ D.σ = -1) ∧ D.σ ≠ 0 ∧ D.σ * D.m < D.σ * D.f := by
  obtain ⟨⟨h1, h2⟩, -⟩ := D.mem_slab
  rcases D.face with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2] <;> refine ⟨?_, by norm_num, by linarith⟩
  exacts [Or.inl rfl, Or.inr rfl]

/-- The middle heights are between the turning value and the face. -/
theorem mem_mid {u : ℝ} :
    u ∈ uIcc D.m D.f ↔ D.σ * D.m ≤ D.σ * u ∧ D.σ * u ≤ D.σ * D.f :=
  mem_uIcc_iff_of_sign D.sign.1 D.sign.2.2

/-- The heights on an arm grow from the turning value, and stay short of the face. -/
theorem armHeight_lt {j : Fin 2} :
    D.σ * D.m < D.σ * armHeight D.Hp D.x₀ (D.reach / 8) j ∧
      D.σ * armHeight D.Hp D.x₀ (D.reach / 8) j < D.σ * armHeight D.Hp D.x₀ (D.reach / 4) j ∧
      D.σ * armHeight D.Hp D.x₀ (D.reach / 4) j < D.σ * D.f := by
  have hr := D.turn.pos
  have h0 : (0 : ℝ) ∈ Icc 0 D.reach := left_mem_Icc.2 hr.le
  have h8 : D.reach / 8 ∈ Icc 0 D.reach := ⟨by linarith, by linarith⟩
  have h4 : D.reach / 4 ∈ Icc 0 D.reach := ⟨by linarith, by linarith⟩
  have k1 := D.turn.strictMonoOn j h0 h8 (by linarith)
  simp only [mul_zero, add_zero, D.turn.height_top] at k1
  refine ⟨k1, D.turn.strictMonoOn j h8 h4 (by linarith), ?_⟩
  obtain ⟨k2, k3⟩ := abs_lt.1 (D.zone j _ h4).2.1
  have := D.below
  have := D.above
  have := D.target.eta_pos
  rcases D.face with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2] <;> linarith

/-- The heights of a graph over the heights on an arm. -/
theorem mem_graphRange_mid {j : Fin 2} {u : ℝ} : u ∈ D.graphRange (midIndex j) ↔
    D.σ * armHeight D.Hp D.x₀ (D.reach / 8) j ≤ D.σ * u ∧ D.σ * u ≤ D.σ * D.f :=
  mem_uIcc_iff_of_sign D.sign.1 (D.armHeight_lt.2.1.trans D.armHeight_lt.2.2)

/-- The heights of a piece over the heights on an arm. -/
theorem mem_piece_mid {j : Fin 2} {u : ℝ} :
    u ∈ Icc (D.lo (some (midIndex j))) (D.hi (some (midIndex j))) ↔
      D.σ * armHeight D.Hp D.x₀ (D.reach / 4) j ≤ D.σ * u ∧ D.σ * u ≤ D.σ * D.f :=
  mem_uIcc_iff_of_sign D.sign.1 D.armHeight_lt.2.2

/-- A graph over the heights runs through heights of its strand. -/
theorem graphRange_subset {i : SliceIndex x 2} : D.graphRange i ⊆ turnRange a b D.f D.m i := by
  rcases i with i | j | i
  · exact subset_rfl
  · intro u hu
    obtain ⟨h1, h2⟩ := D.mem_graphRange_mid.1 hu
    exact D.mem_mid.2 ⟨D.armHeight_lt.1.le.trans h1, h2⟩
  · exact subset_rfl

/-- A piece over the heights runs in the graph. -/
theorem piece_subset {i : SliceIndex x 2} :
    Icc (D.lo (some i)) (D.hi (some i)) ⊆ D.graphRange i := by
  rcases i with i | j | i
  · exact subset_rfl
  · intro u hu
    obtain ⟨h1, h2⟩ := D.mem_piece_mid.1 hu
    exact D.mem_graphRange_mid.2 ⟨D.armHeight_lt.2.1.le.trans h1, h2⟩
  · exact subset_rfl

/-- The graphs over the heights avoid the turning value. -/
theorem ne_top {j : Fin 2} {u : ℝ} (hu : u ∈ D.graphRange (midIndex j)) : u ≠ D.m := by
  rintro rfl
  exact (D.mem_graphRange_mid.1 hu).1.not_gt D.armHeight_lt.1

/-- The straight ends are away from the turning values. -/
theorem band_far {y : ℝ} (hy : y ∈ D.band) :
    D.g y = y ∧ D.bandWidth ≤ |y - D.m| ∧ y ≠ D.m' := by
  obtain ⟨h1, h2⟩ := D.below
  obtain ⟨h3, h4⟩ := D.above
  rcases hy with hy | hy
  · exact ⟨D.low hy.2, le_abs.2 (Or.inr (by linarith [hy.2])), fun h => by linarith [hy.2]⟩
  · exact ⟨D.high hy.1, le_abs.2 (Or.inl (by linarith [hy.1])), fun h => by linarith [hy.1]⟩

/-- In the straight ends the same strands are present in both pictures. -/
theorem band_iff {y : ℝ} (hy : y ∈ D.band) {i : SliceIndex x 2} :
    y ∈ turnRange a b D.f D.m i ↔ y ∈ turnRange a b D.f D.m' i := by
  obtain ⟨⟨-, hm₂⟩, -, hm₂'⟩ := D.mem_slab
  obtain ⟨⟨hm₁, -⟩, hm₁', -⟩ := D.mem_slab
  have := D.width_pos
  obtain ⟨h1, h2⟩ := D.below
  obtain ⟨h3, h4⟩ := D.above
  rcases i with i | j | i
  · exact Iff.rfl
  · show y ∈ uIcc D.m D.f ↔ y ∈ uIcc D.m' D.f
    rcases D.face with ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e]
    · rw [uIcc_of_le hm₂.le, uIcc_of_le hm₂'.le]
      rcases hy with hy | hy <;> simp only [mem_Icc] <;> constructor <;> intro h <;>
        constructor <;> linarith [hy.1, hy.2, h.1, h.2]
    · rw [uIcc_of_ge hm₁.le, uIcc_of_ge hm₁'.le]
      rcases hy with hy | hy <;> simp only [mem_Icc] <;> constructor <;> intro h <;>
        constructor <;> linarith [hy.1, hy.2, h.1, h.2]
  · exact Iff.rfl

/-- In the straight ends the heights are kept. -/
theorem map_band {i : SliceIndex x 2} {y : ℝ} (hy : y ∈ D.band)
    (hi : y ∈ turnRange a b D.f D.m i) : D.G i y = y :=
  (D.maps.far i y hi (D.band_far hy).2.1).trans (D.band_far hy).1

/-- Only the straight ends go to the straight ends. -/
theorem band_of_map {i : SliceIndex x 2} {v : ℝ} (hv : v ∈ turnRange a b D.f D.m i)
    (hb : D.G i v ∈ D.band) : v ∈ D.band := by
  have hy := (D.band_iff hb).2 (D.maps.mapsTo i hv)
  exact ((D.maps.strictMonoOn i).injOn hv hy (D.map_band hb hy).symm) ▸ hb

/-- In the straight ends the pictures agree. -/
theorem eq_band {i : SliceIndex x 2} {y : ℝ} (hy : y ∈ D.band)
    (hi : y ∈ turnRange a b D.f D.m i) : D.γ i y = D.δ i y := by
  refine D.target.eq_of_band D.curves D.curves' hy (fun i => D.band_iff hy)
    (fun u v huv hu _ => ?_) hi
  have h0 := D.ordered y hu fun e => by
    have := (D.band_far hy).2.1
    rw [e, sub_self, abs_zero] at this
    linarith [D.width_pos]
  have h1 := D.ordered' y ((D.band_iff hy (i := midIndex 0)).1 hu) (D.band_far hy).2.2
  fin_cases u <;> fin_cases v
  · exact absurd rfl huv
  · exact mul_pos_of_neg_of_neg (sub_neg.2 h0) (sub_neg.2 h1)
  · exact mul_pos (sub_pos.2 h0) (sub_pos.2 h1)
  · exact absurd rfl huv

/-- Along a graph over the heights the strand map is the change of height. -/
theorem map_eq_change {i : SliceIndex x 2} {u : ℝ} (hu : u ∈ D.graphRange i) :
    D.G i u = D.change i u := by
  rcases i with i | j | i
  exacts [rfl, D.arm_eq j u (D.mem_graphRange_mid.1 hu).1, rfl]

/-- The changes of height are smooth with positive derivatives. -/
theorem smooth_map (i : SliceIndex x 2) :
    ContDiff ℝ ∞ (D.change i) ∧ ∀ t, 0 < deriv (D.change i) t := by
  rcases i with i | j | i
  exacts [D.smooth_change, D.smooth_arm j, D.smooth_change]

/-- The graphs are the curves. -/
theorem graph_eq {i : SliceIndex x 2} {u : ℝ} (hu : u ∈ D.graphRange i) : D.P i u = D.γ i u :=
  (D.graphs i).eq_source hu

/-- The graphs of the target are its curves at the new heights. -/
theorem graph_eq' {i : SliceIndex x 2} {u : ℝ} (hu : u ∈ D.graphRange i) :
    D.R i (D.change i u) = D.δ i (D.G i u) := by
  rw [D.map_eq_change hu]
  have hm := (strictMono_of_deriv_pos (D.smooth_map i).2).monotone
  exact (D.graphs i).eq_target ⟨hm hu.1, hm hu.2⟩

/-- In the straight ends the graphs and their images are equal. -/
theorem graph_band {i : SliceIndex x 2} {u : ℝ} (hu : u ∈ D.graphRange i) (hb : u ∈ D.band) :
    D.change i u = u ∧ D.R i u = D.P i u := by
  have hu' := D.graphRange_subset hu
  have h1 : D.change i u = u := (D.map_eq_change hu).symm.trans (D.map_band hb hu')
  refine ⟨h1, ?_⟩
  have := D.graph_eq' hu
  rwa [h1, D.map_band hb hu', ← D.eq_band hb hu', ← D.graph_eq hu] at this

/-- A graph is displaced onto the target. -/
theorem add_armDisp {i : SliceIndex x 2} {u : ℝ} (hu : u ∈ D.graphRange i) :
    D.γ i u + D.armDisp i u = D.δ i (D.G i u) := by
  rw [← D.graph_eq hu, ← D.graph_eq' hu]
  refine add_strandDisp ?_
  by_cases hb : u ∈ D.band
  · obtain ⟨h1, h2⟩ := D.graph_band hu hb
    refine Or.inr ?_
    rw [h1, h2]
    simp
  · have hI := mem_slab_of_mem_turnRange D.face (Ioo_subset_Icc_self D.mem_slab.1)
      (D.graphRange_subset hu)
    exact Or.inl (D.cutoff.2.1 u
      ⟨not_lt.1 fun h => hb (Or.inl ⟨hI.1, h.le⟩), not_lt.1 fun h => hb (Or.inr ⟨h.le, hI.2⟩)⟩)

/-- A point of the piece at the turning point goes to the target. -/
theorem add_turnDisp {j : Fin 2} {s : ℝ} (hs : s ∈ Icc 0 D.reach) :
    turnPath D.Hp D.Zp (D.x₀ + armSign j * s) = D.γ (midIndex j) (armHeight D.Hp D.x₀ s j) ∧
      D.γ (midIndex j) (armHeight D.Hp D.x₀ s j) + D.turnDisp (D.x₀ + armSign j * s) =
        D.δ (midIndex j) (D.G (midIndex j) (armHeight D.Hp D.x₀ s j)) := by
  refine ⟨(D.turn.graph j s hs).symm, ?_⟩
  rw [show D.G (midIndex j) (armHeight D.Hp D.x₀ s j) = armHeight D.Hq D.xs s j from
    (D.zone j s hs).2.2]
  simp only [armHeight, turnDisp]
  rw [D.turn'.graph j s hs, D.turn.graph j s hs,
    show D.x₀ + armSign j * s + (D.xs - D.x₀) = D.xs + armSign j * s by ring, add_sub_cancel]

/-- Where a graph over the heights and the piece at the turning point share a stretch of an arm
their displacements agree. -/
theorem disp_eq_of_zone {j : Fin 2} {s : ℝ} (hs : s ∈ Icc (D.reach / 8) D.reach) :
    D.P (midIndex j) (armHeight D.Hp D.x₀ s j) = turnPath D.Hp D.Zp (D.x₀ + armSign j * s) ∧
      D.armDisp (midIndex j) (armHeight D.Hp D.x₀ s j) =
        D.turnDisp (D.x₀ + armSign j * s) := by
  have hr := D.turn.pos
  have hs' : s ∈ Icc 0 D.reach := ⟨by linarith [hs.1], hs.2⟩
  have hu : armHeight D.Hp D.x₀ s j ∈ D.graphRange (midIndex j) :=
    D.mem_graphRange_mid.2 ⟨(D.turn.strictMonoOn j).monotoneOn ⟨by linarith, by linarith⟩ hs' hs.1,
      (D.mem_mid.1 (D.zone j s hs').1).2⟩
  refine ⟨by rw [D.graph_eq hu, (D.add_turnDisp hs').1], ?_⟩
  exact add_left_cancel ((D.add_armDisp hu).trans (D.add_turnDisp hs').2.symm)

/-- A horizontal coordinate near the turning point is a distance on one of the arms. -/
theorem exists_side {t : ℝ} (ht : t ∈ Icc (D.x₀ - D.reach) (D.x₀ + D.reach)) :
    ∃ j, ∃ s ∈ Icc 0 D.reach, t = D.x₀ + armSign j * s := by
  rcases le_or_gt t D.x₀ with h | h
  · exact ⟨0, D.x₀ - t, ⟨by linarith, by linarith [ht.1]⟩, by simp [armSign]⟩
  · exact ⟨1, t - D.x₀, ⟨by linarith, by linarith [ht.2]⟩, by simp [armSign]⟩

/-- The piece at the turning point is within reach. -/
theorem mem_reach {t : ℝ} (ht : t ∈ Icc (D.lo none) (D.hi none)) :
    t ∈ Icc (D.x₀ - D.reach) (D.x₀ + D.reach) := by
  have hr := D.turn.pos
  have h : t ∈ Icc (D.x₀ - D.reach / 2) (D.x₀ + D.reach / 2) := ht
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

/-- **Pieces and strands.** A point of a piece is a point of a strand and goes to the point of the
target at the new height. -/
theorem exists_assoc (n : Option (SliceIndex x 2)) {t : ℝ} (ht : t ∈ Icc (D.lo n) (D.hi n)) :
    ∃ i v, v ∈ turnRange a b D.f D.m i ∧ D.path n t = D.γ i v ∧
      D.path n t + D.disp n t = D.δ i (D.G i v) ∧ (∀ k, n = some k → i = k ∧ v = t) ∧
      (n = none → v = D.Hp t ∧ |v - D.m| < D.bandWidth ∧ (v ≠ D.m → t ≠ D.x₀) ∧
        ∃ j, i = midIndex j) := by
  rcases n with _ | k
  · obtain ⟨j, s, hs, rfl⟩ := D.exists_side (D.mem_reach ht)
    obtain ⟨h1, h2⟩ := D.add_turnDisp (j := j) hs
    refine ⟨midIndex j, _, (D.zone j s hs).1, h1, ?_,
      fun k hk => (Option.some_ne_none k hk.symm).elim,
      fun _ => ⟨rfl, (D.zone j s hs).2.1, fun h e => h ?_, j, rfl⟩⟩
    · show turnPath D.Hp D.Zp (D.x₀ + armSign j * s) + D.turnDisp (D.x₀ + armSign j * s) = _
      rw [h1, h2]
    · rw [armHeight, e, D.turn.height_top]
  · refine ⟨k, t, D.graphRange_subset (D.piece_subset ht), D.graph_eq (D.piece_subset ht), ?_,
      fun k' hk => ⟨Option.some_inj.1 hk, rfl⟩, fun h => (Option.some_ne_none k h).elim⟩
    show D.P k t + D.armDisp k t = _
    rw [D.graph_eq (D.piece_subset ht), D.add_armDisp (D.piece_subset ht)]

/-- Every point of a strand is on a piece. -/
theorem exists_piece {i : SliceIndex x 2} {v : ℝ} (hv : v ∈ turnRange a b D.f D.m i) :
    ∃ n, ∃ t ∈ Icc (D.lo n) (D.hi n), D.path n t = D.γ i v := by
  by_cases hA : v ∈ Icc (D.lo (some i)) (D.hi (some i))
  · exact ⟨some i, v, hA, D.graph_eq (D.piece_subset hA)⟩
  rcases i with i | j | i
  · exact absurd hv hA
  · obtain ⟨h0, h1⟩ := D.mem_mid.1 hv
    have hr := D.turn.pos
    have h4 : D.reach / 4 ∈ Icc 0 D.reach := ⟨by linarith, by linarith⟩
    have hv1 : D.σ * v < D.σ * armHeight D.Hp D.x₀ (D.reach / 4) j :=
      not_le.1 fun h => hA (D.mem_piece_mid.2 ⟨h, h1⟩)
    obtain ⟨s, hs, rfl⟩ := D.turn.exists_param D.sign.2.1 j h0
      (hv1.le.trans ((D.turn.strictMonoOn j).monotoneOn h4 (right_mem_Icc.2 hr.le) h4.2))
    have hs4 : s < D.reach / 4 := ((D.turn.strictMonoOn j).lt_iff_lt hs h4).1 hv1
    refine ⟨none, D.x₀ + armSign j * s, ?_, (D.turn.graph j s hs).symm⟩
    exact IsTurn.mem_interval (j := j) (show s ∈ Icc 0 (D.reach / 2) from ⟨hs.1, by linarith⟩)
  · exact absurd hv hA

/-- Strand points that are equal have equal images. -/
theorem image_eq_of_eq {i j : SliceIndex x 2} {u v : ℝ} (hu : u ∈ turnRange a b D.f D.m i)
    (hv : v ∈ turnRange a b D.f D.m j) (he : D.γ i u = D.γ j v) :
    D.δ i (D.G i u) = D.δ j (D.G j v) := by
  obtain ⟨rfl, hor⟩ := D.curves.eq_of_point D.ordered hu hv he
  rcases hor with rfl | ⟨hum, p, q, rfl, rfl⟩
  · rfl
  · rw [hum, show D.G (midIndex p) D.m = D.m' from D.maps.top p,
      show D.G (midIndex q) D.m = D.m' from D.maps.top q]
    fin_cases p <;> fin_cases q
    exacts [rfl, D.meet', D.meet'.symm, rfl]

/-- The coordinate of a piece. -/
def param (_D : TurnPlan φ T x a b η Q) (n : Option (SliceIndex x 2)) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
  n.elim (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3))
    fun _ => EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)

/-- A common point of a graph over the heights and the piece at the turning point is on their common
stretch of an arm. -/
theorem exists_zone {i : SliceIndex x 2} {u t : ℝ}
    (hu : u ∈ Icc (D.lo (some i)) (D.hi (some i))) (ht : t ∈ Icc (D.lo none) (D.hi none))
    (he : D.γ i u = turnPath D.Hp D.Zp t) :
    ∃ j s, s ∈ Ioo (D.reach / 8) D.reach ∧ i = midIndex j ∧ t = D.x₀ + armSign j * s ∧
      u = armHeight D.Hp D.x₀ s j := by
  obtain ⟨j, s, hs, rfl⟩ := D.exists_side (D.mem_reach ht)
  rw [(D.add_turnDisp hs).1] at he
  obtain ⟨rfl, hor⟩ := D.curves.eq_of_point D.ordered
    (D.graphRange_subset (D.piece_subset hu)) (D.zone j s hs).1 he
  obtain rfl : i = midIndex j := by
    rcases hor with h | ⟨h, p, q, rfl, -⟩
    · exact h
    · exact absurd h (D.ne_top (D.piece_subset hu))
  have hr := D.turn.pos
  have h4 : D.reach / 4 ≤ s := ((D.turn.strictMonoOn j).le_iff_le
    (show D.reach / 4 ∈ Icc 0 D.reach from ⟨by linarith, by linarith⟩) hs).1
      (D.mem_piece_mid.1 hu).1
  refine ⟨j, s, ⟨by linarith, ?_⟩, rfl, rfl, rfl⟩
  have hh : D.x₀ + armSign j * s ∈ Icc (D.x₀ - D.reach / 2) (D.x₀ + D.reach / 2) := ht
  fin_cases j <;> simp [armSign] at hh <;> linarith

/-- **Agreement.** Where two pieces have a common point their displacements agree. -/
theorem agree (n n' : Option (SliceIndex x 2)) {v : ℝ} (hv : v ∈ Icc (D.lo n') (D.hi n'))
    (hm : D.path n' v ∈ D.path n '' Icc (D.lo n) (D.hi n)) :
    ∀ᶠ v' in 𝓝[Icc (D.lo n') (D.hi n')] v,
      D.disp n (D.param n (D.path n' v')) = D.disp n' v' := by
  obtain ⟨t, ht, he⟩ := hm
  rcases n with _ | i <;> rcases n' with _ | i'
  · refine Eventually.of_forall fun s => ?_
    show D.turnDisp (turnPath D.Hp D.Zp s 0) = D.turnDisp s
    rw [(turnPath_apply _ _ s).1]
  · change turnPath D.Hp D.Zp t = D.P i' v at he
    rw [D.graph_eq (D.piece_subset hv)] at he
    obtain ⟨j, s, hs, rfl, -, rfl⟩ := D.exists_zone hv ht he.symm
    have hr := D.turn.pos
    have h8 : D.reach / 8 ∈ Icc 0 D.reach := ⟨by linarith, by linarith⟩
    have hsI : s ∈ Icc 0 D.reach := ⟨by linarith [hs.1], hs.2.le⟩
    have hend : D.reach ∈ Icc 0 D.reach := right_mem_Icc.2 hr.le
    have hlow : D.σ * armHeight D.Hp D.x₀ (D.reach / 8) j < D.σ * armHeight D.Hp D.x₀ s j :=
      D.turn.strictMonoOn j h8 hsI hs.1
    have hhigh : D.σ * armHeight D.Hp D.x₀ s j < D.σ * armHeight D.Hp D.x₀ D.reach j :=
      D.turn.strictMonoOn j hsI hend hs.2
    have hc : Tendsto (fun v' => D.σ * v') (𝓝 (armHeight D.Hp D.x₀ s j))
        (𝓝 (D.σ * armHeight D.Hp D.x₀ s j)) := (continuous_const.mul continuous_id).tendsto _
    filter_upwards [nhdsWithin_le_nhds (hc.eventually (Ioo_mem_nhds hlow hhigh))] with v' hv'
    obtain ⟨s', hs', rfl⟩ := D.turn.exists_param D.sign.2.1 j
      (D.armHeight_lt.1.le.trans hv'.1.le) hv'.2.le
    obtain ⟨h2, h3⟩ := D.disp_eq_of_zone (j := j) (s := s')
      ⟨(((D.turn.strictMonoOn j).lt_iff_lt h8 hs').1 hv'.1).le,
        (((D.turn.strictMonoOn j).lt_iff_lt hs' hend).1 hv'.2).le⟩
    simp only [armHeight] at h2 h3
    show D.turnDisp (D.P (midIndex j) (D.Hp (D.x₀ + armSign j * s')) 0) = D.armDisp (midIndex j) _
    rw [h2, (turnPath_apply _ _ _).1, h3]
  · change D.P i t = turnPath D.Hp D.Zp v at he
    rw [D.graph_eq (D.piece_subset ht)] at he
    obtain ⟨j, s, hs, rfl, rfl, -⟩ := D.exists_zone ht hv he
    have hc : Tendsto (fun t' => armSign j * (t' - D.x₀)) (𝓝 (D.x₀ + armSign j * s)) (𝓝 s) := by
      refine Continuous.tendsto' (by fun_prop) _ _ ?_
      fin_cases j <;> simp [armSign]
    filter_upwards [nhdsWithin_le_nhds (hc.eventually (Ioo_mem_nhds hs.1 hs.2))] with t' ht'
    have hx : D.x₀ + armSign j * (armSign j * (t' - D.x₀)) = t' := by
      fin_cases j <;> simp [armSign]
    obtain ⟨-, h3⟩ := D.disp_eq_of_zone (j := j) (Ioo_subset_Icc_self ht')
    simp only [armHeight, hx] at h3
    show D.armDisp (midIndex j) (turnPath D.Hp D.Zp t' 1) = D.turnDisp t'
    rw [(turnPath_apply _ _ t').2, h3]
  · change D.P i t = D.P i' v at he
    rw [D.graph_eq (D.piece_subset ht), D.graph_eq (D.piece_subset hv)] at he
    obtain ⟨rfl, hor⟩ := D.curves.eq_of_point D.ordered (D.graphRange_subset (D.piece_subset ht))
      (D.graphRange_subset (D.piece_subset hv)) he
    obtain rfl : i = i' := by
      rcases hor with h | ⟨h, p, q, rfl, -⟩
      · exact h
      · exact absurd h (D.ne_top (D.piece_subset ht))
    refine Eventually.of_forall fun t' => ?_
    show D.armDisp i (D.P i t' 1) = D.armDisp i t'
    rw [(D.graphs i).height_source t']

end TurnPlan

end RibbonSkein.OtherBridge
