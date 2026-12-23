import Canon.CobordismSingularities.Structured.Proofs.Extend.Flatten.DeepWall
import Canon.CobordismSingularities.Structured.Proofs.Extend.Flatten.Nested
import Canon.CobordismSingularities.Structured.Proofs.Extend.Straight

/-!
# One step of flattening

Pushing the radial coordinate of codimension `i₀ + 1` makes a bordism that is flat above that
codimension into another one.  At the full depth it is flat from that codimension on; straight
walls stay straight.

## Main results

* `CobordismSingularities.Extend.exists_flatStep`: **one step of flattening**.
-/

open Bundle Function HigherBord Set

noncomputable section

namespace CobordismSingularities.Extend

variable {n k m l : ℕ} {K : Fin n → ℕ} {X : SingularityShape n k}
  {p : X.toStructured.Tuple m K l} {i₀ i : Fin k} {A W : ℝ} {d : ExtSimplex l → ℝ} {β : Fin m}

/-- The walls of a smaller codimension after the step. -/
theorem flatWalls_of_lt (hi : i < i₀) (j : Fin ((i : ℕ) + 1)) :
    flatWalls W d i₀ p i j β = shallowWall (radialCoord k i₀) W d (p.walls i j β) :=
  if_pos hi

/-- The walls of a larger codimension at the pushed coordinate after the step. -/
theorem flatWalls_of_gt (hi : i₀ < i) {j : Fin ((i : ℕ) + 1)} (hj : (j : ℕ) ≤ i₀) :
    flatWalls W d i₀ p i j β =
      deepWall (radialCoord k i₀) (radialCoord i i₀) W d (p.walls i j β) := by
  rw [flatWalls, if_neg (not_lt.2 hi.le), if_pos ⟨hi, hj⟩]

/-- The other walls stay. -/
theorem flatWalls_of_le (hi : i₀ ≤ i) {j : Fin ((i : ℕ) + 1)}
    (hj : i₀ < i → (i₀ : ℕ) < j) : flatWalls W d i₀ p i j β = p.walls i j β := by
  rw [flatWalls, if_neg (not_lt.2 hi), if_neg fun h => absurd (hj h.1) (not_lt.2 h.2)]

/-- The strata of the walls from the pushed coordinate on stay. -/
theorem flatStrata_succ (hi : i₀ ≤ i) :
    flatStrata p i₀ A W d i.succ β = p.strata i.succ β :=
  flatStrata_of_lt (Nat.lt_succ_of_le hi) β

/-- A collar of some radius is one of every smaller constant radius. -/
theorem isCollared_const {X : StructuredShape n k} {i : Fin k} {j : Fin ((i : ℕ) + 1)}
    {ε : (Fin n → ℝ) × ExtSimplex l → ℝ} {G : Set (X.Graph i.succ l)}
    {Gj : Set (X.Graph (j.castLE (Nat.succ_le_succ i.isLt.le)) l)} {V : Set (WallGraph n l)}
    {S : Set ((Fin n → ℝ) × ExtSimplex l)} (h : X.IsCollared i j ε G Gj V)
    (hG : ∀ z ∈ G, z.1.1.2 ∈ S) (hj : ∀ z ∈ Gj, z.1.1.2 ∈ S) {a : ℝ} (ha : ∀ t ∈ S, a ≤ ε t) :
    X.IsCollared i j (fun _ => a) G Gj V := fun z hz => by
  by_cases ht : z.1.1.2 ∈ S
  · exact h z (hz.trans_le (ha _ ht))
  · refine ⟨fun hz' => absurd (hj z hz') ht, fun hz' => ?_⟩
    obtain ⟨zS, hS, _, _, _, _, _, _, _, _, e, _⟩ := hz'
    rw [show z.1.1.2 = zS.1.1.2 from (congrArg Prod.snd e :)] at ht
    exact absurd (hG zS hS) ht

variable (h : IsCorrectable p i₀ A W d)

include h in
/-- The walls after the step are identifications. -/
theorem isWallMap_flatWalls (j : Fin ((i : ℕ) + 1)) :
    IsWallMap k i (X.toStructured.wallDomain i j (flatStrata p i₀ A W d i.succ β))
      (flatWalls W d i₀ p i j β) := by
  rcases lt_or_ge i i₀ with hi | hi
  · rw [flatWalls_of_lt hi]
    exact isWallMap_shallowWall h hi j
  rw [flatStrata_succ hi]
  by_cases hj : i₀ < i ∧ (j : ℕ) ≤ i₀
  · rw [flatWalls_of_gt hj.1 hj.2]
    exact isWallMap_deepWall h.length_le h.isLink hj.1 ⟨j, Nat.lt_succ_of_le hj.2⟩ h.depth
      (h.wide i hj.1 β)
  · rw [flatWalls_of_le hi fun hlt => not_le.1 fun hle => hj ⟨hlt, hle⟩]
    exact p.2.2.2.1 i j β

include h in
/-- The collars after the step, wide at the full depth from the pushed coordinate on. -/
theorem exists_isCollared_flat (i : Fin k) (j : Fin ((i : ℕ) + 1)) (β : Fin m) :
    ∃ ε : (Fin n → ℝ) × ExtSimplex l → ℝ, ContinuousOn ε (boxFamily p.intervals) ∧
      (∀ t ∈ boxFamily p.intervals, 0 < ε t) ∧
      X.toStructured.IsCollared i j ε (flatStrata p i₀ A W d i.succ β)
        (flatStrata p i₀ A W d (j.castLE (Nat.succ_le_succ i.isLt.le)) β)
        (flatWalls W d i₀ p i j β) ∧
      (i₀ ≤ i → (∀ s, d s = 2 * W) →
        ∀ t ∈ boxFamily p.intervals, min (A / 2) (2 * W) ≤ ε t) := by
  have hA := h.flat.pos
  have hW := h.depth.pos
  have hle : min (A / 2) (2 * W) ≤ A := (min_le_left _ _).trans (by linarith)
  rcases lt_trichotomy i i₀ with hi | rfl | hi
  · rw [flatWalls_of_lt hi]
    obtain ⟨ε, hc, hpos, hcol⟩ := exists_isCollared_shallowWall h hi j β
    exact ⟨ε, hc, hpos, hcol, fun h' => absurd h' (not_le.2 hi)⟩
  · rw [flatStrata_succ le_rfl, flatWalls_of_le le_rfl fun h' => absurd h' (lt_irrefl _)]
    obtain ⟨ε, hc, hpos, hcol⟩ := exists_isCollared_flatStrata h j β
    refine ⟨fun t => min (d t.2 + ε t) (3 * W),
      (((h.depth.continuous.comp continuous_snd).continuousOn).add hc).inf continuousOn_const,
      fun t ht => lt_min (by linarith [hpos t ht, (h.depth.mem t.2).1]) (by linarith), hcol,
      fun _ hd t ht => le_min ?_ ?_⟩
    · linarith [hpos t ht, hd t.2, min_le_right (A / 2) (2 * W)]
    · linarith [min_le_right (A / 2) (2 * W)]
  · rw [flatStrata_succ hi.le]
    rcases le_or_gt (j : ℕ) i₀ with hj | hj
    · rw [flatWalls_of_gt hi hj]
      exact ⟨fun _ => A / 2, continuousOn_const, fun _ _ => by linarith,
        isCollared_deepWall h hi ⟨j, Nat.lt_succ_of_le hj⟩ β, fun _ _ _ _ => min_le_left _ _⟩
    · rw [flatWalls_of_le hi.le fun _ => hj,
        flatStrata_of_lt (show (i₀ : ℕ) < j.castLE (Nat.succ_le_succ i.isLt.le) from hj) β]
      exact ⟨fun _ => A, continuousOn_const, fun _ _ => hA, h.flat.collared i hi j β,
        fun _ _ _ _ => hle⟩

include h in
/-- The nestings after the step, wide at the full depth from the pushed coordinate on. -/
theorem exists_isNestedUpTo_flat (i : Fin k) (i' : Fin (i : ℕ)) (j : Fin ((i' : ℕ) + 1))
    (β : Fin m) :
    ∃ ε ε' : (Fin n → ℝ) × ExtSimplex l → ℝ, ContinuousOn ε (boxFamily p.intervals) ∧
      ContinuousOn ε' (boxFamily p.intervals) ∧
      (∀ t ∈ boxFamily p.intervals, 0 < ε t ∧ 0 < ε' t) ∧
      IsNestedUpTo X.toStructured i i' j ε ε' (flatStrata p i₀ A W d i.succ β)
        (flatWalls W d i₀ p i (j.castLE (Nat.succ_le_succ i'.isLt.le)) β)
        (flatWalls W d i₀ p i i'.succ β) (flatWalls W d i₀ p (i'.castLE i.isLt.le) j β) ∧
      (i₀ ≤ i → (∀ s, d s = 2 * W) → ∀ t ∈ boxFamily p.intervals,
        min (A / 2) (2 * W) ≤ ε t ∧ ((i₀ : ℕ) ≤ i' → min (A / 2) (2 * W) ≤ ε' t)) := by
  have hA := h.flat.pos
  have hW := h.depth.pos
  have hle : min (A / 2) (2 * W) ≤ A := (min_le_left _ _).trans (by linarith)
  have hgrow : ∀ ε : (Fin n → ℝ) × ExtSimplex l → ℝ, ContinuousOn ε (boxFamily p.intervals) →
      (∀ t ∈ boxFamily p.intervals, 0 < ε t) →
      ContinuousOn (fun t => min (d t.2 + ε t) (3 * W)) (boxFamily p.intervals) ∧
        ∀ t ∈ boxFamily p.intervals, 0 < min (d t.2 + ε t) (3 * W) ∧
          ((∀ s, d s = 2 * W) → min (A / 2) (2 * W) ≤ min (d t.2 + ε t) (3 * W)) :=
    fun ε hc hpos => ⟨(((h.depth.continuous.comp continuous_snd).continuousOn).add hc).inf
        continuousOn_const, fun t ht => ⟨lt_min (by linarith [hpos t ht, (h.depth.mem t.2).1])
          (by linarith), fun hd => le_min
            (by linarith [hpos t ht, hd t.2, min_le_right (A / 2) (2 * W)])
            (by linarith [min_le_right (A / 2) (2 * W)])⟩⟩
  rcases lt_trichotomy i i₀ with hi | rfl | hi
  · rw [flatWalls_of_lt hi, flatWalls_of_lt hi,
      flatWalls_of_lt (i := i'.castLE i.isLt.le) (lt_trans (Fin.lt_def.2 i'.isLt) hi)]
    obtain ⟨ε, hc, hpos, hn⟩ := exists_isNestedUpTo_shallow_shallow h β hi i' j
    exact ⟨ε, ε, hc, hc, fun t ht => ⟨hpos t ht, hpos t ht⟩, hn,
      fun h' => absurd h' (not_le.2 hi)⟩
  · rw [flatStrata_succ le_rfl, flatWalls_of_le le_rfl fun h' => absurd h' (lt_irrefl _),
      flatWalls_of_le le_rfl fun h' => absurd h' (lt_irrefl _),
      flatWalls_of_lt (i := i'.castLE i.isLt.le) (Fin.lt_def.2 i'.isLt)]
    obtain ⟨ε, hc, hpos, hn⟩ := exists_isNestedUpTo_pushed_shallow h β i' j
    obtain ⟨hc', hg⟩ := hgrow ε hc hpos
    exact ⟨_, ε, hc', hc, fun t ht => ⟨(hg t ht).1, hpos t ht⟩, hn, fun _ hd t ht =>
      ⟨(hg t ht).2 hd, fun h' => absurd h' (not_le.2 i'.isLt)⟩⟩
  · rw [flatStrata_succ hi.le]
    rcases lt_trichotomy (i' : ℕ) i₀ with hi' | hi' | hi'
    · have hj : ((j.castLE (Nat.succ_le_succ i'.isLt.le) : Fin ((i : ℕ) + 1)) : ℕ) ≤ i₀ :=
        (Nat.le_of_lt_succ j.isLt).trans hi'.le
      rw [flatWalls_of_gt hi hj, flatWalls_of_gt hi (j := i'.succ) hi',
        flatWalls_of_lt (i := i'.castLE i.isLt.le) hi']
      obtain ⟨ε, hc, hpos, hn⟩ := exists_isNestedUpTo_deep_shallow h β hi hi' j
      exact ⟨_, ε, continuousOn_const, hc, fun t ht => ⟨hA, hpos t ht⟩, hn, fun _ _ _ _ =>
        ⟨hle, fun h' => absurd h' (not_le.2 hi')⟩⟩
    · obtain rfl : i' = ⟨i₀, hi⟩ := Fin.ext hi'
      rw [flatWalls_of_gt hi (Nat.le_of_lt_succ j.isLt),
        flatWalls_of_le hi.le (j := (⟨i₀, hi⟩ : Fin (i : ℕ)).succ) fun _ => Nat.lt_succ_self _,
        flatWalls_of_le (i := (⟨i₀, hi⟩ : Fin (i : ℕ)).castLE i.isLt.le) (i₀ := i₀) le_rfl
          fun h' => absurd h' (lt_irrefl _)]
      obtain ⟨ε, hc, hpos, hn⟩ := exists_isNestedUpTo_deep_pushed h β hi j
      obtain ⟨hc', hg⟩ := hgrow ε hc hpos
      exact ⟨_, _, continuousOn_const, hc', fun t ht => ⟨hA, (hg t ht).1⟩, hn,
        fun _ hd t ht => ⟨hle, fun _ => (hg t ht).2 hd⟩⟩
    · refine ⟨fun _ => A, fun _ => A, continuousOn_const, continuousOn_const,
        fun _ _ => ⟨hA, hA⟩, ?_, fun _ _ _ _ => ⟨hle, fun _ => hle⟩⟩
      have hi'' : i₀ < i'.castLE i.isLt.le := hi'
      rw [flatWalls_of_le hi.le (j := i'.succ) fun _ => hi'.trans (Nat.lt_succ_self _)]
      rcases le_or_gt (j : ℕ) i₀ with hj | hj
      · rw [flatWalls_of_gt hi (j := j.castLE (Nat.succ_le_succ i'.isLt.le)) hj,
          flatWalls_of_gt hi'' (j := j) hj]
        exact isNestedUpTo_deep_deep h β hi hi'' ⟨j, Nat.lt_succ_of_le hj⟩
      · rw [flatWalls_of_le hi.le (j := j.castLE (Nat.succ_le_succ i'.isLt.le)) fun _ => hj,
          flatWalls_of_le hi''.le (j := j) fun _ => hj]
        exact h.flat.nested i i' hi' j β

include h in
/-- A straight wall of a smaller codimension stays straight. -/
theorem shallowWall_productWalls (hi : i < i₀) (j : Fin ((i : ℕ) + 1))
    (hp : p.walls i j β = X.productWalls p.strata i j β) :
    shallowWall (radialCoord k i₀) W d (p.walls i j β) =
      X.productWalls (flatStrata p i₀ A W d) i j β := by
  rw [shallowWall_eq h hi j]
  refine image_congr fun q hq => Prod.ext rfl ?_
  obtain ⟨-, hmove⟩ := (mem_shallowSource_iff h hi j).1 hq
  have hold : wallFun p i j β (movePush (radialCoord k i₀) W d q.1, q.2) =
      productPoint k i ((movePush (radialCoord k i₀) W d q.1).1.1,
        (movePush (radialCoord k i₀) W d q.1).2.1) q.2 :=
    (mem_walls_iff.1 (show (_, _) ∈ p.walls i j β from hp ▸ ⟨_, hmove, rfl⟩)).2
  have hc := radialCoord_mem_stratumCoords (k := k) (show (i : ℕ) < i₀ from hi) i₀.isLt
  have hne : radialCoord k i₀ ≠ radialCoord k i := radialCoord_ne_of_ne (ne_of_gt hi)
  have hnot : ∀ c, linkCoord k i c ≠ radialCoord k i₀ := fun c he =>
    linkCoord_notMem_stratumCoords i.isLt (Nat.lt_succ_self _) c (he ▸ hc)
  obtain ⟨hcp, hc1, -⟩ := pushPair_cornerPoint_shallow hne hnot W (d q.1.1.2.2) 0 0
    (q.1.1.1, q.1.2.1) q.2
  simp only [cornerPoint, Pi.single_zero, zero_add, Prod.mk.eta] at hcp hc1
  refine eq_of_pushPair_eq h.depth.pos (h.depth.mem q.1.1.2.2).1
    (((pushPair_shallowFun hi j hmove).trans hold).trans ?_)
    ((update_self ..).trans hc1.symm)
  rw [hcp, movePush_eq]

include h in
/-- A straight wall of a larger codimension stays straight. -/
theorem deepWall_productWalls (hi : i₀ < i) (j : Fin ((i₀ : ℕ) + 1))
    (hp : p.walls i (upIndex hi j) β = X.productWalls p.strata i (upIndex hi j) β) :
    deepWall (radialCoord k i₀) (radialCoord i i₀) W d (p.walls i (upIndex hi j) β) =
      X.productWalls p.strata i (upIndex hi j) β := by
  have hX := h.isLink
  have hd := h.depth
  have hwide := h.wide i hi β
  rw [deepWall_eq hX hi j hd hwide h.length_le]
  refine image_congr fun q hq => Prod.ext rfl ?_
  obtain ⟨hpush, hdown, hup⟩ := deepFun_spec hX hi j hd hwide h.length_le hq
  have hps := (pushSource_mem_iff hX hi j hd hwide
    (coord_nonneg_of_mem hX hi j hwide hd.pos hq)).2 hq
  have hold : wallFun p i (upIndex hi j) β (pushSource (radialCoord i i₀) W d q) =
      productPoint k i (q.1.1.1, q.1.2.1) (pushPair (radialCoord i i₀) W (d q.1.1.2.2) q.2) :=
    (mem_walls_iff.1 (show (_, _) ∈ p.walls i (upIndex hi j) β from hp ▸ ⟨_, hps, rfl⟩)).2
  have hR : linkCoord k i (radialCoord i i₀) = radialCoord k i₀ :=
    Collar.linkCoord_radialCoord (show (i₀ : ℕ) < i from hi) i.isLt.le
  obtain ⟨zS, hS, e, -⟩ := mem_wallSource_iff.1 hq
  obtain ⟨h1, h2⟩ := p.2.2.1 i.succ β zS hS (linkCoord k i (radialCoord i i₀))
    (linkCoord_notMem_stratumCoords i.isLt (Nat.lt_succ_self _) _)
  rw [e] at h1 h2
  obtain ⟨hcp, hc1, -⟩ := pushPair_cornerPoint_deep (eS := (q.1.1.1, q.1.2.1)) (e := q.2) i.isLt
    h1 h2 W (d q.1.1.2.2) 0 0
  rw [hR] at hcp hc1
  simp only [cornerPoint, Pi.single_zero, zero_add, Prod.mk.eta] at hcp hc1
  have hval := (hpush.trans hold).trans hcp.symm
  refine eq_of_pushPair_eq hd.pos (hd.mem q.1.1.2.2).1 hval ?_
  rcases le_or_gt (q.2.1 (radialCoord i i₀)) (d q.1.1.2.2) with hle | hlt
  · exact (hdown hle).1.trans hc1.symm
  · refine eq_of_push_eq hd.pos (hd.mem _).1 (hd.le_three _) (hup hlt) ?_
    simpa only [pushPair_fst_apply] using
      congrArg (fun u : PointVector => u.1 (radialCoord k i₀)) hval

include h in
/-- **One step of flattening.** -/
theorem exists_flatStep :
    ∃ q : X.toStructured.Tuple m K l,
      q.1 = (p.intervals, flatStrata p i₀ A W d, flatWalls W d i₀ p) ∧
      ((∀ s, d s = 2 * W) → IsFlatAbove q i₀ (min (A / 2) (2 * W))) ∧
      ∀ a, IsStraightBelow X a p → IsStraightBelow X a q := by
  have hA := h.flat.pos
  have hW := h.depth.pos
  have hbox : ∀ (j : Fin (k + 1)) (β : Fin m), ∀ z ∈ flatStrata p i₀ A W d j β,
      z.1.1.2 ∈ boxFamily p.intervals := fun j β =>
    (isBundleStratum_flatStrata h j).subset_box β
  refine ⟨⟨(p.intervals, flatStrata p i₀ A W d, flatWalls W d i₀ p),
    fun j => isBundleStratum_flatStrata h j, fun j β z hz c hc => flatStrata_eq_zero hz hc,
    fun i j β => isWallMap_flatWalls h j, fun i j β => ?_, fun i i' j β => ?_,
      p.2.isDatumShape⟩, rfl,
    fun hd => ⟨by positivity, fun i hi j β => ?_, fun i i' hi' j β => ?_,
      fun i i' hi hi' j β => ?_⟩, fun a hp i j β hia => ?_⟩
  · obtain ⟨ε, hc, hpos, hcol, -⟩ := exists_isCollared_flat h i j β
    exact ⟨ε, hc, hpos, hcol⟩
  · obtain ⟨ε, ε', hc, hc', hpos, hn, -⟩ := exists_isNestedUpTo_flat h i i' j β
    exact ⟨fun t => min (ε t) (ε' t), hc.inf hc', fun t ht => lt_min (hpos t ht).1 (hpos t ht).2,
      hn.mono (δ := fun t => min (ε t) (ε' t)) (δ' := fun t => min (ε t) (ε' t))
        (fun _ _ => min_le_left _ _) fun _ _ => min_le_right _ _⟩
  · obtain ⟨ε, -, -, hcol, hle⟩ := exists_isCollared_flat h i j β
    exact isCollared_const hcol (hbox _ β) (hbox _ β) (hle hi hd)
  · obtain ⟨ε, ε', -, -, -, hn, hle⟩ := exists_isNestedUpTo_flat h i i' j β
    have hi : i₀ ≤ i := (hi'.trans i'.isLt.le : (i₀ : ℕ) ≤ i)
    exact hn.mono (δ := fun _ => min (A / 2) (2 * W)) (δ' := fun _ => min (A / 2) (2 * W))
      (fun zS hS => (hle hi hd _ (hbox _ β zS hS)).1)
      fun zS hS => (hle hi hd _ (hbox _ β zS hS)).2 hi'
  · obtain ⟨ε, ε', -, hc', hpos, hn, hle⟩ := exists_isNestedUpTo_flat h i i' j β
    exact ⟨ε', hc', fun t ht => (hpos t ht).2,
      hn.mono (δ := fun _ => min (A / 2) (2 * W)) (δ' := ε')
        (fun zS hS => (hle hi hd _ (hbox _ β zS hS)).1) fun _ _ => le_rfl⟩
  · have hw := hp i j β hia
    show flatWalls W d i₀ p i j β = X.productWalls (flatStrata p i₀ A W d) i j β
    rcases lt_or_ge i i₀ with hi | hi
    · rw [flatWalls_of_lt hi]
      exact shallowWall_productWalls h hi j hw
    have hG : X.productWalls (flatStrata p i₀ A W d) i j β = X.productWalls p.strata i j β := by
      unfold SingularityShape.productWalls
      rw [flatStrata_succ hi]
    rw [hG]
    by_cases hj : i₀ < i ∧ (j : ℕ) ≤ i₀
    · rw [flatWalls_of_gt hj.1 hj.2]
      exact deepWall_productWalls h hj.1 ⟨j, Nat.lt_succ_of_le hj.2⟩ hw
    · rw [flatWalls_of_le hi fun hlt => not_le.1 fun hle => hj ⟨hlt, hle⟩]
      exact hw

end CobordismSingularities.Extend
