import Canon.Lemmas.ComplementaryLemmas.HomologyDecomposition.CellMaps
import Canon.Lemmas.ComplementaryLemmas.HomologyDecomposition.Total
import Canon.Lemmas.Topology.CWComplex.Suspension

/-!
# The cells of a sequence of cones

If the space `B` and the spaces `M k` are CW complexes and `b` is a vertex, then the space of
`ComplementaryLemmas.ConeSequence` is a CW complex: its cells are those of `B`, the cone points, and the
cones on the cells of the spaces `M k`. The cones with an index below `k` form a subcomplex.

## Main definitions

* `ComplementaryLemmas.ConeSequence.cwSpace`: the CW structure.
* `ComplementaryLemmas.ConeSequence.stage k`: the subcomplex of the first `k` cones.
-/

noncomputable section

open Metric Set Topology unitInterval

namespace ComplementaryLemmas.ConeSequence

/-- The height in a cone of a coordinate in `[-1, 1]`. -/
def level (s : ℝ) : I := projIcc 0 1 zero_le_one ((s + 1) / 2)

theorem coe_level {s : ℝ} (hs : |s| ≤ 1) : (level s : ℝ) = (s + 1) / 2 := by
  rw [level, projIcc_of_mem _ ⟨by linarith [(abs_le.1 hs).1], by linarith [(abs_le.1 hs).2]⟩]

theorem level_two_mul_sub_one (t : I) : level (2 * t - 1) = t := by
  rw [level, show (2 * (t : ℝ) - 1 + 1) / 2 = t by ring, projIcc_val]

theorem mem_ball_iff {n : ℕ} {v : Fin (n + 1) → ℝ} :
    v ∈ ball (0 : Fin (n + 1) → ℝ) 1 ↔ |v 0| < 1 ∧ Fin.tail v ∈ ball (0 : Fin n → ℝ) 1 := by
  simp only [mem_ball_zero_iff, pi_norm_lt_iff one_pos, Fin.forall_fin_succ, Fin.tail,
    Real.norm_eq_abs]

theorem mem_closedBall_iff {n : ℕ} {v : Fin (n + 1) → ℝ} : v ∈ closedBall (0 : Fin (n + 1) → ℝ) 1 ↔
    |v 0| ≤ 1 ∧ Fin.tail v ∈ closedBall (0 : Fin n → ℝ) 1 := by
  simp only [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one, Fin.forall_fin_succ,
    Fin.tail, Real.norm_eq_abs]

theorem level_ne {s : ℝ} (hs : |s| < 1) : level s ≠ 0 ∧ level s ≠ 1 := by
  have h := coe_level hs.le
  rw [abs_lt] at hs
  refine ⟨fun e => ?_, fun e => ?_⟩ <;> rw [e] at h <;> norm_num at h <;> linarith

variable {B : Type} [TopologicalSpace B] {b : B} {M : ℕ → Type} [∀ k, TopologicalSpace (M k)]
  [∀ k, CWSpace (M k)] [∀ k, Nonempty (M k)]

variable (M) in
/-- The cells of the cones: the cone points and the cones on cells. -/
def ConeCell : ℕ → Type
  | 0 => ℕ
  | n + 1 => Σ k, RelCWComplex.cell (univ : Set (M k)) n

/-- The index of the cone of a cell. -/
def ConeCell.index : {n : ℕ} → ConeCell M n → ℕ
  | 0, k => k
  | _ + 1, c => c.1

/-- The characteristic maps of the cells of the cones. -/
def coneMap : {n : ℕ} → ConeCell M n → (Fin n → ℝ) → Total b M
  | 0, c, _ => cyl b M c.index (Classical.arbitrary _, 0)
  | n + 1, c, y => cyl b M c.1 (RelCWComplex.map n c.2 (Fin.tail y), level (y 0))

/-- A cell of a cone lies in the cone. -/
theorem coneMap_mem {n : ℕ} (c : ConeCell M n) (y : Fin n → ℝ) :
    ∃ p, (coneMap c y : Total b M) = cyl b M c.index p := by
  cases n
  exacts [⟨_, rfl⟩, ⟨_, rfl⟩]

/-- In an open cell of a cone the height is less than one. -/
theorem height_coneMap {n : ℕ} (c : ConeCell M n) {y : Fin n → ℝ} (hy : y ∈ ball 0 1) :
    height c.index (coneMap c y : Total b M) ≠ 1 := by
  cases n with
  | zero => exact fun h => zero_ne_one ((height_cyl _ _ _).symm.trans h)
  | succ n => exact fun h => (level_ne (mem_ball_iff.1 hy).1).2 ((height_cyl _ _ _).symm.trans h)

theorem index_eq {n m : ℕ} {c : ConeCell M n} {c' : ConeCell M m} {y : Fin n → ℝ} {z : Fin m → ℝ}
    (hy : y ∈ ball 0 1) (h : (coneMap c y : Total b M) = coneMap c' z) : c.index = c'.index := by
  by_contra hne
  obtain ⟨p, hp⟩ := coneMap_mem (b := b) c' z
  exact height_coneMap c hy (by rw [h, hp, height_cyl_of_ne (Ne.symm hne)])

/-- The open cells of the cones are disjoint. -/
theorem eq_of_coneMap_eq {n m : ℕ} {c : ConeCell M n} {c' : ConeCell M m} {y : Fin n → ℝ}
    {z : Fin m → ℝ} (hy : y ∈ ball 0 1) (hz : z ∈ ball 0 1)
    (h : (coneMap c y : Total b M) = coneMap c' z) :
    (⟨n, c, y⟩ : Σ k, ConeCell M k × (Fin k → ℝ)) = ⟨m, c', z⟩ := by
  have hi := index_eq hy h
  have hh := congrArg (height c.index) h
  cases n with
  | zero =>
    cases m with
    | zero =>
      obtain rfl : c = c' := hi
      rw [Subsingleton.elim y z]
    | succ m =>
      obtain ⟨k, j⟩ := c'
      obtain rfl : c = k := hi
      exact absurd ((height_cyl _ _ _).symm.trans (hh.symm.trans (height_cyl _ _ _)))
        (level_ne (mem_ball_iff.1 hz).1).1
  | succ n =>
    obtain ⟨k, i⟩ := c
    cases m with
    | zero =>
      obtain rfl : k = c' := hi
      exact absurd ((height_cyl _ _ _).symm.trans (hh.trans (height_cyl _ _ _)))
        (level_ne (mem_ball_iff.1 hy).1).1
    | succ m =>
      obtain ⟨k', j⟩ := c'
      have hl := level_ne (mem_ball_iff.1 hy).1
      have h' := eq_of_cyl_eq hl.1 hl.2 h
      obtain rfl : k = k' := hi
      have h2 := Prod.mk.inj (eq_of_heq (Sigma.mk.inj h').2)
      have hy' := mem_image_of_mem (RelCWComplex.map n i) (mem_ball_iff.1 hy).2
      have hz' := mem_image_of_mem (RelCWComplex.map m j) (mem_ball_iff.1 hz).2
      obtain rfl := CWComplex.dim_eq_of_mem hy' (h2.1 ▸ hz')
      obtain rfl := CWComplex.cell_eq_of_mem hy' (h2.1 ▸ hz')
      have e1 : Fin.tail y = Fin.tail z := by
        rw [← CWComplex.symm_map i (mem_ball_iff.1 hy).2, ← CWComplex.symm_map i
          (mem_ball_iff.1 hz).2, h2.1]
      have e2 : y 0 = z 0 := by
        have h3 := congrArg Subtype.val h2.2
        rw [coe_level (mem_ball_iff.1 hy).1.le, coe_level (mem_ball_iff.1 hz).1.le] at h3
        linarith
      rw [← Fin.cons_self_tail y, e1, e2, Fin.cons_self_tail]

theorem continuousOn_coneMap {n : ℕ} (c : ConeCell M n) :
    ContinuousOn (coneMap c : _ → Total b M) (closedBall 0 1) := by
  cases n with
  | zero => exact continuousOn_const
  | succ n =>
    refine (cyl b M c.1).continuous.comp_continuousOn (ContinuousOn.prodMk
      ((RelCWComplex.continuousOn n c.2).comp (Continuous.continuousOn ?_) fun v hv =>
        (mem_closedBall_iff.1 hv).2) (Continuous.continuousOn ?_))
    · exact continuous_pi fun j => continuous_apply j.succ
    · exact continuous_projIcc.comp (by fun_prop)

/-- The closed cells of a cone contain the points over the closed cells. -/
theorem cyl_mem {k n : ℕ} (i : RelCWComplex.cell (univ : Set (M k)) n) {m : M k}
    (hm : m ∈ RelCWComplex.closedCell n i) (t : I) :
    cyl b M k (m, t) ∈ coneMap (M := M) (b := b) (n := n + 1) ⟨k, i⟩ '' closedBall 0 1 := by
  obtain ⟨v, hv, rfl⟩ := hm
  refine ⟨Fin.cons (2 * (t : ℝ) - 1) v, mem_closedBall_iff.2 ⟨?_, by rwa [Fin.tail_cons]⟩, ?_⟩
  · rw [Fin.cons_zero, abs_le]
    constructor <;> linarith [t.2.1, t.2.2]
  · exact congrArg (cyl b M k) (congrArg₂ Prod.mk
      (congrArg (RelCWComplex.map n i) (Fin.tail_cons _ _)) (level_two_mul_sub_one t))

variable [CWSpace B]

/-- The characteristic maps of all cells. -/
def cellMap {n : ℕ} : RelCWComplex.cell (univ : Set B) n ⊕ ConeCell M n → (Fin n → ℝ) → Total b M
  | .inl i, y => base b M (RelCWComplex.map n i y)
  | .inr c, y => coneMap c y

/-- The characteristic maps, if `b` is a vertex. -/
def cellMaps (v : RelCWComplex.cell (univ : Set B) 0) (hv : RelCWComplex.map 0 v ![] = b) :
    CellMaps (Total b M) where
  cell n := RelCWComplex.cell (univ : Set B) n ⊕ ConeCell M n
  map := cellMap
  continuousOn {n} i := by
    obtain i | c := i
    · exact (base b M).continuous.comp_continuousOn (RelCWComplex.continuousOn n i)
    · exact continuousOn_coneMap c
  eq_of_map_eq {n m i j y z} hy hz h := by
    obtain i | c := i <;> obtain j | c' := j
    · have h' := base_injective h
      have hy' := mem_image_of_mem (RelCWComplex.map n i) hy
      have hz' := mem_image_of_mem (RelCWComplex.map m j) hz
      obtain rfl := CWComplex.dim_eq_of_mem hy' (h' ▸ hz')
      obtain rfl := CWComplex.cell_eq_of_mem hy' (h' ▸ hz')
      rw [← CWComplex.symm_map i hy, ← CWComplex.symm_map i hz, h']
    · exact absurd (congrArg (height c'.index) h).symm (height_coneMap c' hz)
    · exact absurd (congrArg (height c.index) h) (height_coneMap c hy)
    · have h' := eq_of_coneMap_eq hy hz h
      cases h'
      rfl
  mapsTo {n} i := by
    classical
    obtain i | c := i
    · obtain ⟨J, hJ⟩ := CWComplex.mapsTo n i
      refine ⟨fun m => (J m).image .inl, fun y hy => ?_⟩
      obtain ⟨m, hm, j, hj, z, hz, hzy⟩ := by simpa only [mem_iUnion] using hJ hy
      simp only [mem_iUnion]
      exact ⟨m, hm, .inl j, Finset.mem_image_of_mem _ hj, z, hz, congrArg (base b M) hzy⟩
    cases n with
    | zero => exact ⟨fun _ => ∅, by simp [Matrix.zero_empty, sphere_eq_empty_of_subsingleton]⟩
    | succ n =>
      obtain ⟨k, i⟩ := c
      obtain ⟨J, hJ⟩ := CWComplex.mapsTo n i
      refine ⟨fun m => match m with
        | 0 => {.inl v, .inr k}
        | m + 1 => (J m).image fun j => .inr ⟨k, j⟩, fun y hy => ?_⟩
      simp only [mem_iUnion]
      have h1 := mem_closedBall_iff.1 (sphere_subset_closedBall hy)
      by_cases h2 : Fin.tail y ∈ ball (0 : Fin n → ℝ) 1
      · have h3 : |y 0| = 1 := h1.1.eq_of_not_lt fun h3 =>
          (mem_sphere.1 hy).not_lt (mem_ball_iff.2 ⟨h3, h2⟩)
        rcases eq_or_eq_neg_of_abs_eq h3 with h | h
        · have h4 : level (y 0) = 1 := Subtype.ext (by rw [coe_level h1.1, h]; norm_num)
          refine ⟨0, n.succ_pos, .inl v, by simp, ![], by simp [Matrix.zero_empty], ?_⟩
          change base b M (RelCWComplex.map 0 v ![]) = cyl b M k (_, level (y 0))
          rw [h4, cyl_one, hv]
        · have h4 : level (y 0) = 0 := Subtype.ext (by rw [coe_level h1.1, h]; norm_num)
          refine ⟨0, n.succ_pos, .inr k, by simp, ![], by simp [Matrix.zero_empty], ?_⟩
          change cyl b M k (_, 0) = cyl b M k (_, level (y 0))
          rw [h4]
          exact cyl_zero _ _ _
      · obtain ⟨m, hm, j, hj, hx⟩ := by
          simpa only [mem_iUnion] using hJ ((mem_closedBall.1 h1.2).eq_of_not_lt h2)
        exact ⟨m + 1, Nat.succ_lt_succ hm, .inr ⟨k, j⟩, Finset.mem_image_of_mem _ hj,
          cyl_mem j hx _⟩
  isClosed A hA := by
    refine isClosed_of_preimage ?_ fun k => ?_
    · refine (CWComplex.closed (univ : Set B) _ (subset_univ _)).2 fun n i => ?_
      convert ((hA n (.inl i)).preimage (base b M).continuous) using 1
      ext x
      refine and_congr_right fun _ => ⟨fun ⟨y, hy, h⟩ => ⟨y, hy, congrArg (base b M) h⟩, ?_⟩
      rintro ⟨y, hy, h⟩
      exact ⟨y, hy, base_injective h⟩
    · refine CWComplex.isClosed_of_isClosed_inter_closedCell_prod fun n i => ?_
      convert ((hA (n + 1) (.inr ⟨k, i⟩)).preimage (cyl b M k).continuous).inter
        ((RelCWComplex.isClosed_closedCell (i := i)).prod (isClosed_univ (X := I))) using 1
      ext p
      exact ⟨fun h => ⟨⟨h.1, cyl_mem i h.2.1 p.2⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
  exists_mem z := by
    obtain ⟨x, rfl⟩ | ⟨k, m, t, -, rfl⟩ := cases z
    · obtain ⟨n, i, y, hy, h⟩ := CWComplex.exists_mem_openCell x
      exact ⟨n, .inl i, y, ball_subset_closedBall hy, congrArg (base b M) h⟩
    · obtain ⟨n, i, h⟩ := CWComplex.exists_mem_openCell m
      exact ⟨n + 1, .inr ⟨k, i⟩, cyl_mem i (RelCWComplex.openCell_subset_closedCell n i h) t⟩

variable (b) in
/-- The point `b` is a vertex. -/
class IsVertex : Prop where
  exists_map_eq : ∃ v : RelCWComplex.cell (univ : Set B) 0, RelCWComplex.map 0 v ![] = b

/-- A nonempty CW complex has a vertex. -/
theorem exists_isVertex [Nonempty B] : ∃ b : B, IsVertex b := by
  have h (n : ℕ) (i : RelCWComplex.cell (univ : Set B) n) :
      Nonempty (RelCWComplex.cell (univ : Set B) 0) := by
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      cases n with
      | zero => exact ⟨i⟩
      | succ n =>
        obtain ⟨J, hJ⟩ := CWComplex.mapsTo _ i
        have h1 : (fun _ => 1 : Fin (n + 1) → ℝ) ∈ sphere 0 1 := by simp [pi_norm_const]
        obtain ⟨m, hm, j, -⟩ := by simpa only [mem_iUnion] using hJ h1
        exact ih m hm j
  obtain ⟨n, i, -⟩ := CWComplex.exists_mem_openCell (Classical.arbitrary B)
  exact (h n i).elim fun v => ⟨_, v, rfl⟩

variable [hb : IsVertex b]

/-- The space is a CW complex. -/
instance cwSpace : CWSpace (Total b M) where
  toCWComplex := (cellMaps hb.exists_map_eq.choose hb.exists_map_eq.choose_spec).cwComplex

variable (b M) in
/-- The cells of the first `k` cones. -/
def stageCell (k n : ℕ) : Set (RelCWComplex.cell (univ : Set (Total b M)) n) :=
  {c : RelCWComplex.cell (univ : Set B) n ⊕ ConeCell M n | ∀ c', c = .inr c' → c'.index < k}

theorem iUnion_stageCell (k : ℕ) : (∅ : Set (Total b M)) ∪ ⋃ (n : ℕ) (c : stageCell b M k n),
    RelCWComplex.openCell (C := univ) n c.1 = stageSet b M k := by
  rw [empty_union]
  ext z
  simp only [mem_iUnion]
  constructor
  · rintro ⟨n, ⟨i | c, hc⟩, y, hy, rfl⟩ j hj
    · rfl
    · obtain ⟨p, hp⟩ := coneMap_mem (b := b) c y
      exact (congrArg (height j) hp).trans (height_cyl_of_ne ((hc c rfl).trans_le hj).ne p)
  · intro hz
    obtain ⟨n, i, h⟩ := CWComplex.exists_mem_openCell z
    refine ⟨n, ⟨i, ?_⟩, h⟩
    rintro c rfl
    obtain ⟨y, hy, rfl⟩ := h
    by_contra hk
    exact height_coneMap c hy (hz _ (not_lt.1 hk))

variable (b M) in
/-- The subcomplex of the first `k` cones. -/
def stage (k : ℕ) : RelCWComplex.Subcomplex (univ : Set (Total b M)) :=
  ⟨stageSet b M k, stageCell b M k, isClosed_stageSet k, iUnion_stageCell k⟩

theorem monotone_stage : Monotone (stage b M) := fun _ _ h _ hz => stageSet_mono h hz

theorem iUnion_stage : ⋃ k, (stage b M k : Set (Total b M)) = univ := iUnion_stageSet

/-- The vertex `b` lies in every nonempty skeleton. -/
theorem base_mem_skeletonLT {m : ℕ} (hm : m ≠ 0) :
    base b M b ∈ RelCWComplex.skeletonLT (univ : Set (Total b M)) m := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
  refine RelCWComplex.skeletonLT_mono (show ((0 : ℕ) : ℕ∞) + 1 ≤ ((m + 1 : ℕ) : ℕ∞) by
    exact_mod_cast (by omega : 0 + 1 ≤ m + 1)) ?_
  exact RelCWComplex.closedCell_subset_skeletonLT (C := (univ : Set (Total b M))) 0
    (Sum.inl hb.exists_map_eq.choose) ⟨![], by simp [Matrix.zero_empty],
      congrArg (base b M) hb.exists_map_eq.choose_spec⟩

end ComplementaryLemmas.ConeSequence

end
