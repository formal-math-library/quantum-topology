/-
The CW complex of a tower of cell attachments.
-/
import Canon.Bordism.Higher.StructureGroup.Proofs.Cells.Attachment
import Canon.Bordism.Higher.StructureGroup.Proofs.Cells.Tower
import Mathlib.Topology.CWComplex.Classical.Basic

/-!
# The CW complex of a tower of cell attachments

A cellular tower starts with a discrete space and passes from stage `k` to stage `k + 1` by
attaching cells of dimension `k + 1`. Its colimit is a Hausdorff space with a CW structure whose
skeleta are the stages.

* `CellularTower`: the data of such a tower.
* `CellularTower.cwComplex`: the CW structure on the colimit.
* `CellularTower.skeleton_eq_range`: the `k`-skeleton is the `k`-th stage.
-/

open Set Metric Function Topology

namespace CobordismGeneral.StructureGroup

/-- A tower of spaces that starts with a discrete space and in which every stage is obtained from
the preceding one by attaching cells of the next dimension. -/
structure CellularTower extends Tower where
  /-- The cells attached to stage `k`, of dimension `k + 1`. -/
  newCell : ℕ → Type
  /-- The characteristic maps of the attached cells. -/
  charMap : ∀ k, newCell k → C(closedBall (0 : Fin (k + 1) → ℝ) 1, toTower.stage (k + 1))
  /-- Every step is an attachment of cells. -/
  attach : ∀ k, IsCellAttachment (toTower.step k) (charMap k)
  /-- The first stage is discrete. -/
  discrete : DiscreteTopology (toTower.stage 0)

namespace CellularTower

variable (T : CellularTower)

/-- The maps of the tower are closed embeddings. -/
theorem isClosedEmbedding_step (k : ℕ) : IsClosedEmbedding (T.step k) :=
  (T.attach k).isClosedEmbedding

/-- The stages are Hausdorff. -/
theorem t2Space_stage : ∀ k, T2Space (T.stage k)
  | 0 => have := T.discrete; inferInstance
  | k + 1 => have := t2Space_stage k; (T.attach k).t2Space

instance (k : ℕ) : T2Space (T.stage k) := T.t2Space_stage k

/-- The colimit is Hausdorff. -/
instance : T2Space T.Space :=
  Tower.t2Space T.isClosedEmbedding_step fun k _ _ => (T.attach k).exists_open_extension

/-- The cells of the colimit: the points of the first stage and the attached cells. -/
def Cell : ℕ → Type
  | 0 => T.stage 0
  | k + 1 => T.newCell k

/-- The characteristic maps of the cells of the colimit. -/
def cellMap : ∀ n, T.Cell n → C(closedBall (0 : Fin n → ℝ) 1, T.Space)
  | 0, x => ContinuousMap.const _ (T.incl 0 x)
  | k + 1, i => (T.incl (k + 1)).comp (T.charMap k i)

/-- A cell lies in the stage of its dimension. -/
theorem cellMap_mem_range : ∀ (n : ℕ) (i : T.Cell n) (y : closedBall (0 : Fin n → ℝ) 1),
    T.cellMap n i y ∈ range (T.incl n)
  | 0, _, _ => ⟨_, rfl⟩
  | _ + 1, _, _ => ⟨_, rfl⟩

/-- The boundary of a cell lies in the preceding stage. -/
theorem cellMap_mem_range_of_norm_eq_one (k : ℕ) (i : T.Cell (k + 1))
    (y : closedBall (0 : Fin (k + 1) → ℝ) 1) (hy : ‖(y : Fin (k + 1) → ℝ)‖ = 1) :
    T.cellMap (k + 1) i y ∈ range (T.incl k) := by
  obtain ⟨a, ha⟩ := (T.attach k).frontier i
  refine ⟨a ⟨y, mem_sphere_zero_iff_norm.2 hy⟩, ?_⟩
  rw [← T.incl_step, ha]
  rfl

/-- An interior point of a cell is in no stage below the dimension of the cell. -/
theorem le_of_cellMap_eq_incl : ∀ {n : ℕ} (i : T.Cell n) (y : closedBall (0 : Fin n → ℝ) 1),
    ‖(y : Fin n → ℝ)‖ < 1 → ∀ {l : ℕ} (x : T.stage l),
      T.incl l x = T.cellMap n i y → n ≤ l
  | 0, _, _, _, _, _, _ => Nat.zero_le _
  | k + 1, i, y, hy, l, x, h => by
    by_contra hl
    have hl' : l ≤ k := by omega
    refine (T.attach k).notMem_range i y hy ⟨T.push hl' x,
      Tower.injective_incl T.isClosedEmbedding_step (k + 1) ?_⟩
    rw [T.incl_step, T.incl_push, h]
    rfl

/-- An interior point of a cell is the image of no other point of a cell of at most the same
dimension. -/
theorem eq_of_cellMap_eq {n : ℕ} {i i' : T.Cell n} {y y' : closedBall (0 : Fin n → ℝ) 1}
    (hy : ‖(y : Fin n → ℝ)‖ < 1) (h : T.cellMap n i y = T.cellMap n i' y') :
    i = i' ∧ y = y' := by
  cases n with
  | zero => exact ⟨Tower.injective_incl T.isClosedEmbedding_step 0 h,
      Subtype.ext (Subsingleton.elim _ _)⟩
  | succ k =>
    have hy' : ‖(y' : Fin (k + 1) → ℝ)‖ < 1 := by
      refine (mem_closedBall_zero_iff.1 y'.2).lt_of_ne fun e => ?_
      obtain ⟨x, hx⟩ := T.cellMap_mem_range_of_norm_eq_one k i' y' e
      have := T.le_of_cellMap_eq_incl i y hy x (hx.trans h.symm)
      omega
    exact (T.attach k).eq_of_apply_eq i i' y y' hy hy'
      (Tower.injective_incl T.isClosedEmbedding_step (k + 1) h)

/-- The cells attached last whose interiors meet a given set. -/
def meetingCells (k : ℕ) (K : Set (T.stage (k + 1))) : Set (T.newCell k) :=
  {i | ∃ y : closedBall (0 : Fin (k + 1) → ℝ) 1,
    ‖(y : Fin (k + 1) → ℝ)‖ < 1 ∧ T.charMap k i y ∈ K}

/-- A compact part of a stage meets only finitely many of the cells attached last. -/
theorem finite_meetingCells (k : ℕ) {K : Set (T.stage (k + 1))} (hK : IsCompact K) :
    (T.meetingCells k K).Finite := by
  rw [← Set.finite_coe_iff]
  choose y hy hyK using fun i : T.meetingCells k K => i.2
  let p := fun i : T.meetingCells k K => T.charMap k i.1 (y i)
  have hp : Injective p := fun i j h =>
    Subtype.ext ((T.attach k).eq_of_apply_eq _ _ _ _ (hy i) (hy j) h).1
  have hcl : ∀ A, A ⊆ range p → IsClosed A := by
    intro A hA
    refine (T.attach k).isClosed_of A ?_ fun i => ?_
    · convert isClosed_empty
      refine eq_empty_of_forall_notMem fun x hx => ?_
      obtain ⟨i, hi⟩ := hA hx
      exact (T.attach k).notMem_range i.1 (y i) (hy i) ⟨x, hi.symm⟩
    · refine Set.Finite.isClosed (Set.Subsingleton.finite ?_)
      intro z hz z' hz'
      have key : ∀ {w}, T.charMap k i w ∈ A → ∃ h, w = y ⟨i, h⟩ := by
        intro w hw
        obtain ⟨l, hl⟩ := hA hw
        have hlt : ‖(w : Fin (k + 1) → ℝ)‖ < 1 := by
          refine (mem_closedBall_zero_iff.1 w.2).lt_of_ne fun e => ?_
          obtain ⟨a, ha⟩ := (T.attach k).frontier i
          exact (T.attach k).notMem_range l.1 (y l) (hy l)
            ⟨_, (ha ⟨w, mem_sphere_zero_iff_norm.2 e⟩).trans hl.symm⟩
        obtain ⟨e1, e2⟩ := (T.attach k).eq_of_apply_eq _ _ _ _ (hy l) hlt hl
        subst e1
        exact ⟨l.2, e2.symm⟩
      obtain ⟨_, rfl⟩ := key hz
      obtain ⟨_, rfl⟩ := key hz'
      rfl
  have hfin : (range p).Finite := by
    have hc : IsCompact (range p) := hK.of_isClosed_subset (hcl _ Subset.rfl)
      (range_subset_iff.2 hyK)
    have : DiscreteTopology (range p) := by
      refine discreteTopology_iff_forall_isClosed.2 fun A => ?_
      have := (hcl (Subtype.val '' A) (Subtype.coe_image_subset _ _)).preimage
        continuous_subtype_val (f := ((↑) : range p → _))
      rwa [Subtype.val_injective.preimage_image] at this
    exact hc.finite (isDiscrete_iff_discreteTopology.2 this)
  have := hfin.to_subtype
  exact Finite.of_injective (rangeFactorization p) fun i j h => hp (congrArg Subtype.val h)

/-- A compact part of a stage lies in finitely many cells of at most that dimension. -/
theorem exists_finset_cover : ∀ (k : ℕ) {K : Set (T.stage k)}, IsCompact K →
    ∃ I : ∀ n, Finset (T.Cell n),
      T.incl k '' K ⊆ ⋃ (n : ℕ) (_ : n < k + 1) (i ∈ I n), range (T.cellMap n i)
  | 0, K, hK => by
    have := T.discrete
    refine ⟨fun n => match n with | 0 => hK.finite_of_discrete.toFinset | _ + 1 => ∅, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact mem_iUnion₂.2 ⟨0, Nat.zero_lt_one, mem_iUnion₂.2
      ⟨x, hK.finite_of_discrete.mem_toFinset.2 hx, ⟨0, mem_closedBall_self zero_le_one⟩,
        rfl⟩⟩
  | k + 1, K, hK => by
    classical
    obtain ⟨I, hI⟩ := exists_finset_cover k
      ((T.isClosedEmbedding_step k).isCompact_preimage hK)
    refine ⟨Function.update I (k + 1) (I (k + 1) ∪ (T.finite_meetingCells k hK).toFinset), ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    rcases (T.attach k).exists_preimage x with ⟨z, rfl⟩ | ⟨i, y, rfl⟩
    · rw [T.incl_step]
      obtain ⟨n, hn, hz⟩ := mem_iUnion₂.1 (hI ⟨z, hx, rfl⟩)
      refine mem_iUnion₂.2 ⟨n, by omega, ?_⟩
      rwa [Function.update_of_ne (by omega)]
    · rcases (mem_closedBall_zero_iff.1 y.2).lt_or_eq with hy | hy
      · refine mem_iUnion₂.2 ⟨k + 1, by omega, mem_iUnion₂.2 ⟨i, ?_, y, rfl⟩⟩
        rw [Function.update_self]
        exact Finset.mem_union_right _ ((T.finite_meetingCells k hK).mem_toFinset.2 ⟨y, hy, hx⟩)
      · obtain ⟨a, ha⟩ := (T.attach k).frontier i
        have e : T.step k (a ⟨y, mem_sphere_zero_iff_norm.2 hy⟩) = T.charMap k i y := ha _
        rw [← e, T.incl_step]
        obtain ⟨n, hn, hz⟩ := mem_iUnion₂.1 (hI ⟨_, show _ ∈ K from e ▸ hx, rfl⟩)
        refine mem_iUnion₂.2 ⟨n, by omega, ?_⟩
        rwa [Function.update_of_ne (by omega)]

/-- A set with closed traces on all cells is closed. -/
theorem isClosed_of_cellMap {A : Set T.Space}
    (h : ∀ n i, IsClosed (T.cellMap n i ⁻¹' A)) : IsClosed A := by
  refine T.toTower.isClosed_iff.2 fun k => ?_
  induction k with
  | zero => have := T.discrete; exact isClosed_discrete _
  | succ k ih =>
    refine (T.attach k).isClosed_of _ ?_ fun i => h (k + 1) i
    have e : T.step k ⁻¹' (T.incl (k + 1) ⁻¹' A) = T.incl k ⁻¹' A :=
      Set.ext fun x => iff_of_eq (congrArg (fun q => q ∈ A) (T.incl_step k x))
    exact e.symm ▸ ih

open Classical in
/-- The characteristic map of a cell, extended by a constant outside the closed cube. -/
noncomputable def cellFun (n : ℕ) (i : T.Cell n) (y : Fin n → ℝ) : T.Space :=
  if h : y ∈ closedBall 0 1 then T.cellMap n i ⟨y, h⟩
  else T.cellMap n i ⟨0, mem_closedBall_self zero_le_one⟩

/-- On the closed cube the extended characteristic map is the characteristic map. -/
theorem cellFun_of_mem {n : ℕ} (i : T.Cell n) {y : Fin n → ℝ} (h : y ∈ closedBall 0 1) :
    T.cellFun n i y = T.cellMap n i ⟨y, h⟩ :=
  dif_pos h

/-- The image of a closed cell. -/
theorem cellFun_image_closedBall (n : ℕ) (i : T.Cell n) :
    T.cellFun n i '' closedBall 0 1 = range (T.cellMap n i) := by
  ext p
  exact ⟨fun ⟨y, hy, h⟩ => ⟨⟨y, hy⟩, (T.cellFun_of_mem i hy).symm.trans h⟩,
    fun ⟨y, h⟩ => ⟨y, y.2, (T.cellFun_of_mem i y.2).trans h⟩⟩

/-- Interior points of equal image coincide. -/
theorem eq_of_cellFun_eq {n : ℕ} {i i' : T.Cell n} {y y' : Fin n → ℝ} (hy : y ∈ ball 0 1)
    (hy' : y' ∈ closedBall 0 1) (h : T.cellFun n i y = T.cellFun n i' y') :
    i = i' ∧ y = y' := by
  rw [T.cellFun_of_mem i (ball_subset_closedBall hy), T.cellFun_of_mem i' hy'] at h
  obtain ⟨e, e'⟩ := T.eq_of_cellMap_eq (mem_ball_zero_iff.1 hy) h
  exact ⟨e, congrArg Subtype.val e'⟩

/-- The CW structure of the colimit of a cellular tower. -/
@[instance_reducible]
noncomputable def cwComplex : CWComplex (univ : Set T.Space) where
  cell := T.Cell
  map n i := InjOn.toPartialEquiv (T.cellFun n i) (ball 0 1)
    fun _ hy _ hy' h => (T.eq_of_cellFun_eq hy (ball_subset_closedBall hy') h).2
  source_eq _ _ := rfl
  continuousOn n i := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (T.cellMap n i).continuous.congr fun y => (T.cellFun_of_mem i y.2).symm
  continuousOn_symm n i := by
    have hinj : InjOn (T.cellFun n i) (ball 0 1) := fun _ hy _ hy' h =>
      (T.eq_of_cellFun_eq hy (ball_subset_closedBall hy') h).2
    rw [continuousOn_iff_isClosed]
    intro C hC
    refine ⟨T.cellFun n i '' (closedBall 0 1 ∩ C), ?_, ?_⟩
    · refine ((isCompact_closedBall (0 : Fin n → ℝ) 1).inter_right hC).image_of_continuousOn
        (ContinuousOn.mono ?_ inter_subset_left) |>.isClosed
      rw [continuousOn_iff_continuous_domRestrict]
      exact (T.cellMap n i).continuous.congr fun y => (T.cellFun_of_mem i y.2).symm
    · ext p
      constructor
      · rintro ⟨hp, y, hy, rfl⟩
        change Function.invFunOn (T.cellFun n i) (ball 0 1) _ ∈ C at hp
        rw [hinj.leftInvOn_invFunOn hy] at hp
        exact ⟨⟨y, ⟨ball_subset_closedBall hy, hp⟩, rfl⟩, y, hy, rfl⟩
      · rintro ⟨⟨z, ⟨hz, hzC⟩, hzp⟩, y, hy, rfl⟩
        refine ⟨?_, y, hy, rfl⟩
        change Function.invFunOn (T.cellFun n i) (ball 0 1) _ ∈ C
        rw [hinj.leftInvOn_invFunOn hy, (T.eq_of_cellFun_eq hy hz hzp.symm).2]
        exact hzC
  pairwiseDisjoint' := by
    rintro ⟨n, i⟩ - ⟨m, j⟩ - hne
    rw [Function.onFun, disjoint_left]
    rintro _ ⟨y, hy, rfl⟩ ⟨z, hz, h⟩
    change T.cellFun m j z = T.cellFun n i y at h
    rw [T.cellFun_of_mem _ (ball_subset_closedBall hz),
      T.cellFun_of_mem _ (ball_subset_closedBall hy)] at h
    obtain ⟨u, hu⟩ := T.cellMap_mem_range n i ⟨y, ball_subset_closedBall hy⟩
    obtain ⟨v, hv⟩ := T.cellMap_mem_range m j ⟨z, ball_subset_closedBall hz⟩
    have h1 := T.le_of_cellMap_eq_incl j _ (mem_ball_zero_iff.1 hz) u (hu.trans h.symm)
    have h2 := T.le_of_cellMap_eq_incl i _ (mem_ball_zero_iff.1 hy) v (hv.trans h)
    obtain rfl : n = m := le_antisymm h2 h1
    exact hne (congrArg (Sigma.mk n) (T.eq_of_cellMap_eq (mem_ball_zero_iff.1 hy) h.symm).1)
  mapsTo' n i := by
    cases n with
    | zero => exact ⟨fun _ => ∅, fun y hy => absurd (mem_sphere_zero_iff_norm.1 hy) (by
        rw [Subsingleton.elim y 0, norm_zero]; exact zero_ne_one)⟩
    | succ k =>
      obtain ⟨a, ha⟩ := (T.attach k).frontier i
      obtain ⟨I, hI⟩ := T.exists_finset_cover k (isCompact_range a.continuous)
      refine ⟨I, fun y hy => ?_⟩
      have e : T.cellFun (k + 1) i y = T.incl k (a ⟨y, hy⟩) := by
        rw [T.cellFun_of_mem _ (sphere_subset_closedBall hy), ← T.incl_step, ha]
        rfl
      change T.cellFun (k + 1) i y ∈ _
      rw [e]
      obtain ⟨n, hn, hy'⟩ := mem_iUnion₂.1 (hI ⟨_, ⟨_, rfl⟩, rfl⟩)
      refine mem_iUnion₂.2 ⟨n, hn, ?_⟩
      simp only [← T.cellFun_image_closedBall] at hy'
      exact hy'
  closed' A _ hA := T.isClosed_of_cellMap fun n i => by
    have := (hA n i).preimage (T.cellMap n i).continuous
    change IsClosed (T.cellMap n i ⁻¹' (A ∩ T.cellFun n i '' closedBall 0 1)) at this
    rwa [T.cellFun_image_closedBall, preimage_inter, preimage_range, inter_univ] at this
  union' := by
    refine eq_univ_of_forall fun p => ?_
    obtain ⟨k, x, rfl⟩ := T.toTower.exists_incl p
    obtain ⟨I, hI⟩ := T.exists_finset_cover k (isCompact_singleton (x := x))
    obtain ⟨n, -, h⟩ := mem_iUnion₂.1 (hI (mem_image_of_mem _ rfl))
    obtain ⟨i, -, h⟩ := mem_iUnion₂.1 h
    rw [← T.cellFun_image_closedBall] at h
    exact mem_iUnion₂.2 ⟨n, i, h⟩

/-- The `k`-skeleton of the colimit is the image of stage `k`. -/
theorem skeleton_eq_range (k : ℕ) :
    letI := T.cwComplex
    (RelCWComplex.skeleton (univ : Set T.Space) (k : ℕ∞) : Set T.Space) =
      range (T.incl k) := by
  let _ := T.cwComplex
  ext p
  rw [RelCWComplex.skeleton, RelCWComplex.coe_skeletonLT, empty_union]
  constructor
  · intro hp
    obtain ⟨n, hn, hp⟩ := mem_iUnion₂.1 hp
    obtain ⟨i, hp⟩ := mem_iUnion.1 hp
    have hn' : n ≤ k := Order.le_of_lt_add_one hn |> ENat.natCast_le_natCast.1
    obtain ⟨y, hy, rfl⟩ := hp
    obtain ⟨x, hx⟩ := T.cellMap_mem_range n i ⟨y, hy⟩
    exact ⟨T.push hn' x, (T.incl_push hn' x).trans (hx.trans (T.cellFun_of_mem i hy).symm)⟩
  · rintro ⟨x, rfl⟩
    obtain ⟨I, hI⟩ := T.exists_finset_cover k (isCompact_singleton (x := x))
    obtain ⟨n, hn, h⟩ := mem_iUnion₂.1 (hI (mem_image_of_mem _ rfl))
    obtain ⟨i, -, h⟩ := mem_iUnion₂.1 h
    rw [← T.cellFun_image_closedBall] at h
    exact mem_iUnion₂.2 ⟨n, by exact_mod_cast hn, mem_iUnion.2 ⟨i, h⟩⟩

end CellularTower

end CobordismGeneral.StructureGroup
