import Canon.Geometry.Manifold.Bordism.Corners.Depth
import Canon.Lemmas.ComplementaryLemmas.UnitCube.Sides

/-!
# The boundary of the unit cube, sorted by the last coordinate at an end

A boundary point of the cube `[0,1]^n` is sorted by its last coordinate that is `0` or `1`: if it is
the `j`-th one, the point lies on the image of the product of the cube of the coordinates before `j`
and the interior of the cube of the coordinates after `j`. If one side of the last direction is set
apart, its points are sorted in the same way among themselves.

## Main definitions

* `ComplementaryLemmas.UnitCube.Cell`: the unit cube if a proposition holds, and otherwise the empty set.
* `ComplementaryLemmas.UnitCube.insertEnd`: the product map onto a side.
* `ComplementaryLemmas.UnitCube.appendOne`: the map onto the side of the last direction that is set apart.

## Main results

* `ComplementaryLemmas.UnitCube.isSmoothEmbedding_insertEnd`, `isSmoothEmbedding_appendOne`: these maps are
  smooth embeddings.
* `ComplementaryLemmas.UnitCube.isBoundaryDecomposition_insertEnd`: the boundary is sorted by the last
  coordinate at an end.
* `ComplementaryLemmas.UnitCube.pairwise_disjoint_and_iUnion_eq`: the same if one side of the last
  direction is set apart.
-/

open Set Topology Manifold ChartedSpace
open scoped ContDiff

noncomputable section

namespace ComplementaryLemmas

namespace UnitCube

/-- The unit cube `[0,1]^m` if `P` holds, and the empty manifold otherwise. -/
abbrev Cell (P : Prop) (m : ℕ) : Type :=
  (⟨{_x | P}, isOpen_const⟩ : TopologicalSpace.Opens (UnitCube m))

variable {P Q : Prop} {j m n : ℕ}

/-- The cells are compact. -/
instance : CompactSpace (Cell P m) :=
  isCompact_iff_compactSpace.1 (isClosed_const.isCompact : IsCompact {_x : UnitCube m | P})

/-- The depth of a point of a cell is the number of its coordinates that are `0` or `1`. -/
theorem cornerIndex_cell (x : Cell P m) : cornerIndex (m := m) x = x.1.ends.card :=
  cornerIndex_eq x.1

/-- The depth of a cell is at most its dimension. -/
theorem depth_cell_le : depth (m := m) (Cell P m) ≤ m :=
  ciSup_le' fun x => (cornerIndex_cell x).trans_le
    ((Finset.card_le_univ _).trans_eq (Fintype.card_fin m))

/-- The `c`-th entry of a tuple of points of the interval, and `0` if there is none. -/
def nth (t : Fin m → unitInterval) (c : ℕ) : unitInterval :=
  if h : c < m then t ⟨c, h⟩ else 0

/-- The entries of a tuple. -/
theorem nth_of_lt (t : Fin m → unitInterval) {c : ℕ} (h : c < m) : nth t c = t ⟨c, h⟩ :=
  dif_pos h

/-- The entries depend continuously on the tuple. -/
theorem continuous_nth (c : ℕ) : Continuous fun t : Fin m → unitInterval => nth t c := by
  by_cases h : c < m
  · simpa only [nth_of_lt _ h] using continuous_apply _
  · simpa only [nth, dif_neg h] using continuous_const

/-- The coordinates are continuous functions on a cell. -/
theorem continuous_nth_entry (c : ℕ) : Continuous fun x : Cell P m => nth x.1.entry c := by
  have h : Continuous fun x : UnitCube m => nth x.entry c := continuous_nth c
  exact h.comp continuous_subtype_val

/-- The end `0` or `1` of the interval. -/
def endpoint (ε : Bool) : unitInterval := bif ε then 1 else 0

/-- The ends of the interval are `0` and `1`. -/
theorem endpoint_eq (ε : Bool) : (endpoint ε : ℝ) = 0 ∨ (endpoint ε : ℝ) = 1 := by
  cases ε
  exacts [Or.inl rfl, Or.inr rfl]

/-- The point with the coordinates of `p.1`, then an end of the interval, and then the coordinates
of `p.2`. -/
def insertEnd (h : P → Q) (j : ℕ) (ε : Bool) (p : (Fin j → unitInterval) × Cell P m) : Cell Q n :=
  ⟨(fun c : Fin n => if (c : ℕ) < j then nth p.1 c else
    if (c : ℕ) = j then endpoint ε else nth p.2.1.entry (c - (j + 1)) : Fin n → unitInterval),
    h p.2.2⟩

/-- The point with the coordinates of `z` and the last coordinate `1`. -/
def appendOne (h : P → Q) (z : Cell P m) : Cell Q n :=
  ⟨(fun c : Fin n => if (c : ℕ) < m then nth z.1.entry c else 1 : Fin n → unitInterval), h z.2⟩

/-- The coordinates of a point with an inserted end. -/
theorem nth_insertEnd (h : P → Q) (ε : Bool) (p : (Fin j → unitInterval) × Cell P m) {c : ℕ}
    (hc : c < n) : nth (insertEnd (n := n) h j ε p).1.entry c = if c < j then nth p.1 c else
      if c = j then endpoint ε else nth p.2.1.entry (c - (j + 1)) :=
  nth_of_lt _ hc

/-- The coordinates of a point with the last coordinate `1`. -/
theorem nth_appendOne (h : P → Q) (z : Cell P m) {c : ℕ} (hc : c < n) :
    nth (appendOne (n := n) h z).1.entry c = if c < m then nth z.1.entry c else 1 :=
  nth_of_lt _ hc

/-- Two points of a cell with the same coordinates are equal. -/
theorem ext_nth {x y : Cell P m} (h : ∀ c < m, nth x.1.entry c = nth y.1.entry c) : x = y :=
  Subtype.ext (ext_coord fun c => congrArg Subtype.val
    ((nth_of_lt _ c.2).symm.trans ((h c c.2).trans (nth_of_lt _ c.2))))

/-- A coordinate map to a cell is a smooth embedding if it is the inclusion of a hyperplane in the
charts. -/
theorem isSmoothEmbedding_of_flip {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [CompactSpace M] {f : M → Cell Q n} (hc : Continuous f)
    (hi : Function.Injective f) (L : (E × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (h : ∀ p, ∀ q ∈ (chartAt H p).source, ∀ c,
      flip ((f p).1.vertex c) ((f q).1.coord c) < 1 ∧
        flip ((f p).1.vertex c) ((f q).1.coord c) = L (I (chartAt H p q), 0) c) :
    IsSmoothEmbedding I (modelWithCornersEuclideanQuadrant n) ∞ f := by
  refine ⟨⟨ℝ, inferInstance, inferInstance, fun p => ?_⟩, (hc.isClosedEmbedding hi).isEmbedding⟩
  refine IsImmersionAtOfComplement.mk_of_charts L (chartAt _ p) (chartAt _ (f p))
    (mem_chart_source _ p) (mem_chart_source _ _) (IsManifold.chart_mem_maximalAtlas p)
    (IsManifold.chart_mem_maximalAtlas _) (fun q hq => ?_) ?_
  · show f q ∈ ((chartAt (EuclideanQuadrant n) (f p).1).subtypeRestr ⟨f p⟩).source
    rw [OpenPartialHomeomorph.subtypeRestr_source]
    exact fun c => (h p q hq c).1
  intro u hu
  rw [OpenPartialHomeomorph.extend_target_eq_image_source] at hu
  obtain ⟨q, hq, rfl⟩ := hu
  rw [Function.comp_apply, Function.comp_apply, OpenPartialHomeomorph.extend_left_inv _ hq]
  ext c
  exact (h p q hq c).2

/-- The model space of the cube as the product of those of the first `j` coordinates, of the last
`m` ones and of the one between them. -/
def insertModel (hn : j + 1 + m = n) :
    (((Fin j → EuclideanSpace ℝ (Fin 1)) × EuclideanSpace ℝ (Fin m)) × ℝ) ≃L[ℝ]
      EuclideanSpace ℝ (Fin n) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun q => WithLp.toLp 2 fun c => if h : (c : ℕ) < j then q.1.1 ⟨c, h⟩ 0 else
        if h' : (c : ℕ) = j then q.2 else q.1.2 ⟨c - (j + 1), by have := c.2; omega⟩
      invFun := fun v => ((fun l => WithLp.toLp 2 fun _ => v ⟨l, by have := l.2; omega⟩,
        WithLp.toLp 2 fun i => v ⟨j + 1 + i, by have := i.2; omega⟩), v ⟨j, by omega⟩)
      map_add' := fun q r => by
        ext c
        simp only [PiLp.add_apply]
        split_ifs <;> rfl
      map_smul' := fun t q => by
        ext c
        simp only [PiLp.smul_apply]
        split_ifs <;> rfl
      left_inv := fun q => by
        refine Prod.ext (Prod.ext (funext fun l => ?_) ?_) ?_
        · ext i
          simp [Subsingleton.elim i 0]
        · ext i
          have h1 : ¬ j + 1 + (i : ℕ) < j := by omega
          have h2 : ¬ j + 1 + (i : ℕ) = j := by omega
          simp [h1, h2]
        · simp
      right_inv := fun v => by
        ext c
        simp only
        split_ifs with h1 h2
        · rfl
        · exact congrArg v (Fin.ext h2.symm)
        · exact congrArg v (Fin.ext (show j + 1 + ((c : ℕ) - (j + 1)) = c by omega)) }

/-- The first `j` coordinates. -/
theorem insertModel_of_lt (hn : j + 1 + m = n) {c : Fin n} (h : (c : ℕ) < j)
    (q : ((Fin j → EuclideanSpace ℝ (Fin 1)) × EuclideanSpace ℝ (Fin m)) × ℝ) :
    insertModel hn q c = q.1.1 ⟨c, h⟩ 0 :=
  dif_pos h

/-- The map that inserts an end is continuous. -/
theorem continuous_insertEnd (h : P → Q) (j : ℕ) (ε : Bool) :
    Continuous (insertEnd h j ε : (Fin j → unitInterval) × Cell P m → Cell Q n) := by
  refine Continuous.subtype_mk (continuous_pi
    (X := (Fin j → unitInterval) × Cell P m) fun c : Fin n => ?_) _
  split_ifs
  · exact (continuous_nth _).comp continuous_fst
  · exact continuous_const
  · exact (continuous_nth_entry _).comp continuous_snd

/-- The map that inserts an end is injective. -/
theorem insertEnd_injective (h : P → Q) (hn : P → j + 1 + m = n) (ε : Bool) :
    Function.Injective (insertEnd h j ε : (Fin j → unitInterval) × Cell P m → Cell Q n) := by
  intro p q hpq
  have hn := hn p.2.2
  have key : ∀ c < n, _ = _ := fun c hc =>
    (nth_insertEnd h ε p hc).symm.trans ((congrArg (fun x : Cell Q n => nth x.1.entry c) hpq).trans
      (nth_insertEnd h ε q hc))
  refine Prod.ext (funext fun l => ?_) (ext_nth fun c hc => ?_)
  · have := key l (by have := l.2; omega)
    rwa [if_pos l.2, if_pos l.2, nth_of_lt _ l.2, nth_of_lt _ l.2] at this
  · have := key (j + 1 + c) (by omega)
    rwa [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      Nat.add_sub_cancel_left] at this

/-- The product map onto a side of a cell is a smooth embedding. -/
theorem isSmoothEmbedding_insertEnd (h : P → Q) (hn : P → j + 1 + m = n) (ε : Bool) :
    IsSmoothEmbedding ((ModelWithCorners.pi fun _ : Fin j => 𝓡∂ 1).prod
        (modelWithCornersEuclideanQuadrant m)) (modelWithCornersEuclideanQuadrant n) ∞
      (insertEnd h j ε : (Fin j → unitInterval) × Cell P m → Cell Q n) := by
  by_cases hP : P
  · have hn' := hn hP
    have : IsManifold ((ModelWithCorners.pi fun _ : Fin j => 𝓡∂ 1).prod
      (modelWithCornersEuclideanQuadrant m)) ∞ ((Fin j → unitInterval) × Cell P m) := inferInstance
    refine isSmoothEmbedding_of_flip (continuous_insertEnd h j ε) (insertEnd_injective h hn ε)
      (insertModel hn') fun p q hq c => ?_
    have hc := c.2
    have h1 : q.1 ∈ (chartAt (ModelPi fun _ : Fin j => EuclideanHalfSpace 1) p.1).source := hq.1
    have h2 : q.2 ∈ ((chartAt (EuclideanQuadrant m) p.2.1).subtypeRestr ⟨p.2⟩).source := hq.2
    rw [OpenPartialHomeomorph.subtypeRestr_source] at h2
    have h2 : ∀ i, flip (p.2.1.vertex i) (q.2.1.coord i) < 1 := h2
    have hcoord : ∀ r : (Fin j → unitInterval) × Cell P m, (insertEnd (n := n) h j ε r).1.coord c =
        (if (c : ℕ) < j then nth r.1 c else if (c : ℕ) = j then endpoint ε else
          nth r.2.1.entry (c - (j + 1)) : unitInterval) := fun r => rfl
    rcases lt_trichotomy (c : ℕ) j with hlt | heq | hgt
    · have e : ∀ r, (insertEnd (n := n) h j ε r).1.coord c = r.1 ⟨c, hlt⟩ := fun r => by
        rw [hcoord, if_pos hlt, nth_of_lt _ hlt]
      rw [vertex, e, e]
      refine ⟨(mem_chartAt_unitInterval_source _ _).1 (h1 ⟨c, hlt⟩ (mem_univ _)), ?_⟩
      rw [insertModel_of_lt hn' hlt]
      exact (chartAt_unitInterval_apply _ _).symm
    · have e : ∀ r, (insertEnd (n := n) h j ε r).1.coord c = endpoint ε := fun r => by
        rw [hcoord, if_neg heq.not_lt, if_pos heq]
      have e0 : flip (decide ((endpoint ε : ℝ) = 1)) (endpoint ε) = 0 := by
        rcases endpoint_eq ε with h | h <;> simp [h, flip]
      rw [vertex, e, e, e0]
      exact ⟨one_pos, ((dif_neg heq.not_lt).trans (dif_pos heq)).symm⟩
    · have hlt : (c : ℕ) - (j + 1) < m := by omega
      have e : ∀ r, (insertEnd (n := n) h j ε r).1.coord c = r.2.1.coord ⟨c - (j + 1), hlt⟩ :=
        fun r => by rw [hcoord, if_neg hgt.not_gt, if_neg hgt.ne', nth_of_lt _ hlt]; rfl
      rw [vertex, e, e]
      exact ⟨h2 _, ((dif_neg hgt.not_gt).trans (dif_neg hgt.ne')).symm⟩
  · have : IsEmpty (Cell P m) := ⟨fun x => hP x.2⟩
    exact ⟨⟨ℝ, inferInstance, inferInstance, fun p => isEmptyElim p.2⟩,
      IsEmbedding.of_subsingleton _⟩

/-- The model space of the cube as the product of those of the first `m` coordinates and of the last
one. -/
def appendModel (hn : m + 1 = n) :
    (EuclideanSpace ℝ (Fin m) × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun q => WithLp.toLp 2 fun c => if h : (c : ℕ) < m then q.1 ⟨c, h⟩ else q.2
      invFun := fun v => (WithLp.toLp 2 fun i => v ⟨i, by have := i.2; omega⟩, v ⟨m, by omega⟩)
      map_add' := fun q r => by
        ext c
        simp only [PiLp.add_apply]
        split_ifs <;> rfl
      map_smul' := fun t q => by
        ext c
        simp only [PiLp.smul_apply]
        split_ifs <;> rfl
      left_inv := fun q => Prod.ext (by ext i; simp) (by simp)
      right_inv := fun v => by
        ext c
        simp only
        split_ifs with h
        · rfl
        · exact congrArg v (Fin.ext (show m = c by have := c.2; omega)) }

/-- The first `m` coordinates. -/
theorem appendModel_of_lt (hn : m + 1 = n) {c : Fin n} (h : (c : ℕ) < m)
    (q : EuclideanSpace ℝ (Fin m) × ℝ) : appendModel hn q c = q.1 ⟨c, h⟩ :=
  dif_pos h

/-- The last coordinate. -/
theorem appendModel_of_not_lt (hn : m + 1 = n) {c : Fin n} (h : ¬ (c : ℕ) < m)
    (q : EuclideanSpace ℝ (Fin m) × ℝ) : appendModel hn q c = q.2 :=
  dif_neg h

/-- The map onto the last side of a cell is a smooth embedding. -/
theorem isSmoothEmbedding_appendOne (h : P → Q) (hn : P → m + 1 = n) :
    IsSmoothEmbedding (modelWithCornersEuclideanQuadrant m) (modelWithCornersEuclideanQuadrant n) ∞
      (appendOne h : Cell P m → Cell Q n) := by
  by_cases hP : P
  · have hn' := hn hP
    have hcoord : ∀ (c : Fin n) (r : Cell P m), (appendOne (n := n) h r).1.coord c =
        (if (c : ℕ) < m then nth r.1.entry c else 1 : unitInterval) := fun c r => rfl
    refine isSmoothEmbedding_of_flip (Continuous.subtype_mk (continuous_pi
      (X := Cell P m) fun c : Fin n => ?_) _) (fun x y hxy => ext_nth fun c hc => ?_)
      (appendModel hn') fun p q hq c => ?_
    · split_ifs
      exacts [continuous_nth_entry _, continuous_const]
    · have := (nth_appendOne h x (show c < n by omega)).symm.trans
        ((congrArg (fun x : Cell Q n => nth x.1.entry c) hxy).trans (nth_appendOne h y (by omega)))
      rwa [if_pos hc, if_pos hc] at this
    · have h2 : q ∈ ((chartAt (EuclideanQuadrant m) p.1).subtypeRestr ⟨p⟩).source := hq
      rw [OpenPartialHomeomorph.subtypeRestr_source] at h2
      have h2 : ∀ i, flip (p.1.vertex i) (q.1.coord i) < 1 := h2
      by_cases hc : (c : ℕ) < m
      · have e : ∀ r, (appendOne (n := n) h r).1.coord c = r.1.coord ⟨c, hc⟩ := fun r => by
          rw [hcoord, if_pos hc, nth_of_lt _ hc]; rfl
        rw [vertex, e, e]
        exact ⟨h2 _, by rw [appendModel_of_lt hn' hc]; rfl⟩
      · have e : ∀ r, (appendOne (n := n) h r).1.coord c = 1 := fun r => by
          rw [hcoord, if_neg hc]; rfl
        have e0 : flip (decide ((1 : ℝ) = 1)) 1 = 0 := by simp [flip]
        rw [vertex, e, e, e0]
        exact ⟨one_pos, by rw [appendModel_of_not_lt hn' hc]⟩
  · have : IsEmpty (Cell P m) := ⟨fun x => hP x.2⟩
    exact ⟨⟨ℝ, inferInstance, inferInstance, isEmptyElim⟩, IsEmbedding.of_subsingleton _⟩

/-- The interior of a cell: no coordinate is `0` or `1`. -/
theorem mem_depthStratum_zero_cell {x : Cell P m} : x ∈ depthStratum (m := m) (Cell P m) 0 ↔
    ∀ c < m, 0 < (nth x.1.entry c : ℝ) ∧ (nth x.1.entry c : ℝ) < 1 := by
  show cornerIndex (m := m) x = 0 ↔ _
  rw [cornerIndex_cell, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  constructor
  · intro h c hc
    rw [nth_of_lt _ hc]
    exact notMem_ends.1 (h ⟨c, hc⟩)
  · intro h c
    have := h c c.2
    rw [nth_of_lt _ c.2] at this
    exact notMem_ends.2 this

/-- The closure of the points of depth one of the cube is its boundary. -/
theorem mem_closure_depth_one {y : UnitCube m} :
    y ∈ closure {z : UnitCube m | z.ends.card = 1} ↔ ∃ c, c ∈ y.ends := by
  constructor
  · intro hy
    have hsub : {z : UnitCube m | z.ends.card = 1} ⊆ ⋃ c, (side c 0 ∪ side c 1) := fun z hz => by
      obtain ⟨c, hc⟩ := Finset.card_eq_one.1 hz
      exact mem_iUnion.2 ⟨c, mem_ends.1 (hc ▸ Finset.mem_singleton_self c)⟩
    obtain ⟨c, hc⟩ := mem_iUnion.1 (closure_minimal hsub (isClosed_iUnion_of_finite fun c =>
      (isClosed_side c 0).union (isClosed_side c 1)) hy)
    exact ⟨c, mem_ends.2 hc⟩
  · rintro ⟨c, hc⟩
    have he := ends_sideMidpoint (i := c) (a := y.entry c) (mem_ends.1 hc)
    refine closure_mono (s := (sideMidpoint c (y.entry c)).cell) (fun z hz => ?_) ?_
    · have : z.ends = {c} := by
        rw [← he]
        ext i
        constructor
        · intro hi
          by_contra h
          exact notMem_ends.2 (hz.2 i h) hi
        · intro hi
          rw [mem_ends, hz.1 i hi]
          exact mem_ends.1 hi
      show z.ends.card = 1
      rw [this, Finset.card_singleton]
    · rw [closure_cell, he]
      intro i hi
      obtain rfl := Finset.mem_singleton.1 hi
      exact (coord_sideMidpoint_self i _).symm

/-- The boundary of a cell: some coordinate is `0` or `1`. -/
theorem mem_cornerBoundary_cell {x : Cell P m} : x ∈ cornerBoundary (m := m) (Cell P m) ↔
    ∃ c < m, ∃ ε, nth x.1.entry c = endpoint ε := by
  have hiff : (∃ c < m, ∃ ε, nth x.1.entry c = endpoint ε) ↔ ∃ c, c ∈ x.1.ends := by
    constructor
    · rintro ⟨c, hc, ε, h⟩
      refine ⟨⟨c, hc⟩, mem_ends.2 ?_⟩
      rw [nth_of_lt _ hc] at h
      have h : x.1.coord ⟨c, hc⟩ = endpoint ε := congrArg Subtype.val h
      rw [h]
      exact endpoint_eq ε
    · rintro ⟨c, hc⟩
      rcases mem_ends.1 hc with h | h
      · exact ⟨c, c.2, false, (nth_of_lt _ c.2).trans (Subtype.ext h)⟩
      · exact ⟨c, c.2, true, (nth_of_lt _ c.2).trans (Subtype.ext h)⟩
  rw [hiff, ← mem_closure_depth_one]
  have hval : depthStratum (m := m) (Cell P m) 1 =
      Subtype.val ⁻¹' {z : UnitCube m | z.ends.card = 1} := by
    ext z
    show cornerIndex (m := m) z = 1 ↔ _
    rw [cornerIndex_cell]
    rfl
  show x ∈ closure (depthStratum (m := m) (Cell P m) 1) ↔ _
  rw [hval]
  have ho : IsOpen {_x : UnitCube m | P} := isOpen_const
  exact (Set.ext_iff.1 (ho.isOpenMap_subtype_val.preimage_closure_eq_closure_preimage
    continuous_subtype_val _) x).symm

/-- The two ends of the interval are different. -/
theorem endpoint_injective : Function.Injective endpoint := by
  intro ε ε' h
  have h : (endpoint ε : ℝ) = endpoint ε' := congrArg Subtype.val h
  cases ε <;> cases ε' <;> simp_all [endpoint]

/-- A point of the interval is an end or lies strictly between the ends. -/
theorem eq_endpoint_or (a : unitInterval) :
    (∃ ε, a = endpoint ε) ∨ 0 < (a : ℝ) ∧ (a : ℝ) < 1 := by
  rcases eq_or_lt_of_le a.2.1 with h | h
  · exact Or.inl ⟨false, Subtype.ext h.symm⟩
  rcases eq_or_lt_of_le a.2.2 with h' | h'
  exacts [Or.inl ⟨true, Subtype.ext h'⟩, Or.inr ⟨h, h'⟩]

/-- An end does not lie strictly between the ends. -/
theorem endpoint_not_between (ε : Bool) : ¬ (0 < (endpoint ε : ℝ) ∧ (endpoint ε : ℝ) < 1) := by
  rintro ⟨h, h'⟩
  rcases endpoint_eq ε with h'' | h'' <;> rw [h''] at h h'
  exacts [lt_irrefl _ h, lt_irrefl _ h']

/-- If some coordinate is an end, there is a last one. -/
theorem exists_last (x : ℕ → unitInterval) (n : ℕ) (h : ∃ c < n, ∃ ε, x c = endpoint ε) :
    ∃ l < n, ∃ ε, x l = endpoint ε ∧ ∀ c, l < c → c < n → 0 < (x c : ℝ) ∧ (x c : ℝ) < 1 := by
  induction n with
  | zero => obtain ⟨c, hc, -⟩ := h; exact absurd hc (Nat.not_lt_zero c)
  | succ n ih =>
    rcases eq_endpoint_or (x n) with ⟨ε, hε⟩ | hn
    · exact ⟨n, n.lt_succ_self, ε, hε, fun c h1 h2 => by omega⟩
    · obtain ⟨l, hl, ε, hε, hlast⟩ := ih (by
        obtain ⟨c, hc, ε, hε⟩ := h
        refine ⟨c, lt_of_le_of_ne (Nat.lt_succ_iff.1 hc) ?_, ε, hε⟩
        rintro rfl
        exact endpoint_not_between ε (hε ▸ hn))
      refine ⟨l, by omega, ε, hε, fun c h1 h2 => ?_⟩
      rcases (Nat.lt_succ_iff.1 h2).eq_or_lt with rfl | h3
      exacts [hn, hlast c h1 h3]

/-- The image of the interior of a side under the product map: the points whose last coordinate at
an end is the inserted one. -/
theorem mem_image_insertEnd (h : P → Q) (hn : P → j + 1 + m = n) {ε : Bool} {x : Cell Q n} :
    x ∈ (insertEnd h j ε : (Fin j → unitInterval) × Cell P m → Cell Q n) ''
        (univ ×ˢ depthStratum (m := m) (Cell P m) 0) ↔
      P ∧ nth x.1.entry j = endpoint ε ∧
        ∀ c, j < c → c < n → 0 < (nth x.1.entry c : ℝ) ∧ (nth x.1.entry c : ℝ) < 1 := by
  constructor
  · rintro ⟨p, ⟨-, hp⟩, rfl⟩
    have hP : P := p.2.2
    have hn := hn hP
    refine ⟨hP, ?_, fun c h1 h2 => ?_⟩
    · rw [nth_insertEnd h ε p (by omega), if_neg (lt_irrefl j), if_pos rfl]
    · rw [nth_insertEnd h ε p h2, if_neg h1.not_gt, if_neg h1.ne']
      exact mem_depthStratum_zero_cell.1 hp _ (by omega)
  · rintro ⟨hP, he, hlast⟩
    have hn := hn hP
    refine ⟨(fun l => nth x.1.entry l,
      ⟨(fun i => nth x.1.entry (j + 1 + i) : Fin m → unitInterval), hP⟩), ⟨mem_univ _, ?_⟩,
      ext_nth fun c hc => ?_⟩
    · refine mem_depthStratum_zero_cell.2 fun c hc => ?_
      rw [nth_of_lt _ hc]
      exact hlast _ (by show j < j + 1 + c; omega) (by show j + 1 + c < n; omega)
    · rw [nth_insertEnd h ε _ hc]
      rcases lt_trichotomy c j with h1 | rfl | h1
      · rw [if_pos h1, nth_of_lt _ h1]
      · rw [if_neg (lt_irrefl c), if_pos rfl, he]
      · rw [if_neg h1.not_gt, if_neg h1.ne', nth_of_lt _ (show c - (j + 1) < m by omega)]
        exact congrArg (nth x.1.entry) (show j + 1 + (c - (j + 1)) = c by omega)

/-- The image of a set under the map onto the last side. -/
theorem mem_image_appendOne (h : P → Q) (hn : P → m + 1 = n) {T : Set (Cell P m)} {x : Cell Q n} :
    x ∈ (appendOne h : Cell P m → Cell Q n) '' T ↔
      nth x.1.entry m = 1 ∧ ∃ z ∈ T, ∀ c < m, nth x.1.entry c = nth z.1.entry c := by
  constructor
  · rintro ⟨z, hz, rfl⟩
    have hn := hn z.2
    refine ⟨?_, z, hz, fun c hc => ?_⟩
    · rw [nth_appendOne h z (by omega), if_neg (lt_irrefl m)]
    · rw [nth_appendOne h z (by omega), if_pos hc]
  · rintro ⟨h1, z, hz, hx⟩
    have hn := hn z.2
    refine ⟨z, hz, ext_nth fun c hc => ?_⟩
    rw [nth_appendOne h z hc]
    split_ifs with h2
    · exact (hx c h2).symm
    · obtain rfl : c = m := by omega
      exact h1.symm

/-- The boundary of a cell is sorted by the last coordinate at an end. -/
theorem isBoundaryDecomposition_insertEnd {p : ℕ → Prop} {q : ℕ → ℕ}
    (hp : ∀ l, p l ↔ P ∧ l < n) (hq : ∀ l, p l → l + 1 + q l = n) :
    IsBoundaryDecomposition (m := n) (X := Cell P n) (P := fun _ l => Cell (p l) (q l)) q
      fun ε l => insertEnd (fun h => ((hp l).1 h).1) l ε := by
  refine ⟨fun a b hab => Set.disjoint_left.2 fun x ha hb => hab ?_, Set.ext fun x => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := (mem_image_insertEnd _ (hq _)).1 ha
    obtain ⟨h1', h2', h3'⟩ := (mem_image_insertEnd _ (hq _)).1 hb
    rcases lt_trichotomy a.2 b.2 with h | h | h
    · exact absurd (h2' ▸ h3 _ h ((hp _).1 h1').2) (endpoint_not_between _)
    · exact Prod.ext (endpoint_injective (h2.symm.trans (h ▸ h2'))) h
    · exact absurd (h2 ▸ h3' _ h ((hp _).1 h1).2) (endpoint_not_between _)
  · rw [mem_iUnion, mem_cornerBoundary_cell]
    constructor
    · rintro ⟨a, ha⟩
      obtain ⟨h1, h2, -⟩ := (mem_image_insertEnd _ (hq _)).1 ha
      exact ⟨a.2, ((hp _).1 h1).2, a.1, h2⟩
    · intro h
      obtain ⟨l, hl, ε, hε, hlast⟩ := exists_last _ n h
      exact ⟨(ε, l), (mem_image_insertEnd _ (hq _)).2 ⟨(hp l).2 ⟨x.2, hl⟩, hε, hlast⟩⟩

/-- The last coordinate `1` is an end. -/
theorem endpoint_true : endpoint true = 1 := rfl

/-- If the side `1` of the last direction is set apart, the boundary of a cell is sorted as follows:
the points outside this side by the last coordinate at an end, and those of this side by the last
coordinate at an end before the last one, if there is one. -/
theorem pairwise_disjoint_and_iUnion_eq {p : Bool → ℕ → Prop} {q : ℕ → ℕ} {c : ℕ → Prop}
    {r : ℕ → ℕ} {b : Prop} {m : ℕ}
    (hp : ∀ ε l, p ε l ↔ P ∧ (l + 1 < n ∨ l + 1 = n ∧ ε = false))
    (hq : ∀ ε l, p ε l → l + 1 + q l = n) (hb : b ↔ P ∧ 0 < n) (hm : b → m + 1 = n)
    (hc : ∀ l, c l ↔ P ∧ l + 1 < n) (hr : ∀ l, c l → l + 1 + r l = m)
    {S : (Bool × ℕ) ⊕ Option (Bool × ℕ) → Set (Cell P n)}
    (hS : ∀ a, S (.inl a) = (insertEnd (fun h => ((hp a.1 a.2).1 h).1) a.2 a.1 :
      (Fin a.2 → unitInterval) × Cell (p a.1 a.2) (q a.2) → Cell P n) ''
        (univ ×ˢ depthStratum (m := q a.2) (Cell (p a.1 a.2) (q a.2)) 0))
    (hS' : ∀ a, S (.inr (some a)) = (appendOne fun h => (hb.1 h).1 : Cell b m → Cell P n) ''
      ((insertEnd (fun h => hb.2 ⟨((hc a.2).1 h).1, by have := ((hc a.2).1 h).2; omega⟩) a.2 a.1 :
        (Fin a.2 → unitInterval) × Cell (c a.2) (r a.2) → Cell b m) ''
          (univ ×ˢ depthStratum (m := r a.2) (Cell (c a.2) (r a.2)) 0)))
    (hS'' : S (.inr none) = (appendOne fun h => (hb.1 h).1 : Cell b m → Cell P n) ''
      depthStratum (m := m) (Cell b m) 0) :
    Pairwise (Function.onFun Disjoint S) ∧ ⋃ a, S a = cornerBoundary (m := n) (Cell P n) := by
  have h1 : ∀ a x, x ∈ S (.inl a) ↔ p a.1 a.2 ∧ nth x.1.entry a.2 = endpoint a.1 ∧
      ∀ i, a.2 < i → i < n → 0 < (nth x.1.entry i : ℝ) ∧ (nth x.1.entry i : ℝ) < 1 := fun a x => by
    rw [hS]
    exact mem_image_insertEnd _ (hq _ _)
  have h2 : ∀ a x, x ∈ S (.inr (some a)) ↔ c a.2 ∧ nth x.1.entry m = endpoint true ∧
      nth x.1.entry a.2 = endpoint a.1 ∧
      ∀ i, a.2 < i → i < m → 0 < (nth x.1.entry i : ℝ) ∧ (nth x.1.entry i : ℝ) < 1 := fun a x => by
    rw [hS', mem_image_appendOne _ hm]
    constructor
    · rintro ⟨h, z, hz, hx⟩
      obtain ⟨h3, h4, h5⟩ := (mem_image_insertEnd _ (hr _)).1 hz
      have := hr _ h3
      exact ⟨h3, h, (hx _ (by omega)).trans h4, fun i h6 h7 => hx i h7 ▸ h5 i h6 h7⟩
    · rintro ⟨h3, h, h4, h5⟩
      have := hr _ h3
      have hb' : b := hb.2 ⟨x.2, by have := ((hc _).1 h3).2; omega⟩
      have hx : ∀ i < m, nth (fun i : Fin m => nth x.1.entry i) i = nth x.1.entry i :=
        fun i hi => nth_of_lt _ hi
      refine ⟨h, ⟨(fun i => nth x.1.entry i : Fin m → unitInterval), hb'⟩,
        (mem_image_insertEnd _ (hr _)).2 ⟨h3, (hx _ (by omega)).trans h4, fun i h6 h7 => ?_⟩,
        fun i hi => (hx i hi).symm⟩
      exact (hx i h7).symm ▸ h5 i h6 h7
  have h3 : ∀ x, x ∈ S (.inr none) ↔ b ∧ nth x.1.entry m = endpoint true ∧
      ∀ i < m, 0 < (nth x.1.entry i : ℝ) ∧ (nth x.1.entry i : ℝ) < 1 := fun x => by
    rw [hS'', mem_image_appendOne _ hm]
    constructor
    · rintro ⟨h, z, hz, hx⟩
      exact ⟨z.2, h, fun i hi => hx i hi ▸ mem_depthStratum_zero_cell.1 hz i hi⟩
    · rintro ⟨hb', h, h4⟩
      have hx : ∀ i < m, nth (fun i : Fin m => nth x.1.entry i) i = nth x.1.entry i :=
        fun i hi => nth_of_lt _ hi
      exact ⟨h, ⟨(fun i => nth x.1.entry i : Fin m → unitInterval), hb'⟩,
        mem_depthStratum_zero_cell.2 fun i hi => (hx i hi).symm ▸ h4 i hi,
        fun i hi => (hx i hi).symm⟩
  have hcb : ∀ {l}, c l → b := fun h => hb.2 ⟨((hc _).1 h).1, by have := ((hc _).1 h).2; omega⟩
  -- a point that is not on the last side is not sorted among those of the last side
  have hout : ∀ a x, x ∈ S (.inl a) → b → nth x.1.entry m ≠ endpoint true := fun a x hx hb' h => by
    obtain ⟨h4, h5, h6⟩ := (h1 a x).1 hx
    have hm := hm hb'
    rcases ((hp _ _).1 h4).2 with h7 | ⟨h7, h8⟩
    · exact endpoint_not_between true (h ▸ h6 m (by omega) (by omega))
    · obtain rfl : a.2 = m := by omega
      exact Bool.false_ne_true (h8 ▸ endpoint_injective (h5.symm.trans h))
  refine ⟨fun a a' haa' => Set.disjoint_left.2 fun x ha ha' => haa' ?_, Set.ext fun x => ?_⟩
  · rcases a with a | _ | a <;> rcases a' with a' | _ | a'
    · obtain ⟨h4, h5, h6⟩ := (h1 a x).1 ha
      obtain ⟨h4', h5', h6'⟩ := (h1 a' x).1 ha'
      have := hq _ _ h4
      have := hq _ _ h4'
      rcases lt_trichotomy a.2 a'.2 with h | h | h
      · exact absurd (h5' ▸ h6 _ h (by omega)) (endpoint_not_between _)
      · exact congrArg _ (Prod.ext (endpoint_injective (h5.symm.trans (h ▸ h5'))) h)
      · exact absurd (h5 ▸ h6' _ h (by omega)) (endpoint_not_between _)
    · exact absurd ((h3 x).1 ha').2.1 (hout a x ha ((h3 x).1 ha').1)
    · exact absurd ((h2 a' x).1 ha').2.1 (hout a x ha (hcb ((h2 a' x).1 ha').1))
    · exact absurd ((h3 x).1 ha).2.1 (hout a' x ha' ((h3 x).1 ha).1)
    · rfl
    · obtain ⟨h4, -, h5, -⟩ := (h2 a' x).1 ha'
      have := hr _ h4
      exact absurd (h5 ▸ ((h3 x).1 ha).2.2 _ (by omega)) (endpoint_not_between _)
    · exact absurd ((h2 a x).1 ha).2.1 (hout a' x ha' (hcb ((h2 a x).1 ha).1))
    · obtain ⟨h4, -, h5, -⟩ := (h2 a x).1 ha
      have := hr _ h4
      exact absurd (h5 ▸ ((h3 x).1 ha').2.2 _ (by omega)) (endpoint_not_between _)
    · obtain ⟨h4, -, h5, h6⟩ := (h2 a x).1 ha
      obtain ⟨h4', -, h5', h6'⟩ := (h2 a' x).1 ha'
      have := hr _ h4
      have := hr _ h4'
      rcases lt_trichotomy a.2 a'.2 with h | h | h
      · exact absurd (h5' ▸ h6 _ h (by omega)) (endpoint_not_between _)
      · exact congrArg (Sum.inr ∘ some)
          (Prod.ext (endpoint_injective (h5.symm.trans (h ▸ h5'))) h)
      · exact absurd (h5 ▸ h6' _ h (by omega)) (endpoint_not_between _)
  · rw [mem_iUnion, mem_cornerBoundary_cell]
    constructor
    · rintro ⟨a | _ | a, ha⟩
      · obtain ⟨h4, h5, -⟩ := (h1 a x).1 ha
        have := hq _ _ h4
        exact ⟨a.2, by omega, a.1, h5⟩
      · obtain ⟨h4, h5, -⟩ := (h3 x).1 ha
        have := hm h4
        exact ⟨m, by omega, true, h5⟩
      · obtain ⟨h4, h5, -⟩ := (h2 a x).1 ha
        have := hm (hcb h4)
        exact ⟨m, by omega, true, h5⟩
    · intro h
      obtain ⟨l, hl, ε, hε, hlast⟩ := exists_last _ n h
      by_cases hlε : l + 1 < n ∨ l + 1 = n ∧ ε = false
      · exact ⟨.inl (ε, l), (h1 _ x).2 ⟨(hp ε l).2 ⟨x.2, hlε⟩, hε, hlast⟩⟩
      · have hb' : b := hb.2 ⟨x.2, by omega⟩
        have hm' := hm hb'
        obtain rfl : l = m := by
          by_contra h
          exact hlε (Or.inl (by omega))
        obtain rfl : ε = true := by
          by_contra h
          exact hlε (Or.inr ⟨hm', Bool.not_eq_true _ ▸ h⟩)
        by_cases hex : ∃ i < l, ∃ ε, nth x.1.entry i = endpoint ε
        · obtain ⟨i, hi, ε', hε', hlast'⟩ := exists_last _ l hex
          exact ⟨.inr (some (ε', i)), (h2 _ x).2 ⟨(hc i).2 ⟨x.2, by omega⟩, hε, hε', hlast'⟩⟩
        · refine ⟨.inr none, (h3 x).2 ⟨hb', hε, fun i hi => ?_⟩⟩
          exact (eq_endpoint_or _).resolve_left fun ⟨ε', h⟩ => hex ⟨i, hi, ε', h⟩

/-- The entries of two tuples in a row. -/
theorem nth_append (t : Fin j → unitInterval) (s : Fin m → unitInterval) (c : ℕ) :
    nth (Fin.append t s) c = if c < j then nth t c else nth s (c - j) := by
  by_cases h : c < j + m
  · rw [nth_of_lt _ h]
    by_cases h' : c < j
    · rw [if_pos h', nth_of_lt _ h']
      exact Fin.append_left t s ⟨c, h'⟩
    · rw [if_neg h', nth_of_lt _ (show c - j < m by omega)]
      refine Eq.trans (congrArg _ (Fin.ext ?_)) (Fin.append_right t s ⟨c - j, by omega⟩)
      show c = j + (c - j)
      omega
  · rw [nth, dif_neg h, if_neg (by omega), nth, dif_neg (by omega)]

/-- A side of a side: inserting two ends one after the other is the same as inserting the second one
after the coordinates before both and the first end. -/
theorem insertEnd_insertEnd {R : Prop} {i l m' : ℕ} (hPQ : P → Q) (hRP : R → P) (hRQ : R → Q)
    (hn : R → i + 1 + m' = n) (hm : R → l + 1 + m = m') (δ ε : Bool) (t : Fin i → unitInterval)
    (s : Fin l → unitInterval) (z : Cell R m) :
    (insertEnd hPQ i δ (t, (insertEnd hRP l ε (s, z) : Cell P m')) : Cell Q n) =
      insertEnd hRQ (i + 1 + l) ε
        (Fin.append (Fin.append t fun _ : Fin 1 => endpoint δ) s, z) := by
  have hn := hn z.2
  have hm := hm z.2
  refine ext_nth fun c hc => ?_
  rw [nth_insertEnd _ _ _ hc, nth_insertEnd _ _ _ hc]
  simp only [nth_append]
  rcases lt_trichotomy c i with h1 | rfl | h1
  · rw [if_pos h1, if_pos (by omega), if_pos (by omega), if_pos h1]
  · rw [if_neg (lt_irrefl c), if_pos rfl, if_pos (by omega), if_pos (by omega),
      if_neg (lt_irrefl c), nth_of_lt _ (by omega)]
  · rw [if_neg h1.not_gt, if_neg h1.ne', nth_insertEnd _ _ _ (by omega)]
    rcases lt_trichotomy (c - (i + 1)) l with h2 | h2 | h2
    · rw [if_pos h2, if_pos (by omega), if_neg (by omega)]
    · rw [if_neg (by omega), if_pos h2, if_neg (by omega), if_pos (by omega)]
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      exact congrArg _ (by omega)

/-- Inserting an end and appending the last coordinate `1` commute. -/
theorem insertEnd_appendOne {R S : Prop} {m' l : ℕ} (hPQ : P → Q) (hRP : R → P) (hSQ : S → Q)
    (hRS : R → S) (hn : R → j + 1 + m' = n) (hm : R → m + 1 = m') (hl : R → l + 1 = n) (δ : Bool)
    (t : Fin j → unitInterval) (z : Cell R m) :
    (insertEnd hPQ j δ (t, (appendOne hRP z : Cell P m')) : Cell Q n) =
      appendOne hSQ (insertEnd hRS j δ (t, z) : Cell S l) := by
  have hn := hn z.2
  have hm := hm z.2
  have hl := hl z.2
  refine ext_nth fun c hc => ?_
  rw [nth_insertEnd _ _ _ hc, nth_appendOne _ _ hc]
  rcases lt_trichotomy c j with h1 | rfl | h1
  · rw [if_pos h1, if_pos (by omega), nth_insertEnd _ _ _ (by omega), if_pos h1]
  · rw [if_neg (lt_irrefl c), if_pos rfl, if_pos (by omega), nth_insertEnd _ _ _ (by omega),
      if_neg (lt_irrefl c), if_pos rfl]
  · rw [if_neg h1.not_gt, if_neg h1.ne', nth_appendOne _ _ (by omega)]
    by_cases h2 : c < l
    · rw [if_pos (by omega), if_pos h2, nth_insertEnd _ _ _ h2, if_neg h1.not_gt, if_neg h1.ne']
    · rw [if_neg (by omega), if_neg h2]

end UnitCube

end ComplementaryLemmas
