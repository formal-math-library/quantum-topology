/-
Thinner tubes for a capped body.
-/
import Canon.Lemmas.DiscEmbedding.Good.CappedBody
import Canon.Lemmas.DiscEmbedding.Good.CopyBody.StagePoints
import Canon.Lemmas.DiscEmbedding.Good.StageNormal

/-!
# Thinner tubes for a capped body

Narrowing the tubes of a stage adds to it only points in thin rings about the tubes.  So the tubes
of the three stages of a capped body can be narrowed with the pieces still meeting in the circles
of children and caps alone; the narrowed stages are those which carry normal coordinates.

## Main definitions

* `DiscEmbedding.CappedBody.Radii`: such radii.

## Main results

* `DiscEmbedding.TubedDiscs.exists_narrow_stage_inter_subset`.
* `DiscEmbedding.CappedBody.exists_radii`: radii exist, also such that the
  narrowed stages meet a given closed set off the tubes only as the stages do.
-/

open Set Metric Function Filter Complex Topology
open scoped Manifold ContDiff

noncomputable section

namespace DiscEmbedding

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] {ι : Type*}

namespace TubedDiscs

variable (T : TubedDiscs J M ι)

theorem stage_subset_stages (i : ι) : T.stage i ⊆ T.stages :=
  subset_iUnion T.stage i

theorem tube_subset_stage {pq : (ι × ℂ) × (ι × ℂ)} (h : pq ∈ T.pairs) :
    T.tube pq ⊆ T.stage pq.1.1 := fun _ hy => T.mem_stage_iff.2 (Or.inr ⟨pq, h, rfl, Or.inl hy⟩)

theorem tube_subset_stages {pq : (ι × ℂ) × (ι × ℂ)} (h : pq ∈ T.pairs) : T.tube pq ⊆ T.stages :=
  (T.tube_subset_stage h).trans (T.stage_subset_stages _)

theorem tube_subset_bulges {pq : (ι × ℂ) × (ι × ℂ)} (h : pq ∈ T.pairs) : T.tube pq ⊆ T.bulges :=
  fun _ hy => mem_iUnion₂.2 ⟨pq, h, Or.inl hy⟩

theorem isClosed_stages [T2Space M] [Finite ι] : IsClosed T.stages :=
  (isCompact_iUnion fun i => T.isCompact_stage i).isClosed

/-- A point of a torus a quarter off the puncture lies on no tube. -/
theorem torus_notMem_tube {pq pq' : (ι × ℂ) × (ι × ℂ)} (h : pq ∈ T.pairs) (h' : pq' ∈ T.pairs)
    {z : ℂ} (hz : ∀ l ∈ gaussLattice, 1 / 4 ≤ ‖z - l‖) : T.torus pq (z, 0) ∉ T.tube pq' := by
  rintro ⟨⟨a, t⟩, ⟨ha, ht⟩, he⟩
  obtain ⟨-, -, l, hl, hla⟩ :=
    T.torus_mem_tube pq h pq' h' z a t ht (mem_sphere_zero_iff_norm.1 ha).le he.symm
  have := hz l hl
  rw [hla, mem_sphere_zero_iff_norm.1 ha] at this
  linarith [T.tubeRadius_pos.2.2]

/-- **Narrowed stages** meet a closed set which misses the tubes only as the stages do. -/
theorem exists_narrow_stage_inter_subset {Y : Set M} (hY : IsClosed Y)
    (hd : ∀ pq ∈ T.pairs, Disjoint (T.tube pq) Y) :
    ∃ (r : ℝ) (hr : r ∈ Ioo 0 T.tubeRadius), ∀ i, (T.narrow hr).stage i ∩ Y ⊆ T.stage i := by
  have key : ∀ pq ∈ T.pairs, ∀ᶠ r in 𝓝[<] T.tubeRadius, ∀ (a : ℂ) (t : ℝ), r ≤ ‖a‖ →
      ‖a‖ ≤ T.tubeRadius → t ∈ Icc 0 T.height → T.toFun pq.1.1 (pq.1.2 + a, (t : ℂ)) ∉ Y := by
    intro pq h
    set D : Set (ℂ × ℝ) := closedBall 0 T.tubeRadius ×ˢ Icc 0 T.height
    have hD : IsCompact D := (isCompact_closedBall _ _).prod isCompact_Icc
    have hc : ContinuousOn (T.tubePoint pq) D :=
      (T.continuousOn_toFun _).comp (by fun_prop) fun k hk => T.mk_mem_domain
        (PlumbedDiscs.add_mem_closedBall_fst h
          ((mem_closedBall_zero_iff.1 hk.1).trans_lt T.tubeRadius_lt_radius))
        (T.norm_ofReal_lt_radius hk.2)
    have hZ : IsCompact (D ∩ T.tubePoint pq ⁻¹' Y) :=
      hD.of_isClosed_subset (hc.preimage_isClosed_of_isClosed hD.isClosed hY) inter_subset_left
    have hN := (hZ.image (f := fun k : ℂ × ℝ => ‖k.1‖) (by fun_prop)).isClosed
    have hτ : T.tubeRadius ∉ (fun k : ℂ × ℝ => ‖k.1‖) '' (D ∩ T.tubePoint pq ⁻¹' Y) := by
      rintro ⟨k, ⟨hk, hkY⟩, hn⟩
      exact disjoint_left.1 (hd pq h) ⟨k, ⟨mem_sphere_zero_iff_norm.2 hn, hk.2⟩, rfl⟩ hkY
    obtain ⟨ε, hε, hεN⟩ := Metric.isOpen_iff.1 hN.isOpen_compl _ hτ
    filter_upwards [Ioo_mem_nhdsLT (show T.tubeRadius - ε < T.tubeRadius by linarith)]
      with r hr a t hra haτ ht hY'
    have hmem : ‖a‖ ∈ ball T.tubeRadius ε := by
      rw [mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hr.1]
    exact hεN hmem ⟨(a, t), ⟨⟨mem_closedBall_zero_iff.2 haτ, ht⟩, hY'⟩, rfl⟩
  obtain ⟨r, hall, hr⟩ := (((T.pairs.eventually_all).2 key).and
    (Ioo_mem_nhdsLT T.tubeRadius_pos.1)).exists
  refine ⟨r, hr, fun i y ⟨hy, hyY⟩ => ?_⟩
  have h0 : (0 : ℝ) ∈ Icc 0 T.height := ⟨le_rfl, T.height_pos.1.le⟩
  obtain ⟨x, hx, rfl⟩ | ⟨pq, h, hi, ⟨⟨a, t⟩, ⟨ha, ht⟩, rfl⟩ | ⟨z, hz, rfl⟩⟩ :=
    (T.narrow hr).mem_stage_iff.1 hy
  · refine T.mem_stage_iff.2 (Or.inl ⟨x, ⟨hx.1, fun pq h hi => ?_⟩, rfl⟩)
    subst hi
    by_contra hlt
    exact hall pq h (x - pq.1.2) 0 (hx.2 pq h rfl) (not_le.1 hlt).le h0
      (by rw [add_sub_cancel, ofReal_zero]; exact hyY)
  · exact absurd hyY (hall pq h a t (mem_sphere_zero_iff_norm.1 ha).ge
      ((mem_sphere_zero_iff_norm.1 ha).trans_le hr.2.le) ht)
  · refine T.torus_mem_stage h hi fun l hl => ?_
    by_contra hlt
    have he : T.toFun pq.1.1 (pq.1.2 + (z - l), (T.height : ℂ)) ∈ Y := by
      have he := T.torus_eq pq h (z - l) 0 (not_le.1 hlt).le
        (by simpa using T.tubeRadius_pos.1.le)
      rw [add_zero] at he
      rw [← he, ← (T.isTube_torus pq h).apply_add hl (z - l) 0, sub_add_cancel]
      exact hyY
    exact hall pq h (z - l) T.height (hz l hl) (not_le.1 hlt).le
      ⟨T.height_pos.1.le, le_rfl⟩ he

/-- The circle of a disc on a socket lies on the torus, a quarter off the puncture. -/
theorem exists_circle_eq_torus {κ : Type*} {D : PlumbedDiscs J M κ} {i : κ} {s : Bool}
    {pq : {pq // pq ∈ T.pairs}} (hC : D.HasCollar i (T.socket s pq)) {x : ℂ} (hx : ‖x‖ = 1) :
    ∃ z, (∀ l ∈ gaussLattice, 1 / 4 ≤ ‖z - l‖) ∧ D.toFun i (x, 0) = T.torus pq.1 (z, 0) := by
  obtain ⟨δ, hδ, hC⟩ := hC
  obtain ⟨t, -, ht⟩ := exists_collarPoint_eq x
  rw [hx, sub_self] at ht
  have he : D.toFun i (x, 0) = T.socket s pq (⟨t, 0⟩, ⟨0, 0⟩) := by
    rw [← ht]
    exact hC t 0 0 (by simpa using hδ) (by simpa using hδ)
  refine ⟨(if s then 1 else I) * t + (1 + I) / 2,
    fun l hl => le_norm_corner_sub ?_ hl, he.trans ?_⟩
  · cases s
    · left; simp
    · right; simp
  · simp only [socket, gridCircle, OpenPartialHomeomorph.univBall_apply_zero]
    congr 2
    · simp; ring
    · exact mul_eq_zero_of_right _ rfl

end TubedDiscs

theorem PlumbedDiscs.isCompact_support [Finite ι] (D : PlumbedDiscs J M ι) :
    IsCompact D.support :=
  isCompact_iUnion fun i => (isCompact_closedBall 0 1).image_of_continuousOn
    ((D.contMDiffOn i).continuousOn.comp (by fun_prop) fun _ hx =>
      ⟨closedBall_subset_ball one_lt_two hx, mem_ball_self D.radius_pos⟩)

namespace CappedBody

variable {κ : Type} (B : CappedBody J M κ)

/-- All caps. -/
def capUnion : Set M := ⋃ h, ⋃ h', (B.cap h h').support

/-- **Radii of thinner tubes** with which the pieces still meet only in their circles. -/
structure Radii where
  /-- The radius of the root. -/
  root : ℝ
  /-- The radii of the children. -/
  child : Bool → ℝ
  /-- The root's is less than its tube radius. -/
  root_mem : root ∈ Ioo 0 B.root.tubeRadius
  /-- The children's are less than their tube radii. -/
  child_mem : ∀ h, child h ∈ Ioo 0 (B.child h).tubeRadius
  /-- Children meet the root in their circles only. -/
  child_root : ∀ h i,
    ((B.child h).narrow (child_mem h)).stage i ∩ (B.root.narrow root_mem).stages ⊆
      (B.child h).rim i
  /-- The children on the two sides meet in their circles only. -/
  child_child : ∀ h i,
    ((B.child h).narrow (child_mem h)).stage i ∩
      ((B.child (!h)).narrow (child_mem !h)).stages ⊆ (B.child h).rim i
  /-- Caps miss the root. -/
  cap_root : ∀ h h', Disjoint (B.cap h h').support (B.root.narrow root_mem).stages
  /-- Caps meet the children in their circles only. -/
  cap_child : ∀ h h' i, ∀ x ∈ closedBall (0 : ℂ) 1, ∀ d,
    (B.cap h h').toFun i (x, 0) ∈ ((B.child d).narrow (child_mem d)).stages → ‖x‖ = 1

theorem stage_child_inter_root (h : Bool) (i) :
    (B.child h).stage i ∩ B.root.stages ⊆ (B.child h).rim i := by
  rintro y ⟨hy, hy'⟩
  obtain ⟨x, hx, rfl⟩ | ⟨pq, hp, -, hb⟩ := (B.child h).mem_stage_iff.1 hy
  · exact ⟨x, mem_sphere_zero_iff_norm.2
      (B.child_root h i x hx hy'), rfl⟩
  · exact absurd hy' (disjoint_left.1 (B.bulges_root h) (mem_iUnion₂.2 ⟨pq, hp, hb⟩))

theorem stage_child_inter_child (h : Bool) (i) :
    (B.child h).stage i ∩ (B.child (!h)).stages ⊆ (B.child h).rim i := by
  rintro y ⟨hy, hy'⟩
  obtain ⟨x, hx, rfl⟩ | ⟨pq, hp, -, hb⟩ := (B.child h).mem_stage_iff.1 hy
  · exact ⟨x, mem_sphere_zero_iff_norm.2
      (B.child_child h i x hx hy'), rfl⟩
  · exact absurd hy' (disjoint_left.1 (B.bulges_child h) (mem_iUnion₂.2 ⟨pq, hp, hb⟩))

/-- The caps miss the tubes of the children. -/
theorem disjoint_tube_capUnion (d : Bool) {q} (hq : q ∈ (B.child d).pairs) :
    Disjoint ((B.child d).tube q) B.capUnion := by
  refine disjoint_left.2 fun y hy hy' => ?_
  simp only [capUnion, PlumbedDiscs.support, mem_iUnion] at hy'
  obtain ⟨h, h', k, x, hx, rfl⟩ := hy'
  have hn := B.cap_child h h' k x hx d ((B.child d).tube_subset_stages hq hy)
  obtain ⟨z, hz, he⟩ := (B.child h).exists_circle_eq_torus (B.hasCollar_cap h h' k) hn
  simp only at hy
  rw [he] at hy
  rcases eq_or_ne h d with rfl | hne
  · exact (B.child h).torus_notMem_tube k.2 hq hz hy
  · refine disjoint_left.1 (B.bulges_child d) ((B.child d).tube_subset_bulges hq hy) ?_
    rw [show (!d) = h by cases h <;> cases d <;> simp_all]
    exact (B.child h).stage_subset_stages _
      ((B.child h).torus_mem_stage k.2 rfl
        fun l hl => (B.child h).tubeRadius_pos.2.2.le.trans (hz l hl))

variable [T2Space M] [Finite κ]

/-- **Radii exist**, also such that the narrowed stages meet closed sets which miss their tubes
only as the stages do. -/
theorem exists_radii {Z Z' : Set M} (hZ : IsClosed Z) (hZ' : IsClosed Z')
    (hroot : ∀ pq ∈ B.root.pairs, Disjoint (B.root.tube pq) Z)
    (hchild : ∀ h, ∀ pq ∈ (B.child h).pairs, Disjoint ((B.child h).tube pq) Z') :
    ∃ R : B.Radii, (∀ i, (B.root.narrow R.root_mem).stage i ∩ Z ⊆ B.root.stage i) ∧
      ∀ h i, ((B.child h).narrow (R.child_mem h)).stage i ∩ Z' ⊆ (B.child h).stage i := by
  have hcap : IsClosed B.capUnion :=
    (isCompact_iUnion fun h => isCompact_iUnion fun h' => (B.cap h h').isCompact_support).isClosed
  obtain ⟨r, hr, hR⟩ := B.root.exists_narrow_stage_inter_subset
    (Y := ((B.child true).stages ∪ (B.child false).stages ∪ B.capUnion) ∪ Z)
    ((((B.child true).isClosed_stages.union (B.child false).isClosed_stages).union hcap).union hZ)
    fun pq hpq => by
      refine disjoint_left.2 fun y hy hy' => ?_
      have hyr := B.root.tube_subset_stages hpq hy
      rcases hy' with ((hy' | hy') | hy') | hy'
      rotate_right
      · exact disjoint_left.1 (hroot pq hpq) hy hy'
      rotate_right
      · simp only [capUnion, mem_iUnion] at hy'
        obtain ⟨h, h', hy'⟩ := hy'
        exact disjoint_left.1 (B.cap_root h h') hy' hyr
      all_goals
        obtain ⟨i, hi⟩ := mem_iUnion.1 hy'
        obtain ⟨x, hx, rfl⟩ := B.stage_child_inter_root _ i ⟨hi, hyr⟩
        obtain ⟨z, hz, he⟩ :=
          B.root.exists_circle_eq_torus (B.hasCollar_child _ i) (mem_sphere_zero_iff_norm.1 hx)
        simp only at hy
        rw [he] at hy
        exact B.root.torus_notMem_tube i.2 hpq hz hy
  set T₀ := B.root.narrow hr
  have hwide : ∀ d, ∀ y ∈ (B.child d).stages, y ∈ T₀.stages → y ∈ B.root.stages := by
    intro d y hy hy'
    obtain ⟨j, hj⟩ := mem_iUnion.1 hy'
    refine B.root.stage_subset_stages j (hR j ⟨hj, ?_⟩)
    cases d
    exacts [Or.inl (Or.inl (Or.inr hy)), Or.inl (Or.inl (Or.inl hy))]
  obtain ⟨rt, hrt, hT⟩ := (B.child true).exists_narrow_stage_inter_subset
    (Y := (T₀.stages ∪ (B.child false).stages ∪ B.capUnion) ∪ Z')
    (((T₀.isClosed_stages.union (B.child false).isClosed_stages).union hcap).union hZ')
    fun pq hpq => by
      refine disjoint_left.2 fun y hy hy' => ?_
      rcases hy' with ((hy' | hy') | hy') | hy'
      rotate_right
      · exact disjoint_left.1 (hchild true pq hpq) hy hy'
      · exact disjoint_left.1 (B.bulges_root true) ((B.child true).tube_subset_bulges hpq hy)
          (hwide true y ((B.child true).tube_subset_stages hpq hy) hy')
      · exact disjoint_left.1 (B.bulges_child true) ((B.child true).tube_subset_bulges hpq hy) hy'
      · exact disjoint_left.1 (B.disjoint_tube_capUnion true hpq) hy hy'
  set T₁ := (B.child true).narrow hrt
  obtain ⟨rf, hrf, hF⟩ := (B.child false).exists_narrow_stage_inter_subset
    (Y := (T₀.stages ∪ T₁.stages ∪ B.capUnion) ∪ Z')
    (((T₀.isClosed_stages.union T₁.isClosed_stages).union hcap).union hZ')
    fun pq hpq => by
      refine disjoint_left.2 fun y hy hy' => ?_
      have hyf := (B.child false).tube_subset_stages hpq hy
      rcases hy' with ((hy' | hy') | hy') | hy'
      rotate_right
      · exact disjoint_left.1 (hchild false pq hpq) hy hy'
      · exact disjoint_left.1 (B.bulges_root false) ((B.child false).tube_subset_bulges hpq hy)
          (hwide false y hyf hy')
      · obtain ⟨j, hj⟩ := mem_iUnion.1 hy'
        exact disjoint_left.1 (B.bulges_child false) ((B.child false).tube_subset_bulges hpq hy)
          ((B.child true).stage_subset_stages j (hT j ⟨hj, Or.inl (Or.inl (Or.inr hyf))⟩))
      · exact disjoint_left.1 (B.disjoint_tube_capUnion false hpq) hy hy'
  have hmem : ∀ h, cond h rt rf ∈ Ioo 0 (B.child h).tubeRadius := fun h => by
    cases h
    exacts [hrf, hrt]
  have htf : ∀ i j, ∀ y ∈ T₁.stage i, y ∈ ((B.child false).narrow hrf).stage j →
      y ∈ (B.child true).stage i ∧ y ∈ (B.child false).stage j := by
    intro i j y hy hy'
    have hj := hF j ⟨hy', Or.inl (Or.inl (Or.inr (T₁.stage_subset_stages i hy)))⟩
    exact ⟨hT i ⟨hy, Or.inl (Or.inl (Or.inr ((B.child false).stage_subset_stages j hj)))⟩, hj⟩
  refine ⟨⟨r, fun h => cond h rt rf, hr, hmem, ?_, ?_, ?_, ?_⟩,
    fun i y hy => hR i ⟨hy.1, Or.inr hy.2⟩, fun h => ?_⟩
  rotate_right
  · cases h
    exacts [fun i y hy => hF i ⟨hy.1, Or.inr hy.2⟩, fun i y hy => hT i ⟨hy.1, Or.inr hy.2⟩]
  · intro h i y ⟨hy, hy'⟩
    have hy₁ : y ∈ (B.child h).stage i := by
      cases h
      exacts [hF i ⟨hy, Or.inl (Or.inl (Or.inl hy'))⟩, hT i ⟨hy, Or.inl (Or.inl (Or.inl hy'))⟩]
    exact B.stage_child_inter_root h i
      ⟨hy₁, hwide h y ((B.child h).stage_subset_stages i hy₁) hy'⟩
  · intro h i y ⟨hy, hy'⟩
    obtain ⟨j, hj⟩ := mem_iUnion.1 hy'
    cases h
    · obtain ⟨h1, h2⟩ := htf j i y hj hy
      exact B.stage_child_inter_child false i ⟨h2, (B.child true).stage_subset_stages j h1⟩
    · obtain ⟨h1, h2⟩ := htf i j y hy hj
      exact B.stage_child_inter_child true i ⟨h1, (B.child false).stage_subset_stages j h2⟩
  · intro h h'
    refine disjoint_left.2 fun y hy hy' => ?_
    obtain ⟨j, hj⟩ := mem_iUnion.1 hy'
    exact disjoint_left.1 (B.cap_root h h') hy (B.root.stage_subset_stages j
      (hR j ⟨hj, Or.inl (Or.inr (mem_iUnion₂.2 ⟨h, h', hy⟩))⟩))
  · intro h h' i x hx d hxd
    obtain ⟨j, hj⟩ := mem_iUnion.1 hxd
    have hc : (B.cap h h').toFun i (x, 0) ∈ B.capUnion :=
      mem_iUnion₂.2 ⟨h, h', mem_iUnion.2 ⟨i, x, hx, rfl⟩⟩
    refine B.cap_child h h' i x hx d ((B.child d).stage_subset_stages j ?_)
    cases d
    exacts [hF j ⟨hj, Or.inl (Or.inr hc)⟩, hT j ⟨hj, Or.inl (Or.inr hc)⟩]

end CappedBody

end DiscEmbedding
