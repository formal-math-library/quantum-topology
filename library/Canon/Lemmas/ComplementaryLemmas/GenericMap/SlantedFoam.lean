import Canon.Lemmas.ComplementaryLemmas.GenericMap.HalfSpaceModel
import Canon.Lemmas.GenericMap.ChamberingProduct

/-!
# A face whose free edge leaves a strip through its side

Over the strip `|y| ≤ 1` the triangle `x = 0`, `-1 ≤ y ≤ t - 3/2` in `ℝ² × I` has one free edge,
`y = t - 3/2`, which leaves the strip through the side wall `y = -1` at the time `t = 1/2`.  The
slices at earlier times are empty; those at later times are segments with one univalent vertex,
the other end lying on the frontier of the strip.

## Main definitions

* `ComplementaryLemmas.GenericMap.barSkeleton a`: the segment `x = 0`, `-1 ≤ y ≤ a` with its upper end.
* `ComplementaryLemmas.GenericMap.slantedSkeleton`: the triangle with its free edge.

## Main results

* `ComplementaryLemmas.GenericMap.exists_chamberingGraph_bar`: the segment is a chambering graph.
* `ComplementaryLemmas.GenericMap.exists_chamberingGraph_empty`: so is the empty set.
* `ComplementaryLemmas.GenericMap.isLocallyConicalOn_slantedSkeleton`: the triangle has the shapes of a
  chambering foam.
* `ComplementaryLemmas.GenericMap.exists_mem_tangentConeAt_edge`: its free edge rises everywhere.
-/

open Set Filter Stratified GenericMap
open scoped Topology ContDiff

noncomputable section

namespace ComplementaryLemmas.GenericMap

/-- The strip `|y| ≤ 1` in the plane. -/
abbrev strip : Set (Fin 2 → ℝ) := {q | q 1 ∈ Icc (-1 : ℝ) 1}

theorem interior_strip : interior strip = {q | q 1 ∈ Ioo (-1 : ℝ) 1} := by
  have h := (isOpenMap_eval (X := fun _ : Fin 2 => ℝ) 1).preimage_interior_eq_interior_preimage
    (continuous_apply 1) (Icc (-1 : ℝ) 1)
  rw [interior_Icc] at h
  exact h.symm

theorem frontier_strip : frontier strip = {q | q 1 = -1 ∨ q 1 = 1} := by
  have h := (isOpenMap_eval (X := fun _ : Fin 2 => ℝ) 1).preimage_frontier_eq_frontier_preimage
    (continuous_apply 1) (Icc (-1 : ℝ) 1)
  rw [frontier_Icc (by norm_num)] at h
  exact h.symm

/-- The segment `x = 0`, `-1 ≤ y ≤ a`, with its upper end as the only vertex. -/
def barSkeleton (a : ℝ) (j : ℕ) : Set (Fin 2 → ℝ) :=
  if j = 0 then {![0, a]} else {q | q 0 = 0 ∧ q 1 ∈ Icc (-1) a}

theorem barSkeleton_zero (a : ℝ) : barSkeleton a 0 = {![0, a]} := if_pos rfl

theorem barSkeleton_succ (a : ℝ) (j : ℕ) :
    barSkeleton a (j + 1) = {q | q 0 = 0 ∧ q 1 ∈ Icc (-1) a} := if_neg j.succ_ne_zero

theorem mem_barSkeleton_succ {a : ℝ} {j : ℕ} {q : Fin 2 → ℝ} :
    q ∈ barSkeleton a (j + 1) ↔ q 0 = 0 ∧ q 1 ∈ Icc (-1) a := by
  rw [barSkeleton_succ]
  exact Iff.rfl

theorem mem_barSkeleton_zero {a : ℝ} {q : Fin 2 → ℝ} :
    q ∈ barSkeleton a 0 ↔ q 0 = 0 ∧ q 1 = a := by
  rw [barSkeleton_zero]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [mem_singleton_iff.1 h]
    exact ⟨rfl, rfl⟩
  · ext i
    fin_cases i
    exacts [h.1, h.2]

theorem mem_barSkeleton_diff {a : ℝ} {q : Fin 2 → ℝ} :
    q ∈ barSkeleton a 1 \ barSkeleton a 0 ↔ q 0 = 0 ∧ q 1 ∈ Ico (-1) a := by
  rw [Set.mem_sdiff, mem_barSkeleton_succ, mem_barSkeleton_zero]
  exact ⟨fun h => ⟨h.1.1, h.1.2.1, lt_of_le_of_ne h.1.2.2 fun h' => h.2 ⟨h.1.1, h'⟩⟩,
    fun h => ⟨⟨h.1, h.2.1, h.2.2.le⟩, fun h' => h.2.2.ne h'.2⟩⟩

/-- At its vertex the segment is the open cone on one point. -/
theorem isModelAt_barSkeleton_vertex {a : ℝ} (ha : -1 < a) :
    (LocalModel.cone (Link.finDiscrete 1)).IsModelAt (barSkeleton a) ![0, a] := by
  have hV : IsOpen {q : Fin 2 → ℝ | -1 < q 1} := isOpen_lt continuous_const (continuous_apply 1)
  have ha' : 0 < a + 1 := by linarith
  have hmem (v : ↥({q : Fin 2 → ℝ | -1 < q 1} ∩ barSkeleton a (0 + 1))) :
      v.1 0 = 0 ∧ -1 < v.1 1 ∧ v.1 1 ≤ a := by
    have h := mem_barSkeleton_succ.1 v.2.2
    exact ⟨h.1, v.2.1, h.2.2⟩
  have hdom (v : ↥({q : Fin 2 → ℝ | -1 < q 1} ∩ barSkeleton a (0 + 1))) :
      (a - v.1 1) / (a + 1) ∈ Ico (0 : ℝ) 1 := by
    have := hmem v
    exact ⟨div_nonneg (by linarith) ha'.le, by rw [div_lt_one ha']; linarith⟩
  have hcod (r : Ico (0 : ℝ) 1) :
      ![0, a - r * (a + 1)] ∈ {q : Fin 2 → ℝ | -1 < q 1} ∩ barSkeleton a (0 + 1) := by
    have h0 := r.2.1
    have h1 := r.2.2
    refine ⟨show -1 < a - r * (a + 1) by nlinarith, mem_barSkeleton_succ.2 ⟨rfl, ?_, ?_⟩⟩
    · show -1 ≤ a - r * (a + 1)
      nlinarith
    · show a - r * (a + 1) ≤ a
      nlinarith
  let φ : ↥({q : Fin 2 → ℝ | -1 < q 1} ∩ barSkeleton a (0 + 1)) ≃ₜ
      (Fin 0 → ℝ) × Ico (0 : ℝ) 1 :=
    { toFun v := (0, ⟨(a - v.1 1) / (a + 1), hdom v⟩)
      invFun z := ⟨![0, a - z.2 * (a + 1)], hcod z.2⟩
      left_inv v := by
        apply Subtype.ext
        ext i
        fin_cases i
        · exact (hmem v).1.symm
        · show a - (a - v.1 1) / (a + 1) * (a + 1) = v.1 1
          rw [div_mul_cancel₀ _ ha'.ne', sub_sub_cancel]
      right_inv z := by
        refine Prod.ext (Subsingleton.elim _ _) (Subtype.ext ?_)
        show (a - (a - z.2 * (a + 1))) / (a + 1) = z.2
        rw [sub_sub_cancel, mul_div_cancel_right₀ _ ha'.ne']
      continuous_toFun := continuous_const.prodMk (Continuous.subtype_mk
        ((continuous_const.sub ((continuous_apply 1).comp continuous_subtype_val)).div_const _) _)
      continuous_invFun := Continuous.subtype_mk (continuous_pi fun i => by
        fin_cases i
        · exact continuous_const
        · exact continuous_const.sub
            ((continuous_subtype_val.comp continuous_snd).mul continuous_const)) _ }
  refine isModelAt_halfSpace (k := 0) hV φ ?_ fun j v => ?_
  · show ![0, a - 0 * (a + 1)] = ![0, a]
    rw [zero_mul, sub_zero]
  · have hv := hmem v
    have hφ : ((φ v).2 : ℝ) = (a - v.1 1) / (a + 1) := rfl
    rcases j with _ | j
    · rw [mem_barSkeleton_zero, hφ, div_eq_zero_iff, or_iff_left ha'.ne', sub_eq_zero]
      exact ⟨fun h => Or.inr ⟨rfl, h.2.symm⟩,
        fun h => ⟨hv.1, (h.resolve_left (lt_irrefl 0)).2.symm⟩⟩
    · refine iff_of_true ?_ (Or.inl j.succ_pos)
      rw [barSkeleton_succ]
      exact ⟨hv.1, hv.2.1.le, hv.2.2⟩

/-- **The segment from the frontier of the strip to an inner point is a chambering graph**, for
every graphic without curves and points. -/
theorem exists_chamberingGraph_bar {a : ℝ} (ha : a ∈ Ioo (-1 : ℝ) 1) (Ψ : Graphic2D strip)
    [IsEmpty Ψ.Curve] (hmorse : Ψ.morse = ∅) (hcusp : Ψ.cusp = ∅) :
    ∃ Γ : ChamberingGraph Ψ, Γ.skeleton = barSkeleton a := by
  have hclosed : IsClosed {q : Fin 2 → ℝ | q 0 = 0 ∧ q 1 ∈ Icc (-1) a} :=
    (isClosed_eq (continuous_apply 0) continuous_const).inter
      (isClosed_Icc.preimage (continuous_apply 1))
  refine ⟨{
    skeleton := barSkeleton a
    monotone_skeleton := ?_
    skeleton_succ := fun j => by rw [barSkeleton_succ, barSkeleton_succ]
    subset := fun q hq => ?_
    locallyConical := fun x hx => ?_
    edge_isLocalGraph := fun p hp => ?_
    disjoint_vertex := by simp [hmorse, hcusp]
    disjoint_edge := by simp [hmorse, hcusp]
    disjoint_crossing := isEmptyElim
    transverse := isEmptyElim
    disjoint_vertex_frontier := ?_
    transverse_frontier := fun p hp h => ?_
    trivalent := fun p hp => ?_
    isCompact_skeleton := fun j => ?_ }, rfl⟩
  · refine monotone_nat_of_le_succ fun j => ?_
    rcases j with _ | j
    · intro q hq
      obtain ⟨h0, h1⟩ := mem_barSkeleton_zero.1 hq
      rw [barSkeleton_succ]
      exact ⟨h0, h1 ▸ ha.1.le, h1.le⟩
    · rw [barSkeleton_succ, barSkeleton_succ]
  · rw [barSkeleton_succ] at hq
    exact ⟨hq.2.1, hq.2.2.trans ha.2.le⟩
  · by_cases hx0 : x ∈ barSkeleton a 0
    · rw [barSkeleton_zero] at hx0
      exact ⟨_, Or.inr (Or.inr (Or.inl rfl)), hx0 ▸ isModelAt_barSkeleton_vertex ha.1⟩
    · obtain ⟨hx1, hxa⟩ := mem_barSkeleton_diff.1 ⟨hx.1, hx0⟩
      have hxI : x 1 ∈ Ioo (-1) a := by
        have h := hx.2
        rw [interior_strip] at h
        exact ⟨h.1, hxa.2⟩
      obtain ⟨θ, -⟩ := exists_homeomorph_Ioo hxI
      refine ⟨_, Or.inl rfl, LocalModel.isModelAt_euclidean_of_vertical isOpen_Ioo θ hxI
        (fun q hq h => ?_) fun j q hq => ?_⟩
      · exact hq.2.ne (mem_barSkeleton_zero.1 h).2
      · rw [barSkeleton_succ, hx1]
        exact ⟨And.left, fun h => ⟨h, hq.1.le, hq.2.le⟩⟩
  · refine ⟨fun _ => 0, contDiffAt_const, {q | q 1 < a},
      (isOpen_lt (continuous_apply 1) continuous_const).mem_nhds
        (mem_barSkeleton_diff.1 hp).2.2, ?_⟩
    ext q
    rw [mem_inter_iff, mem_barSkeleton_diff]
    exact ⟨fun h => ⟨⟨h.1.1, h.2⟩, h.1.2.1, (h.2.trans ha.2).le⟩,
      fun h => ⟨⟨h.1.1, h.2.1, h.1.2⟩, h.1.2⟩⟩
  · rw [frontier_strip, barSkeleton_zero, disjoint_singleton_left]
    rintro (h | h)
    exacts [ha.1.ne' h, ha.2.ne h]
  · obtain ⟨hp0, hp1⟩ := mem_barSkeleton_diff.1 hp.1
    have hp2 : p 1 = -1 := by
      have h := hp.2
      rw [frontier_strip] at h
      exact h.resolve_right fun h => (hp1.2.trans ha.2).ne h
    -- the segment leaves `p` upwards, the frontier is horizontal
    have hv : ![0, (a + 1) / 2] ∈ tangentConeAt ℝ (barSkeleton a 1 \ barSkeleton a 0) p := by
      have hsub : ![0, (a + 1) / 2] = (p + ![0, (a + 1) / 2]) - p := (add_sub_cancel_left _ _).symm
      rw [hsub]
      refine mem_tangentConeAt_of_segment_subset ?_
      rintro _ ⟨c, d, hc, hd, hcd, rfl⟩
      have hv0 : (c • p + d • (p + ![0, (a + 1) / 2])) 0 = 0 := by
        show c * p 0 + d * (p 0 + 0) = 0
        rw [hp0]; ring
      have hv1 : (c • p + d • (p + ![0, (a + 1) / 2])) 1 = -1 + d * ((a + 1) / 2) := by
        show c * p 1 + d * (p 1 + (a + 1) / 2) = -1 + d * ((a + 1) / 2)
        rw [hp2]; linear_combination -hcd
      have ha1 := ha.1
      rw [mem_barSkeleton_diff, hv0, hv1]
      exact ⟨rfl, by nlinarith, by nlinarith⟩
    have hw := tangentConeAt_subset_ker
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1) ?_ (h hv)
    · have : (a + 1) / 2 = 0 := hw
      linarith [ha.1]
    · have hU : {q : Fin 2 → ℝ | q 1 < 1} ∈ 𝓝 p :=
        (isOpen_lt (continuous_apply 1) continuous_const).mem_nhds (by
          show p 1 < 1
          rw [hp2]; norm_num)
      refine eventually_nhdsWithin_iff.2 (Filter.mem_of_superset hU fun q hq hqX => ?_)
      rw [frontier_strip] at hqX
      exact (hqX.resolve_right (ne_of_lt hq)).trans hp2.symm
  · exfalso
    obtain ⟨V, -, e, -, -⟩ := hp
    let c : PointedOpenCone (Fin 3) → (LocalModel.cone (Link.finDiscrete 3)).Carrier :=
      fun z => (0, fun _ => z)
    have hc : Continuous c := continuous_const.prodMk (continuous_pi fun _ => continuous_id)
    refine not_injective_of_cone_three (f := fun z => (e.symm (c z) : Fin 2 → ℝ) 1)
      ((continuous_apply 1).comp (continuous_subtype_val.comp (e.symm.continuous.comp hc)))
      fun z w hzw => ?_
    have h0 (v : ↥(V ∩ barSkeleton a 1)) : v.1 0 = 0 := (mem_barSkeleton_succ.1 v.2.2).1
    have h : e.symm (c z) = e.symm (c w) := by
      apply Subtype.ext
      ext i
      fin_cases i
      exacts [(h0 _).trans (h0 _).symm, hzw]
    exact congrFun (congrArg Prod.snd (e.symm.injective h)) (0 : Fin 1)
  · rcases j with _ | j
    · rw [barSkeleton_zero]
      exact isCompact_singleton
    · rw [barSkeleton_succ]
      refine Metric.isCompact_of_isClosed_isBounded hclosed
        ((isCompact_univ_pi fun _ : Fin 2 =>
          isCompact_Icc (a := (-1 : ℝ)) (b := 1)).isBounded.subset fun q hq i _ => ?_)
      fin_cases i
      · show q 0 ∈ Icc (-1 : ℝ) 1
        rw [hq.1]
        exact ⟨by norm_num, zero_le_one⟩
      · exact ⟨hq.2.1, hq.2.2.trans ha.2.le⟩

/-- The triangle `x = 0`, `-1 ≤ y ≤ t - 3/2`, `t ≤ 1`, with its free edge `y = t - 3/2` and without
vertices. -/
def slantedSkeleton (j : ℕ) : Set (Fin 3 → ℝ) :=
  if j = 0 then ∅ else
    if j = 1 then {q | q 0 = 0 ∧ -1 ≤ q 1 ∧ q 1 = q 2 - 3 / 2 ∧ q 2 ≤ 1}
    else {q | q 0 = 0 ∧ -1 ≤ q 1 ∧ q 1 ≤ q 2 - 3 / 2 ∧ q 2 ≤ 1}

theorem slantedSkeleton_zero : slantedSkeleton 0 = ∅ := if_pos rfl

theorem mem_slantedSkeleton_one {q : Fin 3 → ℝ} :
    q ∈ slantedSkeleton 1 ↔ q 0 = 0 ∧ -1 ≤ q 1 ∧ q 1 = q 2 - 3 / 2 ∧ q 2 ≤ 1 := Iff.rfl

theorem mem_slantedSkeleton_add_two {j : ℕ} {q : Fin 3 → ℝ} :
    q ∈ slantedSkeleton (j + 2) ↔ q 0 = 0 ∧ -1 ≤ q 1 ∧ q 1 ≤ q 2 - 3 / 2 ∧ q 2 ≤ 1 := by
  rw [slantedSkeleton, if_neg (by omega), if_neg (by omega)]
  exact Iff.rfl

theorem slantedSkeleton_one_diff : slantedSkeleton 1 \ slantedSkeleton 0 = slantedSkeleton 1 := by
  rw [slantedSkeleton_zero, sdiff_empty]

theorem mem_slantedSkeleton_diff {q : Fin 3 → ℝ} :
    q ∈ slantedSkeleton 2 \ slantedSkeleton 1 ↔
      q 0 = 0 ∧ -1 ≤ q 1 ∧ q 1 < q 2 - 3 / 2 ∧ q 2 ≤ 1 := by
  rw [Set.mem_sdiff, mem_slantedSkeleton_add_two, mem_slantedSkeleton_one]
  exact ⟨fun h => ⟨h.1.1, h.1.2.1, lt_of_le_of_ne h.1.2.2.1 fun h' =>
      h.2 ⟨h.1.1, h.1.2.1, h', h.1.2.2.2⟩, h.1.2.2.2⟩,
    fun h => ⟨⟨h.1, h.2.1, h.2.2.1.le, h.2.2.2⟩, fun h' => h.2.2.1.ne h'.2.2.1⟩⟩

/-- At the inner points of its free edge the triangle is a half-plane. -/
theorem isModelAt_slantedSkeleton_edge {x : Fin 3 → ℝ} (hx : x ∈ slantedSkeleton 1)
    (hx1 : -1 < x 1) (hx2 : x 2 < 1) :
    (LocalModel.prodReal (LocalModel.cone (Link.finDiscrete 1))).IsModelAt slantedSkeleton x := by
  obtain ⟨hx0, -, hx12, -⟩ := mem_slantedSkeleton_one.1 hx
  have hxI : x 2 ∈ Ioo (1 / 2 : ℝ) 1 := ⟨by linarith, hx2⟩
  obtain ⟨θ, hθ⟩ := exists_homeomorph_Ioo hxI
  let V : Set (Fin 3 → ℝ) := {q | q 2 ∈ Ioo (1 / 2 : ℝ) 1 ∧ -1 < q 1}
  have hV : IsOpen V := (isOpen_Ioo.preimage (continuous_apply 2)).inter
    (isOpen_lt continuous_const (continuous_apply 1))
  have hmem (v : ↥(V ∩ slantedSkeleton (1 + 1))) : v.1 0 = 0 ∧ v.1 1 ≤ v.1 2 - 3 / 2 :=
    have h := mem_slantedSkeleton_add_two.1 v.2.2
    ⟨h.1, h.2.2.1⟩
  have hpos (t : Ioo (1 / 2 : ℝ) 1) : 0 < (t : ℝ) - 1 / 2 := sub_pos.2 t.2.1
  have hdom (v : ↥(V ∩ slantedSkeleton (1 + 1))) :
      (v.1 2 - 3 / 2 - v.1 1) / (v.1 2 - 1 / 2) ∈ Ico (0 : ℝ) 1 := by
    have h := hpos ⟨v.1 2, v.2.1.1⟩
    have h1 : -1 < v.1 1 := v.2.1.2
    refine ⟨div_nonneg (by linarith [(hmem v).2]) h.le, ?_⟩
    rw [div_lt_one h]
    linarith
  have hcod (t : Ioo (1 / 2 : ℝ) 1) (r : Ico (0 : ℝ) 1) :
      ![0, (t : ℝ) - 3 / 2 - r * (t - 1 / 2), (t : ℝ)] ∈ V ∩ slantedSkeleton (1 + 1) := by
    have h := hpos t
    have h0 := r.2.1
    have h1 := r.2.2
    refine ⟨⟨t.2, ?_⟩, mem_slantedSkeleton_add_two.2 ⟨rfl, ?_, ?_, t.2.2.le⟩⟩
    · show -1 < (t : ℝ) - 3 / 2 - r * (t - 1 / 2)
      nlinarith
    · show -1 ≤ (t : ℝ) - 3 / 2 - r * (t - 1 / 2)
      nlinarith
    · show (t : ℝ) - 3 / 2 - r * (t - 1 / 2) ≤ t - 3 / 2
      nlinarith
  have h1 : Continuous fun v : ↥(V ∩ slantedSkeleton (1 + 1)) => v.1 1 :=
    (continuous_apply 1).comp continuous_subtype_val
  have h2 : Continuous fun v : ↥(V ∩ slantedSkeleton (1 + 1)) => v.1 2 :=
    (continuous_apply 2).comp continuous_subtype_val
  have ht : Continuous fun z : (Fin 1 → ℝ) × Ico (0 : ℝ) 1 => (θ.symm (z.1 0) : ℝ) :=
    continuous_subtype_val.comp (θ.symm.continuous.comp ((continuous_apply 0).comp continuous_fst))
  let φ : ↥(V ∩ slantedSkeleton (1 + 1)) ≃ₜ (Fin 1 → ℝ) × Ico (0 : ℝ) 1 :=
    { toFun v := (fun _ => θ ⟨v.1 2, v.2.1.1⟩,
        ⟨(v.1 2 - 3 / 2 - v.1 1) / (v.1 2 - 1 / 2), hdom v⟩)
      invFun z := ⟨_, hcod (θ.symm (z.1 0)) z.2⟩
      left_inv v := by
        apply Subtype.ext
        have h := (hpos ⟨v.1 2, v.2.1.1⟩).ne'
        have ht : θ.symm (θ ⟨v.1 2, v.2.1.1⟩) = ⟨v.1 2, v.2.1.1⟩ := θ.symm_apply_apply _
        simp only [ht]
        ext i
        fin_cases i
        · exact (hmem v).1.symm
        · show v.1 2 - 3 / 2 - (v.1 2 - 3 / 2 - v.1 1) / (v.1 2 - 1 / 2) * (v.1 2 - 1 / 2) = v.1 1
          rw [div_mul_cancel₀ _ h, sub_sub_cancel]
        · rfl
      right_inv z := by
        refine Prod.ext (funext fun i => ?_) (Subtype.ext ?_)
        · rw [Subsingleton.elim i 0]
          exact θ.apply_symm_apply _
        · show ((θ.symm (z.1 0) : ℝ) - 3 / 2 -
            ((θ.symm (z.1 0) : ℝ) - 3 / 2 - z.2 * ((θ.symm (z.1 0) : ℝ) - 1 / 2))) /
              ((θ.symm (z.1 0) : ℝ) - 1 / 2) = z.2
          rw [sub_sub_cancel, mul_div_cancel_right₀ _ (hpos _).ne']
      continuous_toFun := by
        refine (continuous_pi fun _ => θ.continuous.comp (h2.subtype_mk _)).prodMk
          (Continuous.subtype_mk (((h2.sub continuous_const).sub h1).div₀ (h2.sub continuous_const)
            fun v => (hpos ⟨v.1 2, v.2.1.1⟩).ne') _)
      continuous_invFun := by
        refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
        fin_cases i
        · exact continuous_const
        · exact (ht.sub continuous_const).sub
            ((continuous_subtype_val.comp continuous_snd).mul (ht.sub continuous_const))
        · exact ht }
  refine isModelAt_halfSpace (k := 1) hV φ ?_ fun j v => ?_
  · show ![0, (θ.symm 0 : ℝ) - 3 / 2 - 0 * ((θ.symm 0 : ℝ) - 1 / 2), (θ.symm 0 : ℝ)] = x
    rw [θ.symm_apply_eq.2 hθ.symm, zero_mul, sub_zero]
    ext i
    fin_cases i
    exacts [hx0.symm, hx12.symm, rfl]
  · have hφ : ((φ v).2 : ℝ) = (v.1 2 - 3 / 2 - v.1 1) / (v.1 2 - 1 / 2) := rfl
    have hv := mem_slantedSkeleton_add_two.1 v.2.2
    rcases j with _ | _ | j
    · rw [slantedSkeleton_zero]
      exact iff_of_false id (by omega)
    · rw [hφ, div_eq_zero_iff, or_iff_left (hpos ⟨v.1 2, v.2.1.1⟩).ne', zero_add]
      refine (mem_slantedSkeleton_one).trans ⟨fun h => Or.inr ⟨rfl, by linarith [h.2.2.1]⟩,
        fun h => ⟨hv.1, hv.2.1, ?_, hv.2.2.2⟩⟩
      linarith [(h.resolve_left (lt_irrefl 1)).2]
    · exact iff_of_true (mem_slantedSkeleton_add_two.2 hv) (Or.inl (by omega))

/-- At its inner points the triangle is a plane. -/
theorem isModelAt_slantedSkeleton_face {x : Fin 3 → ℝ}
    (hx : x ∈ slantedSkeleton 2 \ slantedSkeleton 1) (hx1 : -1 < x 1) (hx2 : x 2 < 1) :
    (LocalModel.euclidean.{0} 2).IsModelAt slantedSkeleton x := by
  obtain ⟨hx0, -, hx12, -⟩ := mem_slantedSkeleton_diff.1 hx
  have hxI : x 2 ∈ Ioo (1 / 2 : ℝ) 1 := ⟨by linarith, hx2⟩
  have hpos (t : Ioo (1 / 2 : ℝ) 1) : 0 < (t : ℝ) - 1 / 2 := sub_pos.2 t.2.1
  have hxr : (x 1 + 1) / (x 2 - 1 / 2) ∈ Ioo (0 : ℝ) 1 := by
    have h := hpos ⟨x 2, hxI⟩
    refine ⟨div_pos (by linarith) h, ?_⟩
    rw [div_lt_one h]
    linarith
  obtain ⟨θ, hθ⟩ := exists_homeomorph_Ioo hxI
  obtain ⟨η, hη⟩ := exists_homeomorph_Ioo hxr
  let V : Set (Fin 3 → ℝ) := {q | (q 2 ∈ Ioo (1 / 2 : ℝ) 1 ∧ -1 < q 1) ∧ q 1 < q 2 - 3 / 2}
  have hV : IsOpen V := ((isOpen_Ioo.preimage (continuous_apply 2)).inter
    (isOpen_lt continuous_const (continuous_apply 1))).inter
      (isOpen_lt (continuous_apply 1) ((continuous_apply 2).sub continuous_const))
  have hdom (v : ↥(V ∩ slantedSkeleton 2)) : (v.1 1 + 1) / (v.1 2 - 1 / 2) ∈ Ioo (0 : ℝ) 1 := by
    have h := hpos ⟨v.1 2, v.2.1.1.1⟩
    have h1 : -1 < v.1 1 := v.2.1.1.2
    have h2 : v.1 1 < v.1 2 - 3 / 2 := v.2.1.2
    refine ⟨div_pos (by linarith) h, ?_⟩
    rw [div_lt_one h]
    linarith
  have hcod (t : Ioo (1 / 2 : ℝ) 1) (r : Ioo (0 : ℝ) 1) :
      ![0, (r : ℝ) * (t - 1 / 2) - 1, (t : ℝ)] ∈ V ∩ slantedSkeleton 2 := by
    have h := hpos t
    have h0 := r.2.1
    have h1 := r.2.2
    have hV : ![0, (r : ℝ) * (t - 1 / 2) - 1, (t : ℝ)] ∈ V := by
      refine ⟨⟨t.2, ?_⟩, ?_⟩
      · show -1 < (r : ℝ) * (t - 1 / 2) - 1
        nlinarith
      · show (r : ℝ) * (t - 1 / 2) - 1 < t - 3 / 2
        nlinarith
    exact ⟨hV, mem_slantedSkeleton_add_two.2 ⟨rfl, hV.1.2.le, hV.2.le, t.2.2.le⟩⟩
  have h1 : Continuous fun v : ↥(V ∩ slantedSkeleton 2) => v.1 1 :=
    (continuous_apply 1).comp continuous_subtype_val
  have h2 : Continuous fun v : ↥(V ∩ slantedSkeleton 2) => v.1 2 :=
    (continuous_apply 2).comp continuous_subtype_val
  have ht : Continuous fun z : Fin 2 → ℝ => (θ.symm (z 0) : ℝ) :=
    continuous_subtype_val.comp (θ.symm.continuous.comp (continuous_apply 0))
  have hr : Continuous fun z : Fin 2 → ℝ => (η.symm (z 1) : ℝ) :=
    continuous_subtype_val.comp (η.symm.continuous.comp (continuous_apply 1))
  let φ : ↥(V ∩ slantedSkeleton 2) ≃ₜ (Fin 2 → ℝ) :=
    { toFun v := ![θ ⟨v.1 2, v.2.1.1.1⟩, η ⟨(v.1 1 + 1) / (v.1 2 - 1 / 2), hdom v⟩]
      invFun z := ⟨_, hcod (θ.symm (z 0)) (η.symm (z 1))⟩
      left_inv v := by
        apply Subtype.ext
        have h := (hpos ⟨v.1 2, v.2.1.1.1⟩).ne'
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Homeomorph.symm_apply_apply]
        ext i
        fin_cases i
        · exact (mem_slantedSkeleton_add_two.1 v.2.2).1.symm
        · show (v.1 1 + 1) / (v.1 2 - 1 / 2) * (v.1 2 - 1 / 2) - 1 = v.1 1
          rw [div_mul_cancel₀ _ h, add_sub_cancel_right]
        · rfl
      right_inv z := by
        have h := (hpos (θ.symm (z 0))).ne'
        ext i
        fin_cases i
        · exact θ.apply_symm_apply _
        · refine (congrArg η (Subtype.ext ?_)).trans (η.apply_symm_apply (z 1))
          show ((η.symm (z 1) : ℝ) * ((θ.symm (z 0) : ℝ) - 1 / 2) - 1 + 1) /
            ((θ.symm (z 0) : ℝ) - 1 / 2) = η.symm (z 1)
          rw [sub_add_cancel, mul_div_cancel_right₀ _ h]
      continuous_toFun := by
        refine continuous_pi fun i => ?_
        fin_cases i
        · exact θ.continuous.comp (h2.subtype_mk _)
        · exact η.continuous.comp (Continuous.subtype_mk ((h1.add continuous_const).div₀
            (h2.sub continuous_const) fun v => (hpos ⟨v.1 2, v.2.1.1.1⟩).ne') _)
      continuous_invFun := by
        refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
        fin_cases i
        · exact continuous_const
        · exact (hr.mul (ht.sub continuous_const)).sub continuous_const
        · exact ht }
  refine isModelAt_euclidean hV φ ?_ fun j v => ?_
  · show ![0, (η.symm 0 : ℝ) * ((θ.symm 0 : ℝ) - 1 / 2) - 1, (θ.symm 0 : ℝ)] = x
    rw [θ.symm_apply_eq.2 hθ.symm, η.symm_apply_eq.2 hη.symm,
      div_mul_cancel₀ _ (hpos ⟨x 2, hxI⟩).ne', add_sub_cancel_right]
    ext i
    fin_cases i
    exacts [hx0.symm, rfl, rfl]
  · have hv := mem_slantedSkeleton_add_two.1 v.2.2
    rcases j with _ | _ | j
    · rw [slantedSkeleton_zero]
      exact iff_of_false id (by omega)
    · exact iff_of_false (fun h => v.2.1.2.ne (mem_slantedSkeleton_one.1 h).2.2.1) (by omega)
    · exact iff_of_true (mem_slantedSkeleton_add_two.2 hv) (by omega)

/-- **The triangle has the shapes of a chambering foam** over the interior of the strip. -/
theorem isLocallyConicalOn_slantedSkeleton :
    IsLocallyConicalOn chamberingFoamModels slantedSkeleton (prism (interior strip) (Ioo 0 1)) := by
  rintro x ⟨hx, hx1, hx2⟩
  rw [interior_strip] at hx1
  by_cases h : x ∈ slantedSkeleton 1
  · exact ⟨_, Or.inr (Or.inl ⟨_, Or.inr (Or.inl rfl), rfl⟩),
      isModelAt_slantedSkeleton_edge h hx1.1 hx2.2⟩
  · exact ⟨_, Or.inl rfl, isModelAt_slantedSkeleton_face ⟨hx, h⟩ hx1.1 hx2.2⟩

/-- The empty chambering graph. -/
theorem exists_chamberingGraph_empty {X : Set (Fin 2 → ℝ)} (Ψ : Graphic2D X) :
    ∃ Γ : ChamberingGraph Ψ, Γ.skeleton = fun _ => ∅ :=
  ⟨{ skeleton := fun _ => ∅
     monotone_skeleton := monotone_const
     skeleton_succ := fun _ => rfl
     subset := empty_subset _
     locallyConical := fun _ h => h.1.elim
     edge_isLocalGraph := fun _ h => h.1.elim
     disjoint_vertex := empty_disjoint _
     disjoint_edge := empty_disjoint _
     disjoint_crossing := fun _ _ _ => empty_disjoint _
     transverse := fun _ _ h => h.1.1.elim
     disjoint_vertex_frontier := empty_disjoint _
     transverse_frontier := fun _ h => h.1.1.elim
     trivalent := fun _ h => (LocalModel.mem_skeleton_zero_of_isModelAt_cone h).elim
     isCompact_skeleton := fun _ => isCompact_empty }, rfl⟩

/-- A vector along which a segment of the set leaves the point is tangent to the set. -/
theorem mem_tangentConeAt_of_forall_mem {S : Set (Fin 3 → ℝ)} {p v : Fin 3 → ℝ}
    (h : ∀ c ∈ Icc (0 : ℝ) 1, p + c • v ∈ S) : v ∈ tangentConeAt ℝ S p := by
  have hv : v = p + v - p := (add_sub_cancel_left p v).symm
  rw [hv]
  refine mem_tangentConeAt_of_segment_subset ?_
  rintro _ ⟨a, b, ha, hb, hab, rfl⟩
  have : a • p + b • (p + v) = p + b • v := by
    rw [smul_add, ← add_assoc, ← add_smul, hab, one_smul]
  exact this ▸ h b ⟨hb, by linarith⟩

/-- Tangent vectors of the side walls of the strip are parallel to them. -/
theorem tangentConeAt_side_subset {p : Fin 3 → ℝ} (hp : p ∈ prism (frontier strip) univ) :
    tangentConeAt ℝ (prism (frontier strip) univ) p ⊆ {w | w 1 = 0} := by
  have hmem {q : Fin 3 → ℝ} (hq : q ∈ prism (frontier strip) univ) : q 1 = -1 ∨ q 1 = 1 := by
    have h := hq.1
    rwa [frontier_strip] at h
  refine tangentConeAt_subset_ker (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1) ?_
  have hU : {q : Fin 3 → ℝ | |q 1 - p 1| < 1} ∈ 𝓝 p :=
    (isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simp)
  refine eventually_nhdsWithin_iff.2 (Filter.mem_of_superset hU fun q hq hqS => ?_)
  have hq1 : |q 1 - p 1| < 1 := hq
  show q 1 = p 1
  rcases hmem hqS with h | h <;> rcases hmem hp with h' | h' <;> rw [h, h'] at hq1 ⊢ <;>
    norm_num at hq1

/-- Tangent vectors of the two ends of `ℝ² × I` are horizontal. -/
theorem tangentConeAt_end_subset {p : Fin 3 → ℝ} (hp : p ∈ prism univ {0, 1}) :
    tangentConeAt ℝ (prism univ {0, 1}) p ⊆ {w | w 2 = 0} := by
  refine tangentConeAt_subset_ker (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2) ?_
  have hU : {q : Fin 3 → ℝ | |q 2 - p 2| < 1} ∈ 𝓝 p :=
    (isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simp)
  refine eventually_nhdsWithin_iff.2 (Filter.mem_of_superset hU fun q hq hqS => ?_)
  have hq1 : |q 2 - p 2| < 1 := hq
  show q 2 = p 2
  rcases hqS.2 with h | h <;> rcases hp.2 with h' | h' <;> rw [h, h'] at hq1 ⊢ <;>
    norm_num at hq1

/-- At each of its points the free edge has a tangent vector that rises at the speed one. -/
theorem exists_mem_tangentConeAt_edge {p : Fin 3 → ℝ} (hp : p ∈ slantedSkeleton 1) :
    ∃ c : ℝ, c ≠ 0 ∧ ![0, c, c] ∈ tangentConeAt ℝ (slantedSkeleton 1) p := by
  obtain ⟨h0, h1, h2, h3⟩ := mem_slantedSkeleton_one.1 hp
  obtain ⟨c, hc0, hc, hc'⟩ : ∃ c : ℝ, c ≠ 0 ∧ -1 ≤ p 1 + c ∧ p 2 + c ≤ 1 := by
    rcases le_total (p 2) (3 / 4) with h | h
    · exact ⟨1 / 4, by norm_num, by linarith, by linarith⟩
    · exact ⟨-1 / 4, by norm_num, by linarith, by linarith⟩
  refine ⟨c, hc0, mem_tangentConeAt_of_forall_mem fun b hb => mem_slantedSkeleton_one.2 ?_⟩
  have hb0 := hb.1
  have hb1 := hb.2
  refine ⟨?_, ?_, ?_, ?_⟩
  · show p 0 + b * 0 = 0
    rw [h0]; ring
  · show -1 ≤ p 1 + b * c
    nlinarith
  · show p 1 + b * c = p 2 + b * c - 3 / 2
    rw [h2]; ring
  · show p 2 + b * c ≤ 1
    nlinarith

end ComplementaryLemmas.GenericMap
