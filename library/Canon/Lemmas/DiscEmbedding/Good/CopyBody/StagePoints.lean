/-
The collar and the tori of a stage as they enter the static construction.
-/
import Canon.Lemmas.DiscEmbedding.Good.CopyPlan
import Canon.Lemmas.DiscEmbedding.Good.CopyRims
import Canon.Lemmas.DiscEmbedding.Grope.StageChart

/-!
# The collar and the tori of a stage

The point of a stage at an angle and a depth of its collar, and the point of one of its tori in
the coordinate whose axes are the two lines of the sockets, so that the puncture sits at the corner
`(1 + i) / 2` of the square.

## Main definitions

* `DiscEmbedding.TubedDiscs.stageRim`, `DiscEmbedding.TubedDiscs.stageTorus`.

## Main results

* `DiscEmbedding.TubedDiscs.isOpen_stageRim`: the collar is a neighbourhood of the circle.
* `DiscEmbedding.TubedDiscs.stageRim_inj`, `stageTorus_inj`, `stageRim_ne_stageTorus`.
-/

open Set Metric Function Complex Topology
open scoped Manifold ContDiff

noncomputable section

namespace DiscEmbedding

/-- Away from the corners the lines of the sockets keep a quarter off the puncture. -/
theorem le_norm_corner_sub {z : ℂ} (hz : z ∈ nearCurves (1 / 4)) {l : ℂ} (hl : l ∈ gaussLattice) :
    1 / 4 ≤ ‖z + (1 + I) / 2 - l‖ := by
  have key : ∀ (x : ℝ) (m : ℤ), |x| < 1 / 4 → 1 / 4 ≤ |x + 1 / 2 - m| := by
    intro x m hx
    obtain ⟨h1, h2⟩ := abs_lt.1 hx
    rcases le_or_gt m 0 with hm | hm
    · have : (m : ℝ) ≤ 0 := by exact_mod_cast hm
      rw [abs_of_nonneg] <;> linarith
    · have : (1 : ℝ) ≤ m := by exact_mod_cast hm
      rw [abs_of_nonpos] <;> linarith
  obtain ⟨⟨m, hm⟩, n, hn⟩ := mem_gaussLattice.1 hl
  rcases hz with h | h
  · refine (key _ m h).trans ((abs_re_le_norm _).trans' (le_of_eq ?_))
    simp [hm]
  · refine (key _ n h).trans ((abs_im_le_norm _).trans' (le_of_eq ?_))
    simp [hn]

/-- A point of the closed disc is on a ray. -/
theorem exists_collarPoint_eq (x : ℂ) :
    ∃ s ∈ Ioc (-(1 / 2 : ℝ)) (1 / 2), collarPoint s (1 - ‖x‖) = x := by
  have hpi := Real.pi_pos
  refine ⟨arg x / (2 * Real.pi), ⟨?_, ?_⟩, ?_⟩
  · rw [lt_div_iff₀ (by positivity)]
    linarith [neg_pi_lt_arg x]
  · rw [div_le_iff₀ (by positivity)]
    linarith [arg_le_pi x]
  · rw [collarPoint, sub_sub_cancel, mul_div_cancel₀ _ (by positivity)]
    exact norm_mul_exp_arg_mul_I x

namespace TubedDiscs

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] {ι : Type*} (T : TubedDiscs J M ι)

/-- The depth of the collar free of tubes. -/
def collarDepth : ℝ := min (1 / 2) (T.radius - T.tubeRadius)

theorem collarDepth_pos : 0 < T.collarDepth :=
  lt_min (by norm_num) (by linarith [T.tubeRadius_lt_radius])

theorem collarDepth_le : T.collarDepth ≤ 1 / 2 ∧ T.collarDepth ≤ T.radius - T.tubeRadius :=
  ⟨min_le_left _ _, min_le_right _ _⟩

/-- Points of the collar are kept. -/
theorem collarPoint_mem_kept {i : ι} {ρ : ℝ} (hρ : ρ ∈ Icc 0 T.collarDepth) (s : ℝ) :
    collarPoint s ρ ∈ T.kept i := by
  obtain ⟨h1, h2⟩ := T.collarDepth_le
  have hn := norm_collarPoint s (ρ := ρ) (by linarith [hρ.2])
  refine ⟨by linarith [hρ.1], fun pq h _ => ?_⟩
  linarith [norm_sub_norm_le (collarPoint s ρ) pq.1.2, (T.norm_pairs pq h).1, hρ.2]

/-- The puncture circle lies in the punctured plane. -/
theorem tubeRadius_le_norm_self_sub {l : ℂ} (hl : l ∈ gaussLattice) :
    T.tubeRadius ≤ ‖(T.tubeRadius : ℂ) - l‖ := by
  have hn : ‖(T.tubeRadius : ℂ)‖ = T.tubeRadius := by simp [T.tubeRadius_pos.1.le]
  rcases eq_or_ne l 0 with rfl | hl0
  · rw [sub_zero, hn]
  · linarith [one_le_norm_of_mem_gaussLattice hl hl0, T.tubeRadius_pos.2.2,
      norm_le_norm_add_norm_sub' l (T.tubeRadius : ℂ), norm_sub_rev l (T.tubeRadius : ℂ)]

theorem torus_mem_stage {pq : (ι × ℂ) × (ι × ℂ)} (h : pq ∈ T.pairs) {i : ι} (hi : pq.1.1 = i)
    {z : ℂ} (hz : ∀ l ∈ gaussLattice, T.tubeRadius ≤ ‖z - l‖) :
    T.torus pq (z, 0) ∈ T.stage i :=
  T.mem_stage_iff.2 (Or.inr ⟨pq, h, hi, Or.inr ⟨z, hz, rfl⟩⟩)

open Classical in
/-- The point at angle `s` and depth `ρ` of the collar of a stage; beyond the collar a fixed
point. -/
def stageRim (i : ι) (s ρ : ℝ) : ↥(T.stage i) :=
  if h : collarPoint s ρ ∈ T.kept i then
    ⟨T.toFun i (collarPoint s ρ, 0), T.mem_stage_iff.2 (Or.inl ⟨_, h, rfl⟩)⟩
  else ⟨T.toFun i (1, 0),
    T.mem_stage_iff.2 (Or.inl ⟨1, T.mem_kept_of_norm_eq_one norm_one, rfl⟩)⟩

open Classical in
/-- The point of the torus of a pair at `z`, read from the corner `(1 + i) / 2`; in the puncture a
fixed point of its circle. -/
def stageTorus {pq : (ι × ℂ) × (ι × ℂ)} (h : pq ∈ T.pairs) {i : ι} (hi : pq.1.1 = i) (z : ℂ) :
    ↥(T.stage i) :=
  if hz : ∀ l ∈ gaussLattice, T.tubeRadius ≤ ‖z + (1 + I) / 2 - l‖ then
    ⟨T.torus pq (z + (1 + I) / 2, 0), T.torus_mem_stage h hi hz⟩
  else ⟨T.torus pq ((T.tubeRadius : ℂ), 0),
    T.torus_mem_stage h hi fun _ hl => T.tubeRadius_le_norm_self_sub hl⟩

variable {T} {i : ι} {pq : (ι × ℂ) × (ι × ℂ)}

theorem coe_stageRim {ρ : ℝ} (hρ : ρ ∈ Icc 0 T.collarDepth) (s : ℝ) :
    (T.stageRim i s ρ : M) = T.toFun i (collarPoint s ρ, 0) := by
  rw [stageRim, dif_pos (T.collarPoint_mem_kept hρ s)]

theorem coe_stageTorus (h : pq ∈ T.pairs) (hi : pq.1.1 = i) {z : ℂ} (hz : z ∈ nearCurves (1 / 4)) :
    (T.stageTorus h hi z : M) = T.torus pq (z + (1 + I) / 2, 0) := by
  rw [stageTorus, dif_pos fun l hl => T.tubeRadius_pos.2.2.le.trans (le_norm_corner_sub hz hl)]

theorem stageTorus_periodic (h : pq ∈ T.pairs) (hi : pq.1.1 = i) (z : ℂ) {l : ℂ}
    (hl : l ∈ gaussLattice) : T.stageTorus h hi (z + l) = T.stageTorus h hi z := by
  have hiff : (∀ m ∈ gaussLattice, T.tubeRadius ≤ ‖z + l + (1 + I) / 2 - m‖) ↔
      ∀ m ∈ gaussLattice, T.tubeRadius ≤ ‖z + (1 + I) / 2 - m‖ :=
    ⟨fun H m hm => by
      convert H (l + m) (add_mem hl hm) using 2; ring,
    fun H m hm => by
      convert H (m - l) (sub_mem hm hl) using 2; ring⟩
  by_cases hz : ∀ m ∈ gaussLattice, T.tubeRadius ≤ ‖z + (1 + I) / 2 - m‖
  · refine Subtype.ext ?_
    simp only [stageTorus, dif_pos hz, dif_pos (hiff.2 hz)]
    rw [add_right_comm, (T.isTube_torus pq h).apply_add hl]
  · simp only [stageTorus, dif_neg hz, dif_neg (mt hiff.1 hz)]

theorem continuousOn_stageTorus (h : pq ∈ T.pairs) (hi : pq.1.1 = i) {δ : ℝ} (hδ : δ ≤ 1 / 4) :
    ContinuousOn (T.stageTorus h hi) {z | ∃ l ∈ gaussLattice, z - l ∈ nearCurves δ} := by
  refine Topology.IsInducing.subtypeVal.continuousOn_iff.2 ?_
  refine ContinuousOn.congr (f := fun z => T.torus pq (z + (1 + I) / 2, 0))
    ((T.isTube_torus pq h).contMDiff.continuous.comp (by fun_prop)).continuousOn ?_
  rintro z ⟨l, hl, hz⟩
  have hz' : z - l ∈ nearCurves (1 / 4) :=
    hz.imp (fun hh => hh.trans_le hδ) fun hh => hh.trans_le hδ
  rw [comp_apply, ← sub_add_cancel z l, stageTorus_periodic h hi _ hl, coe_stageTorus h hi hz',
    sub_add_cancel]
  rw [← (T.isTube_torus pq h).apply_add hl]
  congr 2
  ring

/-- Near their curves the tori are disjoint and embedded. -/
theorem stageTorus_inj {pq' : (ι × ℂ) × (ι × ℂ)} (h : pq ∈ T.pairs) (hi : pq.1.1 = i)
    (h' : pq' ∈ T.pairs) (hi' : pq'.1.1 = i) {z z' : ℂ} (hz : z ∈ torusSquare)
    (hz' : z' ∈ torusSquare) (hn : z ∈ nearCurves (1 / 4))
    (he : T.stageTorus h hi z = T.stageTorus h' hi' z') : pq = pq' ∧ z = z' := by
  have he' := congrArg Subtype.val he
  rw [coe_stageTorus h hi hn] at he'
  obtain ⟨w, hw, hcase⟩ : ∃ w, (T.stageTorus h' hi' z' : M) = T.torus pq' (w, 0) ∧
      (w = z' + (1 + I) / 2 ∨ w = (T.tubeRadius : ℂ)) := by
    rw [stageTorus]
    split
    · exact ⟨_, rfl, Or.inl rfl⟩
    · exact ⟨_, rfl, Or.inr rfl⟩
  rw [hw] at he'
  obtain rfl : pq = pq' := by
    by_contra hne
    exact T.torus_disjoint pq h pq' h' hne _ _ he'
  obtain ⟨-, hl⟩ := ((T.isTube_torus pq h).eq_iff _ _).1 he'
  simp only at hl
  rcases hcase with rfl | rfl
  · rw [add_sub_add_right_eq_sub] at hl
    obtain ⟨⟨m, hm⟩, n, hn'⟩ := mem_gaussLattice.1 hl
    have hz0 : ∀ j : ℤ, |(j : ℝ)| < 1 → j = 0 := fun j hj => by
      rw [← Int.cast_abs, ← Int.cast_one, Int.cast_lt] at hj
      exact Int.abs_lt_one_iff.1 hj
    have hm0 : |(z' - z).re| < 1 := by
      rw [sub_re, abs_lt]; exact ⟨by linarith [hz.1.2, hz'.1.1], by linarith [hz.1.1, hz'.1.2]⟩
    have hn0 : |(z' - z).im| < 1 := by
      rw [sub_im, abs_lt]; exact ⟨by linarith [hz.2.2, hz'.2.1], by linarith [hz.2.1, hz'.2.2]⟩
    exact ⟨rfl, (sub_eq_zero.1 (Complex.ext (by rw [hm, hz0 m (hm ▸ hm0)]; simp)
      (by rw [hn', hz0 n (hn' ▸ hn0)]; simp))).symm⟩
  · have h1 := le_norm_corner_sub hn (neg_mem hl)
    rw [show z + (1 + I) / 2 - -((T.tubeRadius : ℂ) - (z + (1 + I) / 2)) = (T.tubeRadius : ℂ) by
      ring, norm_real, Real.norm_of_nonneg T.tubeRadius_pos.1.le] at h1
    linarith [T.tubeRadius_pos.2.2]

theorem continuousOn_stageRim {a : ℝ} (ha : a ≤ T.collarDepth) :
    ContinuousOn (fun u : ℝ × ℝ => T.stageRim i u.1 u.2) (univ ×ˢ Icc 0 a) := by
  refine Topology.IsInducing.subtypeVal.continuousOn_iff.2 ?_
  refine ContinuousOn.congr (f := fun u : ℝ × ℝ => T.toFun i (collarPoint u.1 u.2, 0))
    ((T.continuousOn_toFun i).comp
      ((show Continuous fun u : ℝ × ℝ => ((collarPoint u.1 u.2, 0) : ℂ × ℂ) by
        unfold collarPoint; fun_prop)).continuousOn fun u hu => T.mk_mem_domain
        (T.kept_subset_closedBall i
          (T.collarPoint_mem_kept ⟨hu.2.1, hu.2.2.trans ha⟩ u.1))
        (by simpa using T.radius_pos))
    fun u hu => coe_stageRim ⟨hu.2.1, hu.2.2.trans ha⟩ u.1

/-- The collar is embedded. -/
theorem stageRim_inj {s s' ρ ρ' : ℝ} (hs : s ∈ Ioc (-(1 / 2 : ℝ)) (1 / 2))
    (hs' : s' ∈ Ioc (-(1 / 2 : ℝ)) (1 / 2)) (hρ : ρ ∈ Icc 0 T.collarDepth)
    (hρ' : ρ' ∈ Icc 0 T.collarDepth) (he : T.stageRim i s ρ = T.stageRim i s' ρ') :
    s = s' ∧ ρ = ρ' := by
  have he' := congrArg Subtype.val he
  rw [coe_stageRim hρ, coe_stageRim hρ'] at he'
  exact collarPoint_inj hs hs' (by linarith [hρ.2, T.collarDepth_le.1])
    (by linarith [hρ'.2, T.collarDepth_le.1])
    (T.eq_of_kept (T.collarPoint_mem_kept hρ s) (T.collarPoint_mem_kept hρ' s') he').2

theorem coe_stageRim_ne_punctured (h : pq ∈ T.pairs) {ρ : ℝ} (hρ : ρ ∈ Icc 0 T.collarDepth)
    (s : ℝ) {z : ℂ} (hz : ∀ l ∈ gaussLattice, T.tubeRadius ≤ ‖z - l‖) :
    (T.stageRim i s ρ : M) ≠ T.torus pq (z, 0) := by
  rw [coe_stageRim hρ]
  exact T.kept_ne_punctured h (T.collarPoint_mem_kept hρ s) hz

/-- The collar misses the tori. -/
theorem stageRim_ne_stageTorus (h : pq ∈ T.pairs) (hi : pq.1.1 = i) {ρ : ℝ}
    (hρ : ρ ∈ Icc 0 T.collarDepth) (s : ℝ) (z : ℂ) :
    T.stageRim i s ρ ≠ T.stageTorus h hi z := by
  intro he
  have he' := congrArg Subtype.val he
  rw [stageTorus] at he'
  split at he'
  · rename_i hz
    exact coe_stageRim_ne_punctured h hρ s hz he'
  · exact coe_stageRim_ne_punctured h hρ s (fun _ hl => T.tubeRadius_le_norm_self_sub hl) he'

/-- The open collar of depth `a` consists of the kept points at distance over `1 - a`. -/
theorem image_stageRim_eq {a : ℝ} (ha : a ≤ T.collarDepth) :
    (fun u : ℝ × ℝ => T.stageRim i u.1 u.2) '' (Ioc (-(1 / 2 : ℝ)) (1 / 2) ×ˢ Ico 0 a) =
      {p : ↥(T.stage i) | ∃ x ∈ T.kept i, 1 - a < ‖x‖ ∧ T.toFun i (x, 0) = p} := by
  ext p
  constructor
  · rintro ⟨⟨s, ρ⟩, ⟨-, hρ⟩, rfl⟩
    have hρ' : ρ ∈ Icc 0 T.collarDepth := ⟨hρ.1, hρ.2.le.trans ha⟩
    refine ⟨_, T.collarPoint_mem_kept hρ' s, ?_, (coe_stageRim hρ' s).symm⟩
    rw [norm_collarPoint s (by linarith [hρ'.2, T.collarDepth_le.1])]
    linarith [hρ.2]
  · rintro ⟨x, hx, hxa, he⟩
    obtain ⟨s, hs, hsx⟩ := exists_collarPoint_eq x
    have hρ : 1 - ‖x‖ ∈ Ico 0 a := ⟨by linarith [hx.1], by linarith⟩
    refine ⟨(s, 1 - ‖x‖), ⟨hs, hρ⟩, Subtype.ext ?_⟩
    rw [coe_stageRim ⟨hρ.1, hρ.2.le.trans ha⟩, hsx, he]

/-- **The collar is a neighbourhood of the circle.** -/
theorem isOpen_stageRim [T2Space M] {a : ℝ} (ha : a ≤ T.collarDepth) :
    IsOpen ((fun u : ℝ × ℝ => T.stageRim i u.1 u.2) ''
      (Ioc (-(1 / 2 : ℝ)) (1 / 2) ×ˢ Ico 0 a)) := by
  classical
  obtain ⟨-, hd⟩ := T.collarDepth_le
  set P := T.pairs.filter fun pq => pq.1.1 = i
  set K : Set M := (fun x => T.toFun i (x, 0)) '' (T.kept i ∩ closedBall 0 (1 - a)) ∪
    ⋃ pq ∈ P, T.tube pq ∪ T.punctured pq
  have hK : IsCompact K := by
    refine (((T.isCompact_kept i).inter_right isClosed_closedBall).image_of_continuousOn
      ((T.continuousOn_kept i).mono inter_subset_left)).union (P.isCompact_biUnion fun q hq => ?_)
    exact (T.isCompact_tube (Finset.mem_filter.1 hq).1).union
      (T.isCompact_punctured (Finset.mem_filter.1 hq).1)
  rw [image_stageRim_eq ha]
  have heq : {p : ↥(T.stage i) | ∃ x ∈ T.kept i, 1 - a < ‖x‖ ∧ T.toFun i (x, 0) = p} =
      ((↑) ⁻¹' K)ᶜ := by
    ext p
    constructor
    · rintro ⟨x, hx, hxa, he⟩ (hK' | hK')
      · obtain ⟨y, ⟨hy, hy'⟩, hye⟩ := hK'
        obtain rfl := (T.eq_of_kept hy hx (hye.trans he.symm)).2
        linarith [mem_closedBall_zero_iff.1 hy']
      · obtain ⟨q, hq, ⟨⟨b, t⟩, ⟨hb, ht⟩, hbe⟩ | ⟨z, hz, hze⟩⟩ := mem_iUnion₂.1 hK'
        · obtain ⟨-, rfl, -⟩ := T.eq_of_kept_tube (Finset.mem_filter.1 hq).1 hx
            (mem_sphere_zero_iff_norm.1 hb) ht (he.trans hbe.symm)
          linarith [norm_add_le q.1.2 b, mem_sphere_zero_iff_norm.1 hb,
            (T.norm_pairs q (Finset.mem_filter.1 hq).1).1]
        · exact T.kept_ne_punctured (Finset.mem_filter.1 hq).1 hx hz (he.trans hze.symm)
    · intro hp
      obtain ⟨x, hx, he⟩ | ⟨q, hq, hqi, hy⟩ := T.mem_stage_iff.1 p.2
      · refine ⟨x, hx, ?_, he⟩
        by_contra hle
        exact hp (Or.inl ⟨x, ⟨hx, mem_closedBall_zero_iff.2 (not_lt.1 hle)⟩, he⟩)
      · exact absurd (Or.inr (mem_iUnion₂.2 ⟨q, Finset.mem_filter.2
          (show q ∈ T.pairs ∧ q.1.1 = i from ⟨hq, hqi⟩), hy⟩)) hp
  rw [heq]
  exact (hK.isClosed.preimage continuous_subtype_val).isOpen_compl

end TubedDiscs

end DiscEmbedding
