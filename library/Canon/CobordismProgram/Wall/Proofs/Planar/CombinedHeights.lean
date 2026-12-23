import Canon.CobordismProgram.Wall.Proofs.Planar.SheetReading
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Convex combinations of two heights

Two heights with the centres of their intervals in common and positive on the same parts of the
levels have the same zeros there, with slopes of one sign, and one sign over each cut of the first
time.  So on all intervals of a small radius about the common centres their convex combinations
avoid the cuts of the first time and have zeros which move along the levels, at each parameter
and weight separately.

## Main results

* `CobordismProgram.Walls.Planar.mul_pos_of_eventually_pos_iff`: slopes at common sign changes.
* `CobordismProgram.Walls.Planar.eventually_mem_of_near_span`: small thickenings of boxes.
* `CobordismProgram.Walls.Planar.IsSheetHeight.eventually_combined`: the combinations near the
  centres.
-/

open CategoryTheory Simplicial Opposite Set Filter Canon Canon.Bordism Topology

noncomputable section

namespace CobordismProgram.Walls.Planar

/-- A combination of two values of one sign is not zero. -/
theorem combination_ne_zero {a b v : ℝ} (h : 0 < a * b) (hv : v ∈ Icc (0 : ℝ) 1) :
    (1 - v) * a + v * b ≠ 0 := by
  intro e
  have h₁ : 0 ≤ (1 - v) * (a * a) := mul_nonneg (sub_nonneg.2 hv.2) (mul_self_nonneg a)
  have h₂ : (1 - v) * (a * a) + v * (a * b) = 0 := by linear_combination a * e
  have h₃ : v * (a * b) = 0 := le_antisymm (by linarith) (mul_nonneg hv.1 h.le)
  obtain rfl : v = 0 := (mul_eq_zero.1 h₃).resolve_right h.ne'
  simp_all

/-- Near a zero where a function changes sign, another one positive at the same places vanishes. -/
theorem eq_zero_of_eventually_pos_iff {f g : ℝ → ℝ} {a t : ℝ} (hf : HasDerivAt f a t) (ha : a ≠ 0)
    (hg : ContinuousAt g t) (ht : f t = 0) (h : ∀ᶠ y in 𝓝 t, 0 < f y ↔ 0 < g y) : g t = 0 := by
  rcases lt_trichotomy (g t) 0 with hn | hz | hp
  · refine absurd (IsLocalMax.hasDerivAt_eq_zero ?_ hf) ha
    filter_upwards [h, hg.eventually (eventually_lt_nhds hn)] with y hy hy'
    exact ht ▸ not_lt.1 fun e ↦ hy'.not_gt (hy.1 e)
  · exact hz
  · exact absurd (h.self_of_nhds.2 hp) (by simp [ht])

/-- **Slopes at a common change of sign have one sign.** -/
theorem mul_pos_of_eventually_pos_iff {f g : ℝ → ℝ} {a b t : ℝ} (hf : HasDerivAt f a t)
    (hg : HasDerivAt g b t) (ha : a ≠ 0) (hb : b ≠ 0) (hft : f t = 0) (hgt : g t = 0)
    (h : ∀ᶠ y in 𝓝 t, 0 < f y ↔ 0 < g y) : 0 < a * b := by
  refine (mul_ne_zero ha hb).lt_or_gt.resolve_left fun hlt ↦ ?_
  obtain ⟨y, hy, -, hiff⟩ :=
    ((((hasDerivAt_iff_tendsto_slope.1 hf).mul (hasDerivAt_iff_tendsto_slope.1 hg)).eventually
      (eventually_lt_nhds hlt)).and ((eventually_mem_nhdsWithin).and
        (h.filter_mono nhdsWithin_le_nhds))).exists
  rw [slope_def_field, slope_def_field, hft, hgt, sub_zero, sub_zero, div_mul_div_comm] at hy
  rcases div_neg_iff.1 hy with ⟨-, h'⟩ | ⟨h', -⟩
  · exact (mul_self_nonneg (y - t)).not_gt h'
  · rcases mul_neg_iff.1 h' with ⟨hp, hn⟩ | ⟨hn, hp⟩
    · exact hn.not_gt (hiff.1 hp)
    · exact hn.not_gt (hiff.2 hp)

variable {S : Type*} [PseudoMetricSpace S] [CompactSpace S]

/-- **Small thickenings of boxes stay in an open set** which contains the boxes over all parameters
and weights. -/
theorem eventually_mem_of_near_span {lo hi : Fin 2 → S → ℝ} (hlo : ∀ i, Continuous (lo i))
    (hhi : ∀ i, Continuous (hi i)) (hle : ∀ i s, lo i s ≤ hi i s)
    {O : Set (((Fin 2 → ℝ) × S) × ℝ)} (hO : IsOpen O)
    (h : ∀ s, ∀ v ∈ Icc (0 : ℝ) 1, ∀ x : Fin 2 → ℝ, (∀ i, x i ∈ Icc (lo i s) (hi i s)) →
      ((x, s), v) ∈ O) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ s, ∀ v ∈ Icc (0 : ℝ) 1, ∀ x : Fin 2 → ℝ,
      (∀ i, x i ∈ Icc (lo i s - r) (hi i s + r)) → ((x, s), v) ∈ O := by
  let φ : (S × (Fin 2 → ℝ)) × ℝ → ((Fin 2 → ℝ) × S) × ℝ := fun p ↦
    ((fun i ↦ lo i p.1.1 + p.1.2 i * (hi i p.1.1 - lo i p.1.1), p.1.1), p.2)
  let K := φ '' ((univ ×ˢ univ.pi fun _ ↦ Icc (0 : ℝ) 1) ×ˢ Icc (0 : ℝ) 1)
  have hK : IsCompact K :=
    ((isCompact_univ.prod (isCompact_univ_pi fun _ ↦ isCompact_Icc)).prod isCompact_Icc).image
      (by fun_prop)
  obtain ⟨δ, hδ, hsub⟩ := hK.exists_thickening_subset_open hO (by
    rintro _ ⟨⟨⟨s, w⟩, v⟩, ⟨⟨-, hw⟩, hv⟩, rfl⟩
    refine h s v hv _ fun i ↦ ?_
    have hwi : w i ∈ Icc (0 : ℝ) 1 := hw i (mem_univ i)
    have hd := sub_nonneg.2 (hle i s)
    exact ⟨le_add_of_nonneg_right (mul_nonneg hwi.1 hd), by
      nlinarith [mul_le_of_le_one_left hd hwi.2]⟩)
  filter_upwards [Ioo_mem_nhdsGT hδ] with r hr s v hv x hx
  let y : Fin 2 → ℝ := fun i ↦ max (lo i s) (min (hi i s) (x i))
  refine hsub (Metric.mem_thickening_iff.2 ⟨((y, s), v), ⟨((s, fun i ↦
    (y i - lo i s) / (hi i s - lo i s)), v), ⟨⟨mem_univ _, fun i _ ↦ ?_⟩, hv⟩, ?_⟩, ?_⟩)
  · have h₁ : lo i s ≤ y i := le_max_left _ _
    have h₂ : y i ≤ hi i s := max_le (hle i s) (min_le_left _ _)
    exact ⟨div_nonneg (sub_nonneg.2 h₁) (sub_nonneg.2 (hle i s)),
      div_le_one_of_le₀ (sub_le_sub_right h₂ _) (sub_nonneg.2 (hle i s))⟩
  · refine Prod.ext (Prod.ext (funext fun i ↦ ?_) rfl) rfl
    change lo i s + (y i - lo i s) / (hi i s - lo i s) * (hi i s - lo i s) = y i
    rcases (hle i s).eq_or_lt with e | e
    · have : y i = lo i s := le_antisymm
        (e ▸ max_le (hle i s) (min_le_left _ _)) (le_max_left _ _)
      simp [this]
    · rw [div_mul_cancel₀ _ (sub_pos.2 e).ne', add_sub_cancel]
  · refine lt_of_le_of_lt ?_ hr.2
    rw [Prod.dist_eq, Prod.dist_eq, dist_self, dist_self]
    refine max_le (max_le ((dist_pi_le_iff hr.1.le).2 fun i ↦ ?_) hr.1.le) hr.1.le
    obtain ⟨h₁, h₂⟩ := hx i
    rw [Real.dist_eq, abs_le]
    simp only [y]
    constructor
    · linarith [max_le (show lo i s ≤ x i + r by linarith)
        ((min_le_right (hi i s) (x i)).trans (le_add_of_nonneg_right hr.1.le))]
    · linarith [le_max_of_le_right (a := x i - r) (b := lo i s)
        (le_min (show x i - r ≤ hi i s by linarith) (sub_le_self (x i) hr.1.le))]

variable {q : (Fin 2 → SimplexCategory)ᵒᵖ} {l : ℕ}
  {I J : IntervalGrid (fun i ↦ (q.unop i).len) l}
  {F G : (Fin 2 → ℝ) × TopologicalSimplex l → ℝ}

/-- The combination of two heights with a weight. -/
abbrev combinedValue (F G : (Fin 2 → ℝ) × TopologicalSimplex l → ℝ)
    (w : ((Fin 2 → ℝ) × TopologicalSimplex l) × ℝ) : ℝ :=
  (1 - w.2) * F w.1 + w.2 * G w.1

/-- Between the centres of the intervals places are inside the box. -/
theorem mem_box_of_centres (I : IntervalGrid (fun i ↦ (q.unop i).len) l) {x : Fin 2 → ℝ}
    {s : TopologicalSimplex l}
    (hx : ∀ i, x i ∈ Icc ((I i).mid 0 s) ((I i).mid (Fin.last _) s)) : (x, s) ∈ I.box :=
  fun i ↦ ⟨(mid_mem_span (I i) 0 s).1.trans_le (hx i).1,
    (hx i).2.trans_lt (mid_mem_span (I i) (Fin.last _) s).2⟩

/-- Over a cut the height has the sign of any level. -/
theorem IsSheetHeight.pos_iff_levelValues (h : IsSheetHeight I F) {x : Fin 2 → ℝ}
    {s : TopologicalSimplex l}
    (hx : ∀ i, x i ∈ Icc ((I i).mid 0 s) ((I i).mid (Fin.last _) s))
    {i : Fin ((q.unop 0).len + 1)} (hi : x 0 = (I 0).mid i s) (j : Fin ((q.unop 1).len + 1)) :
    0 < F (x, s) ↔ 0 < levelValues I F (x 0, s) j := by
  let a := x 1
  let b := (I 1).mid j.rev s
  have hbox : ∀ y ∈ uIcc a b, (![x 0, y], s) ∈ I.box := fun y hy ↦
    mem_box_of_centres I (Fin.forall_fin_two.2 ⟨hx 0, ordConnected_Icc.uIcc_subset (hx 1)
      ⟨(I 1).monotone_mid s (Fin.zero_le _), (I 1).monotone_mid s (Fin.le_last _)⟩ hy⟩)
  have hcont : ContinuousOn (fun y ↦ F (![x 0, y], s)) (uIcc a b) :=
    h.smooth.continuousOn.comp
      (Continuous.continuousOn (.prodMk (continuous_pi (Fin.forall_fin_two.2
        ⟨continuous_const, continuous_id⟩)) continuous_const)) hbox
  have hne : ∀ y ∈ uIcc a b, F (![x 0, y], s) ≠ 0 := fun y hy ↦
    h.cut₀ _ (hbox y hy) i (by simpa [hi] using Ioo_subset_Icc_self ((I 0).mid_mem_Ioo i s))
  rw [show x = ![x 0, a] from funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)]
  change 0 < F (![x 0, a], s) ↔ 0 < F (![x 0, b], s)
  constructor <;> intro hpos <;> by_contra hn <;>
    obtain ⟨y, hy, hy0⟩ := intermediate_value_uIcc hcont
      (show (0 : ℝ) ∈ uIcc (F (![x 0, a], s)) (F (![x 0, b], s)) from
        mem_uIcc.2 (by first
          | exact Or.inr ⟨not_lt.1 hn, hpos.le⟩
          | exact Or.inl ⟨not_lt.1 hn, hpos.le⟩)) <;>
    exact hne y hy hy0

variable (h : IsSheetHeight I F) (h' : IsSheetHeight J G)
  (hmid : ∀ i (j : Fin ((q.unop i).len + 1)) s, (J i).mid j s = (I i).mid j s)
  (hpos : ∀ s, ∀ t ∈ Icc ((I 0).mid 0 s) ((I 0).mid (Fin.last _) s), ∀ j,
    0 < levelValues I F (t, s) j ↔ 0 < levelValues J G (t, s) j)

include h h' hmid hpos

/-- Over a cut the two heights have one sign. -/
theorem IsSheetHeight.mul_pos_of_cut {x : Fin 2 → ℝ} {s : TopologicalSimplex l}
    (hx : ∀ i, x i ∈ Icc ((I i).mid 0 s) ((I i).mid (Fin.last _) s))
    {i : Fin ((q.unop 0).len + 1)} (hi : x 0 = (I 0).mid i s) : 0 < F (x, s) * G (x, s) := by
  have hx' : ∀ i, x i ∈ Icc ((J i).mid 0 s) ((J i).mid (Fin.last _) s) := fun i ↦ by
    rw [hmid, hmid]
    exact hx i
  have hF : F (x, s) ≠ 0 := h.cut₀ _ (mem_box_of_centres I hx) i
    (by change x 0 ∈ _; rw [hi]; exact Ioo_subset_Icc_self ((I 0).mid_mem_Ioo i s))
  have hG : G (x, s) ≠ 0 := h'.cut₀ _ (mem_box_of_centres J hx') i
    (by change x 0 ∈ _; rw [hi, ← hmid 0 i s]; exact Ioo_subset_Icc_self ((J 0).mid_mem_Ioo i s))
  have hiff := ((h.pos_iff_levelValues hx hi 0).trans (hpos s (x 0) (hx 0) 0)).trans
    (h'.pos_iff_levelValues hx' (hi.trans (hmid 0 i s).symm) 0).symm
  rcases hF.lt_or_gt with e | e
  · exact mul_pos_of_neg_of_neg e (hG.lt_or_gt.resolve_right fun e' ↦ e.not_gt (hiff.2 e'))
  · exact mul_pos e (hiff.1 e)

/-- On the levels a combination vanishes only with slope along the level. -/
theorem IsSheetHeight.combination_level {t v : ℝ} {s : TopologicalSimplex l}
    (ht : t ∈ Icc ((I 0).mid 0 s) ((I 0).mid (Fin.last _) s)) (hv : v ∈ Icc (0 : ℝ) 1)
    (j : Fin ((q.unop 1).len + 1))
    (h0 : (1 - v) * levelValues I F (t, s) j + v * levelValues J G (t, s) j = 0) :
    (1 - v) * levelSlopes I F (t, s) j + v * levelSlopes J G (t, s) j ≠ 0 := by
  have htI : (t, s) ∈ timeSpan I := mem_timeSpan I ht
  have htJ : (t, s) ∈ timeSpan J := mem_timeSpan J (i := 0) (i' := Fin.last _)
    (by rw [hmid, hmid]; exact ht)
  set f := fun y ↦ levelValues I F (y, s) j
  set g := fun y ↦ levelValues J G (y, s) j
  have hd : HasDerivAt f (levelSlopes I F (t, s) j) t := h.isSlabCurve.hasDerivAt _ htI j
  have hd' : HasDerivAt g (levelSlopes J G (t, s) j) t := h'.isSlabCurve.hasDerivAt _ htJ j
  have hne : f t = 0 ∨ g t = 0 → levelSlopes I F (t, s) j ≠ 0 ∧ levelSlopes J G (t, s) j ≠ 0 ∧
      f t = 0 ∧ g t = 0 ∧ ∀ᶠ y in 𝓝 t, 0 < f y ↔ 0 < g y := by
    intro hz
    have hint : ∀ᶠ y in 𝓝 t, 0 < f y ↔ 0 < g y := by
      refine Filter.mem_of_superset (Icc_mem_nhds (ht.1.lt_of_ne ?_) (ht.2.lt_of_ne ?_))
        fun y hy ↦ hpos s y hy j <;>
      · intro e
        rcases hz with hz | hz
        · first
            | exact h.isOffLevels_centre 0 s j (e ▸ hz)
            | exact h.isOffLevels_centre (Fin.last _) s j (e ▸ hz)
        · first
            | exact h'.isOffLevels_centre 0 s j ((hmid 0 0 s).trans e ▸ hz)
            | exact h'.isOffLevels_centre (Fin.last _) s j
                ((hmid 0 (Fin.last _) s).trans e.symm ▸ hz)
    have hcut : f t = 0 → levelSlopes I F (t, s) j ≠ 0 := h.cut₁ _ (levelPoint_mem I htI j) j.rev
      (Ioo_subset_Icc_self ((I 1).mid_mem_Ioo j.rev s))
    have hcut' : g t = 0 → levelSlopes J G (t, s) j ≠ 0 := h'.cut₁ _ (levelPoint_mem J htJ j) j.rev
      (Ioo_subset_Icc_self ((J 1).mid_mem_Ioo j.rev s))
    obtain ⟨hf, hg⟩ : f t = 0 ∧ g t = 0 := hz.elim
      (fun e ↦ ⟨e, eq_zero_of_eventually_pos_iff hd (hcut e) hd'.continuousAt e hint⟩)
      fun e ↦ ⟨eq_zero_of_eventually_pos_iff hd' (hcut' e) hd.continuousAt e
        (hint.mono fun _ ↦ Iff.symm), e⟩
    exact ⟨hcut hf, hcut' hg, hf, hg, hint⟩
  by_cases hz : f t = 0 ∨ g t = 0
  · obtain ⟨ha, hb, hf, hg, hint⟩ := hne hz
    exact combination_ne_zero (mul_pos_of_eventually_pos_iff hd hd' ha hb hf hg hint) hv
  · obtain ⟨hf, hg⟩ := not_or.1 hz
    refine absurd h0 (combination_ne_zero ?_ hv)
    rcases lt_or_gt_of_ne hf with e | e
    · exact mul_pos_of_neg_of_neg e
        ((lt_or_gt_of_ne hg).resolve_right fun e' ↦ e.not_gt ((hpos s t ht j).2 e'))
    · exact mul_pos e ((hpos s t ht j).1 e)

/-- **Near the centres combinations of two heights are heights.**  For all small radii, at each
parameter and weight, the places within the radius of the rectangle of centres are in both boxes,
the combination has no zero within the radius of a cut of the first time, and its zeros within
the radius of a level move along it. -/
theorem IsSheetHeight.eventually_combined :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ s, ∀ v ∈ Icc (0 : ℝ) 1, ∀ x : Fin 2 → ℝ,
      (∀ i, x i ∈ Icc ((I i).mid 0 s - r) ((I i).mid (Fin.last _) s + r)) →
      (x, s) ∈ I.box ∧ (x, s) ∈ J.box ∧
      (∀ i, x 0 ∈ Icc ((I 0).mid i s - r) ((I 0).mid i s + r) →
        (1 - v) * F (x, s) + v * G (x, s) ≠ 0) ∧
      ∀ j, x 1 ∈ Icc ((I 1).mid j s - r) ((I 1).mid j s + r) →
        (1 - v) * F (x, s) + v * G (x, s) = 0 →
          (1 - v) * timeSlope 0 F (x, s) + v * timeSlope 0 G (x, s) ≠ 0 := by
  let U : Set (((Fin 2 → ℝ) × TopologicalSimplex l) × ℝ) := (I.box ∩ J.box) ×ˢ univ
  have hU : IsOpen U := (I.isOpen_box.inter J.isOpen_box).prod isOpen_univ
  have hJ : ∀ {x : Fin 2 → ℝ} {s : TopologicalSimplex l},
      (∀ i, x i ∈ Icc ((I i).mid 0 s) ((I i).mid (Fin.last _) s)) → (x, s) ∈ J.box :=
    fun hx ↦ mem_box_of_centres J fun i ↦ by
      rw [hmid, hmid]
      exact hx i
  have hcont : ∀ {H : (Fin 2 → ℝ) × TopologicalSimplex l → ℝ}
      {B : Set ((Fin 2 → ℝ) × TopologicalSimplex l)}, I.box ∩ J.box ⊆ B → ContinuousOn H B →
      ContinuousOn (fun w : ((Fin 2 → ℝ) × TopologicalSimplex l) × ℝ ↦ H w.1) U := fun hB hH ↦
    hH.comp continuous_fst.continuousOn fun w hw ↦ hB hw.1
  have hw : ContinuousOn (Prod.snd : ((Fin 2 → ℝ) × TopologicalSimplex l) × ℝ → ℝ) U :=
    continuous_snd.continuousOn
  have hcomb : ∀ {H H' : (Fin 2 → ℝ) × TopologicalSimplex l → ℝ}, ContinuousOn H I.box →
      ContinuousOn H' J.box → ContinuousOn (combinedValue H H') U := fun hH hH' ↦
    ((continuousOn_const.sub hw).mul (hcont inter_subset_left hH)).add
      (hw.mul (hcont inter_subset_right hH'))
  have hval := hcomb h.smooth.continuousOn h'.smooth.continuousOn
  have hslope := hcomb
    ((h.smooth.fibreDeriv I.isOpen_box).continuousOn.clm_apply
      (continuousOn_const (c := Pi.single (0 : Fin 2) (1 : ℝ))))
    ((h'.smooth.fibreDeriv J.isOpen_box).continuousOn.clm_apply
      (continuousOn_const (c := Pi.single (0 : Fin 2) (1 : ℝ))))
  have hmid' : ∀ i (j : Fin ((q.unop i).len + 1)), Continuous fun s ↦ (I i).mid j s :=
    fun i j ↦ (I i).continuous_mid j
  have hmono : ∀ i s, (I i).mid 0 s ≤ (I i).mid (Fin.last _) s :=
    fun i s ↦ (I i).monotone_mid s (Fin.zero_le _)
  have hmem : ∀ i s (j : Fin ((q.unop i).len + 1)),
      (I i).mid j s ∈ Icc ((I i).mid 0 s) ((I i).mid (Fin.last _) s) := fun i s j ↦
    ⟨(I i).monotone_mid s (Fin.zero_le j), (I i).monotone_mid s (Fin.le_last j)⟩
  have hbox := eventually_mem_of_near_span (fun i ↦ hmid' i 0) (fun i ↦ hmid' i (Fin.last _))
    hmono hU fun s v _ x hx ↦ ⟨⟨mem_box_of_centres I hx, hJ hx⟩, mem_univ v⟩
  have hcuts := fun i ↦ eventually_mem_of_near_span
    (lo := ![fun s ↦ (I 0).mid i s, fun s ↦ (I 1).mid 0 s])
    (hi := ![fun s ↦ (I 0).mid i s, fun s ↦ (I 1).mid (Fin.last _) s])
    (Fin.forall_fin_two.2 ⟨hmid' 0 i, hmid' 1 0⟩)
    (Fin.forall_fin_two.2 ⟨hmid' 0 i, hmid' 1 (Fin.last _)⟩)
    (Fin.forall_fin_two.2 ⟨fun _ ↦ le_rfl, hmono 1⟩)
    (hval.isOpen_inter_preimage hU (isOpen_compl_singleton (x := (0 : ℝ))))
    fun s v hv x hx ↦ by
      have hi : x 0 = (I 0).mid i s := le_antisymm (hx 0).2 (hx 0).1
      have hx' : ∀ i, x i ∈ Icc ((I i).mid 0 s) ((I i).mid (Fin.last _) s) :=
        Fin.forall_fin_two.2 ⟨hi ▸ hmem 0 s i, hx 1⟩
      exact ⟨⟨⟨mem_box_of_centres I hx', hJ hx'⟩, mem_univ v⟩,
        combination_ne_zero (h.mul_pos_of_cut h' hmid hpos hx' hi) hv⟩
  have hlevels := fun j ↦ eventually_mem_of_near_span
    (lo := ![fun s ↦ (I 0).mid 0 s, fun s ↦ (I 1).mid j s])
    (hi := ![fun s ↦ (I 0).mid (Fin.last _) s, fun s ↦ (I 1).mid j s])
    (Fin.forall_fin_two.2 ⟨hmid' 0 0, hmid' 1 j⟩)
    (Fin.forall_fin_two.2 ⟨hmid' 0 (Fin.last _), hmid' 1 j⟩)
    (Fin.forall_fin_two.2 ⟨hmono 0, fun _ ↦ le_rfl⟩)
    ((hval.prodMk hslope).isOpen_inter_preimage hU
      (isOpen_compl_singleton (x := ((0 : ℝ), (0 : ℝ)))))
    fun s v hv x hx ↦ by
      have hj : x 1 = (I 1).mid j s := le_antisymm (hx 1).2 (hx 1).1
      have hx' : ∀ i, x i ∈ Icc ((I i).mid 0 s) ((I i).mid (Fin.last _) s) :=
        Fin.forall_fin_two.2 ⟨hx 0, hj ▸ hmem 1 s j⟩
      refine ⟨⟨⟨mem_box_of_centres I hx', hJ hx'⟩, mem_univ v⟩, fun e ↦ ?_⟩
      obtain ⟨e₀, e₁⟩ := Prod.mk.inj (e : (_, _) = ((0 : ℝ), (0 : ℝ)))
      have hpI : levelPoint I (x 0, s) j.rev = (x, s) :=
        Prod.ext (funext (Fin.forall_fin_two.2 ⟨rfl, by simp [levelPoint, hj]⟩)) rfl
      have hpJ : levelPoint J (x 0, s) j.rev = (x, s) :=
        Prod.ext (funext (Fin.forall_fin_two.2 ⟨rfl, by simp [levelPoint, hj, hmid]⟩)) rfl
      refine h.combination_level h' hmid hpos (hx 0) hv j.rev ?_ ?_
      · simpa [levelValues, hpI, hpJ, combinedValue] using e₀
      · simpa [levelSlopes, hpI, hpJ, combinedValue, timeSlope] using e₁
  filter_upwards [hbox, eventually_all.2 hcuts, eventually_all.2 hlevels] with
    r hb hc hl s v hv x hx
  refine ⟨(hb s v hv x hx).1.1, (hb s v hv x hx).1.2, fun i hi ↦
    (hc i s v hv x (Fin.forall_fin_two.2 ⟨hi, hx 1⟩)).2, fun j hj h0 h1 ↦ ?_⟩
  exact (hl j s v hv x (Fin.forall_fin_two.2 ⟨hx 0, hj⟩)).2 (Prod.ext h0 h1)

end CobordismProgram.Walls.Planar

end
