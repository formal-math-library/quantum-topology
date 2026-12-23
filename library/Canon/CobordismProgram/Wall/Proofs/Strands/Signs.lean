import Canon.CobordismProgram.Wall.Proofs.Strands.Setting
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.Occupancy
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Each strand crosses the wall at most once

Along a sheet of a family of strands the first coordinate is positive from the first time where it
is not negative.  So a strand is below the wall exactly at the levels before its class, and if it
crosses it does so at one time, in a gap between the intervals, continuous in the parameter.

## Main definitions

* `CobordismProgram.Strands.sheetClass σ f`: the number of levels at which a sheet is negative.
* `CobordismProgram.Strands.crossTime σ f s`: the time at which a sheet crosses the wall.

## Main results

* `CobordismProgram.Strands.IsStrandFamily.pos_of_nonneg`: the first coordinate changes sign once.
* `CobordismProgram.Strands.IsStrandFamily.height_neg_iff`: signs over the intervals.
* `CobordismProgram.Strands.IsStrandFamily.continuous_crossTime`.
-/

open CategoryTheory Set Filter Topology Canon Canon.Bordism

noncomputable section

namespace CobordismProgram.Strands

variable {m : ℕ} {k : Fin 1 → ℕ} {a : SimplexCategory}
  (σ : StructuredFamily (fieldStructure (frameType 1 1)) m k a)

/-- A sheet of a family with frames. -/
abbrev IsSheetOf (f : C(span σ.family.intervals, ℕ → ℝ)) : Prop :=
  IsSheet σ.family.intervals σ.family.total f

/-- The first coordinate of a sheet. -/
abbrev height (f : C(span σ.family.intervals, ℕ → ℝ)) (t : ℝ)
    (s : TopologicalSimplex a.len) : ℝ :=
  onPlane f (t, s) 0

variable {σ} {f : C(span σ.family.intervals, ℕ → ℝ)}

/-- The first coordinate is continuous on the span. -/
theorem continuousOn_height :
    ContinuousOn (fun q : ℝ × TopologicalSimplex a.len ↦ height σ f q.1 q.2)
      (span σ.family.intervals) :=
  (continuous_apply 0).comp_continuousOn (continuousOn_onPlane f)

/-- Where two times lie in the box so does the segment between them. -/
theorem segment_mem_span {I : IntervalGrid k a.len} {s : TopologicalSimplex a.len} {t t' u : ℝ}
    (ht : (t, s) ∈ span I) (ht' : (t', s) ∈ span I) (hu : u ∈ Icc t t') : (u, s) ∈ span I :=
  ⟨ht.1.trans_le hu.1, hu.2.trans_lt ht'.2⟩

namespace IsStrandFamily

variable (hσ : IsStrandFamily σ) (hf : IsSheetOf σ f) {s : TopologicalSimplex a.len}

include hσ hf

/-- On the wall the first coordinate increases. -/
theorem velocity_pos {t : ℝ} (ht : (t, s) ∈ span σ.family.intervals) (h0 : height σ f t s = 0) :
    0 < velocity (onPlane f) (t, s) 0 := by
  have hp := hf.sheetPoint_mem ht
  have hv := value_eq_smul_velocity σ (isMoving_of_increasing hσ.increasing) hf ht
  have h1 : 0 < (frameVec σ ⟨sheetPoint (onPlane f) (t, s), hp⟩).1 0 :=
    hσ.inward ⟨sheetPoint (onPlane f) (t, s), hp⟩ h0
  rw [hv] at h1
  exact pos_of_mul_pos_right h1 (hσ.increasing _).le

/-- Just after a zero the first coordinate is positive, just before negative. -/
theorem eventually_sign {t : ℝ} (ht : (t, s) ∈ span σ.family.intervals)
    (h0 : height σ f t s = 0) :
    ∀ᶠ u in 𝓝[≠] t, (t < u → 0 < height σ f u s) ∧ (u < t → height σ f u s < 0) := by
  have hd := hf.hasDerivAt σ.family.isBordismFamily_total
    (isMoving_of_increasing hσ.increasing) ht 0
  filter_upwards [(hasDerivAt_iff_tendsto_slope.1 hd).eventually
    (eventually_gt_nhds (hσ.velocity_pos hf ht h0))] with u hu
  rw [slope_def_field] at hu
  change 0 < (height σ f u s - height σ f t s) / (u - t) at hu
  rw [h0, sub_zero] at hu
  exact ⟨fun h ↦ (div_pos_iff_of_pos_right (sub_pos.2 h)).1 hu,
    fun h ↦ ((div_pos_iff.1 hu).resolve_left fun h' ↦ (sub_pos.1 h'.2).not_gt h).1⟩

/-- **The first coordinate changes sign at most once**: from a time where it is not negative it
is positive. -/
theorem pos_of_nonneg {t t' : ℝ} (ht : (t, s) ∈ span σ.family.intervals)
    (ht' : (t', s) ∈ span σ.family.intervals) (hlt : t < t') (h : 0 ≤ height σ f t s) :
    0 < height σ f t' s := by
  by_contra hne
  -- a time after `t` where it is positive
  obtain ⟨t₁, ht₁, h₁⟩ : ∃ t₁ ∈ Ico t t', 0 < height σ f t₁ s := by
    rcases h.lt_or_eq with h | h
    · exact ⟨t, ⟨le_rfl, hlt⟩, h⟩
    · have h' := (hσ.eventually_sign hf ht h.symm).filter_mono
        (nhdsWithin_mono t (show Ioi t ⊆ {t}ᶜ from fun u hu ↦ ne_of_gt hu))
      obtain ⟨u, hu, hu'⟩ := (h'.and (Ioo_mem_nhdsGT hlt)).exists
      exact ⟨u, ⟨hu'.1.le, hu'.2⟩, hu.1 hu'.1⟩
  -- the first time after it where it is not positive
  have hspan : ∀ u ∈ Icc t₁ t', (u, s) ∈ span σ.family.intervals := fun u hu ↦
    segment_mem_span ht ht' ⟨ht₁.1.trans hu.1, hu.2⟩
  have hcont : ContinuousOn (fun u ↦ height σ f u s) (Icc t₁ t') :=
    continuousOn_height.comp (Continuous.prodMk_left s).continuousOn hspan
  set A := Icc t₁ t' ∩ (fun u ↦ height σ f u s) ⁻¹' Iic 0
  have hAc : IsClosed A := hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hAne : A.Nonempty := ⟨t', ⟨ht₁.2.le, le_rfl⟩, not_lt.1 hne⟩
  have hbdd : BddBelow A := ⟨t₁, fun u hu ↦ hu.1.1⟩
  obtain ⟨⟨hu₁, hu₂⟩, hu₀⟩ := hAc.csInf_mem hAne hbdd
  set u := sInf A
  have hlt₁ : t₁ < u := lt_of_le_of_ne hu₁ fun e ↦ (not_le.2 h₁) (e.symm ▸ hu₀ : _)
  have hbefore : ∀ v ∈ Ico t₁ u, 0 < height σ f v s := fun v hv ↦
    not_le.1 fun hv' ↦ not_le.2 hv.2 (csInf_le hbdd ⟨⟨hv.1, hv.2.le.trans hu₂⟩, hv'⟩)
  have hz : height σ f u s = 0 := by
    refine le_antisymm hu₀ ?_
    have hmem : u ∈ closure (Ico t₁ u) := by
      rw [closure_Ico hlt₁.ne]
      exact ⟨hlt₁.le, le_rfl⟩
    exact ((hcont.continuousWithinAt ⟨hu₁, hu₂⟩).mono
      fun v hv ↦ ⟨hv.1, hv.2.le.trans hu₂⟩).mem_closure hmem
      (t := Ici 0) (fun v hv ↦ (hbefore v hv).le) |> isClosed_Ici.closure_subset
  have h' := (hσ.eventually_sign hf (hspan u ⟨hu₁, hu₂⟩) hz).filter_mono
    (nhdsWithin_mono u (show Iio u ⊆ {u}ᶜ from fun v hv ↦ ne_of_lt hv))
  obtain ⟨v, hv, hv'⟩ := (h'.and (Ioo_mem_nhdsLT hlt₁)).exists
  exact lt_asymm (hbefore v ⟨hv'.1.le, hv'.2⟩) (hv.2 hv'.2)

/-- Over an interval the first coordinate does not vanish. -/
theorem height_ne_zero (y : Fin (k 0 + 1)) {t : ℝ} (ht : (t, s) ∈ span σ.family.intervals)
    (hy : t ∈ Icc ((σ.family.intervals 0).lo y s) ((σ.family.intervals 0).hi y s)) :
    height σ f t s ≠ 0 :=
  hσ.offCuts y ⟨_, hf.sheetPoint_mem ht⟩ hy

end IsStrandFamily

/-- The centre of an interval is in the span. -/
theorem mid_mem_span (I : IntervalGrid k a.len) (j : Fin (k 0 + 1))
    (s : TopologicalSimplex a.len) : ((I 0).mid j s, s) ∈ span I :=
  ⟨((I 0).monotone_lo s (Fin.zero_le j)).trans_lt ((I 0).mid_mem_Ioo j s).1,
    ((I 0).mid_mem_Ioo j s).2.trans_le ((I 0).monotone_hi s (Fin.le_last j))⟩

variable (σ) (f) in
/-- The number of levels at which a sheet is negative, read at the first vertex. -/
def sheetClass : Fin (k 0 + 2) :=
  ⟨(Finset.univ.filter fun j ↦
      height σ f ((σ.family.intervals 0).mid j (stdSimplex.vertex 0))
        (stdSimplex.vertex 0) < 0).card,
    Nat.lt_succ_of_le ((Finset.card_le_univ _).trans_eq (Fintype.card_fin _))⟩

namespace IsStrandFamily

variable (hσ : IsStrandFamily σ) (hf : IsSheetOf σ f) {s : TopologicalSimplex a.len}

include hσ hf

/-- The sign at the centre of an interval does not depend on the parameter. -/
theorem height_mid_neg_iff (j : Fin (k 0 + 1)) (s' : TopologicalSimplex a.len) :
    height σ f ((σ.family.intervals 0).mid j s) s < 0 ↔
      height σ f ((σ.family.intervals 0).mid j s') s' < 0 := by
  have : PreconnectedSpace (TopologicalSimplex a.len) :=
    Subtype.preconnectedSpace (convex_stdSimplex ℝ _).isPreconnected
  set g := fun u : TopologicalSimplex a.len ↦ height σ f ((σ.family.intervals 0).mid j u) u
  have hg : Continuous g := continuousOn_height.comp_continuous
    (((σ.family.intervals 0).continuous_mid j).prodMk continuous_id) fun u ↦ mid_mem_span _ j u
  have key : ∀ u v, g u < 0 → g v < 0 := fun u v hu ↦ by
    by_contra hv
    obtain ⟨w, hw⟩ := mem_range_of_exists_le_of_exists_ge hg (c := (0 : ℝ)) ⟨u, hu.le⟩
      ⟨v, not_lt.1 hv⟩
    exact hσ.height_ne_zero hf j (mid_mem_span _ j w)
      (Ioo_subset_Icc_self ((σ.family.intervals 0).mid_mem_Ioo j w)) hw
  exact ⟨key s s', key s' s⟩

/-- A sheet is negative at exactly the levels below its class. -/
theorem height_mid_neg_iff_lt (j : Fin (k 0 + 1)) :
    height σ f ((σ.family.intervals 0).mid j s) s < 0 ↔ j.val < (sheetClass σ f).val := by
  rw [hσ.height_mid_neg_iff hf j (stdSimplex.vertex 0)]
  set s₀ : TopologicalSimplex a.len := stdSimplex.vertex 0
  set S := Finset.univ.filter fun i ↦ height σ f ((σ.family.intervals 0).mid i s₀) s₀ < 0
  have hdown : ∀ i i', i ≤ i' → i' ∈ S → i ∈ S := fun i i' hi hi' ↦ by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi' ⊢
    rcases ((σ.family.intervals 0).monotone_mid s₀ hi).lt_or_eq with h | h
    · exact not_le.1 fun h0 ↦ lt_asymm hi'
        (hσ.pos_of_nonneg hf (mid_mem_span _ i s₀) (mid_mem_span _ i' s₀) h h0)
    · exact (congrArg (height σ f · s₀ < 0) h).mpr hi'
  change _ ↔ j.val < S.card
  constructor
  · intro h
    have : (Finset.Iic j).card ≤ S.card := Finset.card_le_card fun i hi ↦
      hdown i j (Finset.mem_Iic.1 hi) (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
    rw [Fin.card_Iic] at this
    omega
  · intro h
    by_contra h'
    have : S.card ≤ (Finset.Iio j).card := Finset.card_le_card fun i hi ↦ Finset.mem_Iio.2
      (not_le.1 fun hji ↦ h' (Finset.mem_filter.1 (hdown j i hji hi)).2)
    rw [Fin.card_Iio] at this
    omega

/-- **Signs over the intervals**: a sheet is negative over exactly the intervals below its
class. -/
theorem height_neg_iff (y : Fin (k 0 + 1)) {t : ℝ} (ht : (t, s) ∈ span σ.family.intervals)
    (hy : t ∈ Icc ((σ.family.intervals 0).lo y s) ((σ.family.intervals 0).hi y s)) :
    height σ f t s < 0 ↔ y.val < (sheetClass σ f).val := by
  rw [← hσ.height_mid_neg_iff_lt hf (s := s)]
  set c := (σ.family.intervals 0).mid y s
  have hc : (c, s) ∈ span σ.family.intervals := mid_mem_span _ y s
  have hcy := Ioo_subset_Icc_self ((σ.family.intervals 0).mid_mem_Ioo y s)
  have hJ : ∀ u ∈ uIcc t c, (u, s) ∈ span σ.family.intervals ∧
      u ∈ Icc ((σ.family.intervals 0).lo y s) ((σ.family.intervals 0).hi y s) := fun u hu ↦
    ⟨⟨(lt_min ht.1 hc.1).trans_le hu.1, hu.2.trans_lt (max_lt ht.2 hc.2)⟩,
      (le_min hy.1 hcy.1).trans hu.1, hu.2.trans (max_le hy.2 hcy.2)⟩
  have hcont : ContinuousOn (fun u ↦ height σ f u s) (uIcc t c) :=
    continuousOn_height.comp (Continuous.prodMk_left s).continuousOn fun u hu ↦ (hJ u hu).1
  by_contra hne
  have h0 : (0 : ℝ) ∈ uIcc (height σ f t s) (height σ f c s) := by
    rw [mem_uIcc]
    rcases lt_or_ge (height σ f t s) 0 with h | h
    · exact Or.inl ⟨h.le, not_lt.1 fun h' ↦ hne (iff_of_true h h')⟩
    · exact Or.inr ⟨(not_not.1 fun h' : ¬ height σ f c s < 0 ↦
        hne (iff_of_false (not_lt.2 h) h')).le, h⟩
  obtain ⟨u, hu, hu0⟩ := intermediate_value_uIcc hcont h0
  exact hσ.height_ne_zero hf y (hJ u hu).1 (hJ u hu).2 hu0

end IsStrandFamily

/-! ### The crossing time -/

variable (σ f) in
open scoped Classical in
/-- The time at which a sheet crosses the wall, if it does. -/
def crossTime (s : TopologicalSimplex a.len) : ℝ :=
  if h : ∃ t, (t, s) ∈ span σ.family.intervals ∧ height σ f t s = 0 then h.choose else 0

namespace IsStrandFamily

variable (hσ : IsStrandFamily σ) (hf : IsSheetOf σ f)
  (h₁ : 0 < (sheetClass σ f).val) (h₂ : (sheetClass σ f).val < k 0 + 1)

include hσ hf h₁ h₂

/-- A sheet with an inner class crosses. -/
theorem crossTime_spec (s : TopologicalSimplex a.len) :
    (crossTime σ f s, s) ∈ span σ.family.intervals ∧ height σ f (crossTime σ f s) s = 0 := by
  classical
  have h : ∃ t, (t, s) ∈ span σ.family.intervals ∧ height σ f t s = 0 := by
    let i : Fin (k 0 + 1) := ⟨(sheetClass σ f).val - 1, by omega⟩
    let j : Fin (k 0 + 1) := ⟨(sheetClass σ f).val, h₂⟩
    have hi : height σ f ((σ.family.intervals 0).mid i s) s < 0 :=
      (hσ.height_mid_neg_iff_lt hf i).2 (by change (sheetClass σ f).val - 1 < _; omega)
    have hj : ¬ height σ f ((σ.family.intervals 0).mid j s) s < 0 := fun h ↦
      lt_irrefl _ ((hσ.height_mid_neg_iff_lt hf j).1 h)
    have hspan : ∀ u ∈ Icc ((σ.family.intervals 0).mid i s) ((σ.family.intervals 0).mid j s),
        (u, s) ∈ span σ.family.intervals := fun u hu ↦
      segment_mem_span (mid_mem_span _ i s) (mid_mem_span _ j s) hu
    obtain ⟨u, hu, hu0⟩ := intermediate_value_Icc
      ((σ.family.intervals 0).monotone_mid s (show i ≤ j from Nat.sub_le _ _))
      (continuousOn_height.comp (Continuous.prodMk_left s).continuousOn hspan)
      ⟨hi.le, not_lt.1 hj⟩
    exact ⟨u, hspan u hu, hu0⟩
  rw [crossTime, dif_pos h]
  exact h.choose_spec

/-- Before its crossing a sheet is negative, after it positive. -/
theorem height_neg_iff_lt_crossTime {t : ℝ} {s : TopologicalSimplex a.len}
    (ht : (t, s) ∈ span σ.family.intervals) :
    (height σ f t s < 0 ↔ t < crossTime σ f s) ∧
      (0 < height σ f t s ↔ crossTime σ f s < t) := by
  obtain ⟨hτ, h0⟩ := hσ.crossTime_spec hf h₁ h₂ s
  rcases lt_trichotomy t (crossTime σ f s) with h | h | h
  · have hneg : height σ f t s < 0 := not_le.1 fun h' ↦
      (hσ.pos_of_nonneg hf ht hτ h h').ne' h0
    exact ⟨iff_of_true hneg h, iff_of_false hneg.not_gt h.not_gt⟩
  · subst h
    exact ⟨iff_of_false h0.not_lt (lt_irrefl _), iff_of_false h0.symm.not_lt (lt_irrefl _)⟩
  · have hpos : 0 < height σ f t s := hσ.pos_of_nonneg hf hτ ht h h0.ge
    exact ⟨iff_of_false hpos.not_gt h.not_gt, iff_of_true hpos h⟩

/-- The crossing lies above the intervals below the class and below the others. -/
theorem crossTime_gap (y : Fin (k 0 + 1)) (s : TopologicalSimplex a.len) :
    (y.val < (sheetClass σ f).val → (σ.family.intervals 0).hi y s < crossTime σ f s) ∧
      ((sheetClass σ f).val ≤ y.val → crossTime σ f s < (σ.family.intervals 0).lo y s) := by
  obtain ⟨hτ, h0⟩ := hσ.crossTime_spec hf h₁ h₂ s
  have hsign := hσ.height_neg_iff_lt_crossTime hf h₁ h₂ (mid_mem_span σ.family.intervals y s)
  have hnot : crossTime σ f s ∉
      Icc ((σ.family.intervals 0).lo y s) ((σ.family.intervals 0).hi y s) := fun h ↦
    hσ.height_ne_zero hf y hτ h h0
  have hm := (σ.family.intervals 0).mid_mem_Ioo y s
  constructor <;> intro hy
  · have hlt := hsign.1.1 ((hσ.height_mid_neg_iff_lt hf y).2 hy)
    exact not_le.1 fun h ↦ hnot ⟨(hm.1.trans hlt).le, h⟩
  · have hge : crossTime σ f s ≤ (σ.family.intervals 0).mid y s := not_lt.1 fun h ↦
      absurd ((hσ.height_mid_neg_iff_lt hf y).1 (hsign.1.2 h)) (not_lt.2 hy)
    exact not_le.1 fun h ↦ hnot ⟨h, (hge.trans_lt hm.2).le⟩

/-- **The crossing time is continuous.** -/
theorem continuous_crossTime : Continuous (crossTime σ f) := by
  refine continuous_iff_continuousAt.2 fun s ↦ Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  obtain ⟨hτ, h0⟩ := hσ.crossTime_spec hf h₁ h₂ s
  set τ := crossTime σ f s
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1
    ((isOpen_span σ.family.intervals).preimage (Continuous.prodMk_left s)) τ hτ
  set η := min (ε / 2) (δ / 2)
  have hη : 0 < η := lt_min (by linarith) (by linarith)
  have hηδ : η < δ := (min_le_right _ _).trans_lt (by linarith)
  have hηε : η < ε := (min_le_left _ _).trans_lt (by linarith)
  have hl : ((τ - η, s) : ℝ × _) ∈ span σ.family.intervals :=
    hball (by simp [abs_of_pos hη, hηδ])
  have hr : ((τ + η, s) : ℝ × _) ∈ span σ.family.intervals :=
    hball (by simp [abs_of_pos hη, hηδ])
  have hat : ∀ t : ℝ, ((t, s) : ℝ × _) ∈ span σ.family.intervals →
      ContinuousAt (fun u ↦ height σ f t u) s ∧
        ∀ᶠ u in 𝓝 s, ((t, u) : ℝ × _) ∈ span σ.family.intervals := fun t ht ↦
    ⟨ContinuousAt.comp (g := fun q : ℝ × TopologicalSimplex a.len ↦ height σ f q.1 q.2)
        (f := fun u ↦ (t, u)) (x := s)
        (continuousOn_height.continuousAt ((isOpen_span _).mem_nhds ht))
        (Continuous.prodMk_right t).continuousAt,
      (Continuous.prodMk_right t).continuousAt.eventually_mem ((isOpen_span _).mem_nhds ht)⟩
  have hneg := (hσ.height_neg_iff_lt_crossTime hf h₁ h₂ hl).1.2 (by linarith)
  have hpos := (hσ.height_neg_iff_lt_crossTime hf h₁ h₂ hr).2.2 (by linarith)
  filter_upwards [(hat _ hl).1.eventually (eventually_lt_nhds hneg), (hat _ hl).2,
    (hat _ hr).1.eventually (eventually_gt_nhds hpos), (hat _ hr).2] with u hul hul' hur hur'
  have e₁ := (hσ.height_neg_iff_lt_crossTime hf h₁ h₂ hul').1.1 hul
  have e₂ := (hσ.height_neg_iff_lt_crossTime hf h₁ h₂ hur').2.1 hur
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end IsStrandFamily

end CobordismProgram.Strands
