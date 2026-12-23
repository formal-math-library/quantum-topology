import Canon.CobordismProgram.Wall.Proofs.Collar.SparseImage
import Canon.CobordismProgram.Wall.Proofs.Collar.WallSlice
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Generic positions which keep a collar

Perturbations blended with the collar of width `a` move the collar as they move the wall.  So away
from the collar they move a submanifold freely, and on it thinness is read off the wall, in which
each of the times in turn takes the place of the first position: if a point of the collar off the
wall is critical, its wall point is critical for the times without the last, and a critical point
on the wall is critical there with all times from its direction on.  So generic cones of blended
perturbations make a collared submanifold thin.

## Main results

* `CobordismProgram.Collar.exists_dense_isThinImage_collar`.
-/

open Set Function Filter Module CobordismLow MeasureTheory
open scoped ContDiff Topology

noncomputable section

namespace CobordismProgram.Collar

variable {M n K L : ℕ}

/-- The weight of the collar, made less than one within `b` of the wall. -/
def bandWeight (a b y : ℝ) : ℝ := collarCutoff a y * Real.smoothTransition (y ^ 2 / b ^ 2)

/-- Perturbations of the wall read without one of the times. -/
def slicePerturbation (j : Fin (n + 1))
    (ev : (Fin K → ℝ) →ₗ[ℝ] ChartSpace M n → ChartSpace M n) :
    (Fin K → ℝ) →ₗ[ℝ]
      ((Fin (M + 1) → ℝ) × (Fin n → ℝ)) → (Fin (M + 1) → ℝ) × (Fin n → ℝ) where
  toFun p z := dropTime j (ev p (insertTime j z))
  map_add' p q := funext fun z ↦ by simp
  map_smul' c p := funext fun z ↦ by simp

/-- The weight within the band is never one. -/
theorem bandWeight_ne_one {a b : ℝ} (ha : 0 < a) (hab : a < b) (y : ℝ) :
    bandWeight a b y ≠ 1 := by
  refine ne_of_lt ?_
  rcases le_or_gt |y| a with h | h
  · rw [bandWeight, collarCutoff_of_abs_le h, one_mul]
    refine Real.smoothTransition.lt_one_of_lt_one ((div_lt_one (pow_pos (ha.trans hab) 2)).2 ?_)
    nlinarith [sq_abs y, abs_nonneg y]
  · exact (mul_le_of_le_one_right (Real.smoothTransition.nonneg _)
      (Real.smoothTransition.le_one _)).trans_lt (collarCutoff_lt_one ha h)

/-- The weight within the band is smooth. -/
theorem contDiff_bandWeight (a b : ℝ) : ContDiff ℝ ∞ (bandWeight a b) :=
  (contDiff_collarCutoff a).mul
    (Real.smoothTransition.contDiff.comp ((contDiff_id.pow 2).div_const _))

/-- The weight within the band vanishes to first order on the wall. -/
theorem bandWeight_zero (a b : ℝ) : bandWeight a b 0 = 0 ∧ deriv (bandWeight a b) 0 = 0 := by
  have h0 : bandWeight a b 0 = 0 := by simp [bandWeight]
  refine ⟨h0, IsLocalMin.deriv_eq_zero (Eventually.of_forall fun y ↦ ?_)⟩
  rw [h0]
  exact mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

/-- Outside the band the weight is that of the collar. -/
theorem bandWeight_of_lt {a b y : ℝ} (hb : 0 < b) (h : b < |y|) :
    bandWeight a b y = collarCutoff a y := by
  rw [bandWeight, Real.smoothTransition.one_of_one_le ((one_le_div (pow_pos hb 2)).2
    (by nlinarith [sq_abs y, abs_nonneg y])), mul_one]

/-- A blend on the collar is the perturbation at the collar point with its first position
cleared, with the derivative of that. -/
theorem hasFDerivAt_collarBlend_of_abs_le {a : ℝ} {g : ChartSpace M n → ChartSpace M n}
    (hg : Differentiable ℝ g) {x : ChartSpace M n} (hx : |x.1 0| ≤ a) :
    collarBlend a g x = killFirst (g (collarPoint x)) ∧
      HasFDerivAt (collarBlend a g)
        (killFirst.comp ((fderiv ℝ g (collarPoint x)).comp (collarPointDeriv x))) x := by
  have h1 := collarCutoff_of_abs_le hx
  refine ⟨collarBlend_of_abs_le g hx, ?_⟩
  rw [collarBlend_eq_shearBlend]
  refine (hasFDerivAt_shearBlend
    ((contDiff_collarCutoff a).differentiable (by simp) _).hasDerivAt (hg x).hasFDerivAt
    (hg (collarPoint x)).hasFDerivAt).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v ↦ ?_
  simp [h1, deriv_collarCutoff_of_abs_le hx]

/-- Lowering a number by the squares pulls sets with empty interior back to such sets. -/
theorem interior_setOf_sub_sq_mem {T : Set ℝ} (hT : interior T = ∅) (y : ℝ) :
    interior {s : ℝ | y - s ^ 2 ∈ T} = ∅ := by
  refine eq_empty_of_forall_notMem fun z hz ↦ ?_
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hz)
  rw [Real.ball_eq_Ioo] at hball
  obtain ⟨c, c', hc, hc', hne⟩ : ∃ c c', c ∈ Ioo (z - ε) (z + ε) ∧ c' ∈ Ioo (z - ε) (z + ε) ∧
      y - c ^ 2 ≠ y - c' ^ 2 := by
    have hin : ∀ t, |t| < ε → z + t ∈ Ioo (z - ε) (z + ε) := fun t ht ↦
      ⟨by linarith [(abs_lt.1 ht).1], by linarith [(abs_lt.1 ht).2]⟩
    by_cases hz0 : z = 0
    · exact ⟨z + 0, z + ε / 2, hin 0 (by simpa using hε),
        hin _ (by rw [abs_of_pos (half_pos hε)]; linarith),
        by rw [hz0]; intro he; nlinarith [pow_pos hε 2]⟩
    · refine ⟨z + ε / 2, z + -(ε / 2), hin _ (by rw [abs_of_pos (half_pos hε)]; linarith),
        hin _ (by rw [abs_neg, abs_of_pos (half_pos hε)]; linarith), fun he ↦ ?_⟩
      exact mul_ne_zero hz0 hε.ne' (by linarith)
  have hcov : uIcc (y - c ^ 2) (y - c' ^ 2) ⊆ T := fun t ht ↦ by
    obtain ⟨s, hs, rfl⟩ := intermediate_value_uIcc (f := fun s ↦ y - s ^ 2) (by fun_prop) ht
    exact hball (ordConnected_Ioo.uIcc_subset hc hc' hs)
  have := interior_mono hcov
  rw [hT, uIcc, interior_Icc, subset_empty_iff, Ioo_eq_empty_iff] at this
  exact this (min_lt_max.2 hne)

/-- Countably many closed sets with empty interior cover no open set. -/
theorem interior_iUnion_eq_empty {ι : Type*} [Countable ι] {S : ι → Set ℝ}
    (hS : ∀ i, IsClosed (S i)) (h : ∀ i, interior (S i) = ∅) : interior (⋃ i, S i) = ∅ := by
  rw [interior_eq_empty_iff_dense_compl, compl_iUnion]
  exact dense_iInter_of_isOpen (fun i ↦ (hS i).isOpen_compl)
    fun i ↦ interior_eq_empty_iff_dense_compl.1 (h i)

/-- A submanifold of a finite-dimensional space is a countable union of compact sets. -/
theorem isSigmaCompact_of_isSubmanifold {d : ℕ} {X : Set (ChartSpace M n)}
    (hX : Canon.IsSubmanifold d X) : IsSigmaCompact X := by
  choose c hc using hX
  obtain ⟨u, hu, hcover⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun x : X ↦ (c x.1 x.2).source) fun x ↦ (c x.1 x.2).isOpen_source
  have : Countable u := hu.to_subtype
  have hX' : X = ⋃ i : u, (c i.1.1 i.1.2).param '' (c i.1.1 i.1.2).domain := by
    refine Subset.antisymm (fun x hx ↦ ?_) (iUnion_subset fun i ↦ ?_)
    · obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1
        (hcover ▸ mem_iUnion.2 ⟨⟨x, hx⟩, hc x hx⟩ : x ∈ ⋃ i ∈ u, (c i.1 i.2).source)
      exact mem_iUnion.2 ⟨⟨i, hi⟩, _, (c i.1 i.2).coord_mem x hxi,
        (c i.1 i.2).param_coord x ⟨hx, hxi⟩⟩
    · rintro _ ⟨v, hv, rfl⟩
      exact ((c i.1.1 i.1.2).param_mem v hv).1
  rw [hX']
  refine isSigmaCompact_iUnion _ fun i ↦ IsSigmaCompact.image_of_continuousOn ?_
    (c i.1.1 i.1.2).contDiffOn_param.continuousOn
  have := (c i.1.1 i.1.2).isOpen_domain.locallyCompactSpace
  exact isSigmaCompact_iff_sigmaCompactSpace.2 inferInstance

/-- On the collar the blend moves a point as its collar point is moved, keeping the first
position and the difference of the last times. -/
theorem add_collarBlend_of_abs_le {a : ℝ} {g : ChartSpace M n → ChartSpace M n}
    (hg : Differentiable ℝ g) {x : ChartSpace M n} (hx : |x.1 0| ≤ a) :
    (x + collarBlend a g x).1 0 = x.1 0 ∧
      (∀ k, k ≠ 0 → (x + collarBlend a g x).1 k = (collarPoint x + g (collarPoint x)).1 k) ∧
      (∀ i, i ≠ Fin.last n →
        (x + collarBlend a g x).2 i = (collarPoint x + g (collarPoint x)).2 i) ∧
      (x + collarBlend a g x).2 (Fin.last n) =
        (collarPoint x + g (collarPoint x)).2 (Fin.last n) + x.1 0 ^ 2 := by
  rw [(hasFDerivAt_collarBlend_of_abs_le hg hx).1, killFirst_eq]
  refine ⟨?_, fun k hk ↦ ?_, fun i hi ↦ ?_, ?_⟩
  · simp
  · simp [collarPoint, hk]
  · simp [collarPoint, hi]
  · simp [collarPoint]
    ring

/-- A point of the collar read without one time is a point of that reading of the wall. -/
theorem dropTime_collarPoint_mem {a : ℝ} {U X : Set (ChartSpace M n)} (h : IsCollared a U X)
    (g : ChartSpace M n → ChartSpace M n) (j : Fin (n + 1)) {x : ChartSpace M n} (hx : x ∈ X ∩ U)
    (hxa : |x.1 0| ≤ a) :
    dropTime j (collarPoint x) ∈ insertTime j ⁻¹' (X ∩ U) ∧
      dropTime j (collarPoint x) +
          dropTime j (g (insertTime j (dropTime j (collarPoint x)))) =
        dropTime j (collarPoint x + g (collarPoint x)) := by
  have hk : insertTime j (dropTime j (collarPoint x)) = collarPoint x := by
    rw [insertTime_dropTime, killFirst_eq_sub]
    simp [firstPos_apply, collarPoint_fst_zero]
  refine ⟨?_, by rw [hk, map_add]⟩
  rw [mem_preimage, hk]
  exact h.collarPoint_mem_inter hx hxa

/-- A solution on a reading of the wall moves to one on the collar. -/
theorem exists_lift_sliceCritical {a : ℝ} {U X : Set (ChartSpace M n)} (h : IsCollared a U X)
    {g : ChartSpace M n → ChartSpace M n} (hg : Differentiable ℝ g) (j : Fin (n + 1))
    {x : ChartSpace M n} (hx : x ∈ X ∩ U) (hxa : |x.1 0| ≤ a)
    {u : (Fin (M + 1) → ℝ) × (Fin n → ℝ)}
    (hu : u ∈ Submodule.span ℝ
      (tangentConeAt ℝ (insertTime j ⁻¹' (X ∩ U)) (dropTime j (collarPoint x)))) (r : ℝ) :
    ∃ v ∈ Submodule.span ℝ (tangentConeAt ℝ (X ∩ U) x),
      (∀ i, i ≠ Fin.last n → (v + fderiv ℝ (collarBlend a g) x v).2 i =
        (insertTime j u + fderiv ℝ g (collarPoint x) (insertTime j u)).2 i) ∧
      (v + fderiv ℝ (collarBlend a g) x v).2 (Fin.last n) =
        (insertTime j u + fderiv ℝ g (collarPoint x) (insertTime j u)).2 (Fin.last n) +
          2 * x.1 0 * r ∧
      dropTime j (insertTime j u + fderiv ℝ g (collarPoint x) (insertTime j u)) =
        u + fderiv ℝ (fun z ↦ dropTime j (g (insertTime j z))) (dropTime j (collarPoint x)) u := by
  have hk : insertTime j (dropTime j (collarPoint x)) = collarPoint x := by
    rw [insertTime_dropTime, killFirst_eq_sub]
    simp [firstPos_apply, collarPoint_fst_zero]
  refine ⟨_, h.mem_tangentSpan j hx hxa hu r, ?_⟩
  have hd : fderiv ℝ (collarBlend a g) x
      (insertTime j u + r • (firstDir + (2 * x.1 0) • lastDir)) =
      killFirst (fderiv ℝ g (collarPoint x) (insertTime j u)) := by
    rw [(hasFDerivAt_collarBlend_of_abs_le hg hxa).2.fderiv]
    simp only [ContinuousLinearMap.comp_apply]
    congr 2
    simp [collarPointDeriv, killFirst_eq_sub, firstPos_apply, insertTime_fst_zero, firstDir,
      lastDir]
    ext k <;> simp; ring
  have hd' : fderiv ℝ (fun z ↦ dropTime j (g (insertTime j z))) (dropTime j (collarPoint x)) u =
      dropTime j (fderiv ℝ g (collarPoint x) (insertTime j u)) := by
    have := ((dropTime j).hasFDerivAt.comp _ ((hg _).hasFDerivAt.comp
      (dropTime j (collarPoint x)) (insertTime j).hasFDerivAt))
    show fderiv ℝ (dropTime j ∘ g ∘ insertTime j) _ u = _
    rw [this.fderiv]
    simp [hk]
  rw [hd, hd', killFirst_eq, map_add, dropTime_insertTime]
  refine ⟨fun i hi ↦ ?_, ?_, rfl⟩
  · simp [firstDir, lastDir, hi]
  · simp [firstDir, lastDir]
    ring

/-- **Thinness read off the collar.** When outside every band the blends meet few levels and so do
all readings of the wall, the collar blend makes the submanifold thin. -/
theorem isThinImage_collarBlend {a : ℝ} {U X : Set (ChartSpace M n)} (h : IsCollared a U X)
    {g : ChartSpace M n → ChartSpace M n} (hg : ContDiff ℝ ∞ g)
    (hoff : ∀ m : ℕ, IsSparseImage L (X ∩ U) (shearBlend (bandWeight a (a + 1 / (m + 1))) g))
    (hwall : ∀ j, IsSparseImage L (insertTime j ⁻¹' (X ∩ U))
      fun z ↦ dropTime j (g (insertTime j z)))
    (hX : Canon.IsSubmanifold (n + 1) X) :
    IsThinImage (X ∩ U) (collarBlend a g) := by
  have hgd : Differentiable ℝ g := hg.differentiable (by simp)
  -- the moved collar and its readings
  have hband := fun x hx ↦ add_collarBlend_of_abs_le (a := a) (x := x) hgd hx
  have hslice := fun j x hx hxa ↦ dropTime_collarPoint_mem h g j (x := x) hx hxa
  have hlift := fun j x hx hxa u hu r ↦
    exists_lift_sliceCritical h hgd j (x := x) hx hxa (u := u) hu r
  set f := collarBlend a g with hf
  have ha := h.pos
  -- outside the bands
  let b : ℕ → ℝ := fun m ↦ a + 1 / (m + 1)
  have hb : ∀ m, a < b m := fun m ↦ by
    simp only [b]
    linarith [Nat.one_div_pos_of_nat (α := ℝ) (n := m)]
  have hanti : ∀ m m', m ≤ m' → b m' ≤ b m := fun m m' hm ↦ by
    simp only [b]
    gcongr
  have hlim : ∀ x : ChartSpace M n, a < |x.1 0| → ∃ m, b m < |x.1 0| := fun x hx ↦ by
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.2 hx)
    exact ⟨m, by simp only [b]; linarith⟩
  have hgerm : ∀ m (x : ChartSpace M n), b m < |x.1 0| →
      f =ᶠ[𝓝 x] shearBlend (bandWeight a (b m)) g := fun m x hx ↦ by
    filter_upwards [(isOpen_lt continuous_const (by fun_prop :
      Continuous fun y : ChartSpace M n ↦ |y.1 0|)).mem_nhds hx] with y hy
    simp only [hf, collarBlend_eq_shearBlend, shearBlend_apply,
      bandWeight_of_lt (ha.trans (hb m)) hy]
  refine ⟨fun y t ht htc e he e' he' ↦ ?_, fun i y ↦ ?_⟩
  · by_contra hne
    obtain ⟨k, hk⟩ : ∃ k, e.1 k ≠ e'.1 k := by
      by_contra hall
      push Not at hall
      exact hne (Prod.ext (funext hall) ((ht he).2.trans (ht he').2.symm))
    have him : uIcc (e.1 k) (e'.1 k) ⊆ (fun x ↦ (x + f x).1 k) ''
        {x : ChartSpace M n | x ∈ X ∩ U ∧ (x + f x).2 = y} := fun c hc ↦ by
      obtain ⟨d, hd, rfl⟩ := (htc.image (fun d : ChartSpace M n ↦ d.1 k)
        (by fun_prop)).ordConnected.uIcc_subset (mem_image_of_mem _ he) (mem_image_of_mem _ he') hc
      obtain ⟨⟨x, hx, rfl⟩, hy⟩ := ht hd
      exact ⟨x, ⟨hx, hy⟩, rfl⟩
    suffices hS : interior ((fun x ↦ (x + f x).1 k) ''
        {x : ChartSpace M n | x ∈ X ∩ U ∧ (x + f x).2 = y}) = ∅ by
      have := interior_mono him
      rw [hS, uIcc, interior_Icc, subset_empty_iff, Ioo_eq_empty_iff] at this
      exact this (min_lt_max.2 hk)
    let A : ℕ → Set ℝ := fun m ↦ (fun x ↦ (x + f x).1 k) ''
      {x : ChartSpace M n | x ∈ X ∩ U ∧ b m < |x.1 0| ∧ (x + f x).2 = y}
    have hA : {q : ℚ | (q : ℝ) ∈ ⋃ m, A m}.Finite := by
      refine (MeetsFewLevels.iUnion (L := L) (F := A)
        (fun m m' hm ↦ image_mono fun x hx ↦ ⟨hx.1, (hanti m m' hm).trans_lt hx.2.1, hx.2.2⟩)
        fun m ↦ ((hoff m).fibre k y).mono ?_).finite
      rintro _ ⟨x, ⟨hx, hm, hy⟩, rfl⟩
      refine ⟨x, ⟨hx, ?_⟩, ?_⟩
      · rw [← (hgerm m x hm).eq_of_nhds]
        exact hy
      · dsimp only
        rw [(hgerm m x hm).eq_of_nhds]
    let T : Fin (M + 1) → Set ℝ := fun k' ↦
      (fun z ↦ (z + dropTime (Fin.last n) (g (insertTime (Fin.last n) z))).1 k') ''
        {z : (Fin (M + 1) → ℝ) × (Fin n → ℝ) | z ∈ insertTime (Fin.last n) ⁻¹' (X ∩ U) ∧
          (z + dropTime (Fin.last n) (g (insertTime (Fin.last n) z))).2 =
            fun s ↦ y s.castSucc}
    have hT : ∀ k', MeetsFewLevels L (T k') := fun k' ↦ (hwall _).fibre k' _
    have hmem : ∀ x ∈ X ∩ U, |x.1 0| ≤ a → (x + f x).2 = y → ∀ k',
        (dropTime (Fin.last n) (collarPoint x + g (collarPoint x))).1 k' ∈ T k' := by
      intro x hx hxa hy k'
      obtain ⟨hz, hsum⟩ := hslice (Fin.last n) x hx hxa
      refine ⟨_, ⟨hz, ?_⟩, congrArg (fun z ↦ z.1 k') hsum⟩
      rw [hsum]
      funext s
      rw [dropTime_snd, Fin.succAbove_last, ← (hband x hxa).2.2.1 _ (Fin.castSucc_ne_last s), hy]
    rcases eq_or_ne k 0 with rfl | hk0
    · obtain ⟨Q, hQ, hQU⟩ := isSigmaCompact_of_isSubmanifold (isSubmanifold_inter_open hX h.isOpen)
      have hfc : Continuous f := by
        rw [hf, collarBlend_eq_shearBlend]
        exact (contDiff_shearBlend (contDiff_collarCutoff a)
        (P := ℝ) (ev := fun _ ↦ g) (hg.comp contDiff_snd)).continuous.comp
          (f := fun x : ChartSpace M n ↦ ((0 : ℝ), x)) (by fun_prop)
      have hval : Continuous fun x : ChartSpace M n ↦ (x + f x).1 0 := by fun_prop
      have h₀c : Continuous fun x : ChartSpace M n ↦ |x.1 0| := by fun_prop
      let C : ℕ × Option ℕ → Set (ChartSpace M n) := fun p ↦ {x ∈ Q p.1 | (x + f x).2 = y} ∩
        p.2.elim {x | |x.1 0| ≤ a} fun m ↦ {x | b m ≤ |x.1 0|}
      have hC : ∀ p, IsCompact (C p) := fun p ↦ by
        refine ((hQ p.1).inter_right (isClosed_eq (by fun_prop) continuous_const)).inter_right ?_
        cases p.2 with
        | none => exact isClosed_le h₀c continuous_const
        | some m => exact isClosed_le continuous_const h₀c
      refine subset_empty_iff.1 ((interior_mono ?_).trans
        (interior_iUnion_eq_empty (fun p ↦ ((hC p).image hval).isClosed) fun p ↦ ?_).subset)
      · rintro _ ⟨x, ⟨hx, hy⟩, rfl⟩
        obtain ⟨l, hl⟩ := mem_iUnion.1 (hQU.symm.subset hx)
        rcases le_or_gt |x.1 0| a with hxa | hxa
        · exact mem_iUnion.2 ⟨(l, none), x, ⟨⟨hl, hy⟩, hxa⟩, rfl⟩
        · obtain ⟨m, hm⟩ := hlim x hxa
          exact mem_iUnion.2 ⟨(l, some m), x, ⟨⟨hl, hy⟩, hm.le⟩, rfl⟩
      · obtain ⟨l, _ | m⟩ := p
        · refine subset_empty_iff.1 ((interior_mono ?_).trans (interior_setOf_sub_sq_mem
            (interior_eq_empty_of_finite (hT 0).finite) (y (Fin.last n))).subset)
          rintro _ ⟨x, ⟨⟨hl, hy⟩, hxa⟩, rfl⟩
          have hx : x ∈ X ∩ U := hQU.subset (mem_iUnion.2 ⟨l, hl⟩)
          have h₀ := hmem x hx hxa hy 0
          rw [dropTime_fst_zero] at h₀
          show y (Fin.last n) - (x + f x).1 0 ^ 2 ∈ T 0
          rw [(hband x hxa).1, ← hy, (hband x hxa).2.2.2, add_sub_cancel_right]
          exact h₀
        · refine interior_eq_empty_of_finite (hA.subset ?_)
          rintro q ⟨x, ⟨⟨hl, hy⟩, hm⟩, hq⟩
          have hx : x ∈ X ∩ U := hQU.subset (mem_iUnion.2 ⟨l, hl⟩)
          obtain ⟨m', hm'⟩ := hlim x ((hb m).trans_le hm)
          exact mem_iUnion.2 ⟨m', x, ⟨hx, hm', hy⟩, hq⟩
    · refine interior_eq_empty_of_finite ((hA.union (hT k).finite).subset ?_)
      rintro q ⟨x, ⟨hx, hy⟩, hq⟩
      rcases le_or_gt |x.1 0| a with hxa | hxa
      · refine Or.inr (show (q : ℝ) ∈ T k from ?_)
        have h₀ := hmem x hx hxa hy k
        rw [← hq]
        rwa [dropTime_fst_ne _ _ hk0, ← (hband x hxa).2.1 k hk0] at h₀
      · obtain ⟨m, hm⟩ := hlim x hxa
        exact Or.inl (mem_iUnion.2 ⟨m, x, ⟨hx, hm, hy⟩, hq⟩)
  · let crit : Set (ChartSpace M n) := {x | x ∈ X ∩ U ∧ (∀ j, i < j → (x + f x).2 j = y j) ∧
      ∃ w : Fin (n + 1) → ℝ, ¬ ∃ v ∈ Submodule.span ℝ (tangentConeAt ℝ (X ∩ U) x),
        ∀ j, i ≤ j → (v + fderiv ℝ f x v).2 j = w j}
    have hA : {q : ℚ | (q : ℝ) ∈ ⋃ m,
        (fun x ↦ (x + f x).2 i) '' {x | x ∈ crit ∧ b m < |x.1 0|}}.Finite := by
      refine (MeetsFewLevels.iUnion (L := L)
        (F := fun m ↦ (fun x ↦ (x + f x).2 i) '' {x | x ∈ crit ∧ b m < |x.1 0|})
        (fun m m' hm ↦ image_mono fun x hx ↦ ⟨hx.1, (hanti m m' hm).trans_lt hx.2⟩)
        fun m ↦ ((hoff m).critical i y).mono ?_).finite
      rintro _ ⟨x, ⟨⟨hx, hline, w, hw⟩, hm⟩, rfl⟩
      refine ⟨x, ⟨hx, fun j hj ↦ ?_, w, ?_⟩, ?_⟩
      · rw [← (hgerm m x hm).eq_of_nhds]; exact hline j hj
      · rwa [← (hgerm m x hm).fderiv_eq]
      · show (x + _).2 i = (x + f x).2 i
        rw [(hgerm m x hm).eq_of_nhds]
    -- off the wall a critical point is critical for the times without the last
    have hB₁ : {q : ℚ | (q : ℝ) ∈ (fun x ↦ (x + f x).2 i) ''
        {x | x ∈ crit ∧ |x.1 0| ≤ a ∧ x.1 0 ≠ 0}}.Finite := by
      rcases Fin.eq_castSucc_or_eq_last i with ⟨i', rfl⟩ | rfl
      · refine ((hwall (Fin.last n)).critical i' fun s ↦ y s.castSucc).finite.subset ?_
        rintro q ⟨x, ⟨⟨hx, hline, w, hw⟩, hxa, hx0⟩, hq⟩
        obtain ⟨hz, hsum⟩ := hslice (Fin.last n) x hx hxa
        refine ⟨_, ⟨hz, fun s hs ↦ ?_, fun s ↦ w s.castSucc, ?_⟩, ?_⟩
        · rw [hsum, dropTime_snd, Fin.succAbove_last,
            ← (hband x hxa).2.2.1 _ (Fin.castSucc_ne_last s)]
          exact hline _ (Fin.castSucc_lt_castSucc_iff.2 hs)
        · rintro ⟨u, hu, huw⟩
          obtain ⟨r, hr⟩ : ∃ r : ℝ, (insertTime (Fin.last n) u + fderiv ℝ g (collarPoint x)
              (insertTime (Fin.last n) u)).2 (Fin.last n) + 2 * x.1 0 * r = w (Fin.last n) :=
            ⟨(w (Fin.last n) - (insertTime (Fin.last n) u + fderiv ℝ g (collarPoint x)
              (insertTime (Fin.last n) u)).2 (Fin.last n)) / (2 * x.1 0), by
                rw [mul_div_cancel₀ _ (mul_ne_zero two_ne_zero hx0), add_sub_cancel]⟩
          obtain ⟨v, hv, hv₁, hv₂, hv₃⟩ := hlift (Fin.last n) x hx hxa u hu r
          refine hw ⟨v, hv, fun j hj ↦ ?_⟩
          rcases Fin.eq_castSucc_or_eq_last j with ⟨j', rfl⟩ | rfl
          · rw [hv₁ _ (Fin.castSucc_ne_last j')]
            refine Eq.trans ?_ (huw j' (Fin.castSucc_le_castSucc_iff.1 hj))
            rw [← hv₃, dropTime_snd, Fin.succAbove_last]
          · rw [hv₂, hr]
        · dsimp only
          rw [hsum, dropTime_snd, Fin.succAbove_last,
            ← (hband x hxa).2.2.1 _ (Fin.castSucc_ne_last i'), ← hq]
      · refine Finite.subset finite_empty ?_
        rintro q ⟨x, ⟨⟨hx, -, w, hw⟩, hxa, hx0⟩, -⟩
        obtain ⟨v, hv, -, hv₂, -⟩ := hlift (Fin.last n) x hx hxa 0 (Submodule.zero_mem _)
          (w (Fin.last n) / (2 * x.1 0))
        refine hw ⟨v, hv, fun j hj ↦ ?_⟩
        rw [le_antisymm (Fin.le_last j) hj, hv₂, mul_div_cancel₀ _ (mul_ne_zero two_ne_zero hx0)]
        simp
    -- on the wall it is critical with all times from its direction on
    have hB₀ : {q : ℚ | (q : ℝ) ∈ (fun x ↦ (x + f x).2 i) ''
        {x | x ∈ crit ∧ x.1 0 = 0}}.Finite := by
      have hx₀ : ∀ x : ChartSpace M n, x.1 0 = 0 →
          (x + f x).2 = (collarPoint x + g (collarPoint x)).2 := fun x hx0 ↦ funext fun j ↦ by
        have hb' := hband x (by rw [hx0, abs_zero]; exact ha.le)
        rcases eq_or_ne j (Fin.last n) with rfl | hj
        · simp [hb'.2.2.2, hx0]
        · exact hb'.2.2.1 j hj
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
      · refine ((hwall 0).fibre 0 fun s ↦ y s.succ).finite.subset ?_
        rintro q ⟨x, ⟨⟨hx, hline, -⟩, hx0⟩, hq⟩
        obtain ⟨hz, hsum⟩ := hslice 0 x hx (by rw [hx0, abs_zero]; exact ha.le)
        refine ⟨_, ⟨hz, ?_⟩, ?_⟩
        · funext s
          rw [hsum, dropTime_snd, ← hx₀ x hx0, Fin.succAbove_zero]
          exact hline _ (Fin.succ_pos s)
        · dsimp only
          rw [hsum, dropTime_fst_zero, ← hx₀ x hx0, ← hq]
      · refine ((hwall i'.castSucc).critical i' fun s ↦ y s.succ).finite.subset ?_
        have hsucc : ∀ s, i' ≤ s → i'.castSucc.succAbove s = s.succ := fun s hs ↦
          Fin.succAbove_of_le_castSucc _ _ (Fin.castSucc_le_castSucc_iff.2 hs)
        rintro q ⟨x, ⟨⟨hx, hline, w, hw⟩, hx0⟩, hq⟩
        have hxa : |x.1 0| ≤ a := by rw [hx0, abs_zero]; exact ha.le
        obtain ⟨hz, hsum⟩ := hslice i'.castSucc x hx hxa
        refine ⟨_, ⟨hz, fun s hs ↦ ?_, fun s ↦ w s.succ, ?_⟩, ?_⟩
        · rw [hsum, dropTime_snd, hsucc s hs.le, ← hx₀ x hx0]
          exact hline _ (Fin.succ_lt_succ_iff.2 hs)
        · rintro ⟨u, hu, huw⟩
          obtain ⟨v, hv, hv₁, hv₂, hv₃⟩ := hlift i'.castSucc x hx hxa u hu 0
          refine hw ⟨v, hv, fun j hj ↦ ?_⟩
          obtain ⟨j', rfl⟩ := Fin.eq_succ_of_ne_zero
            ((Fin.succ_pos i').trans_le hj).ne'
          have hj' : i' ≤ j' := Fin.succ_le_succ_iff.1 hj
          refine Eq.trans ?_ (huw j' hj')
          rw [← hv₃, dropTime_snd, hsucc j' hj']
          rcases eq_or_ne j'.succ (Fin.last n) with hl | hl
          · rw [hl, hv₂, mul_zero, add_zero]
          · exact hv₁ _ hl
        · dsimp only
          rw [hsum, dropTime_snd, hsucc i' le_rfl, ← hx₀ x hx0, ← hq]
    refine interior_eq_empty_of_finite ((hA.union (hB₁.union hB₀)).subset ?_)
    rintro q ⟨x, hx, hq⟩
    rcases le_or_gt |x.1 0| a with hxa | hxa
    · rcases eq_or_ne (x.1 0) 0 with hx0 | hx0
      · exact Or.inr (Or.inr ⟨x, ⟨hx, hx0⟩, hq⟩)
      · exact Or.inr (Or.inl ⟨x, ⟨hx, hxa, hx0⟩, hq⟩)
    · obtain ⟨m, hm⟩ := hlim x hxa
      exact Or.inl (mem_iUnion.2 ⟨m, x, ⟨hx, hm⟩, hq⟩)

/-- Countably many small sets leave a dense complement. -/
theorem dense_compl_iUnion_of_dimH_lt {ι : Type*} [Countable ι] {K : ℕ}
    {A : ι → Set (Fin K → ℝ)} (h : ∀ i, dimH (A i) < K) : Dense (⋃ i, A i)ᶜ := by
  have hnull : ∀ i, (volume : Measure (Fin K → ℝ)) (A i) = 0 := fun i ↦ by
    rw [← hausdorffMeasure_pi_real, Fintype.card_fin]
    exact hausdorffMeasure_of_dimH_lt (d := (K : NNReal)) (by exact_mod_cast h i)
  exact Measure.dense_of_ae (measure_eq_zero_iff_ae_notMem.1 (measure_iUnion_null hnull))

/-- **Generic collared cones are thin.** There is a finite-dimensional space of smooth
perturbations such that for every submanifold which is collared in an open set and every smooth
family of at most `l` parameters the apices of the cones on it all whose blended points make the
part in the open set thin are dense. -/
theorem exists_dense_isThinImage_collar (M n l : ℕ) :
    ∃ (K : ℕ) (ev : (Fin K → ℝ) →ₗ[ℝ] ChartSpace M n → ChartSpace M n),
      ContDiff ℝ ∞ (fun z : (Fin K → ℝ) × ChartSpace M n ↦ ev z.1 z.2) ∧
      ∀ X : Set (ChartSpace M n), Canon.IsSubmanifold (n + 1) X →
      ∀ (a : ℝ) (U : Set (ChartSpace M n)), IsCollared a U X →
      ∀ (J : Type) [Fintype J], Fintype.card J ≤ l → ∀ g : (J → ℝ) → Fin K → ℝ,
        ContDiff ℝ 1 g → Dense {p | ∀ (w : J → ℝ) (θ : ℝ), θ ∈ Ioc (0 : ℝ) 1 →
          IsThinImage (X ∩ U) (collarBlend a (ev (θ • p + (1 - θ) • g w)))} := by
  obtain ⟨K₀, ev₀, hev₀, hjets₀⟩ :=
    exists_finite_jets_surjective (ChartSpace M n) (ChartSpace M n) (2 * (n + 1 + l + 2))
  let π : (Fin (K₀ + 1) → ℝ) →ₗ[ℝ] Fin K₀ → ℝ := LinearMap.funLeft ℝ ℝ Fin.castSucc
  let ev := ev₀.comp π
  have hev : ContDiff ℝ ∞ fun z : (Fin (K₀ + 1) → ℝ) × ChartSpace M n ↦ ev z.1 z.2 :=
    hev₀.comp (f := fun z : (Fin (K₀ + 1) → ℝ) × ChartSpace M n ↦ (π z.1, z.2))
      (((LinearMap.toContinuousLinearMap π).contDiff.comp contDiff_fst).prodMk contDiff_snd)
  refine ⟨K₀ + 1, ev, hev, fun X hX a U hcol J _ hJ g hg ↦ ?_⟩
  have hjets : ∀ x : Fin (2 * (n + 1 + l + 2)) → ChartSpace M n, Injective x →
      ∀ (v : Fin (2 * (n + 1 + l + 2)) → ChartSpace M n)
        (T : Fin (2 * (n + 1 + l + 2)) → ChartSpace M n →L[ℝ] ChartSpace M n),
      ∃ p, ∀ k, ev p (x k) = v k ∧ HasFDerivAt (ev p) (T k) (x k) := fun x hx v T ↦ by
    obtain ⟨p, hp⟩ := hjets₀ x hx v T
    have e : π (Fin.snoc p 0) = p := funext fun k ↦ by simp [π, LinearMap.funLeft]
    exact ⟨Fin.snoc p 0, fun k ↦ by
      rw [show ev (Fin.snoc p 0) = ev₀ p from by rw [LinearMap.comp_apply, e]]
      exact hp k⟩
  let L := n + 1 + l + 2
  let bad : ℕ ⊕ Fin (n + 1) → Set (Fin (K₀ + 1) → ℝ) := Sum.elim
    (fun m ↦ {p | ∃ (w : J → ℝ) (θ : ℝ), θ ≠ 0 ∧ ¬ IsSparseImage L (X ∩ U)
      ((shearBlend (bandWeight a (a + 1 / (m + 1)))).comp ev (θ • p + (1 - θ) • g w))})
    fun j ↦ {p | ∃ (w : J → ℝ) (θ : ℝ), θ ≠ 0 ∧ ¬ IsSparseImage L (insertTime j ⁻¹' (X ∩ U))
      (slicePerturbation j ev (θ • p + (1 - θ) • g w))}
  have hsmall : ∀ k, dimH (bad k) < (K₀ + 1 : ℕ) := by
    rintro (m | j)
    · have hab : a < a + 1 / (m + 1) := lt_add_of_pos_right a (by positivity)
      refine dimH_not_isSparseImage_lt (isSubmanifold_inter_open hX hcol.isOpen)
        (contDiff_shearBlend (contDiff_bandWeight _ _) hev) (by omega) K₀.succ_pos ?_ hg
      intro x hx v T
      exact exists_jets_shearBlend hjets ((contDiff_bandWeight _ _).differentiable (by simp))
        (bandWeight_ne_one hcol.pos hab) (bandWeight_zero _ _).1 (bandWeight_zero _ _).2 hx v T
    · refine dimH_not_isSparseImage_lt (hcol.isSubmanifold_slice hX j)
        ((dropTime j).contDiff.comp (hev.comp (f := fun z : (Fin (K₀ + 1) → ℝ) ×
          ((Fin (M + 1) → ℝ) × (Fin n → ℝ)) ↦ (z.1, insertTime j z.2))
          (contDiff_fst.prodMk ((insertTime j).contDiff.comp contDiff_snd))))
        (by omega) K₀.succ_pos ?_ hg
      intro x hx v T
      classical
      have : Infinite (ChartSpace M n) := Module.Free.infinite ℝ _
      obtain ⟨p, hp⟩ := exists_jets_of_card_le hjets
        (P := Finset.univ.image fun k ↦ insertTime j (x k))
        (Finset.card_image_le.trans (by simp; omega))
        (fun y ↦ if h : ∃ k, insertTime j (x k) = y then insertTime j (v h.choose) else 0)
        (fun y ↦ if h : ∃ k, insertTime j (x k) = y then
          (insertTime j).comp ((T h.choose).comp (dropTime j)) else 0)
      have hinj : ∀ k k', insertTime j (x k) = insertTime j (x k') → k = k' := fun k k' h ↦
        hx (by simpa only [dropTime_insertTime] using congrArg (dropTime j) h)
      refine ⟨p, fun k ↦ ?_⟩
      obtain ⟨h₁, h₂⟩ := hp _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))
      have hk : ∃ k', insertTime j (x k') = insertTime j (x k) := ⟨k, rfl⟩
      simp only [dif_pos hk, hinj _ _ hk.choose_spec] at h₁ h₂
      refine ⟨?_, ?_⟩
      · show dropTime j (ev p (insertTime j (x k))) = v k
        rw [h₁, dropTime_insertTime]
      · refine ((dropTime j).hasFDerivAt.comp (x k)
          (h₂.comp (x k) (insertTime j).hasFDerivAt)).congr_fderiv ?_
        refine ContinuousLinearMap.ext fun u ↦ ?_
        simp [dropTime_insertTime]
  refine (dense_compl_iUnion_of_dimH_lt hsmall).mono fun p hp w θ hθ ↦ ?_
  simp only [mem_compl_iff, mem_iUnion, not_exists] at hp
  refine isThinImage_collarBlend (L := L) hcol
    (hev.comp (f := fun x : ChartSpace M n ↦ (θ • p + (1 - θ) • g w, x))
      (contDiff_const.prodMk contDiff_id)) (fun m ↦ ?_) (fun j ↦ ?_) hX
  · by_contra hm
    exact hp (.inl m) ⟨w, θ, hθ.1.ne', hm⟩
  · by_contra hj
    exact hp (.inr j) ⟨w, θ, hθ.1.ne', hj⟩

end CobordismProgram.Collar
