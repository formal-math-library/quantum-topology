/-
The closed core of the model of a handleslide and the components outside it.
-/
import Canon.Lemmas.FloerAnalysis.HS.OutsideBands
import Canon.Lemmas.FloerAnalysis.HS.SlideFamilies
import Canon.Lemmas.FloerAnalysis.HS.SlideCore.Basic

/-!
# The core of the model

The skeleton is the union of the pants and of the bands of a quarter of the width.  Cut along
the cores every component of the surface holds a basepoint; taking away the pants keeps it
connected, as the new outer boundary is one circle, and so does pushing the bands outwards.  So
outside the slightly widened pants and the bands of half width every point is joined to a
basepoint off the skeleton.  The core is the skeleton with the parts of its complement that hold
no basepoint.

## Main results

* `FloerAnalysis.HS.SlideBase.skeleton`, `SlideBase.slideCore`: the two closed sets.
* `FloerAnalysis.HS.SlideBase.exists_w_of_notMem`: outside the core there are basepoints.
* `FloerAnalysis.HS.SlideBase.notMem_slideCore`: the points outside pants and bands are outside it.
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff

namespace FloerAnalysis.HS

/-- Near a circle of the coordinates the form of the circle has the sign of the height and that of
another one is between its values at the two points of the axis. -/
theorem roundForm_roundPoint_mem {l r δ : ℝ} (hlr : l < r) {p q : ℝ} {z : ℝ × ℝ} :
    roundForm l r (roundPoint ((l + r) / 2) ((r - l) / 2) δ z) =
        2 * roundRadius ((r - l) / 2) δ z.2 * (δ * z.2) ∧
      roundForm p q (roundPoint ((l + r) / 2) ((r - l) / 2) δ z) ∈ uIcc
        (roundForm p q (((l + r) / 2 - roundRadius ((r - l) / 2) δ z.2 : ℝ) : ℂ))
        (roundForm p q (((l + r) / 2 + roundRadius ((r - l) / 2) δ z.2 : ℝ) : ℂ)) := by
  have hR : 0 < (r - l) / 2 := div_pos (sub_pos.2 hlr) zero_lt_two
  have hρ := roundRadius_pos (δ := δ) hR z.2
  refine ⟨?_, roundForm_mem_uIcc (le_add_of_le_of_nonneg (sub_le_self _ hρ.le) hρ.le) ?_⟩
  · rw [roundForm_roundPoint]
    linear_combination roundRadius_sq ((r - l) / 2) δ z.2
  · rw [roundForm_roundPoint]
    ring

namespace SlideBase

variable {D : PointedDiagram} {K : Set D.Surface} (B : SlideBase D K)

/-- The pants and the bands of a quarter of the width. -/
def skeleton : Set D.Surface :=
  B.chart '' B.shape.pants ∪ ⋃ l, B.shell l '' (univ ×ˢ Icc (-(1 / 4) : ℝ) (1 / 4))

/-- The skeleton with the parts of its complement that hold no basepoint. -/
def slideCore : Set D.Surface :=
  (⋃ y ∈ range D.w, connectedComponentIn B.skeletonᶜ y)ᶜ

/-- The pants widened at the outer circle. -/
def outerPants : Set ℂ :=
  roundPants (B.shape.outLeft - B.δ) B.shape.oldLeft B.shape.oldRight B.shape.keptLeft
    B.shape.keptRight (B.shape.outRight + B.δ)

/-- Their interior points. -/
def openPants : Set ℂ :=
  {z | roundForm (B.shape.outLeft - B.δ) (B.shape.outRight + B.δ) z < 0 ∧
    0 < roundForm B.shape.oldLeft B.shape.oldRight z ∧
    0 < roundForm B.shape.keptLeft B.shape.keptRight z}

/-- The widened pants lie in the enlarged pants. -/
theorem outerPants_subset_enlarge : B.outerPants ⊆ (B.shape.enlarge B.small).pants := by
  have hδ := B.δ_pos
  obtain ⟨-, -, ho, -, hk, -⟩ := B.small
  rintro z ⟨h1, h2, h3⟩
  rw [roundForm_eq] at h1 h2 h3
  refine ⟨?_, ?_, ?_⟩ <;> simp only [PantsShape.enlarge, roundForm_eq] <;>
    nlinarith [B.shape.outLeft_lt, B.shape.old_lt, B.shape.oldRight_lt, B.shape.kept_lt,
      B.shape.keptRight_lt]

/-- The widened pants lie in the window. -/
theorem outerPants_subset_window : B.outerPants ⊆ B.window :=
  B.outerPants_subset_enlarge.trans B.enlarge_subset

/-- A closed band of any width below one is compact. -/
theorem isCompact_band_image (l : Fin D.d) (a b : ℝ) :
    IsCompact (B.shell l '' (univ ×ˢ Icc a b)) := by
  have hG := B.isBandFamily_shell.isBand l
  have : B.shell l '' (univ ×ˢ Icc a b) =
      B.shell l '' (Icc 0 (2 * Real.pi) ×ˢ Icc a b) := by
    refine Subset.antisymm ?_ (image_mono (prod_mono (subset_univ _) Subset.rfl))
    rintro _ ⟨⟨θ, y⟩, ⟨-, hy⟩, rfl⟩
    obtain ⟨θ', hθ', he⟩ := (show Periodic (fun t => B.shell l (t, y)) (2 * Real.pi) from
      fun t => hG.periodic t y).exists_mem_Ico₀ Real.two_pi_pos θ
    exact ⟨(θ', y), ⟨Ico_subset_Icc_self hθ', hy⟩, he.symm⟩
  rw [this]
  exact (isCompact_Icc.prod isCompact_Icc).image hG.contMDiff.continuous

/-- The skeleton is closed. -/
theorem isClosed_skeleton : IsClosed B.skeleton :=
  ((B.shape.isCompact_pants.image_of_continuousOn (B.isDisc.contMDiffOn.continuousOn.mono
    (B.pants_subset_window.trans B.window_subset))).isClosed).union
      (isClosed_iUnion_of_finite fun l => (B.isCompact_band_image l _ _).isClosed)

/-- The core is closed. -/
theorem isClosed_slideCore : IsClosed B.slideCore := by
  have : LocallyConnectedSpace D.Surface := ChartedSpace.locallyConnectedSpace ℂ D.Surface
  exact (isOpen_biUnion fun y _ =>
    B.isClosed_skeleton.isOpen_compl.connectedComponentIn).isClosed_compl

/-- The skeleton lies in the core. -/
theorem skeleton_subset_slideCore : B.skeleton ⊆ B.slideCore := fun x hx hU => by
  obtain ⟨y, -, hy⟩ := mem_iUnion₂.1 hU
  exact connectedComponentIn_subset _ _ hy hx

/-- Outside the core every component holds a basepoint. -/
theorem exists_w_of_notMem {p : D.Surface} (hp : p ∉ B.slideCore) :
    ∃ m, D.w m ∈ connectedComponentIn B.slideCoreᶜ p := by
  simp only [slideCore, compl_compl, mem_compl_iff, not_not] at hp ⊢
  obtain ⟨_, ⟨m, rfl⟩, hm⟩ := mem_iUnion₂.1 hp
  have hw : D.w m ∈ B.skeletonᶜ := by
    by_contra h
    rw [connectedComponentIn_eq_empty h] at hm
    exact hm
  refine ⟨m, isPreconnected_connectedComponentIn.subset_connectedComponentIn hm ?_
    (mem_connectedComponentIn hw)⟩
  exact subset_biUnion_of_mem (u := connectedComponentIn B.skeletonᶜ) (mem_range_self m)

/-- A point of the band of a hole up to half the width: inside the hole below the core, in the
widened pants above. -/
theorem shell_mem_pants {l : Fin D.d} (hl : l = B.kept ∨ l = B.slid) {θ t : ℝ}
    (ht : |t| ≤ 1 / 2) :
    (0 < t → B.shell l (θ, t) ∈ B.chart '' B.openPants) ∧
      (t < 0 → B.shell l (θ, t) ∉ B.chart '' B.shape.pants) := by
  obtain ⟨-, h1, h2, h3, h4, h5⟩ := B.small
  have := B.shape.outLeft_lt; have := B.shape.old_lt; have := B.shape.oldRight_lt
  have := B.shape.kept_lt; have := B.shape.keptRight_lt; have hδ := B.δ_pos
  have ht' : heightClamp t = t := heightClamp_of_abs_le (ht.trans (by norm_num))
  -- a point of one band in the coordinates of its circle
  have point : ∀ a b : ℝ, a < b → 16 * B.δ < b - a →
      B.shape.outLeft + 8 * B.δ ≤ a → b ≤ B.shape.outRight - 8 * B.δ →
      B.shell l = roundBand B.chart ((a + b) / 2) ((b - a) / 2) B.δ →
      ∃ z, B.shell l (θ, t) = B.chart z ∧
        (0 < t → 0 < roundForm a b z) ∧ (t < 0 → roundForm a b z < 0) ∧
        roundForm (B.shape.outLeft - B.δ) (B.shape.outRight + B.δ) z < 0 ∧
        (∀ p q, p < q → (b + 8 * B.δ ≤ p ∨ q ≤ a - 8 * B.δ) → 0 < roundForm p q z) ∧
        (a - 4 * B.δ ≤ (a + b) / 2 - roundRadius ((b - a) / 2) B.δ t ∧
          (a + b) / 2 - roundRadius ((b - a) / 2) B.δ t ≤ a + 4 * B.δ) ∧
        z ∈ range (roundCurve ((a + b) / 2 - roundRadius ((b - a) / 2) B.δ t)
          ((a + b) / 2 + roundRadius ((b - a) / 2) B.δ t)) := by
    intro a b hab hlen ha hb hband
    have hR : 0 < (b - a) / 2 := div_pos ((mul_nonneg (by norm_num) hδ.le).trans_lt hlen)
        zero_lt_two
    have hρ := roundRadius_pos (δ := B.δ) hR t
    obtain ⟨hr1, hr2⟩ := abs_le.1 (abs_roundRadius_sub_le hR hδ (y := t) (by linarith))
    refine ⟨roundPoint ((a + b) / 2) ((b - a) / 2) B.δ (θ, t), by rw [hband, roundBand, ht'],
      fun h => ?_, fun h => ?_, ?_, fun p q hpq hsep => ?_, ⟨by linarith, by linarith⟩, ?_⟩
    · rw [(roundForm_roundPoint_mem (p := a) (q := b) hab).1]
      exact mul_pos (mul_pos two_pos hρ) (mul_pos hδ h)
    · rw [(roundForm_roundPoint_mem (p := a) (q := b) hab).1]
      exact mul_neg_of_pos_of_neg (mul_pos two_pos hρ) (mul_neg_of_pos_of_neg hδ h)
    · have hm := (roundForm_roundPoint_mem (p := B.shape.outLeft - B.δ)
        (q := B.shape.outRight + B.δ) (δ := B.δ) (z := (θ, t)) hab).2
      refine lt_of_le_of_lt hm.2 (max_lt ?_ ?_) <;>
        simp only [roundForm_eq, Complex.ofReal_re, Complex.ofReal_im] <;> nlinarith
    · have hm := (roundForm_roundPoint_mem (p := p) (q := q) (δ := B.δ) (z := (θ, t)) hab).2
      refine lt_of_lt_of_le (lt_min ?_ ?_) hm.1 <;>
        simp only [roundForm_eq, Complex.ofReal_re, Complex.ofReal_im] <;>
        rcases hsep with h | h <;> nlinarith
    · rw [range_roundCurve (by linarith)]
      simp only [roundCircle, mem_ofPred_eq, roundForm_roundPoint]
      ring
  -- the point is the only one of the window over it
  have hback : ∀ {z : ℂ} {V : Set ℂ}, z ∈ B.window → V ⊆ B.window →
      B.chart z ∈ B.chart '' V → z ∈ V := by
    rintro z V hz hV ⟨w, hw, he⟩
    exact B.isDisc.injOn (B.window_subset (hV hw)) (B.window_subset hz) he ▸ hw
  rcases hl with rfl | rfl
  · obtain ⟨z, he, hp, hn, hout, hother, hend, hcirc⟩ := point _ _ B.shape.kept_lt (by linarith)
      (by linarith) (by linarith) B.shell_kept
    have hρ := roundRadius_pos (δ := B.δ)
      (show 0 < (B.shape.keptRight - B.shape.keptLeft) / 2 by linarith) t
    have hz : z ∈ B.window := B.range_roundCurve_subset_window (by linarith)
      (Or.inl (Or.inr ⟨by linarith [hend.1], by linarith [hend.2]⟩))
      (Or.inr ⟨by linarith [hend.2], by linarith [hend.1]⟩) hcirc
    rw [he]
    exact ⟨fun h => mem_image_of_mem _
        ⟨hout, hother _ _ B.shape.old_lt (Or.inr (by linarith)), hp h⟩,
      fun h hm => ((hback hz B.pants_subset_window hm).2.2.trans_lt (hn h)).false⟩
  · obtain ⟨z, he, hp, hn, hout, hother, hend, hcirc⟩ := point _ _ B.shape.old_lt (by linarith)
      (by linarith) (by linarith) B.shell_slid
    have hρ := roundRadius_pos (δ := B.δ)
      (show 0 < (B.shape.oldRight - B.shape.oldLeft) / 2 by linarith) t
    have hz : z ∈ B.window := B.range_roundCurve_subset_window (by linarith)
      (Or.inl (Or.inl ⟨by linarith [hend.1], by linarith [hend.2]⟩))
      (Or.inl (Or.inr ⟨by linarith [hend.2], by linarith [hend.1]⟩)) hcirc
    rw [he]
    exact ⟨fun h => mem_image_of_mem _
        ⟨hout, hp h, hother _ _ B.shape.kept_lt (Or.inl (by linarith))⟩,
      fun h hm => ((hback hz B.pants_subset_window hm).2.1.trans_lt (hn h)).false⟩

/-- **Outside pants and bands the surface is outside the core.**  The cores are a family of a
diagram and the basepoints are avoided. -/
theorem notMem_slideCore (hw : range D.w ⊆ K) (hb : Isotopy.IsDiagramFamily D B.coreCurve)
    {x : D.Surface} (hx : x ∉ B.chart '' B.openPants)
    (hx' : ∀ l θ t, |t| < 1 / 2 → B.shell l (θ, t) ≠ x) : x ∉ B.slideCore := by
  classical
  have : LocallyConnectedSpace D.Surface := ChartedSpace.locallyConnectedSpace ℂ D.Surface
  have hδ := B.δ_pos
  have hcont : ∀ a b, Continuous (roundForm a b) := fun a b => by unfold roundForm; fun_prop
  set Θ := Fin D.d × Icc (0 : ℝ) (2 * Real.pi)
  set F : Θ × ℝ → D.Surface := fun q => B.shell q.1.1 ((q.1.2 : ℝ), q.2) with hF
  have hFc : Continuous F := by
    have h : Continuous fun q : Fin D.d × Icc (0 : ℝ) (2 * Real.pi) × ℝ =>
        B.shell q.1 ((q.2.1 : ℝ), q.2.2) :=
      continuous_prod_of_discrete_left.2 fun l =>
        (B.isBandFamily_shell.isBand l).contMDiff.continuous.comp
          ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
    exact h.comp ((continuous_fst.comp continuous_fst).prodMk
      ((continuous_snd.comp continuous_fst).prodMk continuous_snd))
  have hreduce : ∀ (l : Fin D.d) (θ : ℝ), ∃ θ' : Icc (0 : ℝ) (2 * Real.pi),
      ∀ t, B.shell l (θ, t) = F ((l, θ'), t) := by
    intro l θ
    refine ⟨⟨toIcoMod Real.two_pi_pos 0 θ, Ico_subset_Icc_self (by
      simpa using toIcoMod_mem_Ico Real.two_pi_pos 0 θ)⟩, fun t => ?_⟩
    show B.shell l (θ, t) = B.shell l (toIcoMod Real.two_pi_pos 0 θ, t)
    have h := (B.isBandFamily_shell.isBand l).periodic_int (toIcoDiv Real.two_pi_pos 0 θ)
      (toIcoMod Real.two_pi_pos 0 θ) t
    rw [← h, toIcoMod, zsmul_eq_mul, sub_add_cancel]
  obtain ⟨r, hr, hrfix, hrout, hrval⟩ := exists_band_push hFc.continuousOn
    (fun q q' t ht t' ht' he => by
      have hlt : ∀ {t : ℝ}, t ∈ Icc (-(1 / 2) : ℝ) (1 / 2) → |t| < 1 := fun h =>
        (abs_le.2 h).trans_lt (by norm_num)
      obtain ⟨hl, h2, m, hm⟩ : q.1 = q'.1 ∧ t = t' ∧
          ∃ m : ℤ, (q.2 : ℝ) - q'.2 = m * (2 * Real.pi) := by
        have hl := B.isBandFamily_shell.eq_of_apply_eq q.1 q'.1 ((q.2 : ℝ), t) ((q'.2 : ℝ), t')
          (hlt ht) (hlt ht') he
        refine ⟨hl, ?_⟩
        simp only [hF, ← hl] at he
        exact (B.isBandFamily_shell.isBand q.1).injective _ _ (hlt ht) (hlt ht') he
      refine ⟨h2, fun s _ => ?_⟩
      simp only [hF, hl]
      rw [show (q.2 : ℝ) = q'.2 + m * (2 * Real.pi) from le_antisymm (sub_le_iff_le_add'.1 hm.le)
          (le_sub_iff_add_le'.1 hm.ge),
        (B.isBandFamily_shell.isBand q'.1).periodic_int])
    (by
      have : F '' (univ ×ˢ Ioo (-(1 / 2) : ℝ) (1 / 2)) =
          ⋃ l, B.shell l '' (univ ×ˢ Ioo (-(1 / 2) : ℝ) (1 / 2)) := by
        ext y
        simp only [mem_image, mem_iUnion]
        refine ⟨?_, fun ⟨l, ⟨θ, t⟩, ht, hy⟩ => ?_⟩
        · rintro ⟨⟨⟨l, θ⟩, t⟩, ht, rfl⟩
          exact ⟨l, ((θ : ℝ), t), ⟨mem_univ _, ht.2⟩, rfl⟩
        · obtain ⟨θ', hθ'⟩ := hreduce l θ
          exact ⟨((l, θ'), t), ⟨mem_univ _, ht.2⟩, (hθ' t).symm.trans hy⟩
      rw [this]
      exact isOpen_iUnion fun l => B.isBandFamily_shell.isBandSystem.isOpen_image l _
        (isOpen_univ.prod isOpen_Ioo)
        (prod_mono_right (Ioo_subset_Ioo (by norm_num) (by norm_num))))
  have hband : ∀ {y}, y ∈ F '' (univ ×ˢ Ioo (-(1 / 2) : ℝ) (1 / 2)) →
      ∃ l θ t, |t| < 1 / 2 ∧ B.shell l (θ, t) = y := by
    rintro _ ⟨⟨⟨l, θ⟩, t⟩, ⟨-, ht⟩, rfl⟩
    exact ⟨l, θ, t, abs_lt.2 ht, rfl⟩
  -- the surface cut along the cores
  set cores := ⋃ l, range (B.coreCurve l)
  have hcores : ∀ {y}, y ∈ cores ↔ ∃ l θ, B.shell l (θ, 0) = y := by
    intro y
    simp only [cores, range_coreCurve, mem_iUnion, mem_range]
  have hxc : x ∉ cores := fun h => by
    obtain ⟨l, θ, he⟩ := hcores.1 h
    exact hx' l θ 0 (by norm_num) he
  obtain ⟨m, hm⟩ := (hb.component x hxc).exists
  set X := connectedComponentIn coresᶜ x
  have hXsub : X ⊆ coresᶜ := connectedComponentIn_subset _ _
  set Po := B.chart '' B.openPants
  set P := B.chart '' B.outerPants
  have hPoP : Po ⊆ P := image_mono fun z hz => ⟨hz.1.le, hz.2.1.le, hz.2.2.le⟩
  have hPO : B.outerPants ⊆ B.domain := B.outerPants_subset_window.trans B.window_subset
  have hPc : IsClosed P := by
    refine IsCompact.isClosed (IsCompact.image_of_continuousOn ?_
      (B.isDisc.contMDiffOn.continuousOn.mono hPO))
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · simp only [outerPants, roundPants, ofPred_and]
      exact (isClosed_le (hcont _ _) continuous_const).inter
        ((isClosed_le continuous_const (hcont _ _)).inter
          (isClosed_le continuous_const (hcont _ _)))
    · exact (B.shape.enlarge B.small).isCompact_pants.isBounded.subset
        B.outerPants_subset_enlarge
  have hPoo : IsOpen Po := B.isDisc.isOpen_image
    ((isOpen_lt (hcont _ _) continuous_const).inter ((isOpen_lt continuous_const (hcont _ _)).inter
      (isOpen_lt continuous_const (hcont _ _))))
    fun z hz => hPO ⟨hz.1.le, hz.2.1.le, hz.2.2.le⟩
  set C := B.chart '' roundCircle (B.shape.outLeft - B.δ) (B.shape.outRight + B.δ)
  have hCP : C ⊆ P ∧ C ∩ Po = ∅ ∧ C ⊆ coresᶜ ∧ IsPreconnected C := by
    obtain ⟨-, h1, h2, h3, h4, h5⟩ := B.small
    have := B.shape.outLeft_lt; have := B.shape.old_lt; have := B.shape.oldRight_lt
    have := B.shape.kept_lt; have := B.shape.keptRight_lt
    have hlr : B.shape.outLeft - B.δ < B.shape.outRight + B.δ := by linarith
    have hforms : ∀ z ∈ roundCircle (B.shape.outLeft - B.δ) (B.shape.outRight + B.δ),
        ∀ p q, B.shape.oldLeft ≤ p → p < q → q ≤ B.shape.keptRight → 0 < roundForm p q z := by
      intro z hz p q hp hpq hq
      refine lt_of_lt_of_le (lt_min ?_ ?_) (roundForm_mem_uIcc hlr.le hz).1 <;>
        simp only [roundForm_eq, Complex.ofReal_re, Complex.ofReal_im] <;> nlinarith
    have hmem : roundCircle (B.shape.outLeft - B.δ) (B.shape.outRight + B.δ) ⊆ B.outerPants :=
      fun z hz => ⟨le_of_eq hz, (hforms z hz _ _ le_rfl B.shape.old_lt (by linarith)).le,
        (hforms z hz _ _ (by linarith) B.shape.kept_lt le_rfl).le⟩
    refine ⟨image_mono hmem, ?_, ?_, ?_⟩
    · refine eq_empty_of_forall_notMem ?_
      rintro _ ⟨⟨z, hz, rfl⟩, w, hw, he⟩
      obtain rfl := B.isDisc.injOn (hPO ⟨hw.1.le, hw.2.1.le, hw.2.2.le⟩) (hPO (hmem hz)) he
      exact hw.1.ne hz
    · rintro _ ⟨z, hz, rfl⟩ hc
      obtain ⟨l, θ, he⟩ := hcores.1 hc
      have hzW := B.outerPants_subset_window (hmem hz)
      by_cases hk : l = B.kept
      · subst hk
        have : B.chart z ∈ B.chart '' roundCircle B.shape.keptLeft B.shape.keptRight := by
          rw [← range_roundBand_core _ B.shape.kept_lt hδ, ← B.shell_kept]
          exact ⟨θ, he⟩
        obtain ⟨w, hw, he'⟩ := this
        have hwW : w ∈ B.window := B.range_roundCurve_subset_window B.shape.kept_lt
          (Or.inl (Or.inr ⟨by linarith, le_add_of_nonneg_right (mul_nonneg (by norm_num) hδ.le)⟩))
              (Or.inr
              ⟨sub_le_self _ (mul_nonneg (by norm_num) hδ.le), by linarith⟩)
          (by rwa [range_roundCurve B.shape.kept_lt])
        obtain rfl := B.isDisc.injOn (B.window_subset hwW) (B.window_subset hzW) he'
        exact (hforms w hz _ _ (by linarith) B.shape.kept_lt le_rfl).ne' hw
      by_cases hs : l = B.slid
      · subst hs
        have : B.chart z ∈ B.chart '' roundCircle B.shape.oldLeft B.shape.oldRight := by
          rw [← range_roundBand_core _ B.shape.old_lt hδ, ← B.shell_slid]
          exact ⟨θ, he⟩
        obtain ⟨w, hw, he'⟩ := this
        have hwW : w ∈ B.window := B.range_roundCurve_subset_window B.shape.old_lt
          (Or.inl (Or.inl ⟨by linarith, le_add_of_nonneg_right (mul_nonneg (by norm_num) hδ.le)⟩))
          (Or.inl (Or.inr ⟨sub_le_self _ (mul_nonneg (by norm_num) hδ.le), by linarith⟩))
          (by rwa [range_roundCurve B.shape.old_lt])
        obtain rfl := B.isDisc.injOn (B.window_subset hwW) (B.window_subset hzW) he'
        exact (hforms w hz _ _ le_rfl B.shape.old_lt (by linarith)).ne' hw
      exact B.shell_window l hk hs (θ, 0) (by norm_num) (he ▸ mem_image_of_mem _ hzW)
    · have hsub : range (roundCurve (B.shape.outLeft - B.δ) (B.shape.outRight + B.δ)) ⊆ B.domain :=
        (range_roundCurve hlr).le.trans (hmem.trans hPO)
      rw [show C = range (B.chart ∘ roundCurve (B.shape.outLeft - B.δ) (B.shape.outRight + B.δ)) by
        rw [range_comp, range_roundCurve hlr]]
      exact isPreconnected_range ((B.isDisc.contMDiffOn.continuousOn.mono hsub).comp_continuous
        (by unfold roundCurve; fun_prop) mem_range_self)
  -- the component without the pants is connected
  have hbd : ∀ y ∈ X, y ∈ P → y ∉ Po → y ∈ C := by
    rintro _ hyX ⟨z, ⟨h1, h2, h3⟩, rfl⟩ hno
    rcases h1.lt_or_eq with h1' | h1'
    · exfalso
      refine hXsub hyX (hcores.2 ?_)
      rcases h2.lt_or_eq with h2' | h2'
      · rcases h3.lt_or_eq with h3' | h3'
        · exact absurd (mem_image_of_mem _ (show z ∈ B.openPants from ⟨h1', h2', h3'⟩)) hno
        · refine ⟨B.kept, ?_⟩
          have hmem : B.chart z ∈ B.chart '' roundCircle B.shape.keptLeft B.shape.keptRight :=
            mem_image_of_mem _ h3'.symm
          rw [← range_roundBand_core _ B.shape.kept_lt hδ, ← B.shell_kept] at hmem
          exact hmem
      · refine ⟨B.slid, ?_⟩
        have hmem : B.chart z ∈ B.chart '' roundCircle B.shape.oldLeft B.shape.oldRight :=
          mem_image_of_mem _ h2'.symm
        rw [← range_roundBand_core _ B.shape.old_lt hδ, ← B.shell_slid] at hmem
        exact hmem
    · exact mem_image_of_mem _ h1'
  have hsconn : IsPreconnected (X ∩ Poᶜ) := by
    set ι : X → D.Surface := Subtype.val
    have : PreconnectedSpace X := Subtype.preconnectedSpace isPreconnected_connectedComponentIn
    have hs : IsPreconnected (ι ⁻¹' Poᶜ) := by
      refine isPreconnected_left_of_union (t := ι ⁻¹' P) (hPoo.isClosed_compl.preimage
        continuous_subtype_val) (hPc.preimage continuous_subtype_val) ?_ ?_
      · rw [show ι ⁻¹' Poᶜ ∪ ι ⁻¹' P = univ from eq_univ_of_forall fun y =>
          (em ((y : D.Surface) ∈ Po)).symm.imp id fun h => hPoP h]
        exact isPreconnected_univ
      · have heq : ι ⁻¹' Poᶜ ∩ ι ⁻¹' P = ι ⁻¹' C := by
          ext y
          exact ⟨fun h => hbd _ y.2 h.2 h.1,
            fun h => ⟨fun h' => (eq_empty_iff_forall_notMem.1 hCP.2.1 _) ⟨h, h'⟩, hCP.1 h⟩⟩
        rw [heq]
        by_cases hCX : (C ∩ X).Nonempty
        · obtain ⟨y, hyC, hyX⟩ := hCX
          refine IsInducing.subtypeVal.isPreconnected_image.1 ?_
          rw [Subtype.image_preimage_coe, inter_eq_right.2]
          · exact hCP.2.2.2
          · intro u hu
            have := hCP.2.2.2.subset_connectedComponentIn hyC hCP.2.2.1 hu
            rwa [← connectedComponentIn_eq hyX] at this
        · rw [preimage_eq_empty_iff.2]
          · exact isPreconnected_empty
          · rw [Subtype.range_coe, disjoint_iff_inter_eq_empty]
            exact not_nonempty_iff_eq_empty.1 hCX
    have := hs.image ι continuous_subtype_val.continuousOn
    rwa [Subtype.image_preimage_coe] at this
  -- pushing the bands outwards
  have hwo : ∀ l θ t, |t| < 1 → B.shell l (θ, t) ≠ D.w m := fun l θ t ht he =>
    B.isBandFamily_shell.notMem l (θ, t) ht (he ▸ hw (mem_range_self m))
  have hwW : D.w m ∉ B.chart '' B.window := fun h =>
    disjoint_left.1 B.disjoint_avoid h (hw (mem_range_self m))
  have hwPo : D.w m ∉ Po := fun h => hwW (image_mono (fun z hz =>
    B.outerPants_subset_window ⟨hz.1.le, hz.2.1.le, hz.2.2.le⟩) h)
  have hmaps : MapsTo r (X ∩ Poᶜ) B.skeletonᶜ := by
    rintro y ⟨hyX, hyPo⟩ (hsk | hsk)
    · -- on the pants
      by_cases hyO : y ∈ F '' (univ ×ˢ Ioo (-(1 / 2) : ℝ) (1 / 2))
      · obtain ⟨⟨⟨l, θ⟩, t⟩, ⟨-, ht⟩, rfl⟩ := hyO
        rw [hrval _ t (Ioo_subset_Icc_self ht)] at hsk
        by_cases hl : l = B.kept ∨ l = B.slid
        · rcases lt_trichotomy t 0 with h | rfl | h
          · rw [if_neg h.not_ge] at hsk
            exact (B.shell_mem_pants hl (θ := θ) (t := -(1 / 2)) (by norm_num)).2 (by norm_num) hsk
          · exact hXsub hyX (hcores.2 ⟨l, θ, rfl⟩)
          · exact hyPo ((B.shell_mem_pants hl (θ := θ) (t := t) (abs_le.2
              ⟨le_trans (by norm_num) h.le,
              ht.2.le⟩)).1 h)
        · obtain ⟨z, hz, he⟩ := hsk
          exact B.shell_window l (not_or.1 hl).1 (not_or.1 hl).2 _
            (show |if 0 ≤ t then (1 / 2 : ℝ) else -(1 / 2)| < 1 by split_ifs <;> norm_num)
            ⟨z, B.pants_subset_window hz, he⟩
      · rw [hrfix y hyO] at hsk
        obtain ⟨z, ⟨h1, h2, h3⟩, rfl⟩ := hsk
        have hlt : roundForm (B.shape.outLeft - B.δ) (B.shape.outRight + B.δ) z < 0 := by
          rw [PantsShape.roundForm_sub_add]
          nlinarith [B.shape.outLeft_lt, B.shape.old_lt, B.shape.oldRight_lt, B.shape.kept_lt,
            B.shape.keptRight_lt]
        have hnC : B.chart z ∉ C := by
          rintro ⟨u, hu, he⟩
          have hu' : u ∈ B.domain := by
            obtain ⟨-, s1, s2, s3, s4, s5⟩ := B.small
            have := B.shape.outLeft_lt; have := B.shape.old_lt; have := B.shape.oldRight_lt
            have := B.shape.kept_lt; have := B.shape.keptRight_lt
            have hlr : B.shape.outLeft - B.δ < B.shape.outRight + B.δ := by linarith
            refine B.window_subset (B.range_roundCurve_subset_window hlr
              (Or.inl (Or.inl ⟨by linarith, by linarith⟩)) (Or.inr ⟨by linarith, add_le_add le_rfl
                  (le_mul_of_one_le_left hδ.le (by norm_num))⟩) ?_)
            rw [range_roundCurve hlr]
            exact hu
          obtain rfl := B.isDisc.injOn hu'
            (B.window_subset (B.pants_subset_window ⟨h1, h2, h3⟩)) he
          exact hlt.ne hu
        exact hnC (hbd _ hyX (mem_image_of_mem _ ⟨hlt.le, h2, h3⟩) hyPo)
    · obtain ⟨l, ⟨θ, t⟩, ⟨-, ht⟩, he⟩ := mem_iUnion.1 hsk
      obtain ⟨θ', hθ'⟩ := hreduce l θ
      exact hrout y ⟨((l, θ'), t), ⟨mem_univ _, lt_of_lt_of_le (by norm_num) ht.1, ht.2.trans_lt
          (by norm_num)⟩,
        (hθ' t).symm.trans he⟩
  have hxr : r x = x := hrfix x fun h => by
    obtain ⟨l, θ, t, ht, he⟩ := hband h
    exact hx' l θ t ht he
  have hwr : r (D.w m) = D.w m := hrfix _ fun h => by
    obtain ⟨l, θ, t, ht, he⟩ := hband h
    exact hwo l θ t (ht.trans (by norm_num)) he
  have hcorer : X ∩ Poᶜ ⊆ (F '' (univ ×ˢ {(0 : ℝ)}))ᶜ := by
    rintro _ ⟨hy, -⟩ ⟨⟨⟨l, θ⟩, t⟩, ⟨-, rfl⟩, rfl⟩
    exact hXsub hy (hcores.2 ⟨l, θ, rfl⟩)
  have himg := (hsconn.image r (hr.mono hcorer)).subset_connectedComponentIn
    ⟨D.w m, ⟨hm, hwPo⟩, hwr⟩ hmaps.image_subset
    ⟨x, ⟨mem_connectedComponentIn hxc, hx⟩, hxr⟩
  exact fun hcore => hcore (mem_iUnion₂.2 ⟨D.w m, mem_range_self m, himg⟩)

end SlideBase

end FloerAnalysis.HS
