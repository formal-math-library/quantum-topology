/-
The model of the fragments crosses the band of the fragments like a prepared network.
-/
import Canon.DefectTQFT.Proofs.FRS.NormalForm.Bulk.Fragment.Crossing

/-!
# The model in the band of the fragments

With a bend which is straight below the rectangle the model shows in the band the middle line.

## Main results

* `DefectTQFT.FRS.isSpliceable_fragmentModel`: the model can be cut along the frontier.
* `DefectTQFT.FRS.Network.IsPrepared.agreeOn_fragments`: it agrees on the band with a prepared
  network.
-/

open CategoryTheory Set
open RibbonGraphB (level unitSquare)
open scoped Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} {D : Double X}
  {depth : X.carrier → ℝ} {proj : X.carrier → X.carrier}
  {F : ∀ b, BulkFrame X b} {m κ : X.Bulk → ℝ} {a : ℝ → ℝ}

/-- The levels at which the middle line crosses the band. -/
def bandLevels : Set ℝ :=
  Ioo (-(19 / 2)) (-(17 / 2)) ∪ Ioo (13 / 2) (15 / 2)

variable (ha : IsBend a) (h₀ : IsColumnData D F m κ)

/-- The projection of a ribbon of the model. -/
theorem fragmentModel_strand_fst (b : X.Bulk) (r : ExitRibbon) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (r.side = none ∧ (fragmentModel ha h₀).strand (fragmentRibbon ha h₀ b r) s =
        (F b (r.modelCurve a s), 0)) ∨
      (r.side ≠ none ∧ ∃ q ∈ Icc (0 : ℝ) 4 ×ˢ Icc (0 : ℝ) 1,
        ((fragmentModel ha h₀).strand (fragmentRibbon ha h₀ b r) s).1 = F b q) := by
  rw [(fragmentModel_strand ha h₀ b r).1]
  cases hr : r.side with
  | none => exact Or.inl ⟨rfl, by simp [BulkFrame.fragmentStrand, hr]⟩
  | some above =>
    have h := columnProfile_mem_Icc hs
    refine Or.inr ⟨by simp, (columnSlot above * columnProfile s, columnProfile s), ⟨?_, h⟩,
      by simp [BulkFrame.fragmentStrand, hr, BulkFrame.columnStrand]⟩
    cases above <;> simp [columnSlot] <;> constructor <;> linarith [h.1, h.2]

/-- Where a ribbon of the model is in the frame. -/
theorem exists_modelPoint (b : X.Bulk) (r : ExitRibbon) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ∃ q : ℝ × ℝ, q ∈ frameRect ∧ q.1 ∈ Icc (0 : ℝ) 8 ∧
      ((fragmentModel ha h₀).strand (fragmentRibbon ha h₀ b r) s).1 = F b q ∧
      ((r.side = none ∧ q = r.modelCurve a s) ∨ (r.side ≠ none ∧ q.2 ∈ Icc (0 : ℝ) 1)) := by
  rcases fragmentModel_strand_fst ha h₀ b r hs with ⟨hn, he⟩ | ⟨hn, q, hq, he⟩
  · obtain ⟨h1, h2⟩ := r.modelPlace_mem ha (r.modelLevel_mem hs)
    exact ⟨_, r.modelCurve_mem_frameRect ha hs, ⟨by
      show 0 ≤ r.modelPlace a _
      linarith, h2⟩, congrArg Prod.fst he, Or.inl ⟨hn, rfl⟩⟩
  · exact ⟨q, ⟨⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩, by linarith [hq.2.1],
      by linarith [hq.2.2]⟩, ⟨hq.1.1, by linarith [hq.1.2]⟩, he, Or.inr ⟨hn, hq.2⟩⟩

/-- The model leaves the region where its level is outside. -/
theorem mem_fragmentRegion_model (b : X.Bulk) (r : ExitRibbon) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    ((fragmentModel ha h₀).strand (fragmentRibbon ha h₀ b r) s).1 ∈ fragmentRegion F ↔
      r.modelLevel s ∈ Ioo (-9 : ℝ) 7 := by
  obtain ⟨q, hq, hx, he, h⟩ := exists_modelPoint ha h₀ b r hs
  rw [he, mem_fragmentRegion_iff h₀.disjoint ((F b).rect_subset hq)]
  have hx' : q.1 ∈ Ioo (-6 : ℝ) 10 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  rcases h with ⟨-, rfl⟩ | ⟨hn, hy⟩
  · exact ⟨fun h => h.2, fun h => ⟨hx', h⟩⟩
  · have hl := r.modelLevel_mem hs
    refine ⟨fun _ => ?_, fun _ => ⟨hx', by linarith [hy.1], by linarith [hy.2]⟩⟩
    cases r <;> simp [ExitRibbon.side] at hn <;> simp [ExitRibbon.modelSpan] at hl <;>
      constructor <;> linarith [hl.1, hl.2, chartEps_le]

/-- A point of the model in the band. -/
theorem fragmentModel_band_of_mem (hlow : ∀ y ≤ -8, a y = 2)
    (ρ : Fin (fragmentModel ha h₀).graph.ribbons) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (h : ((fragmentModel ha h₀).strand ρ s).1 ∈ fragmentBand F) :
    ∃ (b : X.Bulk) (y : ℝ), y ∈ bandLevels ∧
      (fragmentModel ha h₀).strand ρ s = (F b (2, y), 0) ∧
      (fragmentModel ha h₀).colouring.ribbon ρ = A ∧
      (fragmentModel ha h₀).framing ρ s = (0, 1) ∧
      ∃ l : ℝ, 0 < l ∧ curveVelocity ((fragmentModel ha h₀).strand ρ) s =
        ((F b).diff (2, y) (0, l), 0) := by
  obtain ⟨b, r, rfl⟩ := exists_fragmentRibbon ha h₀ ρ
  obtain ⟨q, hq, hx, he, hcase⟩ := exists_modelPoint ha h₀ b r hs
  obtain ⟨⟨-, h1, h2⟩, h3⟩ := of_mem_fragmentBand h₀.disjoint ((F b).rect_subset hq) (he ▸ h)
  have hy : q.2 ∈ bandLevels := by
    rcases lt_or_ge q.2 (-(17 / 2)) with h' | h'
    · exact Or.inl ⟨h1, h'⟩
    · exact Or.inr ⟨not_le.1 fun h'' => h3 ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, h', h''⟩, h2⟩
  rcases hcase with ⟨hn, hqe⟩ | ⟨-, hq2⟩
  swap
  · rcases hy with hy | hy <;> linarith [hy.1, hy.2, hq2.1, hq2.2]
  have hl := r.modelLevel_mem hs
  have hlev : q.2 = r.modelLevel s := congrArg Prod.snd hqe
  have hr : (r = .into ∧ r.modelLevel s < -(17 / 2)) ∨ (r = .out ∧ 13 / 2 < r.modelLevel s) := by
    have := chartEps_pos
    have := chartEps_le
    rw [hlev] at hy
    rcases hy with hy | hy <;> cases r <;>
      simp only [ExitRibbon.modelSpan, ExitRibbon.levels, mem_Icc] at hl <;>
      first
        | exact Or.inl ⟨rfl, hy.2⟩
        | exact Or.inr ⟨rfl, hy.1⟩
        | (exfalso; linarith [hy.1, hy.2, hl.1, hl.2])
  have hplace : r.modelPlace a (r.modelLevel s) = 2 ∧
      deriv (r.modelPlace a) (r.modelLevel s) = 0 := by
    rcases hr with ⟨rfl, h'⟩ | ⟨rfl, -⟩
    · have hev : (ExitRibbon.into.modelPlace a) =ᶠ[𝓝 (ExitRibbon.into.modelLevel s)]
          fun _ => 2 := by
        filter_upwards [Iio_mem_nhds (show ExitRibbon.into.modelLevel s < -8 by linarith)] with z hz
        exact hlow z (le_of_lt hz)
      exact ⟨hev.eq_of_nhds, hev.deriv_eq.trans (deriv_const _ _)⟩
    · exact ⟨rfl, deriv_const _ _⟩
  have hcurve : r.modelCurve a s = (2, q.2) := Prod.ext hplace.1 hlev.symm
  obtain ⟨hstr, hfr, hcol⟩ := fragmentModel_strand ha h₀ b r
  have hstr' : (fragmentModel ha h₀).strand (fragmentRibbon ha h₀ b r) =
      fun s => (F b (r.modelCurve a s), (0 : ℝ)) := by
    rw [hstr]
    simp [BulkFrame.fragmentStrand, hn]
  refine ⟨b, q.2, hy, by rw [hstr']; simp [hcurve], ?_, ?_,
    r.modelSpan.2 - r.modelSpan.1, sub_pos.2 r.modelSpan_lt, ?_⟩
  · rw [hcol]
    rcases hr with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> rfl
  · rw [hfr]
    simp [BulkFrame.fragmentFraming, hn]
  · have hm := (F b).rect_subset (r.modelCurve_mem_frameRect ha hs)
    have hd := r.hasDerivAt_modelCurve ha s
    have hdiff : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 2) (fun s => F b (r.modelCurve a s))
        (Icc 0 1) s :=
      ((((F b).contMDiffOn.contMDiffAt ((F b).isOpen_dom.mem_nhds hm)).mdifferentiableAt
        (by simp)).comp _ hd.differentiableAt.mdifferentiableAt).mdifferentiableWithinAt
    rw [hstr', curveVelocity_slice hs hdiff]
    refine Prod.ext ?_ rfl
    show _ = (F b).diff (2, q.2) _
    erw [(F b).mfderivWithin_curve hs hd hm]
    rw [hcurve, hplace.2]
    simp

/-- **The model can be cut along the frontier of the region.** -/
theorem isSpliceable_fragmentModel (hlow : ∀ y ≤ -8, a y = 2) :
    (fragmentModel ha h₀).IsSpliceable (fragmentRegion F) (fragmentBand F) where
  coupon c := Or.inl (fragmentModel_plaque_subset ha h₀ c)
  ends ρ := by
    obtain ⟨b, r, rfl⟩ := exists_fragmentRibbon ha h₀ ρ
    suffices key : ∀ e : Bool, ((fragmentModel ha h₀).strand (fragmentRibbon ha h₀ b r)
        (level e)).1 ∉ frontier (fragmentRegion F) from ⟨key false, key true⟩
    intro e h
    have hs : level e ∈ Icc (0 : ℝ) 1 := by cases e <;> simp [level]
    obtain ⟨q, hq, -, he, hcase⟩ := exists_modelPoint ha h₀ b r hs
    obtain ⟨b', q', ⟨hq', hn'⟩, he'⟩ := mem_iUnion.1 (frontier_fragmentRegion_subset h)
    have hq'd : q' ∈ (F b').dom := (F b').rect_subset
      ⟨⟨by linarith [hq'.1.1], by linarith [hq'.1.2]⟩, by linarith [hq'.2.1],
        by linarith [hq'.2.2]⟩
    obtain rfl : b' = b := by
      by_contra hne
      exact (h₀.disjoint b' b hne).ne_of_mem (mem_image_of_mem _ hq'd)
        (mem_image_of_mem _ ((F b).rect_subset hq)) (he'.trans he)
    obtain rfl := (F b').injOn hq'd ((F b').rect_subset hq) (he'.trans he)
    have hnot : ¬ r.modelLevel (level e) ∈ Ioo (-9 : ℝ) 7 := fun hl => by
      rw [← mem_fragmentRegion_model ha h₀ b' r hs] at hl
      exact (isOpen_fragmentRegion F).frontier_eq.subset h |>.2 hl
    rw [r.modelLevel_level] at hnot
    rcases hcase with ⟨-, hc⟩ | ⟨hn, -⟩
    · have hy : r.modelLevel (level e) ∈ Icc (-9 : ℝ) 7 := by
        rw [show r.modelLevel (level e) = q'.2 from (congrArg Prod.snd hc).symm]
        exact hq'.2
      rw [r.modelLevel_level] at hy
      have := chartEps_pos
      have := chartEps_le
      cases r <;> cases e <;>
        simp only [ExitRibbon.modelSpan, ExitRibbon.levels, cond_true, cond_false, mem_Icc,
          mem_Ioo] at hy hnot <;>
        first
          | linarith [hy.1, hy.2]
          | exact hnot ⟨by linarith, by linarith⟩
    · have := chartEps_le
      have := chartEps_pos
      cases r <;> simp [ExitRibbon.side] at hn <;> cases e <;>
        simp only [ExitRibbon.modelSpan, cond_true, cond_false, mem_Ioo] at hnot <;>
        exact hnot ⟨by linarith, by linarith⟩
  interval ρ := by
    obtain ⟨b, r, rfl⟩ := exists_fragmentRibbon ha h₀ ρ
    refine ⟨fun s₁ h₁ s₂ h₂ s hs => ⟨⟨h₁.1.1.trans hs.1, hs.2.trans h₂.1.2⟩, ?_⟩⟩
    have hs01 : s ∈ Icc (0 : ℝ) 1 := ⟨h₁.1.1.trans hs.1, hs.2.trans h₂.1.2⟩
    have g₁ := h₁.2
    have g₂ := h₂.2
    rw [mem_fragmentRegion_model ha h₀ b r h₁.1] at g₁
    rw [mem_fragmentRegion_model ha h₀ b r h₂.1] at g₂
    rw [mem_fragmentRegion_model ha h₀ b r hs01]
    rintro ⟨hlo, hhi⟩
    have hL := sub_pos.2 r.modelSpan_lt
    have m1 : r.modelLevel s₁ ≤ r.modelLevel s := by
      simp only [ExitRibbon.modelLevel]; nlinarith [hs.1]
    have m2 : r.modelLevel s ≤ r.modelLevel s₂ := by
      simp only [ExitRibbon.modelLevel]; nlinarith [hs.2]
    have c1 : r.modelLevel s₁ ≤ -9 := not_lt.1 fun h => g₁ ⟨h, m1.trans_lt hhi⟩
    have c2 : 7 ≤ r.modelLevel s₂ := not_lt.1 fun h => g₂ ⟨hlo.trans_le m2, h⟩
    have := r.modelLevel_mem h₁.1
    have := r.modelLevel_mem h₂.1
    have := chartEps_pos
    have := chartEps_le
    cases r <;> simp only [ExitRibbon.modelSpan, ExitRibbon.levels, mem_Icc] at * <;> linarith
  nontrivial ρ := fun ⟨s₀, hs₀, hout⟩ => by
    obtain ⟨b, r, rfl⟩ := exists_fragmentRibbon ha h₀ ρ
    rw [mem_fragmentRegion_model ha h₀ b r hs₀] at hout
    have hl := r.modelLevel_mem hs₀
    have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
    have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
    obtain ⟨u, v, hu, hv, huv, gu, gv⟩ : ∃ u v, u ∈ Icc (0 : ℝ) 1 ∧ v ∈ Icc (0 : ℝ) 1 ∧ u ≠ v ∧
        r.modelLevel u ∉ Ioo (-9 : ℝ) 7 ∧ r.modelLevel v ∉ Ioo (-9 : ℝ) 7 := by
      have := chartEps_pos
      have := chartEps_le
      cases r
      case into =>
        refine ⟨0, 1 / 100, h0, ⟨by norm_num, by norm_num⟩, by norm_num, fun h => ?_, fun h => ?_⟩
          <;> simp only [ExitRibbon.modelLevel, ExitRibbon.modelSpan, mem_Ioo] at h <;>
          linarith [h.1]
      case out =>
        refine ⟨99 / 100, 1, ⟨by norm_num, by norm_num⟩, h1, by norm_num, fun h => ?_, fun h => ?_⟩
          <;> simp only [ExitRibbon.modelLevel, ExitRibbon.modelSpan, mem_Ioo] at h <;>
          linarith [h.2]
      all_goals
        simp only [ExitRibbon.modelSpan, ExitRibbon.levels, mem_Icc] at hl
        exact absurd (⟨by linarith [hl.1], by linarith [hl.2]⟩ : _ ∈ Ioo (-9 : ℝ) 7) hout
    rw [← mem_fragmentRegion_model ha h₀ b r hu] at gu
    rw [← mem_fragmentRegion_model ha h₀ b r hv] at gv
    exact ⟨u, ⟨hu, gu⟩, v, ⟨hv, gv⟩, huv⟩
  band ρ s hs h := by
    obtain ⟨b, y, -, he, -, hν, -⟩ := fragmentModel_band_of_mem ha h₀ hlow ρ hs h
    exact ⟨by rw [he], hν⟩

/-- At each band level of each frame there is a point of the model. -/
theorem exists_fragmentModel_band (hlow : ∀ y ≤ -8, a y = 2) (b : X.Bulk) {y : ℝ}
    (hy : y ∈ bandLevels) :
    ∃ ρ, ∃ s ∈ Icc (0 : ℝ) 1, (fragmentModel ha h₀).strand ρ s = (F b (2, y), 0) := by
  rcases hy with hy | hy
  · refine ⟨fragmentRibbon ha h₀ b .into, (y + 10) / (49 / 10 + 10),
      ⟨div_nonneg (by linarith [hy.1]) (by norm_num),
        (div_le_one (by norm_num)).2 (by linarith [hy.2])⟩, ?_⟩
    rw [(fragmentModel_strand ha h₀ b .into).1]
    have e : ExitRibbon.into.modelLevel ((y + 10) / (49 / 10 + 10)) = y := by
      simp only [ExitRibbon.modelLevel, ExitRibbon.modelSpan]
      field_simp
      ring
    show (F b (ExitRibbon.into.modelCurve a _), (0 : ℝ)) = _
    rw [ExitRibbon.modelCurve, e]
    show (F b (a y, y), (0 : ℝ)) = _
    rw [hlow y (by linarith [hy.2])]
  · refine ⟨fragmentRibbon ha h₀ b .out, (y - 63 / 20) / (8 - 63 / 20),
      ⟨div_nonneg (by linarith [hy.1]) (by norm_num),
        (div_le_one (by norm_num)).2 (by linarith [hy.2])⟩, ?_⟩
    rw [(fragmentModel_strand ha h₀ b .out).1]
    have e : ExitRibbon.out.modelLevel ((y - 63 / 20) / (8 - 63 / 20)) = y := by
      simp only [ExitRibbon.modelLevel, ExitRibbon.modelSpan]
      field_simp
      ring
    show (F b (ExitRibbon.out.modelCurve a _), (0 : ℝ)) = _
    rw [ExitRibbon.modelCurve, e]
    rfl

omit [RightRigidCategory C] in
/-- The place `(2, y)` at a band level is in the band. -/
theorem mem_fragmentBand_middle (b : X.Bulk) {y : ℝ} (hy : y ∈ bandLevels) :
    ((2, y) : ℝ × ℝ) ∈ frameRect ∧ F b (2, y) ∈ fragmentBand F := by
  have h1 : y ∈ Ioo (-(19 / 2) : ℝ) (15 / 2) ∧ y ∉ Icc (-(17 / 2) : ℝ) (13 / 2) := by
    rcases hy with hy | hy <;>
      exact ⟨⟨by linarith [hy.1, hy.2], by linarith [hy.1, hy.2]⟩,
        fun h => by linarith [h.1, h.2, hy.1, hy.2]⟩
  exact ⟨⟨⟨by norm_num, by norm_num⟩, by linarith [h1.1.1], by linarith [h1.1.2]⟩,
    mem_iUnion.2 ⟨b, _, ⟨⟨⟨by norm_num, by norm_num⟩, h1.1⟩, fun h => h1.2 h.2⟩, rfl⟩⟩

omit [RightRigidCategory C] in
/-- The height is positive on the band. -/
theorem IsColumnData.height_pos_band (h₀ : IsColumnData D F m κ) :
    ∀ x ∈ fragmentBand F, 0 < D.height x := by
  intro x hx
  obtain ⟨b, q, hq, rfl⟩ := mem_iUnion.1 hx
  exact (sq_nonneg (m b)).trans_lt (h₀.below b q (fragmentRect_subset
    ⟨Ioo_subset_Icc_self hq.1.1, Ioo_subset_Icc_self hq.1.2⟩))

omit [RightRigidCategory C] in
/-- A place of the middle line at a band level is at one level of one frame. -/
theorem middle_unique (h₀ : IsColumnData D F m κ) {b b' : X.Bulk} {y y' : ℝ}
    (hy : y ∈ bandLevels) (hy' : y' ∈ bandLevels) (he : F b (2, y) = F b' (2, y')) :
    b = b' ∧ y = y' := by
  obtain ⟨h1, -⟩ := mem_fragmentBand_middle (F := F) b hy
  obtain ⟨h2, -⟩ := mem_fragmentBand_middle (F := F) b' hy'
  obtain rfl : b = b' := by
    by_contra hne
    exact (h₀.disjoint b b' hne).ne_of_mem (mem_image_of_mem _ ((F b).rect_subset h1))
      (mem_image_of_mem _ ((F b').rect_subset h2)) he
  exact ⟨rfl, congrArg Prod.snd ((F b).injOn ((F b).rect_subset h1) ((F b).rect_subset h2) he)⟩

namespace Network

variable (F) in
/-- The ribbon points of the middle lines at the band levels. -/
def middlePoints : Set (Σ x : X.carrier × ℝ, TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x ×
    TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x × C) :=
  {z | ∃ (b : X.Bulk), ∃ y ∈ bandLevels, ∃ α > (0 : ℝ), ∃ β > (0 : ℝ), ∃ γ : ℝ,
    z = ⟨(F b (2, y), 0), α • (((F b).diff (2, y) (0, 1), 0) : EuclideanSpace ℝ (Fin 2) × ℝ),
      β • ((0, 1) : EuclideanSpace ℝ (Fin 2) × ℝ) +
        γ • (((F b).diff (2, y) (0, 1), 0) : EuclideanSpace ℝ (Fin 2) × ℝ), A⟩}

variable {K N : Network X}

/-- A network which shows in the band the middle lines, running up. -/
theorem bandFigure_eq (h₀ : IsColumnData D F m κ)
    (h1 : ∀ (r : Fin K.graph.ribbons), ∀ s ∈ Icc (0 : ℝ) 1,
      (K.strand r s).1 ∈ fragmentBand F → ∃ (b : X.Bulk) (y : ℝ), y ∈ bandLevels ∧
        K.strand r s = (F b (2, y), 0) ∧ K.colouring.ribbon r = A ∧ K.framing r s = (0, 1) ∧
        ∃ l : ℝ, 0 < l ∧ curveVelocity (K.strand r) s = ((F b).diff (2, y) (0, l), 0))
    (h2 : ∀ (b : X.Bulk), ∀ y ∈ bandLevels, ∃ r, ∃ s ∈ Icc (0 : ℝ) 1,
      K.strand r s = (F b (2, y), 0)) :
    {z ∈ K.strandFigure D.height | z.1.1 ∈ fragmentBand F} = middlePoints F := by
  refine Subset.antisymm ?_ ?_
  · rintro z ⟨⟨r, s, hs, -, α, hα, β, hβ, γ, rfl⟩, hz⟩
    obtain ⟨b, y, hy, he, hA, hν, l, hl, hv⟩ := h1 r s hs hz
    refine ⟨b, y, hy, α * l, mul_pos hα hl, β, hβ, γ * l, ?_⟩
    rw [he, hA, hν, hv]
    simp [Prod.smul_mk, mul_smul, ← map_smul]
  · rintro z ⟨b, y, hy, α, hα, β, hβ, γ, rfl⟩
    obtain ⟨-, hb⟩ := mem_fragmentBand_middle (F := F) b hy
    obtain ⟨r, s, hs, hf⟩ := h2 b y hy
    obtain ⟨b', y', hy', he, hA, hν, l, hl, hv⟩ := h1 r s hs (by rw [hf]; exact hb)
    obtain ⟨rfl, rfl⟩ := middle_unique h₀ hy hy' (congrArg Prod.fst (hf.symm.trans he))
    refine ⟨⟨r, s, hs, ?_, α / l, div_pos hα hl, β, hβ, γ / l, ?_⟩, hb⟩
    · rw [hf]
      simpa using h₀.height_pos_band _ hb
    · rw [hf, hA, hν, hv]
      simp [Prod.smul_mk, ← map_smul, hl.ne']

/-- **The model and a prepared network agree on the band.** -/
theorem IsPrepared.agreeOn_fragments (hN : N.IsPrepared D depth proj F)
    (hcol : N.HasStandardColumns D F m κ) (hlow : ∀ y ≤ -8, a y = 2) :
    AgreeOn D.height (fragmentModel ha h₀) N.unpaired (fragmentBand F) := by
  have e1 := bandFigure_eq (K := fragmentModel ha h₀) h₀
    (fun ρ s hs h => fragmentModel_band_of_mem ha h₀ hlow ρ hs h)
    fun b y hy => exists_fragmentModel_band ha h₀ hlow b hy
  have e2 := bandFigure_eq (K := N) h₀
    (fun r s hs h => by
      obtain ⟨hr, b, y, he, hy, hA, hν, hv⟩ := hN.band_of_mem hcol hs h
      exact ⟨b, y, hy, Prod.ext he (hN.slice r hr s hs), hA, hν, hv⟩)
    fun b y hy => by
      obtain ⟨c, hk, -⟩ := hN.assembled.2.1 b
      obtain ⟨u, m', v, t, hlb, hlt, -⟩ := exists_fieldRibbons hk (hN.assembled.1 c)
      obtain ⟨e, r, hr, hspan, hne, hne'⟩ : ∃ (e : Bool) (r : Fin N.graph.ribbons),
          (N.graph.legs c !e)[if e then 1 else 0]? = some (r, e) ∧ y ∈ middleSpan e ∧
            y ≠ -12 ∧ y ≠ 10 := by
        rcases hy with hy | hy
        · exact ⟨true, m', by simp [hlb], by
            simp only [middleSpan, if_true, mem_Icc]; constructor <;> linarith [hy.1, hy.2],
            by linarith [hy.1], by linarith [hy.2]⟩
        · exact ⟨false, t, by simp [hlt], by
            simp only [middleSpan, Bool.false_eq_true, if_false, mem_Icc]
            constructor <;> linarith [hy.1, hy.2], by linarith [hy.1], by linarith [hy.2]⟩
      obtain ⟨-, -, hmid⟩ := hN.exists_middle hk e hr
      obtain ⟨s, hs, -, -, hf, -⟩ := hmid y hspan hne hne'
      exact ⟨r, s, hs, hf⟩
  refine ⟨e1.trans (e2.symm.trans rfl), ?_⟩
  have hempty : ∀ {K : Network X}, (∀ c, Disjoint (K.plaque c '' unitSquare) (fragmentBand F)) →
      {w ∈ K.couponFigure | ∃ q, (w.1 q).1 ∈ fragmentBand F} = ∅ := by
    intro K hK
    refine eq_empty_iff_forall_notMem.2 fun w ⟨⟨c, _, ρ, hρ, _⟩, q, hq⟩ => ?_
    rw [hρ q] at hq
    exact (hK c).ne_of_mem (mem_image_of_mem _ (ρ q).2) hq rfl
  refine (hempty (K := fragmentModel ha h₀) fun c => ?_).trans
    (hempty (K := N.unpaired) fun c => ?_).symm
  · obtain ⟨b, d, rfl⟩ := exists_fragmentCoupon ha h₀ c
    rw [(fragmentModel_plaque ha h₀ b d).1, disjoint_left]
    rintro _ ⟨q, hq, rfl⟩ hmem
    obtain ⟨h1, h2⟩ := d.modelSquare_mem hq
    refine (of_mem_fragmentBand h₀.disjoint ((F b).rect_subset
      (d.modelSquare_mem_frameRect hq)) hmem).2 ?_
    have := chartEps_pos
    have := chartEps_le
    cases d <;> simp only [ExitCoupon.rect, mem_Icc] at h1 h2 <;>
      exact ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, by linarith [h2.1], by linarith [h2.2]⟩
  · show Disjoint (N.plaque c '' unitSquare) _
    refine disjoint_left.2 fun x hx hmem => ?_
    obtain ⟨b, q, hq, rfl⟩ := mem_iUnion.1 hmem
    have hqr : q ∈ frameRect :=
      fragmentRect_subset ⟨Ioo_subset_Icc_self hq.1.1, Ioo_subset_Icc_self hq.1.2⟩
    by_cases hk : N.kind c = .bulkField b
    · obtain ⟨p, hp, he⟩ := hx
      rw [(hN.clear b).field c hk p hp] at he
      have hin : ((4 * p.1, 1 + p.2) : ℝ × ℝ) ∈ Icc (-(11 / 2) : ℝ) 9 ×ˢ
          Icc (-(17 / 2) : ℝ) (13 / 2) :=
        ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, by linarith [hp.2.1], by linarith [hp.2.2]⟩
      rw [(F b).injOn ((F b).rect_subset (prod_mono (Icc_subset_Icc (by norm_num) (by norm_num))
        (Icc_subset_Icc (by norm_num) (by norm_num)) hin)) ((F b).rect_subset hqr) he] at hin
      exact hq.2 hin
    · exact ((hN.clear b).coupon c hk).ne_of_mem hx (mem_image_of_mem _ hqr) rfl

include ha h₀ in
/-- **The two networks are spliceable and agree on the band around the frontier.** -/
theorem IsPrepared.isSpliceable_fragments (hN : N.IsPrepared D depth proj F)
    (hcol : N.HasStandardColumns D F m κ) (hlow : ∀ y ≤ -8, a y = 2) :
    (fragmentModel ha h₀).IsSpliceable (fragmentRegion F) (fragmentBand F) ∧
      N.unpaired.IsSpliceable (fragmentRegion F) (fragmentBand F) ∧
      frontier (fragmentRegion F) ⊆ fragmentBand F ∧
      (∀ x ∈ fragmentBand F, 0 < D.height x) ∧
      AgreeOn D.height (fragmentModel ha h₀) N.unpaired (fragmentBand F) :=
  ⟨isSpliceable_fragmentModel ha h₀ hlow, hN.isSpliceable_unpaired hcol,
    frontier_fragmentRegion_subset_band, h₀.height_pos_band,
    hN.agreeOn_fragments ha h₀ hcol hlow⟩

end Network

end DefectTQFT.FRS
