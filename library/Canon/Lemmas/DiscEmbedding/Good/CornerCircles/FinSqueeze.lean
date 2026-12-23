/-
Filled corners squeeze onto their free edges.
-/
import Canon.Lemmas.DiscEmbedding.Good.CornerCircles.Fins
import Canon.Lemmas.DiscEmbedding.Grope.Collapse.Storey

/-!
# A filled corner squeezes onto its free edges

The double point loop of a pair runs along the row and the two straight sides of the filled
corner; the circle of the corner runs along the row and the curved corner.  The filled corner is
the region between the sides and the curved corner, so moving across it along the bisector
squeezes it onto the corner and chords through finitely many given points.  It meets the discs
only in the double point loop and the circle only in the corner.

## Main definitions and results

* `DiscEmbedding.PlumbedDiscs.CornerPlan.rowLoop`: the double point loop in the disc.
* `DiscEmbedding.PlumbedDiscs.CornerPlan.corner`: the curved corner in the manifold.
* `DiscEmbedding.PlumbedDiscs.CornerPlan.exists_starConvex_param`: a fin is a disc.
* `DiscEmbedding.PlumbedDiscs.CornerPlan.fin_inter_range_loop`: a fin meets its circle in the
  corner.
* `DiscEmbedding.PlumbedDiscs.CornerPlan.exists_squeezesOnto_fin`: the squeeze across a corner.
-/

open Set Metric Function Filter Complex
open scoped Manifold ContDiff Topology unitInterval

noncomputable section

namespace DiscEmbedding

theorem monotone_cornerFoot : Monotone cornerFoot :=
  monotone_of_deriv_nonneg (contDiff_cornerFoot.differentiable (by simp)) deriv_cornerFoot_nonneg

theorem cornerFoot_zero : cornerFoot 0 = 0 := cornerFoot_of_nonpos le_rfl

theorem cornerFoot_one : cornerFoot 1 = 1 := cornerFoot_of_le (by norm_num)

/-- The difference of the two feet runs through all reals, and has a continuous inverse. -/
theorem exists_cornerSum_inverse :
    ∃ T : ℝ → ℝ, Continuous T ∧ ∀ u, cornerFoot (T u) - cornerFoot (1 - T u) = u := by
  set g : ℝ → ℝ := fun τ => cornerFoot τ - cornerFoot (1 - τ) with hg
  have hg1 : ∀ τ, 1 ≤ τ → g τ = τ := fun τ h => by
    simp [hg, cornerFoot_of_le (show 1 / 4 ≤ τ by linarith),
      cornerFoot_of_nonpos (show 1 - τ ≤ 0 by linarith)]
  have hg0 : ∀ τ, τ ≤ 0 → g τ = -(1 - τ) := fun τ h => by
    simp [hg, cornerFoot_of_le (show 1 / 4 ≤ 1 - τ by linarith), cornerFoot_of_nonpos h]
  have hc : Continuous g := by
    have := contDiff_cornerFoot.continuous
    rw [hg]; fun_prop
  have hs : Surjective g := fun u => by
    have ha := abs_le.1 (le_refl |u|)
    obtain ⟨τ, -, hτ⟩ := intermediate_value_Icc (show -|u| ≤ |u| + 1 by linarith [abs_nonneg u])
      hc.continuousOn (show u ∈ Icc (g (-|u|)) (g (|u| + 1)) by
        rw [hg1 (|u| + 1) (by linarith [abs_nonneg u]), hg0 (-|u|) (by linarith [abs_nonneg u])]
        constructor <;> linarith)
    exact ⟨τ, hτ⟩
  set e := strictMono_cornerSum.orderIsoOfSurjective g hs
  exact ⟨e.symm, e.symm.continuous, fun u => e.apply_symm_apply u⟩

namespace PlumbedDiscs.CornerPlan

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] {ι : Type*}
  {C : PlumbedDiscs J M ι} (P : C.CornerPlan) {pq : (ι × ℂ) × (ι × ℂ)}

/-- The loop at a double point along its row and the two straight sides of the filled corner. -/
def rowLoop (pq : (ι × ℂ) × (ι × ℂ)) : Set M :=
  (fun r : ℝ => C.toFun pq.1.1 (P.move pq.1.1 (P.start pq + r), 0)) '' Icc 0 P.len

/-- The curved corner of a pair, in the manifold. -/
def corner (pq : (ι × ℂ) × (ι × ℂ)) : Set M :=
  (fun p : ℂ × ℂ => C.toFun pq.1.1 ((pq.1.2, 0) + p)) '' (P.cornerPlace '' Icc 0 1)

/-- The region of a filled corner in the coordinates of its box. -/
private def region : Set (ℂ × ℂ) :=
  (fun u : ℝ × ℝ => u.1 • P.cornerPlace u.2) '' (Icc 0 1 ×ˢ Icc 0 1)

private theorem fin_eq_image (pq : (ι × ℂ) × (ι × ℂ)) :
    P.fin pq = (fun p : ℂ × ℂ => C.toFun pq.1.1 ((pq.1.2, 0) + p)) '' P.region := by
  rw [region, image_image]
  rfl

private theorem isCompact_region : IsCompact P.region := by
  refine (isCompact_Icc.prod isCompact_Icc).image ?_
  have := contDiff_cornerFoot.continuous
  unfold cornerPlace
  fun_prop

private theorem starConvex_region : StarConvex ℝ (0 : ℂ × ℂ) P.region := by
  rintro _ ⟨⟨s, τ⟩, ⟨hs, hτ⟩, rfl⟩ a b ha hb hab
  exact ⟨(b * s, τ), ⟨⟨mul_nonneg hb hs.1, mul_le_one₀ (by linarith) hs.1 hs.2⟩, hτ⟩,
    by simp [mul_smul]⟩

private theorem region_subset_ball : P.region ⊆ ball 0 (8 * P.scale) := by
  rintro _ ⟨⟨s, τ⟩, ⟨hs, hτ⟩, rfl⟩
  exact mem_ball_zero_iff.2
    ((P.smul_cornerPlace_bounds hs hτ).1.trans_lt (by linarith [P.scale_pos.1]))

private theorem cornerPlace_mem_region {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    P.cornerPlace τ ∈ P.region :=
  ⟨(1, τ), ⟨right_mem_Icc.2 zero_le_one, hτ⟩, one_smul _ _⟩

/-- The region is bounded by the axes and the graph of the sum of the coordinates over their
difference. -/
private theorem mem_region_iff {T : ℝ → ℝ}
    (hT : ∀ u, cornerFoot (T u) - cornerFoot (1 - T u) = u) {p : ℂ × ℂ} :
    p ∈ P.region ↔ p.1.im = 0 ∧ p.2.im = 0 ∧ 0 ≤ p.1.re ∧ p.2.re ≤ 0 ∧
      |p.1.re + p.2.re| ≤ P.scale ∧
      p.1.re - p.2.re ≤ P.scale * (cornerFoot (T ((p.1.re + p.2.re) / P.scale)) +
        cornerFoot (1 - T ((p.1.re + p.2.re) / P.scale))) := by
  have ht := P.scale_pos.1
  constructor
  · rintro ⟨⟨s, τ⟩, ⟨hs, hτ⟩, rfl⟩
    set f := cornerFoot τ
    set g := cornerFoot (1 - τ)
    have hf : 0 ≤ f := cornerFoot_nonneg _
    have hg : 0 ≤ g := cornerFoot_nonneg _
    have hf1 : f ≤ 1 := cornerFoot_one ▸ monotone_cornerFoot hτ.2
    have hg1 : g ≤ 1 := cornerFoot_one ▸ monotone_cornerFoot (by linarith [hτ.1])
    have e : ((s • P.cornerPlace τ).1.re + (s • P.cornerPlace τ).2.re) / P.scale = s * (f - g) := by
      simp [cornerPlace, f, g]
      field_simp
      ring
    refine ⟨by simp [cornerPlace], by simp [cornerPlace], ?_, ?_, ?_, ?_⟩
    · simpa [cornerPlace] using mul_nonneg hs.1 (mul_nonneg ht.le hf)
    · simpa [cornerPlace] using mul_nonneg hs.1 (mul_nonneg ht.le hg)
    · rw [show (s • P.cornerPlace τ).1.re + (s • P.cornerPlace τ).2.re = P.scale * (s * (f - g)) by
        rw [← e]; field_simp, abs_mul, abs_of_pos ht, abs_mul, abs_of_nonneg hs.1]
      exact mul_le_of_le_one_right ht.le (mul_le_one₀ hs.2 (abs_nonneg _)
        (abs_le.2 ⟨by linarith, by linarith⟩))
    · rw [e]
      set τ' := T (s * (f - g)) with hτ'
      have hk := hT (s * (f - g))
      rw [← hτ'] at hk
      have key : s * f + s * g ≤ cornerFoot τ' + cornerFoot (1 - τ') := by
        have hsf : s * f ≤ f := mul_le_of_le_one_left hf hs.2
        have hsg : s * g ≤ g := mul_le_of_le_one_left hg hs.2
        rcases le_total τ τ' with h | h
        · have := monotone_cornerFoot h
          linarith
        · have := monotone_cornerFoot (show 1 - τ ≤ 1 - τ' by linarith)
          linarith
      calc (s • P.cornerPlace τ).1.re - (s • P.cornerPlace τ).2.re
          = P.scale * (s * f + s * g) := by simp [cornerPlace, f, g]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left key ht.le
  · rintro ⟨h1, h2, hx, hy, hu, hw⟩
    set x := p.1.re
    set y := -p.2.re
    have hp : p = ((x : ℂ), ((-y : ℝ) : ℂ)) :=
      Prod.ext (Complex.ext (by simp [x]) (by simp [h1])) (Complex.ext (by simp [y]) (by simp [h2]))
    have hy' : 0 ≤ y := by simp only [y]; linarith
    rcases eq_or_lt_of_le (add_nonneg hx hy') with h0 | h0
    · exact ⟨(0, 0), ⟨left_mem_Icc.2 zero_le_one, left_mem_Icc.2 zero_le_one⟩, by
        rw [hp, show x = 0 by linarith, show y = 0 by linarith]; simp [Prod.zero_eq_mk]⟩
    have hc : Continuous fun τ => x * cornerFoot (1 - τ) - y * cornerFoot τ := by
      have := contDiff_cornerFoot.continuous
      fun_prop
    obtain ⟨τ, hτ, he⟩ := intermediate_value_Icc' zero_le_one hc.continuousOn
      (show (0 : ℝ) ∈ Icc _ _ from ⟨by simp [cornerFoot_zero, cornerFoot_one]; linarith,
        by simpa [cornerFoot_zero, cornerFoot_one] using hx⟩)
    simp only at he
    set f := cornerFoot τ
    set g := cornerFoot (1 - τ)
    have hf : 0 ≤ f := cornerFoot_nonneg _
    have hg : 0 ≤ g := cornerFoot_nonneg _
    have hfg : 0 < f + g := by
      rcases hτ.1.eq_or_lt with h | h
      · simp [f, g, ← h, cornerFoot_zero, cornerFoot_one]
      · linarith [cornerFoot_pos h]
    set s := (x + y) / (P.scale * (f + g)) with hs
    have hsx : s * (P.scale * f) = x := by
      rw [hs]; field_simp; linear_combination -he
    have hsy : s * (P.scale * g) = y := by
      rw [hs]; field_simp; linear_combination he
    refine ⟨(s, τ), ⟨⟨by positivity, not_lt.1 fun hlt => ?_⟩, hτ⟩, ?_⟩
    · have hu' : (p.1.re + p.2.re) / P.scale = s * (f - g) := by
        rw [show p.2.re = -y by simp [y], show p.1.re = x from rfl, ← hsx, ← hsy]
        field_simp
        ring
      rw [hu'] at hw
      rw [show p.1.re + p.2.re = x - y by simp [x, y], abs_le] at hu
      set τ' := T (s * (f - g)) with hτ'
      have hk := hT (s * (f - g))
      rw [← hτ'] at hk
      have hwk : s * f + s * g ≤ cornerFoot τ' + cornerFoot (1 - τ') := by
        refine le_of_mul_le_mul_left (le_of_eq_of_le ?_ hw) ht
        rw [show p.2.re = -y by simp [y]]
        linarith
      rcases le_total τ τ' with h | h
      · have hle := monotone_cornerFoot (show 1 - τ' ≤ 1 - τ by linarith)
        rcases hg.eq_or_lt with hg0 | hg0
        · obtain rfl : τ = 1 := hτ.2.antisymm (not_lt.1 fun h' =>
            (cornerFoot_pos (show 0 < 1 - τ by linarith)).ne hg0)
          have : f = 1 := cornerFoot_one
          simp only at hlt
          nlinarith [mul_pos (sub_pos.2 hlt) ht]
        · nlinarith
      · have hle := monotone_cornerFoot h
        rcases hf.eq_or_lt with hf0 | hf0
        · obtain rfl : τ = 0 := hτ.1.antisymm' (not_lt.1 fun h' => (cornerFoot_pos h').ne hf0)
          have : g = 1 := by simp [g, cornerFoot_one]
          simp only at hlt
          nlinarith [mul_pos (sub_pos.2 hlt) ht]
        · nlinarith
    · rw [hp]
      simp only [cornerPlace, Prod.smul_mk, Complex.real_smul, ← ofReal_mul]
      simp only [mul_neg, hsx, hsy, f, g]

/-- **The planar squeeze.** -/
private theorem exists_squeezesOnto_region {F : Set (ℂ × ℂ)} (hF : F.Finite)
    (hFR : F ⊆ P.region) :
    ∃ A, IsArcUnion 𝓘(ℝ, ℂ × ℂ) A ∧ A ⊆ P.region ∧ F ⊆ A ∧
      (A ∩ P.cornerPlace '' Icc 0 1).Finite ∧
      (A ∩ {p : ℂ × ℂ | p.1 = 0 ∨ p.2 = 0}).Finite ∧
      SqueezesOnto 𝓘(ℝ, ℂ × ℂ) P.region (P.cornerPlace '' Icc 0 1 ∪ A) := by
  classical
  have ht := P.scale_pos.1
  obtain ⟨T, hTc, hT⟩ := exists_cornerSum_inverse
  set H : ℝ → ℝ := fun u =>
    P.scale * (cornerFoot (T (u / P.scale)) + cornerFoot (1 - T (u / P.scale))) with hH
  set diag : ℂ × ℂ → ℝ := fun p => p.1.re + p.2.re with hdiag
  set height : ℂ × ℂ → ℝ := fun p => p.1.re - p.2.re with hheight
  set pt : ℝ → ℝ → ℂ × ℂ := fun a w => ((((w + a) / 2 : ℝ) : ℂ), (((a - w) / 2 : ℝ) : ℂ)) with hpt
  have hiff : ∀ p, p ∈ P.region ↔ p.1.im = 0 ∧ p.2.im = 0 ∧ 0 ≤ p.1.re ∧ p.2.re ≤ 0 ∧
      |diag p| ≤ P.scale ∧ height p ≤ H (diag p) := fun p => P.mem_region_iff hT
  have hle : ∀ p ∈ P.region, height p ∈ Icc |diag p| (H (diag p)) ∧ p = pt (diag p) (height p) := by
    intro p hp
    obtain ⟨h1, h2, h3, h4, -, h6⟩ := (hiff p).1 hp
    refine ⟨⟨abs_le.2 ⟨by simp [hdiag, hheight]; linarith, by simp [hdiag, hheight]; linarith⟩, h6⟩,
      Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_)⟩ <;>
      simp [hpt, hdiag, hheight, h1, h2]
  have hptm : ∀ a w, diag (pt a w) = a ∧ height (pt a w) = w := fun a w => by
    constructor <;> simp [hdiag, hheight, hpt] <;> ring
  have hHt : ∀ p ∈ P.region, H (diag p) ≤ P.scale := fun p hp => by
    obtain ⟨-, -, -, -, hu, -⟩ := (hiff p).1 hp
    set τ := T (diag p / P.scale)
    have hk := hT (diag p / P.scale)
    have hu' : diag p / P.scale ∈ Icc (-1 : ℝ) 1 := by
      rw [abs_le] at hu
      exact ⟨(le_div_iff₀ ht).2 (by linarith), (div_le_one ht).2 hu.2⟩
    have h0 : 0 ≤ τ := strictMono_cornerSum.le_iff_le.1 (show _ - _ ≤ _ by
      rw [hk]; simpa [cornerFoot_zero, cornerFoot_one] using hu'.1)
    have h1 : τ ≤ 1 := strictMono_cornerSum.le_iff_le.1 (show _ ≤ _ - _ by
      rw [hk]; simpa [cornerFoot_zero, cornerFoot_one] using hu'.2)
    exact mul_le_of_le_one_right ht.le (by
      linarith [cornerFoot_le_self h0, cornerFoot_le_self (sub_nonneg.2 h1)])
  -- the chords through the given points
  set s : Finset ℝ := (hF.image diag).toFinset
  have hs : ∀ a ∈ s, ∃ p ∈ F, diag p = a := fun a ha => by simpa [s] using ha
  set A : Set (ℂ × ℂ) := ⋃ a ∈ s, pt a '' Icc |a| (H a) with hA
  have hAR : A ⊆ P.region := by
    refine iUnion₂_subset fun a ha => ?_
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨p, hp, rfl⟩ := hs a ha
    obtain ⟨h1, h2⟩ := abs_le.1 hw.1
    refine (hiff _).2 ⟨by simp [hpt], by simp [hpt], by simp [hpt]; linarith,
      by simp [hpt]; linarith, ?_, ?_⟩
    · rw [(hptm _ _).1]; exact ((hiff p).1 (hFR hp)).2.2.2.2.1
    · rw [(hptm _ _).1, (hptm _ _).2]; exact hw.2
  have harc : IsArcUnion 𝓘(ℝ, ℂ × ℂ) A := by
    refine IsArcUnion.biUnion s (fun a ha => ?_) fun a _ b _ hab => ?_
    · obtain ⟨p, hp, rfl⟩ := hs a ha
      have hd : ∀ w, HasDerivAt (pt (diag p)) (((2⁻¹ : ℝ) : ℂ), ((-2⁻¹ : ℝ) : ℂ)) w := fun w => by
        refine ((((hasDerivAt_id w).add_const (diag p)).div_const 2).ofReal_comp.prodMk
          (((hasDerivAt_id w).const_sub (diag p)).div_const 2).ofReal_comp).congr_deriv ?_
        simp
        norm_num
      refine isArcUnion_image_Icc ((hle p (hFR hp)).1.1.trans (hle p (hFR hp)).1.2)
        (contDiff_infty_iff_deriv.2 ⟨fun w => (hd w).differentiableAt, ?_⟩)
        (fun w _ w' _ h => by simpa [(hptm _ _).2] using congrArg height h)
        fun w _ => by rw [(hd w).deriv]; simp
      rw [funext fun w => (hd w).deriv]
      exact contDiff_const
    · refine finite_empty.subset ?_
      rintro _ ⟨⟨w, -, rfl⟩, w', -, he⟩
      exact hab (by simpa [(hptm _ _).1] using congrArg diag he.symm)
  have hpl : ∀ τ, (P.cornerPlace τ) =
      pt (diag (P.cornerPlace τ)) (height (P.cornerPlace τ)) := fun τ =>
    Prod.ext (Complex.ext (by simp [cornerPlace, hpt, hdiag, hheight]; ring)
      (by simp [cornerPlace, hpt])) (Complex.ext (by simp [cornerPlace, hpt, hdiag, hheight]; ring)
      (by simp [cornerPlace, hpt]))
  have hH' : ∀ τ, H (diag (P.cornerPlace τ)) = height (P.cornerPlace τ) := fun τ => by
    have he : diag (P.cornerPlace τ) / P.scale = cornerFoot τ - cornerFoot (1 - τ) := by
      simp [hdiag, cornerPlace]; field_simp; ring
    have : T (diag (P.cornerPlace τ) / P.scale) = τ := strictMono_cornerSum.injective (by
      simpa [he] using hT (diag (P.cornerPlace τ) / P.scale))
    simp only [hH, this]
    simp [hheight, cornerPlace]
    ring
  have hdiagA : ∀ p ∈ A, diag p ∈ s := by
    intro p hp
    obtain ⟨a, ha, w, -, rfl⟩ := mem_iUnion₂.1 hp
    rwa [(hptm a w).1]
  refine ⟨A, harc, hAR, fun p hp => mem_iUnion₂.2 ⟨diag p, by simpa [s] using mem_image_of_mem _ hp,
    height p, (hle p (hFR hp)).1, (hle p (hFR hp)).2.symm⟩, ?_, ?_, ?_⟩
  · refine (s.finite_toSet.image fun a => pt a (H a)).subset ?_
    rintro _ ⟨hp, τ, -, rfl⟩
    exact ⟨_, hdiagA _ hp, by simp only [hH']; exact (hpl τ).symm⟩
  · refine (s.finite_toSet.image fun a => pt a |a|).subset ?_
    rintro p ⟨hp, hax⟩
    refine ⟨_, hdiagA p hp, ((hle p (hAR hp)).2.trans (congrArg (pt _) ?_)).symm⟩
    obtain ⟨-, -, hx, hy, -, -⟩ := (hiff p).1 (hAR hp)
    rcases hax with h | h <;> simp [hdiag, hheight, h] <;>
      [rw [abs_of_nonpos hy]; rw [abs_of_nonneg hx]]
  -- the squeeze
  set v : ℂ × ℂ := (((2⁻¹ : ℝ) : ℂ), ((-2⁻¹ : ℝ) : ℂ))
  have hvd : ∀ z : ℂ × ℂ, ∀ r : ℝ, diag (z + r • v) = diag z ∧ height (z + r • v) = height z + r :=
    fun z r => by constructor <;> simp [hdiag, hheight, v] <;> ring
  set B : ℕ → ℝ → ℝ := fun n u => ∑ a ∈ s, max 0 (1 - (n : ℝ) * |u - a|) with hB
  have hB0 : ∀ n u, 0 ≤ B n u := fun n u => Finset.sum_nonneg fun a _ => le_max_left _ _
  set dn : ℕ → ℂ × ℂ → ℝ := fun n p => H (diag p) - height p - P.scale * B n (diag p) with hdn
  have hdc : ∀ n, Continuous (dn n) := fun n => by
    have := contDiff_cornerFoot.continuous
    simp only [hdn, hB, hH, hdiag, hheight]
    fun_prop
  have hmono : ∀ m n, m ≤ n → ∀ z, dn m z ≤ dn n z := fun m n hmn z =>
    sub_le_sub_left (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ =>
      max_le_max le_rfl (sub_le_sub_left (mul_le_mul_of_nonneg_right (by exact_mod_cast hmn)
        (abs_nonneg _)) _)) ht.le) _
  have hstay : ∀ n, ∀ z ∈ P.region, ∀ r ∈ Icc (0 : ℝ) (dn n z),
      z + r • v ∈ P.region ∧ dn n (z + r • v) = dn n z - r := by
    intro n z hz r hr
    obtain ⟨h1, h2, h3, h4, h5, -⟩ := (hiff z).1 hz
    obtain ⟨e1, e2⟩ := hvd z r
    refine ⟨(hiff _).2 ⟨by simp [v, h1], by simp [v, h2], by simp [v]; linarith [hr.1],
      by simp [v]; linarith [hr.1], by rwa [e1], ?_⟩, by simp only [hdn, e1, e2]; ring⟩
    rw [e1, e2]
    have := mul_nonneg ht.le (hB0 n (diag z))
    simp only [hdn] at hr
    linarith [hr.2]
  have hL : {z ∈ P.region | ∀ n, dn n z ≤ 0} = P.cornerPlace '' Icc 0 1 ∪ A := by
    ext z
    constructor
    · rintro ⟨hz, hall⟩
      obtain ⟨hI, hzp⟩ := hle z hz
      by_cases hzs : diag z ∈ s
      · exact Or.inr (mem_iUnion₂.2 ⟨_, hzs, _, hI, hzp.symm⟩)
      obtain ⟨n, hn⟩ := ((Finset.eventually_all s).2 fun a ha => (tendsto_natCast_atTop_atTop
        (R := ℝ)).atTop_mul_const (abs_pos.2 (sub_ne_zero.2 fun h : diag z = a => hzs (h ▸ ha)))
          |>.eventually_ge_atTop 1).exists
      have hBz : B n (diag z) = 0 :=
        Finset.sum_eq_zero fun a ha => max_eq_left (by linarith [hn a ha])
      have hzH : height z = H (diag z) := le_antisymm hI.2 (by
        have := hall n
        simp only [hdn, hBz] at this
        linarith)
      left
      obtain ⟨⟨r, τ⟩, ⟨hr, hτ⟩, rfl⟩ := hz
      set u := diag (r • P.cornerPlace τ)
      set τ' := T (u / P.scale)
      have hk := hT (u / P.scale)
      have hu5 := abs_le.1 ((hiff _).1 ⟨_, ⟨hr, hτ⟩, rfl⟩).2.2.2.2.1
      refine ⟨τ', ⟨strictMono_cornerSum.le_iff_le.1 (show _ - _ ≤ _ by
        rw [hk]; simp [cornerFoot_zero, cornerFoot_one]; rw [le_div_iff₀ ht]; linarith [hu5.1]),
        strictMono_cornerSum.le_iff_le.1 (show _ ≤ _ - _ by
        rw [hk]; simp [cornerFoot_zero, cornerFoot_one]; rw [div_le_one ht]; exact hu5.2)⟩, ?_⟩
      refine (hpl τ').trans (Eq.trans ?_ hzp.symm)
      have e1 : diag (P.cornerPlace τ') = u := by
        rw [show diag (P.cornerPlace τ') = P.scale * (u / P.scale) by
          rw [← hk]; simp [hdiag, cornerPlace]; ring]
        field_simp
      rw [e1]
      congr 1
      rw [hzH, ← hH' τ', e1]
    · rintro (⟨τ, hτ, rfl⟩ | hz)
      · refine ⟨P.cornerPlace_mem_region hτ, fun n => ?_⟩
        simp only [hdn, hH' τ]
        linarith [mul_nonneg ht.le (hB0 n (diag (P.cornerPlace τ)))]
      · refine ⟨hAR hz, fun n => ?_⟩
        have h1 : 1 ≤ B n (diag z) := le_trans (by simp)
          (Finset.single_le_sum (f := fun a => max 0 (1 - (n : ℝ) * |diag z - a|))
            (fun a _ => le_max_left _ _) (hdiagA z hz))
        have h2 := hHt z (hAR hz)
        have h3 := (abs_nonneg _).trans (hle z (hAR hz)).1.1
        simp only [hdn]
        nlinarith
  have hsq := squeezesOnto_of_distance (P := fun r z => z + r • v) (v := fun _ => v)
    contDiff_const (fun z => by simp)
    (fun z => contDiff_const.add (contDiff_id.smul contDiff_const))
    (fun r z => by simpa using ((hasDerivAt_id r).smul_const v).const_add z)
    P.isCompact_region hdc hmono hstay
  rwa [hL] at hsq

theorem corner_subset_fin (pq : (ι × ℂ) × (ι × ℂ)) : P.corner pq ⊆ P.fin pq := by
  rw [fin_eq_image]
  exact image_mono (image_subset_iff.2 fun _ hτ => P.cornerPlace_mem_region hτ)

theorem isPathConnected_corner (h : pq ∈ C.pairs) : IsPathConnected (P.corner pq) := by
  have hfoot := contDiff_cornerFoot.continuous
  refine (((convex_Icc (0 : ℝ) 1).isPathConnected ⟨0, by simp⟩).image' ?_).image'
    ((C.contMDiffOn pq.1.1).continuousOn.comp (continuous_const.add continuous_id).continuousOn ?_)
  · unfold cornerPlace; fun_prop
  · rintro _ ⟨τ, hτ, rfl⟩
    exact P.box_subset_domain h
      (mem_ball_zero_iff.1 (P.region_subset_ball (P.cornerPlace_mem_region hτ)))

/-- The place `σ` after the start of a row is the place `σ` of the box on the first sheet. -/
theorem row_eq_fst (h : pq ∈ C.pairs) {r : ℝ} (hr : |r| < 8 * P.scale) :
    C.toFun pq.1.1 (P.move pq.1.1 (P.start pq + r), 0) =
      C.toFun pq.1.1 ((pq.1.2, 0) + ((r : ℂ), 0)) := by
  rw [P.move_fst pq h _ (by simpa using hr), Prod.mk_add_mk, add_zero]

/-- The places before the end of a row are the places of the box on the second sheet. -/
theorem row_eq_snd (h : pq ∈ C.pairs) {r : ℝ} (hr : |r| < 8 * P.scale) :
    C.toFun pq.1.1 (P.move pq.1.1 (P.start pq + (P.len + r : ℝ)), 0) =
      C.toFun pq.1.1 ((pq.1.2, 0) + (0, (r : ℂ))) := by
  have hr' : ‖(r : ℂ)‖ < 8 * P.scale := by simpa using hr
  have hfl : sheetFlip (C.sign pq) (r : ℂ) = r := by cases C.sign pq <;> simp [sheetFlip]
  rw [ofReal_add, ← add_assoc, P.move_snd pq h _ hr',
    toFun_box_eq_snd h (by simpa using C.radius_pos)
    (hr'.trans_le P.scale_pos.2.1), sheetFlip_zero, hfl, P.self pq h]

/-- A point of a filled corner on the discs lies on its two sides. -/
private theorem axis_of_mem_support (h : pq ∈ C.pairs) {p : ℂ × ℂ} (hp : p ∈ P.region)
    (hm : C.toFun pq.1.1 ((pq.1.2, 0) + p) ∈ C.support) : p.1 = 0 ∨ p.2 = 0 := by
  by_contra hne
  rw [not_or] at hne
  obtain ⟨h1, h2⟩ := max_lt_iff.1 (mem_ball_zero_iff.1 (P.region_subset_ball hp))
  refine box_notMem_support h (h1.trans_le P.scale_pos.2.1) (h2.trans_le P.scale_pos.2.1)
    hne.1 hne.2 ?_
  simpa [Prod.add_def] using hm

/-- A filled corner is the injective image of a compact star shaped region of its box. -/
theorem exists_starConvex_param (h : pq ∈ C.pairs) :
    ∃ S : Set (ℂ × ℂ), IsCompact S ∧ StarConvex ℝ 0 S ∧ S.Nonempty ∧
      LocallyPathConnectedSpace ↥S ∧ S ⊆ ball 0 (8 * P.scale) ∧
      InjOn (fun p : ℂ × ℂ => C.toFun pq.1.1 ((pq.1.2, 0) + p)) S ∧
      (fun p : ℂ × ℂ => C.toFun pq.1.1 ((pq.1.2, 0) + p)) '' S = P.fin pq := by
  refine ⟨P.region, P.isCompact_region, P.starConvex_region,
    ⟨_, P.cornerPlace_mem_region (left_mem_Icc.2 zero_le_one)⟩, ?_, P.region_subset_ball,
    (P.injOn_smallBox h).mono P.region_subset_ball, (P.fin_eq_image pq).symm⟩
  have := (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace
  have := ((convex_Icc (0 : ℝ) 1).prod (convex_Icc (0 : ℝ) 1)).locallyPathConnectedSpace
  have : CompactSpace ↥(Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_Icc.prod isCompact_Icc)
  have hc : Continuous fun u : ℝ × ℝ => u.1 • P.cornerPlace u.2 := by
    have := contDiff_cornerFoot.continuous
    unfold cornerPlace
    fun_prop
  exact (Topology.IsQuotientMap.of_surjective_continuous
    (imageFactorization_surjective (f := fun u : ℝ × ℝ => u.1 • P.cornerPlace u.2)
      (s := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
    ((hc.comp continuous_subtype_val).subtype_mk _)).locallyPathConnectedSpace

/-- **A filled corner meets the discs only in the double point loop.** -/
theorem fin_inter_support_subset (h : pq ∈ C.pairs) :
    P.fin pq ∩ C.support ⊆ P.rowLoop pq := by
  rintro _ ⟨hf, hs⟩
  rw [fin_eq_image] at hf
  obtain ⟨p, hp, rfl⟩ := hf
  obtain ⟨ht, htr, htl⟩ := P.scale_pos
  obtain ⟨⟨s, τ⟩, ⟨hsI, hτ⟩, hsp⟩ := id hp
  have hb := P.smul_cornerPlace_bounds hsI hτ
  simp only at hsp hb
  rw [hsp] at hb
  obtain ⟨hn, him, him', -⟩ := hb
  obtain ⟨hre, hre'⟩ : 0 ≤ p.1.re ∧ p.2.re ≤ 0 := by
    obtain ⟨T, -, hT⟩ := exists_cornerSum_inverse
    obtain ⟨-, -, h3, h4, -, -⟩ := (P.mem_region_iff hT).1 hp
    exact ⟨h3, h4⟩
  obtain ⟨hn1, hn2⟩ := max_le_iff.1 hn
  rcases P.axis_of_mem_support h hp hs with h0 | h0
  · have hb : |p.2.re| ≤ P.scale := (abs_re_le_norm _).trans hn2
    refine ⟨P.len + p.2.re, ⟨by linarith [abs_le.1 hb], by linarith⟩, ?_⟩
    simp only
    rw [P.row_eq_snd h (by linarith), show (p.2.re : ℂ) = p.2 from Complex.ext rfl him'.symm, ← h0]
  · have ha : |p.1.re| ≤ P.scale := (abs_re_le_norm _).trans hn1
    refine ⟨p.1.re, ⟨hre, by linarith [abs_le.1 ha]⟩, ?_⟩
    simp only
    rw [P.row_eq_fst h (by linarith), show (p.1.re : ℂ) = p.1 from Complex.ext rfl him.symm, ← h0]

theorem rowLoop_subset_disc (h : pq ∈ C.pairs) : P.rowLoop pq ⊆ C.disc pq.1.1 := by
  rintro _ ⟨r, hr, rfl⟩
  exact ⟨_, mem_closedBall_zero_iff.2 (P.norm_lt pq h r hr).le, rfl⟩

private theorem continuousOn_row (h : pq ∈ C.pairs) :
    ContinuousOn (fun r : ℝ => C.toFun pq.1.1 (P.move pq.1.1 (P.start pq + r), 0))
      (Icc 0 P.len) :=
  (C.contMDiffOn pq.1.1).continuousOn.comp
    (((P.contDiff _).continuous.comp (by fun_prop)).prodMk continuous_const).continuousOn
    fun r hr => ⟨mem_ball_zero_iff.2 ((P.norm_lt pq h r hr).trans one_lt_two),
      mem_ball_self C.radius_pos⟩

theorem isCompact_rowLoop (h : pq ∈ C.pairs) : IsCompact (P.rowLoop pq) :=
  isCompact_Icc.image_of_continuousOn (P.continuousOn_row h)

theorem isPathConnected_rowLoop (h : pq ∈ C.pairs) : IsPathConnected (P.rowLoop pq) :=
  ((convex_Icc (0 : ℝ) P.len).isPathConnected
    ⟨0, left_mem_Icc.2 (by linarith [P.scale_pos.1, P.scale_pos.2.2])⟩).image'
    (P.continuousOn_row h)

/-- The corner lies on the circle. -/
theorem corner_subset_range_loop (h : pq ∈ C.pairs) :
    P.corner pq ⊆ range fun x : ℝ => P.loop pq ((x : ℂ), 0) := by
  rintro _ ⟨_, ⟨τ, hτ, rfl⟩, rfl⟩
  refine ⟨(τ + 2) / 4, ?_⟩
  simp only
  rw [P.loop_line_box h (n := 0) (by constructor <;> push_cast <;> linarith [hτ.1, hτ.2]),
    show 4 * ((τ + 2) / 4 - ((0 : ℤ) : ℝ)) - 2 = τ by push_cast; ring]
  rfl

/-- **The double point loop lies on the filled corner and the circle.** -/
theorem rowLoop_subset (h : pq ∈ C.pairs) :
    P.rowLoop pq ⊆ P.fin pq ∪ range fun x : ℝ => P.loop pq ((x : ℂ), 0) := by
  rintro _ ⟨r, hr, rfl⟩
  obtain ⟨ht, htr, htl⟩ := P.scale_pos
  rw [fin_eq_image]
  simp only
  rcases le_or_gt r P.scale with h1 | h1
  · left
    refine ⟨_, ⟨(r / P.scale, 1), ⟨⟨div_nonneg hr.1 ht.le, (div_le_one ht).2 h1⟩,
      right_mem_Icc.2 zero_le_one⟩, rfl⟩, ?_⟩
    rw [P.row_eq_fst h (abs_lt.2 ⟨by linarith [hr.1], by linarith⟩)]
    simp [cornerPlace, cornerFoot_zero, cornerFoot_one, ht.ne']
  rcases le_or_gt (P.len - P.scale) r with h2 | h2
  · left
    refine ⟨_, ⟨((P.len - r) / P.scale, 0), ⟨⟨div_nonneg (by linarith [hr.2]) ht.le,
      (div_le_one ht).2 (by linarith)⟩, left_mem_Icc.2 zero_le_one⟩, rfl⟩, ?_⟩
    conv_rhs => rw [show r = P.len + (r - P.len) by ring,
      P.row_eq_snd h (abs_lt.2 ⟨by linarith, by linarith [hr.2]⟩)]
    simp [cornerPlace, cornerFoot_zero, cornerFoot_one, ht.ne']
  right
  rcases lt_or_ge r (2 * P.scale) with h3 | h3
  · refine ⟨(r / P.scale + 2) / 4, ?_⟩
    have hr1 : 1 ≤ r / P.scale := (one_le_div ht).2 h1.le
    have hr2 : r / P.scale ≤ 2 := (div_le_iff₀ ht).2 h3.le
    simp only
    rw [P.loop_line_box h (n := 0) (by constructor <;> push_cast <;> linarith),
      show 4 * ((r / P.scale + 2) / 4 - ((0 : ℤ) : ℝ)) - 2 = r / P.scale by push_cast; ring,
      cornerFoot_of_le (by linarith), cornerFoot_of_nonpos (by linarith : 1 - r / P.scale ≤ 0),
      P.row_eq_fst h (abs_lt.2 ⟨by linarith [hr.1], by linarith⟩)]
    simp [mul_div_cancel₀, ht.ne']
  rcases lt_or_ge (P.len - 2 * P.scale) r with h4 | h4
  · set u := (r - P.len) / P.scale with hu
    have hu1 : -2 < u := (lt_div_iff₀ ht).2 (by linarith)
    have hu2 : u ≤ -1 := (div_le_iff₀ ht).2 (by linarith)
    refine ⟨(1 + u + 2) / 4, ?_⟩
    simp only
    rw [P.loop_line_box h (n := 0) (by constructor <;> push_cast <;> linarith),
      show 4 * ((1 + u + 2) / 4 - ((0 : ℤ) : ℝ)) - 2 = 1 + u by push_cast; ring,
      cornerFoot_of_le (by linarith : 1 / 4 ≤ 1 - (1 + u)), cornerFoot_of_nonpos (by linarith),
      show r = P.len + (r - P.len) by ring,
      P.row_eq_snd h (abs_lt.2 ⟨by linarith, by linarith [hr.2]⟩)]
    simp [hu, mul_div_cancel₀, ht.ne']
  obtain ⟨x, hx, hxr⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1 / 4)
    (contDiff_stripPos P.scale P.len).continuous.continuousOn
    (show r ∈ Icc _ _ by
      rw [stripPos_of_le _ _ (by norm_num), stripPos_of_ge _ _ (by norm_num)]
      constructor <;> linarith)
  refine ⟨x, ?_⟩
  simp only
  rw [P.loop_line_row h (n := 0) (by constructor <;> push_cast <;> linarith [hx.1, hx.2]),
    show x - ((0 : ℤ) : ℝ) = x by push_cast; ring, hxr]

/-- **A filled corner meets its circle in the corner.** -/
theorem fin_inter_range_loop (h : pq ∈ C.pairs) :
    P.fin pq ∩ (range fun x : ℝ => P.loop pq ((x : ℂ), 0)) = P.corner pq := by
  refine Subset.antisymm ?_
    (subset_inter (P.corner_subset_fin pq) (P.corner_subset_range_loop h))
  rintro _ ⟨hf, x, rfl⟩
  rw [fin_eq_image] at hf
  obtain ⟨p, hp, he⟩ := hf
  obtain ⟨ht, htr, htl⟩ := P.scale_pos
  obtain ⟨⟨s, τ⟩, ⟨hsI, hτ⟩, hsp⟩ := id hp
  have hb := P.smul_cornerPlace_bounds hsI hτ
  simp only at hsp hb
  rw [hsp] at hb
  obtain ⟨hn, -, -, hch⟩ := hb
  obtain ⟨hn1, hn2⟩ := max_le_iff.1 hn
  simp only at he
  rcases row_or_box x with ⟨n, hx⟩ | ⟨n, hx⟩
  · rw [P.loop_line_row h (n := n) ⟨by linarith [hx.1], by linarith [hx.2]⟩] at he
    obtain ⟨hσ1, hσ2⟩ := P.stripPos_mem hx
    rcases (P.box_ne_row h h ⟨hσ1, hσ2⟩ (a := p.1) (b := p.2) (by linarith) (by linarith)
      (by simpa using he)).2 with ⟨-, ha⟩ | ⟨-, hb⟩
    · rw [ha, norm_real, Real.norm_eq_abs] at hn1
      linarith [le_abs_self (stripPos P.scale P.len (x - n))]
    · rw [← norm_sheetFlip (C.sign pq), hb, norm_real, Real.norm_eq_abs] at hn2
      linarith [neg_abs_le (stripPos P.scale P.len (x - n) - P.len)]
  · set u := 4 * (x - n) - 2 with hu
    obtain ⟨hb1, hb2⟩ := P.norm_box_lt (τ := u) ⟨by linarith [hx.1], by linarith [hx.2]⟩
    rw [P.loop_line_box h (n := n) ⟨hx.1, by linarith [hx.2]⟩] at he
    have hp' := P.injOn_smallBox h (P.region_subset_ball hp)
      (mem_ball_zero_iff.2 (max_lt hb1 hb2)) he
    have hsum : cornerFoot u + cornerFoot (1 - u) ≤ 1 := by
      rw [hp'] at hch
      simp only [ofReal_re] at hch
      nlinarith
    refine ⟨p, ⟨u, ⟨not_lt.1 fun h' => ?_, not_lt.1 fun h' => ?_⟩, hp'.symm⟩, ?_⟩
    · rw [cornerFoot_of_le (τ := 1 - u) (by linarith)] at hsum
      linarith [cornerFoot_nonneg u]
    · rw [cornerFoot_of_le (τ := u) (by linarith)] at hsum
      linarith [cornerFoot_nonneg (1 - u)]
    · simp only
      rw [P.loop_line_box h (n := n) ⟨hx.1, by linarith [hx.2]⟩]
      exact he

/-- The filled corners of two pairs are disjoint. -/
theorem disjoint_fin {pq' : (ι × ℂ) × (ι × ℂ)} (h : pq ∈ C.pairs) (h' : pq' ∈ C.pairs)
    (hne : pq ≠ pq') : Disjoint (P.fin pq) (P.fin pq') := by
  refine disjoint_left.2 fun y hy hy' => ?_
  rw [fin_eq_image] at hy
  obtain ⟨p, hp, rfl⟩ := hy
  exact hne (P.exists_eq_smul_of_mem_fin h h' (mem_ball_zero_iff.1 (P.region_subset_ball hp)) hy').1

variable [T2Space M] [CompleteSpace EM] [IsManifold J ∞ M]

/-- **A filled corner squeezes across** onto the corner and arcs through any given finitely many
of its points, which meet the double point loop and the corner finitely often. -/
theorem exists_squeezesOnto_fin (h : pq ∈ C.pairs) {F : Set M} (hF : F.Finite)
    (hFf : F ⊆ P.fin pq) :
    ∃ A, IsArcUnion J A ∧ A ⊆ P.fin pq ∧ F ⊆ A ∧ (A ∩ P.corner pq).Finite ∧
      (A ∩ P.rowLoop pq).Finite ∧ SqueezesOnto J (P.fin pq) (P.corner pq ∪ A) := by
  set q : ℂ × ℂ → M := fun p => C.toFun pq.1.1 ((pq.1.2, 0) + p) with hq
  have hinj : InjOn q P.region := (P.injOn_smallBox h).mono P.region_subset_ball
  rw [fin_eq_image] at hFf ⊢
  have hF' : (P.region ∩ q ⁻¹' F).Finite :=
    Finite.of_finite_image (hF.subset (by rintro _ ⟨p, hp, rfl⟩; exact hp.2))
      (hinj.mono inter_subset_left)
  obtain ⟨A, hA, hAR, hFA, hAc, hAa, hsq⟩ := P.exists_squeezesOnto_region hF' inter_subset_left
  let e : (ℂ × ℂ) ≃ₘ⟮𝓘(ℝ, ℂ × ℂ), 𝓘(ℝ, ℂ × ℂ)⟯ (ℂ × ℂ) :=
    { toEquiv := Equiv.addLeft (pq.1.2, (0 : ℂ))
      contMDiff_toFun := (contDiff_const.add contDiff_id).contMDiff
      contMDiff_invFun := (contDiff_const.add contDiff_id).contMDiff }
  have hd : ∀ z ∈ ball (0 : ℂ × ℂ) (8 * P.scale),
      IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) J ∞ q z := fun z hz =>
    (e.isLocalDiffeomorph z).comp J M
      (C.isLocalDiffeomorphAt_toFun pq.1.1 (P.box_subset_domain h (mem_ball_zero_iff.1 hz)))
  refine ⟨q '' A, hA.image (fun x hx => (hd x (P.region_subset_ball (hAR hx))).contMDiffAt)
      (fun x hx => ?_) (finite_empty.subset ?_), image_mono hAR, fun y hy => ?_, ?_, ?_, ?_⟩
  · exact ((hd x (P.region_subset_ball (hAR hx))).mfderivToContinuousLinearEquiv
      (by simp)).injective
  · rintro x ⟨hx, y, hy, hne, he⟩
    exact hne (hinj (hAR hy) (hAR hx) he)
  · obtain ⟨p, hp, rfl⟩ := hFf hy
    exact mem_image_of_mem q (hFA ⟨hp, hy⟩)
  · refine (hAc.image q).subset ?_
    rintro _ ⟨⟨a, ha, rfl⟩, b, ⟨τ, hτ, rfl⟩, he⟩
    exact ⟨_, ⟨ha, τ, hτ, hinj (P.cornerPlace_mem_region hτ) (hAR ha) he⟩, rfl⟩
  · refine (hAa.image q).subset ?_
    rintro _ ⟨⟨a, ha, rfl⟩, hm⟩
    exact ⟨a, ⟨ha, P.axis_of_mem_support h (hAR ha)
      (mem_iUnion.2 ⟨pq.1.1, P.rowLoop_subset_disc h hm⟩)⟩, rfl⟩
  · have hsub : P.cornerPlace '' Icc 0 1 ∪ A ⊆ P.region :=
      union_subset (image_subset_iff.2 fun _ hτ => P.cornerPlace_mem_region hτ) hAR
    have := hsq.image_of_injOn P.isCompact_region hinj isOpen_ball P.region_subset_ball hd hsub
    rwa [image_union] at this

end PlumbedDiscs.CornerPlan

end DiscEmbedding
