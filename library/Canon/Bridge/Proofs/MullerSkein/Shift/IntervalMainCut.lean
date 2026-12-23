/-
A line parallel to a collared edge which the bands next to it cross once each.
-/
import Canon.Lemmas.Skein.EndNormal.Main
import Canon.Lemmas.Skein.MullerShift.StripChart
import Canon.Lemmas.Skein.TangleEnds
import Canon.Skein.TangleLift

/-!
# A line next to a collared edge crossed once by each end

Let the bands of a boundary tangle, apart from the band `j`, leave the edge `x = 0` of a collar as
vertical ribbons over cores along which `x` increases.  For small `c` the line `x = c` meets the
closed bands and these bands in one vertical segment for each of these ends, transversally and
at different heights.

## Main results

* `Skein.IntervalMain.exists_cut`.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Skein.KRel

noncomputable section

namespace Skein.IntervalMain

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [T2Space S]
  {n m : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}
  {κ : Icc (0 : ℝ) 1 × ℝ → S} {k : S → ℝ × ℝ} {ke : ℝ × ℝ → S}

omit [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] in
/-- The first coordinate of a point of the collar. -/
theorem fst_coord (hk : IsStripChart (κ '' {z | (z.1 : ℝ) < 1}) k ke)
    (hke : ∀ z : Icc (0 : ℝ) 1 × ℝ, (z.1 : ℝ) < 1 → ke ((z.1 : ℝ), z.2) = κ z)
    {z : Icc (0 : ℝ) 1 × ℝ} (hz : (z.1 : ℝ) < 1) : (k (κ z)).1 = z.1 := by
  rw [← hke z hz, (hk.ofCoord_mem ((z.1 : ℝ), z.2) ⟨⟨z.1.2.1, hz⟩, mem_univ _⟩).2]

omit [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] in
/-- **A line crossed once by each end.**  Let `P` be the set of the ends over `x = 0` of the
bands other than `j`.  If near each of them the band is the vertical ribbon over its core and
the coordinate `x` of the core has positive derivative there, then some line `x = c₁`, `c₁ ≤ c₀`,
is crossed by these bands at one parameter `τ` for each end of `P` only, vertically and
transversally, at distinct heights, and no closed band meets it. -/
theorem exists_cut (hinj : Injective κ) (hκc : Continuous κ) (hclosed : IsClosedMap κ)
    (hk : IsStripChart (κ '' {z | (z.1 : ℝ) < 1}) k ke)
    (hke : ∀ z : Icc (0 : ℝ) 1 × ℝ, (z.1 : ℝ) < 1 → ke ((z.1 : ℝ), z.2) = κ z)
    (hbd : ∀ z, (z.1 : ℝ) < 1 → (κ z ∈ (𝓡∂ 2).boundary S ↔ (z.1 : ℝ) = 0))
    (hconn : IsPreconnected (κ '' {z | (z.1 : ℝ) = 0}))
    (hp : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) c a) (j : Fin m)
    (P : Set (Fin m × Bool))
    (hP : ∀ q, q ∈ P ↔ q.1 ≠ j ∧ (a q.1 (fromEnd q.2 0, 0)).1 ∈ κ '' {z | (z.1 : ℝ) = 0})
    {ρ : ℝ} (hρ : 0 < ρ)
    (hnew : ∀ q ∈ P, ∃ (w : ℝ) (g : ℝ → ℝ), 0 < w ∧ w ≤ 1 / 4 ∧ ContDiffAt ℝ ∞ g 0 ∧ g 0 = 0 ∧
      0 < deriv g 0 ∧ ∀ τ ∈ Icc (0 : ℝ) w,
        (∃ z : Icc (0 : ℝ) 1 × ℝ, (z.1 : ℝ) = g τ ∧ κ z = (a q.1 (fromEnd q.2 τ, 0)).1) ∧
        ∀ s ∈ Icc (-1 : ℝ) 1, a q.1 (fromEnd q.2 τ, s) =
          ((a q.1 (fromEnd q.2 τ, 0)).1, (a q.1 (fromEnd q.2 τ, 0)).2 + ρ * s))
    {c₀ : ℝ} (hc₀ : 0 < c₀) :
    ∃ c₁ ∈ Ioc (0 : ℝ) c₀, ∃ τ : Fin m × Bool → ℝ,
      (∀ i p, p.2 ∈ Icc (-1 : ℝ) 1 → (c i p).1 ∉ κ '' {z | (z.1 : ℝ) = c₁}) ∧
      (∀ q ∈ P, τ q ∈ Ioo (0 : ℝ) (1 / 4) ∧ ∀ s ∈ Icc (-1 : ℝ) 1,
        (a q.1 (fromEnd q.2 (τ q), s)).1 ∈ κ '' {z | (z.1 : ℝ) = c₁} ∧
        IsVerticalCrossing (𝓡∂ 2) (κ '' {z | (z.1 : ℝ) = c₁}) (a q.1)
          (fromEnd q.2 (τ q), s)) ∧
      (∀ i, i ≠ j → ∀ p ∈ bandRect, (a i p).1 ∈ κ '' {z | (z.1 : ℝ) = c₁} →
        ∃ e, (i, e) ∈ P ∧ p.1 = fromEnd e (τ (i, e))) ∧
      ∀ q ∈ P, ∀ q' ∈ P, ∀ s ∈ Icc (-1 : ℝ) 1, ∀ s' ∈ Icc (-1 : ℝ) 1,
        (a q.1 (fromEnd q.2 (τ q), s)).2 = (a q'.1 (fromEnd q'.2 (τ q'), s')).2 →
          q = q' ∧ s = s' := by
  classical
  set E : Set S := κ '' {z | (z.1 : ℝ) = 0} with hE
  have hEb : E ⊆ (𝓡∂ 2).boundary S := by
    rintro _ ⟨z, hz, rfl⟩
    exact (hbd z (by rw [show (z.1 : ℝ) = 0 from hz]; norm_num)).2 hz
  have hend0 : ∀ e, fromEnd e 0 ∈ Icc (0 : ℝ) 1 := fun e =>
    fromEnd_mem_Icc e ⟨le_rfl, zero_le_one⟩
  have h00 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, zero_le_one⟩
  choose! w g hw hw4 hg hg0 hg' hwin using hnew
  -- the heights at the ends differ by more than the width
  set H : Fin m × Bool → ℝ → ℝ := fun q τ => (a q.1 (fromEnd q.2 τ, 0)).2 with hH
  have hgap : ∀ q ∈ P, ∀ q' ∈ P, q ≠ q' → 2 * ρ < |H q 0 - H q' 0| := by
    intro q hq q' hq' hne
    by_contra hle
    rw [not_lt, abs_le] at hle
    obtain ⟨s, hs, s', hs', he⟩ : ∃ s ∈ Icc (-1 : ℝ) 1, ∃ s' ∈ Icc (-1 : ℝ) 1,
        H q 0 + ρ * s = H q' 0 + ρ * s' := by
      have hd : |(H q' 0 - H q 0) / (2 * ρ)| ≤ 1 := by
        rw [abs_div, div_le_one (by positivity), abs_of_pos (by positivity : 0 < 2 * ρ), abs_le]
        constructor <;> linarith
      refine ⟨(H q' 0 - H q 0) / (2 * ρ), abs_le.1 hd, -((H q' 0 - H q 0) / (2 * ρ)),
        abs_le.1 (by rwa [abs_neg]), ?_⟩
      field_simp
      ring
    have hr := (hwin q hq 0 ⟨le_rfl, (hw q hq).le⟩).2 s hs
    have hr' := (hwin q' hq' 0 ⟨le_rfl, (hw q' hq').le⟩).2 s' hs'
    have hm : (fromEnd q.2 0, s) ∈ bandRect := ⟨hend0 _, hs⟩
    have hm' : (fromEnd q'.2 0, s') ∈ bandRect := ⟨hend0 _, hs'⟩
    have hEq : (a q.1 (fromEnd q.2 0, s)).1 ∈ E := by rw [hr]; exact ((hP q).1 hq).2
    have hEq' : (a q'.1 (fromEnd q'.2 0, s')).1 ∈ E := by rw [hr']; exact ((hP q').1 hq').2
    have hcomp : connectedComponentIn ((𝓡∂ 2).boundary S) (a q.1 (fromEnd q.2 0, s)).1 =
        connectedComponentIn ((𝓡∂ 2).boundary S) (a q'.1 (fromEnd q'.2 0, s')).1 :=
      connectedComponentIn_eq (hconn.subset_connectedComponentIn hEq hEb hEq')
    have hpt := hp.2.2.2 _ (Or.inr (mem_iUnion.2 ⟨q.1, _, hm, rfl⟩)) _
      (Or.inr (mem_iUnion.2 ⟨q'.1, _, hm', rfl⟩))
      (TangleStack.mem_boundary_prod_real_iff.2 (hEb hEq))
      (TangleStack.mem_boundary_prod_real_iff.2 (hEb hEq')) hcomp (by rw [hr, hr']; exact he)
    obtain ⟨h1, h2⟩ := hp.1.2.2.2.1 q.1 q'.1 _ hm _ hm' hpt
    refine hne (Prod.ext h1 ?_)
    have h3 : fromEnd q.2 0 = fromEnd q'.2 0 := congrArg Prod.fst h2
    revert h3
    cases q.2 <;> cases q'.2 <;> simp
  obtain ⟨γ, hγ, hγgap⟩ : ∃ γ : ℝ, 0 < γ ∧
      ∀ q ∈ P, ∀ q' ∈ P, q ≠ q' → 2 * ρ + 2 * γ < |H q 0 - H q' 0| := by
    have hev : ∀ᶠ γ in 𝓝 (0 : ℝ), ∀ q q', q ∈ P → q' ∈ P → q ≠ q' →
        2 * ρ + 2 * γ < |H q 0 - H q' 0| := by
      refine eventually_all.2 fun q => eventually_all.2 fun q' => ?_
      by_cases h : q ∈ P ∧ q' ∈ P ∧ q ≠ q'
      · have hc : Continuous fun γ : ℝ => 2 * ρ + 2 * γ := by fun_prop
        exact ((hc.tendsto 0).eventually (gt_mem_nhds (by
          simpa using hgap q h.1 q' h.2.1 h.2.2))).mono fun γ hγ _ _ _ => hγ
      · exact Eventually.of_forall fun γ h1 h2 h3 => absurd ⟨h1, h2, h3⟩ h
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
    refine ⟨ε / 2, half_pos hε, fun q hq q' hq' hne => hball ?_ q q' hq hq' hne⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]
    exact half_lt_self hε
  -- one window for all the ends
  obtain ⟨δ, hδ, hδP⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ q ∈ P, δ ≤ w q ∧ ∀ τ ∈ Icc (0 : ℝ) δ,
      DifferentiableAt ℝ (g q) τ ∧ 0 < deriv (g q) τ ∧ g q τ < 1 ∧
        |H q τ - H q 0| < γ := by
    have hev : ∀ᶠ τ in 𝓝 (0 : ℝ), ∀ q, q ∈ P → τ < w q ∧ DifferentiableAt ℝ (g q) τ ∧
        0 < deriv (g q) τ ∧ g q τ < 1 ∧ (0 ≤ τ → |H q τ - H q 0| < γ) := by
      refine eventually_all.2 fun q => ?_
      by_cases hq : q ∈ P
      · obtain ⟨u, hu, hgu⟩ := (hg q hq).contDiffOn (m := 1) (by simp) (by simp)
        obtain ⟨u', hu'u, hu'o, hu'0⟩ := mem_nhds_iff.1 hu
        have hgu' : ContDiffOn ℝ 1 (g q) u' := hgu.mono hu'u
        have h1 : ∀ᶠ τ in 𝓝 (0 : ℝ), τ ∈ u' := hu'o.mem_nhds hu'0
        have h2 : ∀ᶠ τ in 𝓝 (0 : ℝ), 0 < deriv (g q) τ :=
          ((hgu'.continuousOn_deriv_of_isOpen hu'o le_rfl).continuousAt
            (hu'o.mem_nhds hu'0)).eventually (lt_mem_nhds (hg' q hq))
        have h3 : ∀ᶠ τ in 𝓝 (0 : ℝ), g q τ < 1 :=
          (hg q hq).continuousAt.eventually (gt_mem_nhds (by rw [hg0 q hq]; exact one_pos))
        have h4 : ∀ᶠ τ in 𝓝[Icc (0 : ℝ) 1] 0, |H q τ - H q 0| < γ := by
          have hcont : ContinuousOn (H q) (Icc (0 : ℝ) 1) :=
            continuous_snd.comp_continuousOn ((hp.1.2.1 q.1).continuousOn.comp
              (((contDiff_fromEnd q.2).continuous.prodMk continuous_const).continuousOn)
              fun τ hτ => ⟨fromEnd_mem_Icc _ hτ, h00⟩)
          have := (hcont 0 ⟨le_rfl, zero_le_one⟩).eventually (Metric.ball_mem_nhds (H q 0) hγ)
          simpa [Metric.mem_ball, Real.dist_eq] using this
        filter_upwards [gt_mem_nhds (hw q hq), gt_mem_nhds (zero_lt_one' ℝ), h1, h2, h3,
          eventually_nhdsWithin_iff.1 h4] with τ e1 e2 e3 e4 e5 e6 _
        exact ⟨e1, ((hgu'.differentiableOn one_ne_zero) τ e3).differentiableAt (hu'o.mem_nhds e3),
          e4, e5, fun h0 => e6 ⟨h0, e2.le⟩⟩
      · exact Eventually.of_forall fun τ h => absurd h hq
    obtain ⟨r, hr, hrall⟩ := exists_pos_forall_Icc_of_eventually hev
    exact ⟨r, hr, fun q hq => ⟨(hrall r ⟨hr.le, le_rfl⟩ q hq).1.le, fun τ hτ => by
      obtain ⟨-, h1, h2, h3, h4⟩ := hrall τ hτ q hq
      exact ⟨h1, h2, h3, h4 hτ.1⟩⟩⟩
  have hmono : ∀ q ∈ P, StrictMonoOn (g q) (Icc (0 : ℝ) δ) := fun q hq =>
    strictMonoOn_of_deriv_pos (convex_Icc 0 δ)
      (fun τ hτ => ((hδP q hq).2 τ hτ).1.continuousAt.continuousWithinAt)
      fun τ hτ => ((hδP q hq).2 τ (interior_subset hτ)).2.1
  have hgδ : ∀ q ∈ P, 0 < g q δ := fun q hq => by
    have := hmono q hq ⟨le_rfl, hδ.le⟩ ⟨hδ.le, le_rfl⟩ hδ
    rwa [hg0 q hq] at this
  -- the part of the bands away from the windows stays off the edge
  set Q : Fin m → Set (ℝ × ℝ) := fun i =>
    bandRect ∩ {p | ∀ e, (i, e) ∈ P → δ ≤ fromEnd e p.1} with hQ
  set R : Set S := Prod.fst '' ((⋃ i, c i '' (Icc 0 1 ×ˢ Icc (-1) 1)) ∪
    ⋃ i, ⋃ (_ : i ≠ j), a i '' Q i) with hR
  have hRc : IsCompact R := by
    refine (IsCompact.union (isCompact_iUnion fun i => (isCompact_Icc.prod
      isCompact_Icc).image (hp.1.1.1 i).continuous) (isCompact_iUnion fun i => ?_)).image
      continuous_fst
    by_cases hi : i ≠ j
    · simp only [hi, iUnion_true, ne_eq, not_false_eq_true]
      refine ((isCompact_Icc.prod isCompact_Icc).inter_right ?_).image_of_continuousOn
        ((hp.1.2.1 i).continuousOn.mono inter_subset_left)
      simp only [ofPred_forall]
      exact isClosed_iInter fun e => isClosed_iInter fun _ =>
        isClosed_le continuous_const ((contDiff_fromEnd e).continuous.comp continuous_fst)
    · simp [hi]
  have hRE : Disjoint R E := by
    rw [disjoint_left]
    rintro _ ⟨q, hq | hq, rfl⟩ hqE
    · obtain ⟨i, ⟨t, s⟩, ⟨-, hs⟩, rfl⟩ := mem_iUnion.1 hq
      exact (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1
        (hp.1.1.2.2.2.2 i t s (abs_le.2 hs)) (TangleStack.mem_boundary_prod_real_iff.2 (hEb hqE))
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hq
      obtain ⟨hij, ⟨t, s⟩, ⟨hp', hall⟩, rfl⟩ := mem_iUnion.1 hi
      have ht := (hp.1.2.2.2.2.1 i (t, s) hp').1
        (TangleStack.mem_boundary_prod_real_iff.2 (hEb hqE))
      obtain ⟨e, rfl⟩ : ∃ e, t = fromEnd e 0 := by
        rcases ht with h | h
        · exact ⟨false, by simpa using h⟩
        · exact ⟨true, by simpa using h⟩
      have hfst : (a i (fromEnd e 0, s)).1 = (a i (fromEnd e 0, 0)).1 :=
        (hp.2.1 i _ (by cases e <;> simp) s hp'.2).2
      have := hall e ((hP (i, e)).2 ⟨hij, hfst ▸ hqE⟩)
      rw [fromEnd_fromEnd] at this
      linarith
  have hκemb : Topology.IsClosedEmbedding κ :=
    .of_continuous_injective_isClosedMap hκc hinj hclosed
  set A : Set ℝ := (fun z : Icc (0 : ℝ) 1 × ℝ => (z.1 : ℝ)) '' (κ ⁻¹' R) with hA
  have hA0 : (0 : ℝ) ∈ Aᶜ := by
    rintro ⟨z, hz, hz0⟩
    exact disjoint_left.1 hRE hz ⟨z, hz0, rfl⟩
  have hAc : IsClosed A :=
    ((hκemb.isCompact_preimage hRc).image (continuous_subtype_val.comp continuous_fst)).isClosed
  obtain ⟨c₁, hc₁, hc₁0, hc₁A, hc₁g⟩ : ∃ c₁, c₁ ≤ c₀ ∧ 0 < c₁ ∧ c₁ ∉ A ∧
      ∀ q ∈ P, c₁ < g q δ := by
    have hev : ∀ᶠ x in 𝓝 (0 : ℝ), x ≤ c₀ ∧ x ∉ A ∧ ∀ q, q ∈ P → x < g q δ := by
      refine (ge_mem_nhds hc₀).and (Filter.Eventually.and (hAc.isOpen_compl.mem_nhds hA0)
        (eventually_all.2 fun q => ?_))
      by_cases hq : q ∈ P
      · exact (gt_mem_nhds (hgδ q hq)).mono fun x hx _ => hx
      · exact Eventually.of_forall fun x h => absurd h hq
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
    obtain ⟨h1, h2, h3⟩ := hball (y := ε / 2)
      (by rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]; exact half_lt_self hε)
    exact ⟨ε / 2, h1, half_pos hε, h2, h3⟩
  have hnotR : ∀ x ∈ R, x ∉ κ '' {z | (z.1 : ℝ) = c₁} := by
    rintro _ hx ⟨z, hz, rfl⟩
    exact hc₁A ⟨z, hx, hz⟩
  -- the crossing parameters
  have hτex : ∀ q, ∃ τ, q ∈ P → τ ∈ Ioo (0 : ℝ) δ ∧ g q τ = c₁ := by
    intro q
    by_cases hq : q ∈ P
    · obtain ⟨τ, hτ, he⟩ := intermediate_value_Ioo hδ.le
        (fun τ hτ => ((hδP q hq).2 τ hτ).1.continuousAt.continuousWithinAt)
        (show c₁ ∈ Ioo (g q 0) (g q δ) from ⟨by rw [hg0 q hq]; exact hc₁0, hc₁g q hq⟩)
      exact ⟨τ, fun _ => ⟨hτ, he⟩⟩
    · exact ⟨0, fun h => absurd h hq⟩
  choose τ hτ using hτex
  have hδw : ∀ q ∈ P, ∀ t ∈ Icc (0 : ℝ) δ, t ∈ Icc (0 : ℝ) (w q) := fun q hq t ht =>
    ⟨ht.1, ht.2.trans (hδP q hq).1⟩
  refine ⟨c₁, ⟨hc₁0, hc₁⟩, τ, fun i p hp2 => ?_, fun q hq => ?_, fun i hij p hp' hmem => ?_,
    fun q hq q' hq' s hs s' hs' heq => ?_⟩
  · have hper : c i p = c i (Int.fract p.1, p.2) := by
      have h := apply_add_int_of_periodic (hp.1.1.2.1 i) ⌊p.1⌋ (Int.fract p.1) p.2
      rwa [Int.fract_add_floor] at h
    rw [hper]
    exact hnotR _ ⟨c i (Int.fract p.1, p.2), Or.inl (mem_iUnion.2
      ⟨i, (Int.fract p.1, p.2), ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, hp2⟩, rfl⟩), rfl⟩
  · obtain ⟨hτδ, hτg⟩ := hτ q hq
    have hτI : τ q ∈ Icc (0 : ℝ) δ := Ioo_subset_Icc_self hτδ
    obtain ⟨⟨z, hz, hze⟩, hrib⟩ := hwin q hq _ (hδw q hq _ hτI)
    have hfst : ∀ s ∈ Icc (-1 : ℝ) 1,
        (a q.1 (fromEnd q.2 (τ q), s)).1 = (a q.1 (fromEnd q.2 (τ q), 0)).1 := fun s hs => by
      rw [hrib s hs]
    refine ⟨⟨hτδ.1, hτδ.2.trans_le ((hδP q hq).1.trans (hw4 q hq))⟩, fun s hs => ⟨?_, ?_⟩⟩
    · rw [hfst s hs, ← hze]
      exact ⟨z, hz.trans hτg, rfl⟩
    refine ⟨fun s' hs' => (hfst s' hs').trans (hfst s hs).symm, fun s₁ hs₁ s₂ hs₂ hlt => ?_, ?_⟩
    · show (a q.1 (fromEnd q.2 (τ q), s₁)).2 < (a q.1 (fromEnd q.2 (τ q), s₂)).2
      rw [hrib s₁ hs₁, hrib s₂ hs₂]
      show _ + ρ * s₁ < _ + ρ * s₂
      gcongr
    have hzlt : (z.1 : ℝ) < 1 := by rw [hz]; exact ((hδP q hq).2 _ hτI).2.2.1
    have hmem : (a q.1 (fromEnd q.2 (τ q), s)).1 ∈ κ '' {z | (z.1 : ℝ) < 1} :=
      ⟨z, hzlt, by rw [hfst s hs, hze]⟩
    refine ⟨_, hk.isOpen.mem_nhds hmem, fun x => (k x).1 - c₁, ?_, ?_, ?_⟩
    · exact ((contDiff_fst.sub contDiff_const).contMDiff (n := ∞)).comp_contMDiffOn
        hk.contMDiffOn_toCoord
    · ext x
      constructor
      · rintro ⟨⟨z', hz', rfl⟩, hO⟩
        refine ⟨hO, ?_⟩
        obtain ⟨z'', hz'', he⟩ := hO
        rw [hinj he] at hz''
        show (k (κ z')).1 - c₁ = 0
        rw [fst_coord hk hke hz'']
        exact sub_eq_zero.2 hz'
      · rintro ⟨⟨z', hz', rfl⟩, h0⟩
        refine ⟨⟨z', ?_, rfl⟩, ⟨z', hz', rfl⟩⟩
        show (z'.1 : ℝ) = c₁
        rw [← fst_coord hk hke hz']
        exact sub_eq_zero.1 h0
    obtain ⟨σ, hσ, hder⟩ := exists_hasDerivAt_fromEnd q.2
    refine ⟨deriv (g q) (τ q) * σ, mul_ne_zero ((hδP q hq).2 _ hτI).2.1.ne' hσ, ?_⟩
    have hev : ∀ᶠ t in 𝓝 (fromEnd q.2 (τ q)), fromEnd q.2 t ∈ Ioo (0 : ℝ) δ :=
      (contDiff_fromEnd q.2).continuous.continuousAt.eventually
        (isOpen_Ioo.mem_nhds (by rwa [fromEnd_fromEnd]))
    have heqv : (fun x => (k x).1 - c₁) ∘ (fun t => (a q.1 (t, s)).1) =ᶠ[𝓝 (fromEnd q.2 (τ q))]
        fun t => g q (fromEnd q.2 t) - c₁ := by
      filter_upwards [hev] with t ht
      have hI : fromEnd q.2 t ∈ Icc (0 : ℝ) δ := Ioo_subset_Icc_self ht
      obtain ⟨⟨z', hz', hze'⟩, hrib'⟩ := hwin q hq _ (hδw q hq _ hI)
      rw [fromEnd_fromEnd] at hze' hrib'
      show (k (a q.1 (t, s)).1).1 - c₁ = _
      rw [hrib' s hs]
      show (k (a q.1 (t, 0)).1).1 - c₁ = _
      rw [← hze', fst_coord hk hke (by rw [hz']; exact ((hδP q hq).2 _ hI).2.2.1), hz']
    refine (HasDerivAt.congr_of_eventuallyEq ?_ heqv)
    have h1 := ((hδP q hq).2 _ hτI).1.hasDerivAt
    rw [← fromEnd_fromEnd q.2 (τ q)] at h1
    have h2 := (h1.comp (fromEnd q.2 (τ q)) (hder _)).sub_const c₁
    rwa [fromEnd_fromEnd] at h2
  · by_contra hne
    simp only [not_exists, not_and] at hne
    refine hnotR _ ⟨a i p, Or.inr (mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨hij, p, ⟨hp', ?_⟩, rfl⟩⟩),
      rfl⟩ hmem
    intro e he
    by_contra hlt
    have hI : fromEnd e p.1 ∈ Icc (0 : ℝ) δ := ⟨fromEnd_nonneg e hp'.1, (not_le.1 hlt).le⟩
    obtain ⟨⟨z, hz, hze⟩, hrib⟩ := hwin (i, e) he _ (hδw _ he _ hI)
    obtain ⟨z', hz', hze'⟩ := hmem
    have hpe : p = (fromEnd e (fromEnd e p.1), p.2) := by rw [fromEnd_fromEnd]
    rw [hpe, hrib p.2 hp'.2] at hze'
    have : z' = z := hinj (hze'.trans hze.symm)
    refine hne e he ?_
    have hg1 : g (i, e) (fromEnd e p.1) = g (i, e) (τ (i, e)) := by
      rw [(hτ _ he).2, ← hz, ← this]
      exact hz'
    rw [← (hmono _ he).injOn hI (Ioo_subset_Icc_self (hτ _ he).1) hg1, fromEnd_fromEnd]
  · have hI : ∀ q ∈ P, τ q ∈ Icc (0 : ℝ) δ := fun q hq => Ioo_subset_Icc_self (hτ q hq).1
    rw [(hwin q hq _ (hδw q hq _ (hI q hq))).2 s hs,
      (hwin q' hq' _ (hδw q' hq' _ (hI q' hq'))).2 s' hs'] at heq
    have heq' : H q (τ q) + ρ * s = H q' (τ q') + ρ * s' := heq
    by_cases hqq : q = q'
    · subst hqq
      exact ⟨rfl, mul_left_cancel₀ hρ.ne' (add_left_cancel heq')⟩
    exfalso
    have hb := hγgap q hq q' hq' hqq
    have h1 := abs_lt.1 ((hδP q hq).2 _ (hI q hq)).2.2.2
    have h2 := abs_lt.1 ((hδP q' hq').2 _ (hI q' hq')).2.2.2
    have hss : |ρ * s' - ρ * s| ≤ 2 * ρ := by
      rw [abs_le]
      constructor <;> nlinarith [hs.1, hs.2, hs'.1, hs'.2]
    have hss' := abs_le.1 hss
    have : |H q 0 - H q' 0| < 2 * ρ + 2 * γ := by
      rw [abs_lt]
      constructor <;> linarith
    linarith

end Skein.IntervalMain
