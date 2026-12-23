/-
Classes on a hypersurface that is bent along a hypersurface of codimension two.
-/
import Canon.Lemmas.CassonGordon.Signature.TubePush
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Classes beyond a bend

Two continuous functions `a` and `h` on a finite-dimensional space which near their common zeros are
coordinates along straight directions define a hypersurface `max a h = 0`, bent along
`a = h = 0`. Its points near the bend can be pushed across the bend, so a class that vanishes on
the side `h < 0` vanishes a little beyond the bend.

## Main results

* `KirbySiebenmann.exists_continuous_section`: straight sections near a compact set.
* `KirbySiebenmann.exists_forall_mem_coboundariesOn`: classes beyond the bend.
-/

open Set Topology Metric AlgebraicTopology
open scoped unitInterval

noncomputable section

namespace KirbySiebenmann

/-- **Straight sections near a compact set.**  If a map is a coordinate along straight directions
near every point of a compact set, then the directions can be chosen continuously near this set. -/
theorem exists_continuous_section {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {u : E → F} {K : Set E}
    (hK : IsCompact K)
    (hu : ∀ x ∈ K, ∃ s : F →ₗ[ℝ] E, ∀ᶠ y in 𝓝 (x, (0 : F)), u (y.1 + s y.2) = u y.1 + y.2) :
    ∃ S : E → F →L[ℝ] E, Continuous S ∧ ∃ ε > 0, ∀ y ∈ thickening ε K, ∀ t : F, ‖t‖ < ε →
      u (y + S y t) = u y + t := by
  classical
  have h1 : ∀ x : K, ∃ (s : F →L[ℝ] E) (r : ℝ), 0 < r ∧ ∀ y t, dist y x.1 < 2 * r → ‖t‖ < r →
      u (y + s t) = u y + t := fun x => by
    obtain ⟨s, hs⟩ := hu x.1 x.2
    obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff.1 hs
    refine ⟨LinearMap.toContinuousLinearMap s, r / 2, half_pos hr, fun y t hy ht => ?_⟩
    refine h (y := (y, t)) ?_
    rw [Prod.dist_eq, max_lt_iff, dist_zero_right]
    exact ⟨by linarith, by linarith⟩
  choose s r hr hs using h1
  obtain ⟨T, hT⟩ := hK.elim_finite_subcover (fun x : K => ball x.1 (r x)) (fun _ => isOpen_ball)
    fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, mem_ball_self (hr _)⟩
  -- the weights
  let ρ : K → E → ℝ := fun x y => max 0 (r x - dist y x.1)
  have hρ0 : ∀ x y, 0 ≤ ρ x y := fun x y => le_max_left _ _
  have hρc : ∀ x, Continuous (ρ x) := fun x => by fun_prop
  let τ : E → ℝ := fun y => ∑ x ∈ T, ρ x y
  have hτc : Continuous τ := continuous_finsetSum _ fun x _ => hρc x
  have hτ : ∀ y ∈ K, 0 < τ y := fun y hy => by
    obtain ⟨x, hx, hxy⟩ := mem_iUnion₂.1 (hT hy)
    exact Finset.sum_pos' (fun x _ => hρ0 x y) ⟨x, hx, lt_max_of_lt_right (sub_pos.2 hxy)⟩
  obtain ⟨η, hη, hητ⟩ := hK.exists_forall_le' hτc.continuousOn hτ
  obtain ⟨ε₁, hε₁, hsub⟩ := hK.exists_thickening_subset_open
    (isOpen_lt continuous_const hτc) (fun y hy => (half_lt_self hη).trans_le (hητ y hy) :
      K ⊆ {y | η / 2 < τ y})
  let lam : K → E → ℝ := fun x y => ρ x y / max (η / 2) (τ y)
  have hden : ∀ y, 0 < max (η / 2) (τ y) := fun y => lt_max_of_lt_left (half_pos hη)
  have hlam0 : ∀ x y, 0 ≤ lam x y := fun x y => div_nonneg (hρ0 x y) (hden y).le
  have hlamc : ∀ x, Continuous (lam x) := fun x =>
    (hρc x).div (continuous_const.max hτc) fun y => (hden y).ne'
  have hsum : ∀ y ∈ thickening ε₁ K, ∑ x ∈ T, lam x y = 1 := fun y hy => by
    have h : η / 2 < τ y := hsub hy
    rw [← Finset.sum_div, max_eq_right h.le]
    exact div_self ((half_pos hη).trans h).ne'
  -- the sizes
  let M : ℝ := 1 + ∑ x ∈ T, ‖s x‖
  have hM : 1 ≤ M := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  obtain ⟨ε, ⟨hε, hεr⟩, hε0⟩ : ∃ ε : ℝ, (ε ≤ ε₁ ∧ ∀ x ∈ T, M * ε < r x) ∧ 0 < ε := by
    have hM' : Filter.Tendsto (fun ε : ℝ => M * ε) (𝓝[>] 0) (𝓝 0) :=
      ((continuous_const_mul M).tendsto' 0 0 (mul_zero M)).mono_left nhdsWithin_le_nhds
    exact (((eventually_le_nhds hε₁).filter_mono nhdsWithin_le_nhds).and
      ((Filter.eventually_all_finset T).2 fun x _ => hM'.eventually_lt_const (hr x))).and
        self_mem_nhdsWithin |>.exists
  refine ⟨fun y => ∑ x ∈ T, lam x y • s x,
    continuous_finsetSum _ fun x _ => (hlamc x).smul continuous_const, ε, hε0, fun y hy t ht => ?_⟩
  have hy₁ : y ∈ thickening ε₁ K := thickening_mono hε _ hy
  have hle : ∀ x ∈ T, lam x y ≤ 1 := fun x hx =>
    hsum y hy₁ ▸ Finset.single_le_sum (fun x _ => hlam0 x y) hx
  have key : ∀ J ⊆ T, u (y + ∑ x ∈ J, lam x y • s x t) = u y + (∑ x ∈ J, lam x y) • t := by
    intro J
    induction J using Finset.induction_on with
    | empty => intro _; simp
    | insert x J hx ih =>
      intro hJ
      have hJ' := (Finset.subset_insert x J).trans hJ
      have hxT := hJ (Finset.mem_insert_self x J)
      rw [Finset.sum_insert hx, Finset.sum_insert hx, add_smul, add_comm (lam x y • s x t),
        ← add_assoc, add_comm (lam x y • t), ← add_assoc, ← ih hJ', ← map_smul]
      rcases (hlam0 x y).eq_or_lt with h0 | h0
      · rw [← h0, zero_smul, map_zero, add_zero, add_zero]
      have ht' : ‖t‖ < r x := by nlinarith [hεr x hxT]
      refine hs x _ _ ?_ ?_
      · have h2 : dist y x.1 < r x := by
          by_contra h
          refine h0.ne' ?_
          rw [show lam x y = ρ x y / _ from rfl, show ρ x y = 0 from max_eq_left (by linarith),
            zero_div]
        have h3 : ‖∑ x ∈ J, lam x y • s x t‖ ≤ M * ‖t‖ := by
          refine (norm_sum_le _ _).trans ?_
          have h4 : ∀ x ∈ J, ‖lam x y • s x t‖ ≤ ‖s x‖ * ‖t‖ := fun x hx => by
            rw [norm_smul, Real.norm_of_nonneg (hlam0 x y)]
            exact (mul_le_of_le_one_left (norm_nonneg _) (hle x (hJ' hx))).trans ((s x).le_opNorm t)
          refine (Finset.sum_le_sum h4).trans ?_
          rw [← Finset.sum_mul]
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg t)
          exact (Finset.sum_le_sum_of_subset_of_nonneg hJ' fun _ _ _ => norm_nonneg _).trans
            (le_add_of_nonneg_left zero_le_one)
        have h5 := hεr x hxT
        have h6 : M * ‖t‖ ≤ M * ε := mul_le_mul_of_nonneg_left ht.le (by linarith)
        calc dist (y + ∑ x ∈ J, lam x y • s x t) x.1
            ≤ ‖∑ x ∈ J, lam x y • s x t‖ + dist y x.1 := by
              rw [dist_eq_norm, dist_eq_norm, add_sub_right_comm, add_comm]
              exact norm_add_le _ _
          _ < 2 * r x := by linarith
      · rw [norm_smul, Real.norm_of_nonneg (hlam0 x y)]
        exact (mul_le_of_le_one_left (norm_nonneg _) (hle x hxT)).trans_lt ht'
  have h := key T subset_rfl
  rw [hsum y hy₁, one_smul] at h
  rw [← h]
  simp

/-- **Classes beyond a bend.**  Let `V` be a compact part of a hypersurface `max a h = 0` that is
bent along `a = h = 0`. Classes that vanish on the side `h < 0` vanish a little beyond the bend. -/
theorem exists_forall_mem_coboundariesOn {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a h q : E → ℝ} (ha : Continuous a) (hh : Continuous h) (hq : Continuous q)
    (hc : IsCompact {x | max (a x) (h x) = 0 ∧ q x ≤ 0})
    (hY : ∀ x, a x = 0 → h x = 0 → q x ≤ 0 → q x < 0 ∧ ∃ s : ℝ × ℝ →ₗ[ℝ] E,
      ∀ᶠ y in 𝓝 (x, (0 : ℝ × ℝ)), (a (y.1 + s y.2), h (y.1 + s y.2)) = (a y.1, h y.1) + y.2) :
    ∃ δ > 0, ∀ {k : ℕ}, ∀ φ ∈ cocyclesOn (univ : Set {x // max (a x) (h x) = 0 ∧ q x ≤ 0}) k,
      φ ∈ coboundariesOn {x : {x // max (a x) (h x) = 0 ∧ q x ≤ 0} | h x.1 < 0} k →
      φ ∈ coboundariesOn {x : {x // max (a x) (h x) = 0 ∧ q x ≤ 0} | -δ < a x.1} k := by
  let u : E → ℝ × ℝ := fun x => (a x, h x)
  -- the coordinate along the bent line, and the point of the line with a given coordinate
  let w : E → ℝ := fun x => h x - a x
  let bent : ℝ → ℝ × ℝ := fun v => (min (-v) 0, min v 0)
  let K : Set E := {x | (a x = 0 ∧ h x = 0) ∧ q x ≤ 0}
  have hwc : Continuous w := hh.sub ha
  have hK : IsCompact K := by
    refine hc.of_isClosed_subset ?_ fun x hx => ⟨by rw [hx.1.1, hx.1.2, max_self], hx.2⟩
    exact ((isClosed_eq ha continuous_const).inter (isClosed_eq hh continuous_const)).inter
      (isClosed_le hq continuous_const)
  have huw : ∀ x, max (a x) (h x) = 0 → u x = bent (w x) := fun x hx => by
    have h1 := le_max_left (a x) (h x)
    have h2 := le_max_right (a x) (h x)
    rw [hx] at h1 h2
    rcases max_choice (a x) (h x) with h3 | h3 <;> rw [hx] at h3 <;>
      simp [u, w, bent, ← h3, h1, h2]
  obtain ⟨S, hS, ε, hε, hSu⟩ := exists_continuous_section (u := u) hK
    fun x hx => (hY x hx.1.1 hx.1.2 hx.2).2
  -- near the bend the moved points stay where `q ≤ 0`
  have hm : Continuous fun z : E × ℝ × ℝ => z.1 + S z.1 z.2 :=
    continuous_fst.add ((hS.comp continuous_fst).clm_apply continuous_snd)
  have hK0 : K ×ˢ {(0 : ℝ × ℝ)} ⊆ {z | q (z.1 + S z.1 z.2) < 0} := fun z hz => by
    have hz2 : z.2 = 0 := hz.2
    change q (z.1 + S z.1 z.2) < 0
    rw [hz2, map_zero, add_zero]
    exact (hY z.1 hz.1.1.1 hz.1.1.2 hz.1.2).1
  obtain ⟨ε', hε', hq'⟩ := (hK.prod isCompact_singleton).exists_thickening_subset_open
    (isOpen_lt (hq.comp hm) continuous_const) hK0
  -- the points of `V` near the bend
  obtain ⟨η, hη, hηw⟩ : ∃ η > 0,
      ∀ x ∈ {x | max (a x) (h x) = 0 ∧ q x ≤ 0} \ thickening (min ε ε') K, η ≤ |w x| := by
    refine (hc.diff isOpen_thickening).exists_forall_le' hwc.abs.continuousOn fun x hx => ?_
    refine abs_pos.2 fun h0 => hx.2 (self_subset_thickening (lt_min hε hε') _ ⟨?_, hx.1.2⟩)
    have := huw x hx.1.1
    rw [h0] at this
    simpa [u, bent] using this
  obtain ⟨δ, hδ, hδη⟩ : ∃ δ > 0, 3 * δ < min η (min ε ε') :=
    ⟨min η (min ε ε') / 4, by positivity, by linarith [lt_min hη (lt_min hε hε')]⟩
  rw [lt_min_iff, lt_min_iff] at hδη
  let κ : ℝ → ℝ := fun v => max 0 (3 * δ - |v|)
  have hκ0 : ∀ v, 0 ≤ κ v := fun v => le_max_left _ _
  have hbc : Continuous bent := by fun_prop
  let Δ : I × E → ℝ × ℝ := fun z => bent (w z.2 - z.1 * κ (w z.2)) - bent (w z.2)
  have hΔc : Continuous Δ := by fun_prop
  -- the push along the bent line, by at most `κ`
  have hΔ : ∀ z, ‖Δ z‖ ≤ κ (w z.2) := fun z => by
    have h1 : (z.1 : ℝ) * κ (w z.2) ≤ κ (w z.2) := mul_le_of_le_one_left (hκ0 _) z.1.2.2
    have h0 : 0 ≤ (z.1 : ℝ) * κ (w z.2) := mul_nonneg z.1.2.1 (hκ0 _)
    refine max_le ((abs_min_sub_min_le_max _ _ _ _).trans ?_)
      ((abs_min_sub_min_le_max _ _ _ _).trans ?_)
    · simpa [abs_of_nonneg h0] using ⟨h1, hκ0 _⟩
    · simpa [abs_of_nonneg h0] using ⟨h1, hκ0 _⟩
  have hfar : ∀ z : I × E, 3 * δ ≤ |w z.2| → Δ z = 0 := fun z hz => by
    have h1 : κ (w z.2) = 0 := max_eq_left (by linarith)
    simpa [h1] using hΔ z
  have hnear : ∀ z : I × E, max (a z.2) (h z.2) = 0 → q z.2 ≤ 0 → |w z.2| < 3 * δ →
      u (z.2 + S z.2 (Δ z)) = bent (w z.2 - z.1 * κ (w z.2)) ∧ q (z.2 + S z.2 (Δ z)) < 0 := by
    intro z h1 h2 h3
    have h4 : z.2 ∈ thickening (min ε ε') K := by
      by_contra h
      exact absurd (hηw z.2 ⟨⟨h1, h2⟩, h⟩) (by linarith)
    have h5 : ‖Δ z‖ ≤ 3 * δ :=
      (hΔ z).trans (max_le (by linarith) (by linarith [abs_nonneg (w z.2)]))
    constructor
    · rw [hSu z.2 (thickening_mono (min_le_left _ _) _ h4) _ (by linarith), huw z.2 h1]
      exact add_sub_cancel _ _
    · obtain ⟨y, hy, hyz⟩ := mem_thickening_iff.1 h4
      have h6 : (z.2, Δ z) ∈ thickening ε' (K ×ˢ {(0 : ℝ × ℝ)}) := by
        refine mem_thickening_iff.2 ⟨(y, 0), ⟨hy, rfl⟩, ?_⟩
        rw [Prod.dist_eq, max_lt_iff, dist_zero_right]
        exact ⟨hyz.trans_le (min_le_right _ _), by linarith⟩
      exact hq' h6
  let V := {x // max (a x) (h x) = 0 ∧ q x ≤ 0}
  have hmem : ∀ z : I × V, max (a (z.2.1 + S z.2.1 (Δ (z.1, z.2.1))))
      (h (z.2.1 + S z.2.1 (Δ (z.1, z.2.1)))) = 0 ∧ q (z.2.1 + S z.2.1 (Δ (z.1, z.2.1))) ≤ 0 := by
    intro z
    rcases lt_or_ge |w z.2.1| (3 * δ) with h1 | h1
    · obtain ⟨h2, h3⟩ := hnear (z.1, z.2.1) z.2.2.1 z.2.2.2 h1
      refine ⟨?_, h3.le⟩
      have h4 := congrArg (fun v : ℝ × ℝ => max v.1 v.2) h2
      refine h4.trans ?_
      simp only [bent]
      rcases le_total 0 (w z.2.1 - z.1 * κ (w z.2.1)) with h5 | h5
      · rw [min_eq_right h5, max_eq_right (min_le_right _ _)]
      · rw [min_eq_left h5, min_eq_right (neg_nonneg.2 h5), max_eq_left h5]
    · rw [hfar (z.1, z.2.1) h1, map_zero, add_zero]
      exact z.2.2
  let P : C(I × V, V) := ⟨fun z => ⟨z.2.1 + S z.2.1 (Δ (z.1, z.2.1)), hmem z⟩, by
    refine Continuous.subtype_mk ?_ _
    exact hm.comp ((continuous_subtype_val.comp continuous_snd).prodMk
      (hΔc.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))))⟩
  have hP0 : ∀ x, P (0, x) = x := fun x => Subtype.ext <| by
    change x.1 + S x.1 (Δ (0, x.1)) = x.1
    have h0 : Δ (0, x.1) = 0 := by simp [Δ]
    rw [h0, map_zero, add_zero]
  refine ⟨δ, hδ, fun {k} φ hφ hφU => ?_⟩
  refine mem_coboundariesOn_of_homotopic (h := P.comp ((ContinuousMap.const V 1).prodMk
    (ContinuousMap.id V))) (mem_singularCocycles_iff.2 (funext fun s => hφ s fun _ => mem_univ _))
    hφU ⟨ContinuousMap.Homotopy.symm ⟨P, hP0, fun x => rfl⟩⟩ fun x hx => ?_
  change h (x.1 + S x.1 (Δ (1, x.1))) < 0
  have hx' : -δ < a x.1 := hx
  have hh0 : h x.1 ≤ 0 := (le_max_right _ _).trans_eq x.2.1
  have hwδ : w x.1 < δ := by
    change h x.1 - a x.1 < δ
    linarith
  have hbent : ∀ v < 0, (bent v).2 < 0 := fun v hv => min_lt_of_left_lt hv
  rcases lt_or_ge |w x.1| (3 * δ) with h1 | h1
  · refine (congrArg Prod.snd (hnear (1, x.1) x.2.1 x.2.2 h1).1).trans_lt (hbent _ ?_)
    have h2 : 3 * δ - |w x.1| ≤ κ (w x.1) := le_max_right _ _
    rw [Icc.coe_one, one_mul]
    rcases abs_cases (w x.1) with h3 | h3 <;> linarith
  · rw [hfar (1, x.1) h1, map_zero, add_zero]
    refine (congrArg Prod.snd (huw x.1 x.2.1)).trans_lt (hbent _ ?_)
    rcases abs_cases (w x.1) with h3 | h3 <;> linarith

end KirbySiebenmann
