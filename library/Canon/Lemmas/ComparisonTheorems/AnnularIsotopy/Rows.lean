/-
The points of a plane curve on the horizontal lines near a given one.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Set.Card
import Mathlib.Topology.Compactness.Compact

/-!
# The rows of a plane curve

Let `X` be a closed subset of the plane that near all its points at the height `y₀` consists of a
graph over the vertical axis. Then the number of points of `X` at the height `y` to the left of a
point that moves continuously with `y` does not change for `y` near `y₀`, as long as no point of
`X` passes the moving point.
-/

open Set Filter
open scoped Topology

namespace ComparisonTheorems.AnnularIsotopy

/-- The abscissas of the points of `X` at the height `y`. -/
def row (X : Set ℂ) (y : ℝ) : Set ℝ :=
  {x | (⟨x, y⟩ : ℂ) ∈ X}

/-- A number is in the row of a height when the point with that abscissa and height is on the
curve. -/
theorem mem_row {X : Set ℂ} {x y : ℝ} : x ∈ row X y ↔ (⟨x, y⟩ : ℂ) ∈ X :=
  Iff.rfl

/-- The map from pairs of a height and an abscissa to the plane is continuous. -/
theorem continuous_mk_swap : Continuous fun q : ℝ × ℝ => (⟨q.2, q.1⟩ : ℂ) :=
  Complex.equivRealProdCLM.symm.continuous.comp continuous_swap

/-- What holds near a point of the plane holds for all heights and abscissas near those of the
point. -/
theorem eventually_mk_swap {P : ℂ → Prop} {x y : ℝ} (h : ∀ᶠ z in 𝓝 (⟨x, y⟩ : ℂ), P z) :
    ∀ᶠ q : ℝ × ℝ in 𝓝 (y, x), P ⟨q.2, q.1⟩ :=
  continuous_mk_swap.continuousAt.eventually h

/-- The rows of a closed curve are closed. -/
theorem isClosed_row {X : Set ℂ} (hX : IsClosed X) (y : ℝ) : IsClosed (row X y) :=
  hX.preimage (continuous_mk_swap.comp (Continuous.prodMk_right y))

/-- A closed row with isolated points is finite in every compact interval. -/
theorem finite_row_inter {X : Set ℂ} (hX : IsClosed X) {y : ℝ} {K : Set ℝ} (hK : IsCompact K)
    (h : ∀ x ∈ K, x ∈ row X y → ∀ᶠ x' in 𝓝 x, x' ∈ row X y → x' = x) :
    (row X y ∩ K).Finite := by
  have hc : IsCompact (row X y ∩ K) := hK.inter_left (isClosed_row hX y)
  obtain ⟨t, ht, hsub⟩ := hc.elim_nhds_subcover (fun x => {x' | x' ∈ row X y → x' = x})
    fun x hx => h x hx.2 hx.1
  refine t.finite_toSet.subset fun x hx => ?_
  obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.1 (hsub hx)
  rw [hxs hx.1]
  exact hs

/-- The curve `X` is near `p` the graph of `g` over the vertical axis. -/
def IsUprightAt (X : Set ℂ) (p : ℂ) (g : ℝ → ℝ) : Prop :=
  ContinuousAt g p.im ∧ g p.im = p.re ∧ ∀ᶠ z in 𝓝 p, z ∈ X ↔ z.re = g z.im

/-- **Counting the points on the left.** Let `X` be a closed set without a point at the height `y₀`
and the abscissa `a`, which is a graph over the vertical axis near all its points at the height
`y₀` with abscissa between `a` and `m y₀`. If near the moving point `m` there is no point of `X` on
its left, the number of points of `X` between `a` and `m y` at the height `y` is constant for `y`
near `y₀`. -/
theorem eventually_ncard_row_inter {X : Set ℂ} (hX : IsClosed X) {y₀ a : ℝ} {m : ℝ → ℝ}
    (hm : ContinuousAt m y₀) (ha : a ∉ row X y₀)
    (hg : ∀ x ∈ row X y₀, a < x → x < m y₀ → ∃ g, IsUprightAt X ⟨x, y₀⟩ g)
    (hleft : ∀ᶠ q : ℝ × ℝ in 𝓝 (y₀, m y₀), q.2 < m q.1 → q.2 ∉ row X q.1) :
    ∀ᶠ y in 𝓝 y₀, (row X y ∩ Ioo a (m y)).Finite ∧
      (row X y ∩ Ioo a (m y)).ncard = (row X y₀ ∩ Ioo a (m y₀)).ncard := by
  set S := row X y₀ ∩ Ioo a (m y₀) with hS
  have hfin : S.Finite := by
    have h1 : ∀ᶠ x in 𝓝 (m y₀), x < m y₀ → x ∉ row X y₀ :=
      (Continuous.prodMk_right y₀).continuousAt.eventually hleft
    obtain ⟨ε, hε, h1⟩ := Metric.eventually_nhds_iff.1 h1
    refine (finite_row_inter hX (isCompact_Icc (a := a) (b := m y₀ - ε)) fun x hx hxr => ?_).subset
      fun x hx => ⟨hx.1, hx.2.1.le, ?_⟩
    · have hax : a < x := lt_of_le_of_ne hx.1 fun h => ha (h ▸ hxr)
      obtain ⟨g, -, hgx, hgr⟩ := hg x hxr hax (by linarith [hx.2])
      have h2 := (Continuous.prodMk_right y₀).continuousAt.eventually (eventually_mk_swap hgr)
      filter_upwards [h2] with x' h2 hx'
      exact (h2.1 hx').trans hgx
    · by_contra h
      refine h1 ?_ hx.2.2 hx.1
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [hx.2.2]
  choose! g hg using fun (x : ℝ) (hx : x ∈ S) => hg x hx.1 hx.2.1 hx.2.2
  have hgt : ∀ s ∈ S, Tendsto (g s) (𝓝 y₀) (𝓝 s) := fun s hs => by
    have h := (hg s hs).1
    rw [ContinuousAt, (hg s hs).2.1] at h
    exact h
  -- near another abscissa the graph through `s` does not pass
  have hne : ∀ x, ∀ᶠ q : ℝ × ℝ in 𝓝 (y₀, x), ∀ s ∈ S, s ≠ x → q.2 ≠ g s q.1 := fun x => by
    refine (eventually_all_finite hfin).2 fun s hs => ?_
    by_cases hsx : s = x
    · exact Eventually.of_forall fun q h => absurd hsx h
    · have h1 : Tendsto (fun q : ℝ × ℝ => q.2 - g s q.1) (𝓝 (y₀, x)) (𝓝 (x - s)) :=
        (continuous_snd.tendsto' _ _ rfl).sub ((hgt s hs).comp (continuous_fst.tendsto' _ _ rfl))
      filter_upwards [h1.eventually_ne (sub_ne_zero.2 (Ne.symm hsx))] with q hq _ h
      exact hq (sub_eq_zero.2 h)
  have hmt : Tendsto (fun q : ℝ × ℝ => m q.1) (𝓝 (y₀, m y₀)) (𝓝 (m y₀)) :=
    hm.tendsto.comp (continuous_fst.tendsto' _ _ rfl)
  have key : ∀ᶠ y in 𝓝 y₀, ∀ x ∈ Icc a (m y₀ + 1), x < m y →
      (x ∈ row X y ↔ ∃ s ∈ S, x = g s y) := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun x hx => ?_
    rcases lt_trichotomy x (m y₀) with hxm | rfl | hxm
    · by_cases hxr : x ∈ row X y₀
      · have hxS : x ∈ S := ⟨hxr, lt_of_le_of_ne hx.1 fun h => ha (h ▸ hxr), hxm⟩
        filter_upwards [eventually_mk_swap (hg x hxS).2.2, hne x] with q h1 h2 _
        refine h1.trans ⟨fun h => ⟨x, hxS, h⟩, ?_⟩
        rintro ⟨s, hs, h⟩
        by_cases hsx : s = x
        · rwa [← hsx]
        · exact absurd h (h2 s hs hsx)
      · have h1 : ∀ᶠ z in 𝓝 (⟨x, y₀⟩ : ℂ), z ∉ X := hX.isOpen_compl.mem_nhds hxr
        filter_upwards [eventually_mk_swap h1, hne x] with q h1 h2 _
        refine iff_of_false h1 ?_
        rintro ⟨s, hs, h⟩
        exact h2 s hs (fun h => hxr (h ▸ hs.1)) h
    · filter_upwards [hleft, hne (m y₀)] with q h1 h2 hq
      refine iff_of_false (h1 hq) ?_
      rintro ⟨s, hs, h⟩
      exact h2 s hs hs.2.2.ne h
    · have h1 : Tendsto (fun q : ℝ × ℝ => q.2 - m q.1) (𝓝 (y₀, x)) (𝓝 (x - m y₀)) :=
        (continuous_snd.tendsto' _ _ rfl).sub (hm.tendsto.comp (continuous_fst.tendsto' _ _ rfl))
      filter_upwards [h1.eventually_const_lt (sub_pos.2 hxm)] with q h1 h2
      exact absurd h2 (not_lt.2 (sub_pos.1 h1).le)
  have hrange : ∀ᶠ y in 𝓝 y₀, ∀ s ∈ S, a < g s y ∧ g s y < m y :=
    (eventually_all_finite hfin).2 fun s hs =>
      ((hgt s hs).eventually_const_lt hs.2.1).and ((hgt s hs).eventually_lt hm hs.2.2)
  have hinj : ∀ᶠ y in 𝓝 y₀, ∀ s ∈ S, ∀ s' ∈ S, s < s' → g s y < g s' y :=
    (eventually_all_finite hfin).2 fun s hs => (eventually_all_finite hfin).2 fun s' hs' => by
      by_cases h : s < s'
      · filter_upwards [(hgt s hs).eventually_lt (hgt s' hs') h] with y hy _
        exact hy
      · exact Eventually.of_forall fun _ h' => absurd h' h
  filter_upwards [key, hrange, hinj, hm.tendsto.eventually_lt_const (lt_add_one (m y₀))] with
    y key hrange hinj hmy
  have himage : row X y ∩ Ioo a (m y) = (fun s => g s y) '' S := by
    ext x
    constructor
    · rintro ⟨hx, hax, hxm⟩
      obtain ⟨s, hs, h⟩ := (key x ⟨hax.le, (hxm.trans hmy).le⟩ hxm).1 hx
      exact ⟨s, hs, h.symm⟩
    · rintro ⟨s, hs, rfl⟩
      obtain ⟨h1, h2⟩ := hrange s hs
      exact ⟨(key _ ⟨h1.le, (h2.trans hmy).le⟩ h2).2 ⟨s, hs, rfl⟩, h1, h2⟩
  have hinj' : InjOn (fun s => g s y) S := fun s hs s' hs' h => by
    rcases lt_trichotomy s s' with h1 | h1 | h1
    · exact absurd h (hinj s hs s' hs' h1).ne
    · exact h1
    · exact absurd h (hinj s' hs' s hs h1).ne'
  rw [himage]
  exact ⟨hfin.image _, hinj'.ncard_image⟩

/-- The number of points of a curve on the left of a moving point that no point of the curve passes
is constant near a height at which all points on the left are on graphs over the vertical axis. -/
theorem eventually_ncard_row_Iio {X : Set ℂ} (hX : IsClosed X) {a : ℝ} (ha : ∀ z ∈ X, a < z.re)
    {y₀ : ℝ} {m : ℝ → ℝ} (hm : ContinuousAt m y₀)
    (hg : ∀ x ∈ row X y₀, x < m y₀ → ∃ g, IsUprightAt X ⟨x, y₀⟩ g)
    (hleft : ∀ᶠ q : ℝ × ℝ in 𝓝 (y₀, m y₀), q.2 < m q.1 → q.2 ∉ row X q.1) :
    ∀ᶠ y in 𝓝 y₀, (row X y ∩ Iio (m y)).Finite ∧
      (row X y ∩ Iio (m y)).ncard = (row X y₀ ∩ Iio (m y₀)).ncard := by
  have h : ∀ y c, row X y ∩ Iio c = row X y ∩ Ioo a c := fun y c =>
    Subset.antisymm (fun x hx => ⟨hx.1, ha _ hx.1, hx.2⟩) fun x hx => ⟨hx.1, hx.2.2⟩
  simp only [h]
  exact eventually_ncard_row_inter hX hm (fun h => lt_irrefl a (ha _ h))
    (fun x hx _ => hg x hx) hleft

end ComparisonTheorems.AnnularIsotopy
