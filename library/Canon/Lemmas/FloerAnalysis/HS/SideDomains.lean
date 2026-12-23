/-
Domains that are sums of indicators of sides near every crossing.
-/
import Canon.Lemmas.FloerAnalysis.CLS.PeriodicCorners
import Canon.Lemmas.FloerAnalysis.HS.SideDomains.Basic
import Canon.Lemmas.FloerAnalysis.IND.EulerMeasureSum
import Canon.Lemmas.FloerAnalysis.IND.RegionSection
import Canon.Lemmas.FloerAnalysis.ISO.CrossingSides
import Canon.Lemmas.FloerAnalysis.ISO.SideIndicator
import Canon.Lemmas.FurtherNotions.BoundaryCrossing

/-!
# Domains of two families from indicators of sides

Near a crossing of `a i` and `b j` let a function on the regions be a constant plus multiples of
indicators of one side of either circle.  Then its quarters are known in every crossing chart: it
has no corner, its mean is the constant plus half the two multiples, and it jumps by one multiple,
up to sign, across the first circle and by the other across the second.  The Euler measure is
computed in `Canon.Lemmas.FloerAnalysis.HS.SideDomains.Basic`.

## Main results

* `FloerAnalysis.HS.IsSideSum.exists_quarters`: the quarters.
* `FloerAnalysis.HS.IsNullDomain`: periodic domains of index zero with given jumps;
  `FloerAnalysis.HS.exists_isNullDomain`: their recognition.
-/

noncomputable section

open Set Filter Topology Metric Manifold3 HeegaardFloer HeegaardFloer.CurveFamily
open FloerAnalysis.Isotopy
open scoped Manifold ContDiff

namespace FloerAnalysis.HS

variable {S : Type} [TopologicalSpace S] {d : ℕ}

/-- Near the point `p` of `a i` and `b j` the function is, off the curves, `e` plus `n` and `m`
times indicators of sides of these two circles. -/
def IsSideSum (a b : Fin d → Circle → S) (f : S → ℤ) (i j : Fin d) (p : S) (e n m : ℤ) : Prop :=
  ∃ (T : Set S) (g h : S → ℤ), IsOpen T ∧ p ∈ T ∧ p ∈ range (a i) ∧ p ∈ range (b j) ∧
    IsSideIndicator T (range (a i)) g ∧ IsSideIndicator T (range (b j)) h ∧
    ∀ z ∈ T, z ∉ (⋃ k, range (a k)) → z ∉ (⋃ k, range (b k)) → f z = e + n * g z + m * h z

variable {a b : Fin d → Circle → S} {f : S → ℤ} {i j : Fin d} {p : S} {e n m : ℤ}

/-- The description is symmetric in the two families. -/
theorem IsSideSum.swap (h : IsSideSum a b f i j p e n m) : IsSideSum b a f j i p e m n := by
  obtain ⟨T, g, g', hT, hp, hpa, hpb, hg, hg', hf⟩ := h
  exact ⟨T, g', g, hT, hp, hpb, hpa, hg', hg, fun z hz hb ha => by rw [hf z hz ha hb]; ring⟩

section Crossing

variable {c : OpenPartialHomeomorph (univ : Set S) ℂ}

/-- A small disc of a crossing chart covers a neighbourhood of the crossing. -/
theorem image_ball_mem_nhds {A B : Set S} (hc : IsCrossingChart univ A B p c) {r : ℝ} (hr : 0 < r)
    (hr1 : r ≤ 1) : chartPoint c '' ball 0 r ∈ 𝓝 p := by
  have hsub : ball (0 : ℂ) r ⊆ c.symm.source := by
    rw [OpenPartialHomeomorph.symm_source, hc.1]
    exact ball_subset_ball hr1
  have h1 : IsOpen (c.symm '' ball (0 : ℂ) r) := c.symm.isOpen_image_of_subset_source isOpen_ball hsub
  have h2 : IsOpen (chartPoint c '' ball (0 : ℂ) r) := by
    have he : chartPoint c '' ball (0 : ℂ) r = Subtype.val '' (c.symm '' ball (0 : ℂ) r) := by
      rw [image_image]; rfl
    rw [he]
    exact isOpen_univ.isOpenMap_subtype_val _ h1
  exact h2.mem_nhds ⟨0, mem_ball_self hr, hc.2.1⟩

/-- In a small disc of a chart in which `C` is the axis `L = 0` an indicator of a side of `C` has
one value on each side of the axis, and these are zero and one. -/
theorem exists_side_values {A B : Set S} (hc : IsCrossingChart univ A B p c) {T C : Set S}
    {g : S → ℤ} (hg : IsSideIndicator T C g) (hpT : p ∈ T) (hpC : p ∈ C) {L : ℂ →L[ℝ] ℝ} {r : ℝ}
    (hr : 0 < r) (hr1 : r ≤ 1) (hT : MapsTo (chartPoint c) (ball 0 r) T)
    (hax : ∀ z ∈ ball (0 : ℂ) r, chartPoint c z ∈ C ↔ L z = 0) :
    ∃ s : ℤ, (s = 0 ∨ s = 1) ∧ ∀ z ∈ ball (0 : ℂ) r, (0 < L z → g (chartPoint c z) = s) ∧
      (L z < 0 → g (chartPoint c z) = 1 - s) := by
  set P : Set ℂ := ball 0 r ∩ {z | 0 < L z}
  set N : Set ℂ := ball 0 r ∩ {z | L z < 0}
  have hPc : IsPreconnected P :=
    ((convex_ball 0 r).inter (convex_halfSpace_gt L.toLinearMap.isLinear 0)).isPreconnected
  have hNc : IsPreconnected N :=
    ((convex_ball 0 r).inter (convex_halfSpace_lt L.toLinearMap.isLinear 0)).isPreconnected
  have hconst : ∀ Q : Set ℂ, IsPreconnected Q → Q ⊆ ball 0 r → (∀ z ∈ Q, L z ≠ 0) →
      ∀ z ∈ Q, ∀ w ∈ Q, g (chartPoint c z) = g (chartPoint c w) := by
    intro Q hQ hQr hQ0 z hz w hw
    have hmaps : MapsTo (chartPoint c) Q (T \ C) := fun u hu =>
      ⟨hT (hQr hu), fun h => hQ0 u hu ((hax u (hQr hu)).1 h)⟩
    exact hQ.constant ((hg.continuousOn.comp ((continuousOn_chartPoint hc).mono
      (hQr.trans (ball_subset_ball hr1))) hmaps)) hz hw
  have hP' := hconst P hPc inter_subset_left fun z hz => ne_of_gt hz.2
  have hN' := hconst N hNc inter_subset_left fun z hz => ne_of_lt hz.2
  have hpick : ∀ v : ℤ, p ∈ closure {x ∈ T \ C | g x = v} →
      ∃ z, (z ∈ P ∨ z ∈ N) ∧ g (chartPoint c z) = v := by
    intro v hv
    obtain ⟨x, ⟨z, hz, rfl⟩, hx, hxv⟩ :=
      mem_closure_iff_nhds.1 hv _ (image_ball_mem_nhds hc hr hr1)
    have hne : L z ≠ 0 := fun h => hx.2 ((hax z hz).2 h)
    exact ⟨z, (lt_or_gt_of_ne hne).symm.imp (fun h => ⟨hz, h⟩) fun h => ⟨hz, h⟩, hxv⟩
  obtain ⟨z₁, h1, e1⟩ := hpick 1 (hg.mem_closure_one p ⟨hpC, hpT⟩)
  obtain ⟨z₀, h0, e0⟩ := hpick 0 (hg.mem_closure_zero p ⟨hpC, hpT⟩)
  rcases h1 with h1 | h1 <;> rcases h0 with h0 | h0
  · exact absurd ((e1.symm.trans (hP' _ h1 _ h0)).trans e0) one_ne_zero
  · exact ⟨1, Or.inr rfl, fun z hz => ⟨fun h => (hP' z ⟨hz, h⟩ _ h1).trans e1,
      fun h => by rw [(hN' z ⟨hz, h⟩ _ h0).trans e0]; norm_num⟩⟩
  · exact ⟨0, Or.inl rfl, fun z hz => ⟨fun h => (hP' z ⟨hz, h⟩ _ h0).trans e0,
      fun h => by rw [(hN' z ⟨hz, h⟩ _ h1).trans e1]; norm_num⟩⟩
  · exact absurd ((e1.symm.trans (hN' _ h1 _ h0)).trans e0) one_ne_zero

variable [ChartedSpace ℂ S] [RiemannSurface S]

/-- **The quarters of a sum of sides.**  In every crossing chart the values of the two indicators
in the quarters are those of two half discs. -/
theorem IsSideSum.exists_quarters (h : IsSideSum a b f i j p e n m) (ha : IsCurveFamily a)
    (hb : IsCurveFamily b)
    (hf : ∀ z ∉ (⋃ k, range (a k)) ∪ ⋃ k, range (b k),
      ∀ w ∈ connectedComponentIn ((⋃ k, range (a k)) ∪ ⋃ k, range (b k))ᶜ z, f w = f z)
    (hc : IsCrossingChart univ (⋃ k, range (a k)) (⋃ k, range (b k)) p c) :
    ∃ s t : ℤ, (s = 0 ∨ s = 1) ∧ (t = 0 ∨ t = 1) ∧
      f (quadrantPoint c 0) = e + n * s + m * t ∧
      f (quadrantPoint c 1) = e + n * s + m * (1 - t) ∧
      f (quadrantPoint c 2) = e + n * (1 - s) + m * (1 - t) ∧
      f (quadrantPoint c 3) = e + n * (1 - s) + m * t := by
  obtain ⟨T, g, g', hT, hp, hpa, hpb, hg, hg', hsum⟩ := h
  -- near the crossing the other circles of the two families are absent
  have honly : ∀ (c : Fin d → Circle → S), IsCurveFamily c → ∀ k, p ∈ range (c k) →
      ∀ᶠ z in 𝓝 p, z ∈ (⋃ l, range (c l)) ↔ z ∈ range (c k) := by
    intro c hc k hk
    have hev : ∀ᶠ z in 𝓝 p, ∀ l, l ≠ k → z ∉ range (c l) := by
      refine eventually_all.2 fun l => ?_
      rcases eq_or_ne l k with rfl | hl
      · exact Eventually.of_forall fun z h' => absurd rfl h'
      · exact ((hc.isClosed_range l).isOpen_compl.eventually_mem
          (disjoint_right.1 (hc.disjoint hl) hk)).mono fun z hz _ => hz
    refine hev.mono fun z hz => ⟨fun hu => ?_, fun hu => mem_iUnion.2 ⟨k, hu⟩⟩
    obtain ⟨l, hl⟩ := mem_iUnion.1 hu
    by_contra hk'
    exact hz l (fun e => hk' (e ▸ hl)) hl
  obtain ⟨r, hr, hr1, hmaps⟩ := exists_ball_subset hc (inter_mem (hT.mem_nhds hp)
    ((honly a ha i hpa).and (honly b hb j hpb)))
  have haxis : ∀ z ∈ ball (0 : ℂ) r, (chartPoint c z ∈ range (a i) ↔ z.im = 0) ∧
      (chartPoint c z ∈ range (b j) ↔ z.re = 0) := fun z hz =>
    ⟨(hmaps hz).2.1.symm.trans (hc.2.2 z (ball_subset_ball hr1 hz)).1,
      (hmaps hz).2.2.symm.trans (hc.2.2 z (ball_subset_ball hr1 hz)).2⟩
  obtain ⟨s, hs, hs'⟩ := exists_side_values hc hg hp hpa (L := Complex.imCLM) hr hr1
    (fun z hz => (hmaps hz).1) fun z hz => (haxis z hz).1
  obtain ⟨t, ht, ht'⟩ := exists_side_values hc hg' hp hpb (L := Complex.reCLM) hr hr1
    (fun z hz => (hmaps hz).1) fun z hz => (haxis z hz).2
  have hq : ∀ k : ZMod 4, ∃ z : ℂ, z ∈ ball (0 : ℂ) r ∧
      0 < (-1 : ℝ) ^ ((k.val + 1) / 2) * z.re ∧ 0 < (-1 : ℝ) ^ (k.val / 2) * z.im ∧
      f (quadrantPoint c k) = e + n * g (chartPoint c z) + m * g' (chartPoint c z) := by
    intro k
    obtain ⟨z, hz, hzr⟩ := exists_sector_point k hr
    have hzs := (mem_sector_iff k z).1 hz
    have hoff := chartPoint_sector_notMem hc hz
    refine ⟨z, hzr, hzs.2.1, hzs.2.2, ?_⟩
    rw [← CornerChart.apply_eq_quadrantPoint hf hc hz]
    exact hsum _ (hmaps hzr).1 (fun h' => hoff (Or.inl h')) fun h' => hoff (Or.inr h')
  obtain ⟨z₀, b₀, r₀, i₀, q₀⟩ := hq 0
  obtain ⟨z₁, b₁, r₁, i₁, q₁⟩ := hq 1
  obtain ⟨z₂, b₂, r₂, i₂, q₂⟩ := hq 2
  obtain ⟨z₃, b₃, r₃, i₃, q₃⟩ := hq 3
  norm_num [show (1 : ZMod 4).val = 1 from rfl, show (2 : ZMod 4).val = 2 from rfl,
    show (3 : ZMod 4).val = 3 from rfl] at r₀ i₀ r₁ i₁ r₂ i₂ r₃ i₃
  refine ⟨s, t, hs, ht, ?_, ?_, ?_, ?_⟩
  · rw [q₀, (hs' z₀ b₀).1 i₀, (ht' z₀ b₀).1 r₀]
  · rw [q₁, (hs' z₁ b₁).1 i₁, (ht' z₁ b₁).2 r₁]
  · rw [q₂, (hs' z₂ b₂).2 i₂, (ht' z₂ b₂).2 r₂]
  · rw [q₃, (hs' z₃ b₃).2 i₃, (ht' z₃ b₃).1 r₃]

/-- The mean of a sum of sides around the crossing. -/
theorem IsSideSum.pointMeasureAt_eq (h : IsSideSum a b f i j p e n m) (ha : IsCurveFamily a)
    (hb : IsCurveFamily b)
    (hf : ∀ z ∉ (⋃ k, range (a k)) ∪ ⋃ k, range (b k),
      ∀ w ∈ connectedComponentIn ((⋃ k, range (a k)) ∪ ⋃ k, range (b k))ᶜ z, f w = f z)
    (hp : IsCrossing (range ∘ a) (range ∘ b) p) :
    pointMeasureAt (range ∘ a) (range ∘ b) f p = e + ((n : ℚ) + m) / 2 := by
  obtain ⟨s, t, -, -, h0, h1, h2, h3⟩ :=
    h.exists_quarters ha hb hf (Classical.choose_spec hp)
  rw [pointMeasureAt, dif_pos hp, show (Finset.univ : Finset (ZMod 4)) = {0, 1, 2, 3} from rfl]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]
  unfold crossingChart
  rw [h0, h1, h2, h3]
  push_cast
  ring

/-- A function on the regions that is a sum of sides at every crossing is a periodic domain. -/
theorem isPeriodicDomain_of_isSideSum (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hf : ∀ z ∉ (⋃ k, range (a k)) ∪ ⋃ k, range (b k),
      ∀ w ∈ connectedComponentIn ((⋃ k, range (a k)) ∪ ⋃ k, range (b k))ᶜ z, f w = f z)
    {O : Set S} (hO : ∀ y ∈ O, f y = 0)
    (hside : ∀ p ∈ (⋃ k, range (a k)) ∩ ⋃ k, range (b k),
      ∃ i j e n m, IsSideSum a b f i j p e n m) :
    IsPeriodicDomain univ (⋃ k, range (a k)) (⋃ k, range (b k)) O f := by
  refine ⟨fun x hx y hy => hf x hx.2 y (by rwa [← compl_eq_univ_sdiff] at hy), hO,
    fun p hp c hc q hq => ?_⟩
  obtain ⟨i, j, e, n, m, h⟩ := hside p hp
  obtain ⟨s, t, -, -, h0, h1, h2, h3⟩ := h.exists_quarters ha hb hf hc
  have hval : ∀ k, f (q k) = f (quadrantPoint c k) := fun k => by
    obtain ⟨z, hz, hzq⟩ := hq k
    rw [← hzq]
    exact CornerChart.apply_eq_quadrantPoint hf hc hz
  rw [show (Finset.univ : Finset (ZMod 4)) = {0, 1, 2, 3} from rfl, Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton, hval,
    hval, hval, hval, h0, h1, h2, h3]
  norm_num [show (1 : ZMod 4).val = 1 from rfl, show (2 : ZMod 4).val = 2 from rfl,
    show (3 : ZMod 4).val = 3 from rfl]
  ring

/-- **The jumps of a periodic domain.**  Across every circle of the first family a periodic
domain has one jump, which at a crossing where it is a sum of sides is the multiple of the side
of that circle, up to sign. -/
theorem exists_jump_of_isPeriodicDomain (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hab : Crosses a b) {O : Set S}
    (hP : IsPeriodicDomain univ (⋃ k, range (a k)) (⋃ k, range (b k)) O f)
    {x : SymmetricProductSpace S d}
    (hx : x ∈ torus (fun k => range (a k)) ∩ torus fun k => range (b k)) {N : Fin d → ℤ}
    (hN : ∀ i j p, p ∈ range (a i) → p ∈ range (b j) → ∃ e m, IsSideSum a b f i j p e (N i) m) :
    ∃ N' : Fin d → ℤ, (∀ k, N' k = N k ∨ N' k = -N k) ∧
      ∀ k t, (∀ j, a k (Circle.exp t) ∉ range (b j)) → HasJump f (a k) t (N' k) := by
  have hf := DomainBoundary.eq_on_regions_of_isPeriodicDomain hP
  obtain ⟨s, t, hs, ht, hjump⟩ := DomainBoundary.exists_boundaryAngles ha hb hab hf
    (DomainBoundary.hasCorners_of_isPeriodicDomain ha hb hab hP x) hx hx
  -- the passages do not depend on the angle
  have hexp : ∀ k, Circle.exp (s k) = Circle.exp (t k) := by
    intro k
    obtain ⟨σ, hσ⟩ := (SymmetricProductSpace.mk_eq_mk_iff _ _).1 (hs.trans ht.symm)
    have hk := congrFun hσ k
    simp only [Function.comp_apply] at hk
    by_cases h : σ k = k
    · rw [h] at hk
      exact ha.injective k hk.symm
    · exact absurd hk.symm fun h' =>
        disjoint_left.1 (ha.disjoint h) ⟨_, rfl⟩ ⟨_, h'.symm⟩
  choose m hm using fun k => Circle.exp_eq_exp.1 (hexp k).symm
  have hcount : ∀ k θ, crossCount θ (s k) (t k) = m k := by
    intro k θ
    rw [crossCount, hm k, show (s k + m k * (2 * Real.pi) - θ) / (2 * Real.pi) =
      (s k - θ) / (2 * Real.pi) + m k by field_simp; ring, Int.floor_add_intCast]
    ring
  have hj : ∀ k θ, a k (Circle.exp θ) ∉ (⋃ j, range (b j)) → HasJump f (a k) θ (m k) :=
    fun k θ hθ => hcount k θ ▸ hjump k θ hθ
  refine ⟨m, fun k => ?_, fun k θ hθ => hj k θ (by simpa [not_exists] using hθ)⟩
  -- compare with the quarters at the crossing of the tuple on this circle
  obtain ⟨⟨P, hP', hPx⟩, Q, hQ, hQx⟩ := hx
  obtain ⟨σ, hσ⟩ := (SymmetricProductSpace.mk_eq_mk_iff _ _).1 (hQx.trans hPx.symm)
  obtain ⟨v, hv⟩ := hP' k
  obtain ⟨j, hjQ⟩ : ∃ j, P k = Q j := by
    refine ⟨σ k, ?_⟩
    simpa using congrFun hσ k
  obtain ⟨w, hw⟩ := hQ j
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective v
  obtain ⟨φ, rfl⟩ := Circle.exp_surjective w
  have hcross : a k (Circle.exp θ) = b j (Circle.exp φ) := by rw [hv, hw, hjQ]
  obtain ⟨r, σ', Ψ, hr, -, -, -, hΨ, -, hpar, -, hax⟩ := exists_straightening_crossing
    (n := 1) one_ne_zero ha hb hab ha.contMDiff hb.contMDiff hcross (U := univ) univ_mem
  obtain ⟨e, m', hsum⟩ := hN k j _ ⟨_, rfl⟩ ⟨_, hcross.symm⟩
  obtain ⟨s', t', hs', -, h0, -, -, h3⟩ := hsum.exists_quarters ha hb hf
    (CornerChart.isCrossingChart_onUniv hΨ.target_eq hΨ.mem_source hΨ.map_self hax)
  obtain ⟨hright, -⟩ := DomainBoundary.eventually_hasJump_crossing ha hb hf hΨ hr hpar hax
  have hoff : ∀ᶠ θ' in 𝓝[>] θ, a k (Circle.exp θ') ∉ ⋃ l, range (b l) := by
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (show θ < θ + r by linarith)),
      self_mem_nhdsWithin] with θ' (h1 : θ' < θ + r) (h2 : θ < θ') hB
    have hu : |(θ' - θ) / r| < 1 := by
      rw [abs_div, abs_of_pos hr, div_lt_one hr, abs_of_pos (sub_pos.2 h2)]
      linarith
    have hu' : (((θ' - θ) / r : ℝ) : ℂ) ∈ Ψ.target := by
      rw [hΨ.target_eq, mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
      exact hu
    have hp : Ψ.symm (((θ' - θ) / r : ℝ) : ℂ) = a k (Circle.exp θ') := by
      rw [hpar _ hu, mul_div_cancel₀ _ hr.ne', add_sub_cancel]
    have h4 := (hax _ (Ψ.map_target hu')).2.1 (hp ▸ hB)
    rw [Ψ.right_inv hu', Complex.ofReal_re] at h4
    exact absurd h4 (div_pos (sub_pos.2 h2) hr).ne'
  obtain ⟨θ', hθ', hθoff⟩ := (hright.and hoff).exists
  have hm' := (hj k θ' hθoff).unique hθ'
  rw [hm', h0, h3]
  rcases hs' with rfl | rfl
  · right; ring
  · left; ring

end Crossing

/-! ### Null domains -/

variable [ChartedSpace ℂ S]

/-- A periodic domain of index zero at the tuple `x` that vanishes on `O` and jumps by `n` and
`m` across the circles of the two families. -/
structure IsNullDomain (a b : Fin d → Circle → S) (O : Set S) (x : SymmetricProductSpace S d)
    (f : S → ℤ) (n m : Fin d → ℤ) : Prop where
  /-- It is a periodic domain. -/
  isPeriodicDomain : IsPeriodicDomain univ (⋃ k, range (a k)) (⋃ k, range (b k)) O f
  /-- Its index is zero. -/
  index_eq_zero : eulerMeasure (range ∘ a) (range ∘ b) f +
    2 * pointMeasure (range ∘ a) (range ∘ b) f x = 0
  /-- The jumps across the first family. -/
  jump_first : ∀ k t, (∀ j, a k (Circle.exp t) ∉ range (b j)) → HasJump f (a k) t (n k)
  /-- The jumps across the second family. -/
  jump_second : ∀ k t, (∀ j, b k (Circle.exp t) ∉ range (a j)) → HasJump f (b k) t (m k)

variable [RiemannSurface S] [CompactSpace S] {a b : Fin d → Circle → S}
  {O : Set S} {x : SymmetricProductSpace S d}

/-- The Euler measure is linear on the functions on the regions. -/
theorem eulerMeasure_combination (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hab : Crosses a b) (hsa : ∀ i, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => a i (Circle.exp θ))
    (hsb : ∀ i, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => b i (Circle.exp θ)) {f g : S → ℤ}
    (hf : ∀ R ∈ regions (range ∘ a) (range ∘ b), ∀ s ∈ R, f s = regionValue f R)
    (hg : ∀ R ∈ regions (range ∘ a) (range ∘ b), ∀ s ∈ R, g s = regionValue g R) (u v : ℤ) :
    eulerMeasure (range ∘ a) (range ∘ b) (u • f + v • g) =
      u * eulerMeasure (range ∘ a) (range ∘ b) f + v * eulerMeasure (range ∘ a) (range ∘ b) g := by
  classical
  obtain ⟨σ, Z, sgn, ψ, -, hzero, -, hσa, -, hσb, -, hsum⟩ :=
    RegionIndex.exists_quarticSection ha hb hab hsa hsb
  have hZ : ↑Z ⊆ offCurves (range ∘ a) (range ∘ b) := by
    intro q hq hqc
    have h0 : σ q = 0 := (hzero q).2 hq
    rcases hqc with h | h <;> obtain ⟨k, s, rfl⟩ := mem_iUnion.1 h
    · obtain ⟨r, hr, he⟩ := hσa k s
      rw [h0] at he
      exact mul_ne_zero (Complex.ofReal_ne_zero.2 hr.ne')
        (pow_ne_zero 4 (ha.velocity_ne_zero k s)) he.symm
    · obtain ⟨r, hr, he⟩ := hσb k s
      rw [h0] at he
      exact mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.2 hr.ne')
        (pow_ne_zero 4 (hb.velocity_ne_zero k s))) (Complex.exp_ne_zero _) he.symm
  have hfg : ∀ R ∈ regions (range ∘ a) (range ∘ b), ∀ s ∈ R,
      (u • f + v • g) s = regionValue (u • f + v • g) R := by
    intro R hR s hs
    have hne : R.Nonempty := ⟨s, hs⟩
    rw [regionValue, dif_pos hne]
    simp only [Pi.add_apply, Pi.smul_apply, hf R hR s hs, hg R hR s hs,
      hf R hR _ hne.some_mem, hg R hR _ hne.some_mem]
  have e1 := IND.sum_mul_eq_four_mul_eulerMeasure hf hZ hsum
  have e2 := IND.sum_mul_eq_four_mul_eulerMeasure hg hZ hsum
  have e3 := IND.sum_mul_eq_four_mul_eulerMeasure hfg hZ hsum
  have hlin : (∑ q ∈ Z, sgn q * (u • f + v • g) q) =
      u * (∑ q ∈ Z, sgn q * f q) + v * ∑ q ∈ Z, sgn q * g q := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun q _ => by simp; ring
  rw [hlin] at e3
  push_cast at e1 e2 e3
  rw [e1, e2] at e3
  linarith

/-- Null domains form a group. -/
theorem IsNullDomain.combination (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hab : Crosses a b) (hsa : ∀ i, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => a i (Circle.exp θ))
    (hsb : ∀ i, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => b i (Circle.exp θ)) {f g : S → ℤ}
    {n m n' m' : Fin d → ℤ} (hf : IsNullDomain a b O x f n m)
    (hg : IsNullDomain a b O x g n' m') (u v : ℤ) :
    IsNullDomain a b O x (u • f + v • g) (u • n + v • n') (u • m + v • m') := by
  refine ⟨⟨fun p hp q hq => ?_, fun y hy => ?_, fun p hp c hc q hq => ?_⟩, ?_,
    fun k t h => ?_, fun k t h => ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, hf.1.1 p hp q hq, hg.1.1 p hp q hq]
  · simp [hf.1.2.1 y hy, hg.1.2.1 y hy]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib,
      mul_left_comm _ u, mul_left_comm _ v, ← Finset.mul_sum, hf.1.2.2 p hp c hc q hq,
      hg.1.2.2 p hp c hc q hq, mul_zero, add_zero]
  · rw [eulerMeasure_combination ha hb hab hsa hsb
      (eq_regionValue_of_isPeriodicDomain hf.1) (eq_regionValue_of_isPeriodicDomain hg.1)]
    have hpm : ∀ p, pointMeasureAt (range ∘ a) (range ∘ b) (u • f + v • g) p =
        u * pointMeasureAt (range ∘ a) (range ∘ b) f p +
          v * pointMeasureAt (range ∘ a) (range ∘ b) g p := by
      intro p
      unfold pointMeasureAt
      split_ifs
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        push_cast
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        ring
      · simp
    have hsum : pointMeasure (range ∘ a) (range ∘ b) (u • f + v • g) x =
        u * pointMeasure (range ∘ a) (range ∘ b) f x +
          v * pointMeasure (range ∘ a) (range ∘ b) g x := by
      simp only [pointMeasure, hpm, Multiset.sum_map_add, Multiset.sum_map_mul_left]
    rw [hsum]
    linear_combination (u : ℚ) * hf.2 + (v : ℚ) * hg.2
  · filter_upwards [hf.3 k t h, hg.3 k t h] with ε h₁ h₂
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [← h₁, ← h₂]
    ring
  · filter_upwards [hf.4 k t h, hg.4 k t h] with ε h₁ h₂
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [← h₁, ← h₂]
    ring

omit [CompactSpace S] in
/-- **Recognition of null domains.**  A function on the regions, zero outside finitely many, that
is a sum of sides at every crossing is a periodic domain; it is null when the index that its
values and means give is zero. -/
theorem exists_isNullDomain (ha : IsCurveFamily a) (hb : IsCurveFamily b) (hab : Crosses a b)
    (hba : Crosses b a) {f : S → ℤ}
    (hloc : ∀ z ∈ offCurves (range ∘ a) (range ∘ b), ∀ᶠ w in 𝓝 z, f w = f z)
    (hO : ∀ y ∈ O, f y = 0) {n m : Fin d → ℤ}
    (hside : ∀ i j p, p ∈ range (a i) → p ∈ range (b j) →
      ∃ e, IsSideSum a b f i j p e (n i) (m j))
    (hx : x ∈ torus (fun k => range (a k)) ∩ torus fun k => range (b k))
    {κ : Type*} [Fintype κ] {R : κ → Set S} (hR : ∀ k, R k ∈ regions (range ∘ a) (range ∘ b))
    (hinj : Function.Injective R) {v : κ → ℤ} (hv : ∀ k, ∀ y ∈ R k, f y = v k)
    (hcover : ∀ y ∈ offCurves (range ∘ a) (range ∘ b), f y ≠ 0 → ∃ k, y ∈ R k) {X : Finset S}
    (hX : ∀ p, p ∈ X ↔ IsCrossing (range ∘ a) (range ∘ b) p)
    (hindex : ∑ k, (v k : ℚ) * AlgebraicTopology.eulerCharacteristic ↥(R k) -
      ∑ p ∈ X, pointMeasureAt (range ∘ a) (range ∘ b) f p +
        2 * pointMeasure (range ∘ a) (range ∘ b) f x = 0) :
    ∃ n' m' : Fin d → ℤ, (∀ k, n' k = n k ∨ n' k = -n k) ∧ (∀ k, m' k = m k ∨ m' k = -m k) ∧
      IsNullDomain a b O x f n' m' := by
  have hconst : ∀ z ∉ (⋃ k, range (a k)) ∪ ⋃ k, range (b k),
      ∀ w ∈ connectedComponentIn ((⋃ k, range (a k)) ∪ ⋃ k, range (b k))ᶜ z, f w = f z := by
    intro z hz w hw
    exact isPreconnected_connectedComponentIn.constant
      (fun y hy => (continuousWithinAt_const (b := f y)).congr_of_eventuallyEq
        (nhdsWithin_le_nhds (hloc y (connectedComponentIn_subset _ _ hy))) rfl) hw
      (mem_connectedComponentIn hz)
  have hP : IsPeriodicDomain univ (⋃ k, range (a k)) (⋃ k, range (b k)) O f :=
    isPeriodicDomain_of_isSideSum ha hb hconst hO fun p hp => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 hp.1
      obtain ⟨j, hj⟩ := mem_iUnion.1 hp.2
      obtain ⟨e, he⟩ := hside i j p hi hj
      exact ⟨i, j, e, n i, m j, he⟩
  have hP' : IsPeriodicDomain univ (⋃ k, range (b k)) (⋃ k, range (a k)) O f := by
    refine isPeriodicDomain_of_isSideSum hb ha (by rwa [union_comm]) hO fun p hp => ?_
    obtain ⟨j, hj⟩ := mem_iUnion.1 hp.1
    obtain ⟨i, hi⟩ := mem_iUnion.1 hp.2
    obtain ⟨e, he⟩ := hside i j p hi hj
    exact ⟨j, i, e, m j, n i, he.swap⟩
  obtain ⟨n', hn', hjn⟩ := exists_jump_of_isPeriodicDomain ha hb hab hP hx
    fun i j p hi hj => (hside i j p hi hj).imp fun e he => ⟨_, he⟩
  obtain ⟨m', hm', hjm⟩ := exists_jump_of_isPeriodicDomain hb ha hba hP' ⟨hx.2, hx.1⟩
    fun j i p hj hi => (hside i j p hi hj).imp fun e he => ⟨_, he.swap⟩
  refine ⟨n', m', hn', hm', hP, ?_, hjn, hjm⟩
  rw [eulerMeasure_eq_sub_sum hR hinj hv hcover hX]
  exact hindex

end FloerAnalysis.HS
