/-
The corners of a function on the regions at the two crossings of a circle.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.TwoHandles.TranslateCrossing
import Canon.Lemmas.FloerAnalysis.CLS.DomainBoundary
import Mathlib.Topology.Separation.Connected

/-!
# The corners of a function along a circle

Along a circle the jump of a function on the regions changes at each crossing by the alternating
sum of its values round the crossing.  So on a circle with two crossings the two sums cancel.  When
the function has unit jumps across both circles of a crossing, some level of it has one corner
there.

## Main definitions

* `AdditionalLemmas.AbsoluteGrading.IsCornerSum A B f p k`: the alternating sum round `p` is `k`.

## Main results

* `AdditionalLemmas.AbsoluteGrading.isCornerSum_zero`: no corner where the function is constant.
* `AdditionalLemmas.AbsoluteGrading.IsCornerSum.add_eq_zero`: two crossings on a circle.
* `AdditionalLemmas.AbsoluteGrading.exists_isCornerSum_level`: a level with one corner.
-/

open Set Filter Topology Metric HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
open FloerAnalysis.DomainBoundary
open scoped Manifold ContDiff Real

noncomputable section

namespace AdditionalLemmas.AbsoluteGrading

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ}

/-- In a positive crossing chart at `p` the alternating sum of `f` round `p` is `k`. -/
def IsCornerSum (A B : Set S) (f : S → ℤ) (p : S) (k : ℤ) : Prop :=
  ∃ Ψ : OpenPartialHomeomorph S ℂ, IsStraightening 1 p Ψ ∧
    (∀ z ∈ Ψ.source, (z ∈ A ↔ (Ψ z).im = 0) ∧ (z ∈ B ↔ (Ψ z).re = 0)) ∧
    CornerChart.alternatingSum f (CornerChart.onUniv Ψ) = k

variable [RiemannSurface S] {a b : Fin d → Circle → S} {f : S → ℤ}

/-- A function that is constant near a crossing has no corner there. -/
theorem isCornerSum_zero (ha : IsCurveFamily a) (hb : IsCurveFamily b) (hab : Crosses a b)
    {i j : Fin d} {p : S} (hpa : p ∈ range (a i)) (hpb : p ∈ range (b j))
    (hp : ∀ᶠ y in 𝓝 p, f y = f p) :
    IsCornerSum (⋃ k, range (a k)) (⋃ k, range (b k)) f p 0 := by
  obtain ⟨u, rfl⟩ := hpa
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
  obtain ⟨v, hv⟩ := hpb
  obtain ⟨φ, rfl⟩ := Circle.exp_surjective v
  obtain ⟨-, -, Ψ, -, -, -, -, hΨ, hsub, -, -, hax⟩ := exists_straightening_crossing
    (n := 1) one_ne_zero ha hb hab ha.contMDiff hb.contMDiff hv.symm hp
  have h : ∀ j, f (quadrantPoint (CornerChart.onUniv Ψ) j) = f (a i (Circle.exp θ)) := fun j =>
    hsub (Ψ.map_target (hΨ.target_eq ▸ mem_ball_zero_iff.2 (CornerChart.middle_mem_sector j).1))
  exact ⟨Ψ, hΨ, hax, by simp only [CornerChart.alternatingSum, h]; ring⟩

/-- **Two crossings on a circle** have opposite corners. -/
theorem IsCornerSum.add_eq_zero (ha : IsCurveFamily a) (hb : IsCurveFamily b) (hab : Crosses a b)
    (hf : ∀ z ∉ (⋃ k, range (a k)) ∪ ⋃ k, range (b k),
      ∀ w ∈ connectedComponentIn ((⋃ k, range (a k)) ∪ ⋃ k, range (b k))ᶜ z, f w = f z)
    {i : Fin d} {α β : ℝ} (hne : Circle.exp α ≠ Circle.exp β)
    (hP : ∀ θ, a i (Circle.exp θ) ∈ ⋃ j, range (b j) ↔
      Circle.exp α = Circle.exp θ ∨ Circle.exp β = Circle.exp θ) {K L : ℤ}
    (hK : IsCornerSum (⋃ k, range (a k)) (⋃ k, range (b k)) f (a i (Circle.exp α)) K)
    (hL : IsCornerSum (⋃ k, range (a k)) (⋃ k, range (b k)) f (a i (Circle.exp β)) L) :
    K + L = 0 := by
  classical
  obtain ⟨Ψα, hΨα, haxα, hKα⟩ := hK
  obtain ⟨Ψβ, hΨβ, haxβ, hLβ⟩ := hL
  set P : Set ℝ := {θ | a i (Circle.exp θ) ∈ ⋃ j, range (b j)}
  set J : ℝ → ℤ := fun θ => if h : ∃ n, HasJump f (a i) θ n then h.choose else 0
  have hJ : ∀ {θ : ℝ} {n : ℤ}, HasJump f (a i) θ n → J θ = n := fun {θ n} h => by
    have he : ∃ n, HasJump f (a i) θ n := ⟨n, h⟩
    simp only [J, dif_pos he]
    exact he.choose_spec.unique h
  have hex : ∀ θ ∉ P, ∃ n, ∀ᶠ t in 𝓝 θ, HasJump f (a i) t n := by
    intro θ hθ
    obtain ⟨n, -, hn⟩ := exists_eventually_hasJump (ha.injective i) (ha.contMDiff i)
      (ha.velocity_ne_zero i) (mem_chart_source ℂ (a i (Circle.exp θ)))
      (eventually_locallyConstant ha hb hf hθ)
    exact ⟨n, hn.mono fun t ht => ht.1⟩
  set s : ℝ → ℤ := fun t => K * ⌊(α - t) / (2 * π)⌋ + L * ⌊(β - t) / (2 * π)⌋ with hs
  have hg : ∀ θ, ∃ m, (∀ᶠ t in 𝓝[≠] θ, J t + s t = m) ∧ (θ ∉ P → J θ + s θ = m) := by
    intro θ
    obtain ⟨Na, δa, hδa, hal, har⟩ := exists_floor_eventually α θ
    obtain ⟨Nb, δb, hδb, hbl, hbr⟩ := exists_floor_eventually β θ
    by_cases hθ : θ ∈ P
    · obtain ⟨j, u, hju⟩ := mem_iUnion.1 hθ
      obtain ⟨φ, rfl⟩ := Circle.exp_surjective u
      obtain ⟨r, σ, Ψ, hr, -, -, -, hΨ, -, hpar, -, hax⟩ := exists_straightening_crossing
        (n := 1) one_ne_zero ha hb hab ha.contMDiff hb.contMDiff hju.symm (U := univ) univ_mem
      have hsum : CornerChart.alternatingSum f (CornerChart.onUniv Ψ) = K * δa + L * δb := by
        rcases (hP θ).1 hθ with h | h
        · rw [hδa.1 h, hδb.2 fun h' => hne (h.trans h'.symm), mul_one, mul_zero, add_zero, ← hKα]
          exact CornerChart.alternatingSum_eq_of_isStraightening hf one_ne_zero one_ne_zero hΨ
            (h ▸ hΨα) hax haxα
        · rw [hδb.1 h, hδa.2 fun h' => hne (h'.trans h.symm), mul_one, mul_zero, zero_add, ← hLβ]
          exact CornerChart.alternatingSum_eq_of_isStraightening hf one_ne_zero one_ne_zero hΨ
            (h ▸ hΨβ) hax haxβ
      obtain ⟨hjr, hjl⟩ := eventually_hasJump_crossing ha hb hf hΨ hr hpar hax
      refine ⟨f (quadrantPoint (CornerChart.onUniv Ψ) 1) -
        f (quadrantPoint (CornerChart.onUniv Ψ) 2) + (K * Na + L * Nb), ?_, fun h => absurd hθ h⟩
      rw [punctured_nhds_eq_nhdsWithin_sup_nhdsWithin, eventually_sup]
      constructor
      · filter_upwards [hjl, hal, hbl] with t h1 h2 h3
        rw [hJ h1, hs]
        simp only [h2, h3]
      · filter_upwards [hjr, har, hbr] with t h1 h2 h3
        rw [hJ h1, hs]
        simp only [h2, h3]
        simp only [CornerChart.alternatingSum] at hsum
        linarith
    · obtain ⟨n, hn⟩ := hex θ hθ
      have h2 : Circle.exp α ≠ Circle.exp θ := fun h => hθ ((hP θ).2 (Or.inl h))
      have h3 : Circle.exp β ≠ Circle.exp θ := fun h => hθ ((hP θ).2 (Or.inr h))
      -- both floors are constant near a point without a jump
      have hflat : ∀ {z : ℝ}, Circle.exp z ≠ Circle.exp θ →
          ∀ᶠ t in 𝓝 θ, ⌊(z - t) / (2 * π)⌋ = ⌊(z - θ) / (2 * π)⌋ := by
        intro z hz
        have hπ : (0 : ℝ) < 2 * π := by positivity
        have h1 : (⌊(z - θ) / (2 * π)⌋ : ℝ) < (z - θ) / (2 * π) := by
          refine lt_of_le_of_ne (Int.floor_le _) fun he => hz ?_
          refine Circle.exp_eq_exp.2 ⟨⌊(z - θ) / (2 * π)⌋, ?_⟩
          rw [he, div_mul_cancel₀ _ hπ.ne']
          ring
        have hc : Continuous fun t : ℝ => (z - t) / (2 * π) := by fun_prop
        filter_upwards [hc.continuousAt.preimage_mem_nhds
          (Ioo_mem_nhds h1 (Int.lt_floor_add_one _))] with t ht
        exact Int.floor_eq_iff.2 ⟨ht.1.le, ht.2⟩
      have hev : ∀ᶠ t in 𝓝 θ, J t + s t = n + s θ := by
        filter_upwards [hn, hflat h2, hflat h3] with t h1 h2 h3
        rw [hJ h1, hs]
        simp only [h2, h3]
      exact ⟨_, hev.filter_mono nhdsWithin_le_nhds, fun _ => hev.self_of_nhds⟩
  obtain ⟨m, hm⟩ := exists_eq_of_eventually_punctured hg
  -- a point without a crossing and the same point after a turn
  have : PathConnectedSpace Circle :=
    Circle.exp_surjective.pathConnectedSpace Circle.exp.continuous
  have : Nontrivial Circle := ⟨_, _, hne⟩
  have : Infinite Circle := PreconnectedSpace.infinite
  obtain ⟨u, hu⟩ := ({Circle.exp α, Circle.exp β} : Set Circle).toFinite.infinite_compl.nonempty
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
  have hθ : θ ∉ P := fun h => hu (by
    rcases (hP θ).1 h with h | h
    exacts [Or.inl h.symm, Or.inr h.symm])
  have hturn : Circle.exp (θ + 2 * π) = Circle.exp θ := Circle.periodic_exp θ
  have hθ' : θ + 2 * π ∉ P := fun h => hθ (by rwa [mem_ofPred_eq, ← hturn])
  have hJθ : J (θ + 2 * π) = J θ := by
    obtain ⟨n, hn⟩ := hex θ hθ
    refine (hJ (n := n) ?_).trans (hJ hn.self_of_nhds).symm
    have h := hn.self_of_nhds
    simp only [HasJump, sidePoint, hturn] at h ⊢
    exact h
  have hsθ : s (θ + 2 * π) = s θ - (K + L) := by
    have hfl : ∀ z : ℝ, ⌊(z - (θ + 2 * π)) / (2 * π)⌋ = ⌊(z - θ) / (2 * π)⌋ - 1 := fun z => by
      rw [← Int.floor_sub_one]
      congr 1
      field_simp
      ring
    simp only [hs, hfl]
    ring
  have h1 := hm θ hθ
  have h2 := hm _ hθ'
  rw [hJθ, hsθ] at h2
  linarith

/-- **A level with one corner**: if a function on the regions jumps by one or minus one across each
circle of a crossing, the signed indicator of some level of it has the corner one there. -/
theorem exists_isCornerSum_level (ha : IsCurveFamily a) (hb : IsCurveFamily b) (hab : Crosses a b)
    (hf : ∀ z ∉ (⋃ k, range (a k)) ∪ ⋃ k, range (b k),
      ∀ w ∈ connectedComponentIn ((⋃ k, range (a k)) ∪ ⋃ k, range (b k))ᶜ z, f w = f z)
    {i j : Fin d} {p : S} (hpa : p ∈ range (a i)) (hpb : p ∈ range (b j)) {ε k : ℤ}
    (hε : ε.natAbs = 1) (hk : k.natAbs = 1)
    (hja : ∀ θ, (∀ l, a i (Circle.exp θ) ∉ range (b l)) → HasJump f (a i) θ ε)
    (hjb : HasCircleJump f (⋃ l, range (a l)) (b j) k) :
    ∃ m κ : ℤ, IsCornerSum (⋃ k, range (a k)) (⋃ k, range (b k))
      (fun y => if m ≤ f y then κ else 0) p 1 := by
  obtain ⟨u, rfl⟩ := hpa
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
  obtain ⟨w, hw⟩ := hpb
  obtain ⟨φ, rfl⟩ := Circle.exp_surjective w
  obtain ⟨r, σ, Ψ, hr, -, -, -, hΨ, -, hpar, hparb, hax⟩ := exists_straightening_crossing
    (n := 1) one_ne_zero ha hb hab ha.contMDiff hb.contMDiff hw.symm (U := univ) Filter.univ_mem
  have hc := CornerChart.isCrossingChart_onUniv hΨ.target_eq hΨ.mem_source hΨ.map_self hax
  set q : ZMod 4 → ℤ := fun l => f (quadrantPoint (CornerChart.onUniv Ψ) l) with hq
  -- the jumps along the first circle
  have hoff : ∀ t : ℝ, |t - θ| < r → t ≠ θ → ∀ l, a i (Circle.exp t) ∉ range (b l) := by
    intro t ht hne l hl
    have hu : |(t - θ) / r| < 1 := by rwa [abs_div, abs_of_pos hr, div_lt_one hr]
    have ht' : (((t - θ) / r : ℝ) : ℂ) ∈ Ψ.target := by
      rw [hΨ.target_eq]
      simpa only [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs] using hu
    have he : Ψ.symm (((t - θ) / r : ℝ) : ℂ) = a i (Circle.exp t) := by
      rw [hpar _ hu, mul_div_cancel₀ _ hr.ne', add_sub_cancel]
    have hre := (hax _ (Ψ.map_target ht')).2.1 (he ▸ mem_iUnion.2 ⟨l, hl⟩)
    rw [Ψ.right_inv ht', Complex.ofReal_re] at hre
    rcases div_eq_zero_iff.1 hre with h | h
    exacts [hne (sub_eq_zero.1 h), hr.ne' h]
  obtain ⟨hright, hleft⟩ := eventually_hasJump_crossing ha hb hf hΨ hr hpar hax
  have hnear : ∀ᶠ t in 𝓝 θ, |t - θ| < r := by
    filter_upwards [Metric.ball_mem_nhds θ hr] with t ht
    rwa [Metric.mem_ball, Real.dist_eq] at ht
  have h03 : q 0 - q 3 = ε := by
    obtain ⟨t, ⟨h1, h2⟩, ht⟩ :=
      ((hright.and (hnear.filter_mono nhdsWithin_le_nhds)).and self_mem_nhdsWithin).exists
    exact h1.unique (hja t (hoff t h2 (ne_of_gt ht)))
  have h12 : q 1 - q 2 = ε := by
    obtain ⟨t, ⟨h1, h2⟩, ht⟩ :=
      ((hleft.and (hnear.filter_mono nhdsWithin_le_nhds)).and self_mem_nhdsWithin).exists
    exact h1.unique (hja t (hoff t h2 (ne_of_lt ht)))
  -- the values on either side of the second circle
  have h01 : (q 0 - q 1).natAbs = 1 := by
    have hhalf : |(1 / 2 : ℝ)| < 1 := by norm_num
    have hI : (((1 / 2 : ℝ) : ℂ) * Complex.I) ∈ Ψ.target := by
      rw [hΨ.target_eq, mem_ball_zero_iff, norm_mul, Complex.norm_I, mul_one, Complex.norm_real]
      exact hhalf
    set y := Ψ.symm (((1 / 2 : ℝ) : ℂ) * Complex.I) with hy
    have hyb : y = b j (Circle.exp (φ + σ * (1 / 2))) := hparb _ hhalf
    have hyΨ : Ψ y = ((1 / 2 : ℝ) : ℂ) * Complex.I := Ψ.right_inv hI
    have hys : y ∈ Ψ.source := Ψ.map_target hI
    have hya : y ∉ ⋃ l, range (a l) := fun h => by
      have := (hax y hys).1.1 h
      rw [hyΨ] at this
      simp at this
    set N : Set S := Ψ.source ∩ Ψ ⁻¹' {z | 0 < z.im} ∩ ⋂ l ∈ {l | l ≠ j}, (range (b l))ᶜ
    have hNopen : IsOpen N := (Ψ.isOpen_inter_preimage
      (isOpen_lt continuous_const Complex.continuous_im)).inter
      ((Set.toFinite _).isOpen_biInter fun l _ => (hb.isClosed_range l).isOpen_compl)
    have hyN : y ∈ N := by
      refine ⟨⟨hys, by simp [hyΨ]⟩, mem_iInter₂.2 fun l hl h => ?_⟩
      exact disjoint_left.1 (hb.disjoint hl) h ⟨_, hyb.symm⟩
    have hval : ∀ x ∈ N, ∀ l : ZMod 4, Ψ x ∈ HeegaardFloer.sector l → f x = q l := by
      intro x hx l hl
      have h := CornerChart.apply_eq_quadrantPoint hf hc hl
      rwa [CornerChart.onUniv_symm_apply, Ψ.left_inv hx.1.1] at h
    have hball : ∀ x ∈ N, ‖Ψ x‖ < 1 := fun x hx => by
      have := Ψ.map_source hx.1.1
      rwa [hΨ.target_eq, mem_ball_zero_iff] at this
    have hk0 : k ≠ 0 := by omega
    rw [FloerTheory.AbsoluteGrading.natAbs_sub_of_hasCircleJump (hb.injective j) (hb.contMDiff j)
      (hb.velocity_ne_zero j) (isClosed_iUnion_of_finite ha.isClosed_range) hjb hk0 (hyb ▸ hya)
      (g := fun x => (Ψ x).re) (hNopen.mem_nhds (hyb ▸ hyN)) (fun x hx hx0 => ?_)
      (fun x hx hx0 => hval x hx 0 ?_) fun x hx hx0 => hval x hx 1 ?_]
    · exact hk
    · obtain ⟨l, hl⟩ := mem_iUnion.1 ((hax x hx.1.1).2.2 hx0)
      by_contra hne
      exact mem_iInter₂.1 hx.2 l (fun e => hne (e ▸ hl)) hl
    · exact (Manifold3.mem_sector_iff 0 _).2
        ⟨hball x hx, by simpa using hx0, by simpa using (show 0 < (Ψ x).im from hx.1.2)⟩
    · refine (Manifold3.mem_sector_iff 1 _).2 ⟨hball x hx, ?_, ?_⟩
      · simpa [show (1 : ZMod 4).val = 1 from rfl] using hx0
      · simpa [show (1 : ZMod 4).val = 1 from rfl] using (show 0 < (Ψ x).im from hx.1.2)
  -- one of the four values is the largest
  obtain ⟨m, κ, h⟩ : ∃ m κ : ℤ, (if m ≤ q 0 then κ else 0) - (if m ≤ q 1 then κ else 0) +
      (if m ≤ q 2 then κ else 0) - (if m ≤ q 3 then κ else 0) = 1 := by
    have h : (q 1 < q 0 ∧ q 2 < q 0 ∧ q 3 < q 0) ∨ (q 0 < q 2 ∧ q 1 < q 2 ∧ q 3 < q 2) ∨
        (q 0 < q 1 ∧ q 2 < q 1 ∧ q 3 < q 1) ∨ (q 0 < q 3 ∧ q 1 < q 3 ∧ q 2 < q 3) := by omega
    rcases h with ⟨h, h', h''⟩ | ⟨h, h', h''⟩ | ⟨h, h', h''⟩ | ⟨h, h', h''⟩
    · exact ⟨q 0, 1, by simp [not_le.2 h, not_le.2 h', not_le.2 h'']⟩
    · exact ⟨q 2, 1, by simp [not_le.2 h, not_le.2 h', not_le.2 h'']⟩
    · exact ⟨q 1, -1, by simp [not_le.2 h, not_le.2 h', not_le.2 h'']⟩
    · exact ⟨q 3, -1, by simp [not_le.2 h, not_le.2 h', not_le.2 h'']⟩
  exact ⟨m, κ, Ψ, hΨ, hax, h⟩

end AdditionalLemmas.AbsoluteGrading
