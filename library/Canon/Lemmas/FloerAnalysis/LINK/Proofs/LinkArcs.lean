/-
The bumped link is compatible with the diagram on the surface of its tubes with tunnels.
-/
import Canon.Lemmas.FloerAnalysis.LINK.Proofs.BumpedLink
import Canon.Lemmas.FloerAnalysis.LINK.Proofs.LensDiscs
import Canon.Lemmas.FloerAnalysis.LINK.Proofs.SurfacePieces
import Canon.Manifold3.LinkDiagram

/-!
# A link as a link of the diagram on its tubes

The link pushed out of its tubes over a short interval on every component crosses the surface of
the tubes with tunnels at the ends of these intervals.  The radial discs over the intervals avoid
the upper circles and those over their complements the lower circles, so the diagram, pointed at
the ends, is a diagram of the pushed link.

## Main results

* `Manifold3.IsPointedHeegaardDiagram.replace_basepoints`: basepoints may move in the components
  of the surface without either kind of circle.
* `FloerAnalysis.Link.exists_isLinkDiagram_bumpedLink`: the diagram of the pushed link.
-/

noncomputable section

open Set Function Filter Metric
open scoped Manifold ContDiff Topology Real

namespace Manifold3

/-- Basepoints may be replaced by others in the same components of the surface without the
lower circles and of the surface without the upper circles. -/
theorem IsPointedHeegaardDiagram.replace_basepoints {M : Type*} [TopologicalSpace M] [T2Space M]
    {g k : ℕ} {H₁ H₂ : Set M} {α β : Fin (g + k - 1) → Circle → M} {w z : Fin k → M}
    (h : IsPointedHeegaardDiagram g k H₁ H₂ α β w) (hzi : Injective z)
    (hz : ∀ i, z i ∈ (H₁ ∩ H₂) \ (circleSet α ∪ circleSet β))
    (hl : ∀ i, z i ∈ connectedComponentIn ((H₁ ∩ H₂) \ circleSet α) (w i))
    (hu : ∀ i, z i ∈ connectedComponentIn ((H₁ ∩ H₂) \ circleSet β) (w i)) :
    IsPointedHeegaardDiagram g k H₁ H₂ α β z := by
  have key : ∀ {A : Set M}, (∀ i, w i ∈ A) → (∀ i, z i ∈ connectedComponentIn A (w i)) →
      (∀ x ∈ A, ∃! i, w i ∈ connectedComponentIn A x) →
      ∀ x ∈ A, ∃! i, z i ∈ connectedComponentIn A x := by
    intro A hwA hzw h x hx
    refine (existsUnique_congr fun i => ?_).1 (h x hx)
    have e := connectedComponentIn_eq (hzw i)
    constructor <;> intro hi
    · rw [connectedComponentIn_eq hi]
      exact hzw i
    · rw [connectedComponentIn_eq hi, ← e]
      exact mem_connectedComponentIn (hwA i)
  exact { h with
    basepoint_injective := hzi
    basepoint_mem := hz
    lower_component := key
      (fun i => ⟨(h.basepoint_mem i).1, fun e => (h.basepoint_mem i).2 (Or.inl e)⟩) hl
      h.lower_component
    upper_component := key
      (fun i => ⟨(h.basepoint_mem i).1, fun e => (h.basepoint_mem i).2 (Or.inr e)⟩) hu
      h.upper_component }

end Manifold3

namespace FloerAnalysis.Link

open Manifold3 Manifold3.TunnelFilling
open FloerAnalysis.Surgery (closedFeet sidePoint sidePoint_two)

variable {M : Canon.ClosedOrientedManifold 3} {n t g : ℕ} {L : Knot.Link (𝓡 3) M.carrier n}

/-- **The pushed link and its diagram.** -/
theorem exists_isLinkDiagram_bumpedLink (T : Knot.Tube L) {φ : Fin t → E3 → M.carrier}
    (hφ : IsTunnelCharts T.closedTube φ) {a θ : Fin n → ℝ} {ε : ℝ} {P : Set M.carrier}
    {α β : Fin (g + n - 1) → Circle → M.carrier} {w : Fin n → M.carrier}
    (hε : 0 < ε) (hε1 : ε < 1) (hP : IsCompact P) (hbody : linkBody T φ ⊆ T.closedTube ∪ P)
    (hPa : ∀ i s, |s - a i| ≤ ε → T i (s, (Circle.exp (θ i) : ℂ)) ∉ P)
    (hfeet : ∀ i s, T i (s, (Circle.exp (θ i) : ℂ)) ∉ ⋃ j, φ j '' closedFeet)
    (hD : IsPointedHeegaardDiagram g n (linkBody T φ) (closure (linkBody T φ)ᶜ) α β w)
    (hw : ∀ i, w i = T i (a i - ε, (Circle.exp (θ i) : ℂ)))
    (hα : circleSet α = lowerCuts T φ a)
    (hβ : ∀ i s, |s - a i| ≤ ε → T i (s, (Circle.exp (θ i) : ℂ)) ∉ circleSet β) :
    ∃ L' : Knot.Link (𝓡 3) M.carrier n, L.IsotopicB L' ∧
      IsLinkDiagram g n (linkBody T φ) (closure (linkBody T φ)ᶜ) α β w
        (fun i => T i (a i + ε, (Circle.exp (θ i) : ℂ))) L' ∧
      ∀ i, w i ∈ range (L' i) ∧ T i (a i + ε, (Circle.exp (θ i) : ℂ)) ∈ range (L' i) := by
  set N := linkBody T φ
  set N' := closure Nᶜ
  obtain ⟨v, hv⟩ : ∃ v : Fin n → Circle, ∀ i, Circle.exp (θ i) = v i :=
    ⟨fun i => Circle.exp (θ i), fun _ => rfl⟩
  simp only [hv] at hPa hfeet hw hβ ⊢
  have hεπ : ε < π := by linarith [Real.pi_gt_three]
  have hNc : IsClosed N := (isCompact_linkBody hφ).isClosed
  have hfr : frontier N = N ∩ N' := by
    rw [frontier_eq_closure_inter_closure, hNc.closure_eq]
  have hnorm : ∀ (ρ : ℝ) i, ‖(ρ : ℂ) * (v i : ℂ)‖ = |ρ| := fun ρ i => by
    rw [norm_mul, (v i).norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs]
  -- the points at radius one, less than one and more than one
  have hone : ∀ i s, T i (s, (v i : ℂ)) ∈ N ∩ N' := fun i s =>
    hfr ▸ apply_mem_frontier_linkBody hφ (hfeet i s)
  have hin : ∀ i s (ρ : ℝ), |ρ| < 1 → T i (s, (ρ : ℂ) * (v i : ℂ)) ∉ N' := fun i s ρ hρ h => by
    obtain ⟨y, hy, hyN⟩ := mem_closure_iff.1 h _ T.isOpen_openTube
      (T.apply_mem_openTube_iff.2 (by rwa [hnorm]))
    refine hyN (Or.inl ?_)
    obtain ⟨j, q, hq, rfl⟩ := mem_iUnion.1 hy
    exact mem_iUnion.2 ⟨j, q, ⟨hq.1, ball_subset_closedBall hq.2⟩, rfl⟩
  obtain ⟨κ, hκ, hκ4, hκP⟩ : ∃ κ : ℝ, 0 < κ ∧ κ < 1 / 4 ∧ ∀ d : ℝ, |d| ≤ 2 * κ → ∀ i s,
      |s - a i| ≤ ε → T i (s, ((1 + d : ℝ) : ℂ) * (v i : ℂ)) ∉ P := by
    have h : ∀ᶠ d in 𝓝 (0 : ℝ), ∀ i, ∀ s ∈ Icc (a i - ε) (a i + ε),
        T i (s, ((1 + d : ℝ) : ℂ) * (v i : ℂ)) ∉ P := eventually_all.2 fun i =>
      isCompact_Icc.eventually_forall_of_forall_eventually
        (P := fun d s => T i (s, ((1 + d : ℝ) : ℂ) * (v i : ℂ)) ∉ P) fun s hs =>
        Tendsto.eventually (p := fun y => y ∉ P)
          ((show Continuous fun z : ℝ × ℝ => T i (z.2, ((1 + z.1 : ℝ) : ℂ) * (v i : ℂ)) from
            (T.continuous i).comp (continuous_snd.prodMk ((Complex.continuous_ofReal.comp
              (continuous_const.add continuous_fst)).mul continuous_const))).tendsto (0, s))
          (hP.isClosed.isOpen_compl.mem_nhds (by
            simpa using hPa i s (abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩)))
    obtain ⟨η, hη, hηP⟩ := Metric.eventually_nhds_iff.1 h
    refine ⟨min (η / 3) (1 / 5), by positivity, (min_le_right _ _).trans_lt (by norm_num),
      fun d hd i s hs => hηP (y := d) ?_ i s ?_⟩
    · rw [Real.dist_eq, sub_zero]
      linarith [min_le_left (η / 3) (1 / 5)]
    · obtain ⟨h1, h2⟩ := abs_le.1 hs
      exact ⟨by linarith, by linarith⟩
  have hout : ∀ i x (ρ : ℝ) (k : ℤ), |x| ≤ ε → 1 < ρ → ρ ≤ 1 + 2 * κ →
      T i (a i + x + k * (2 * π), (ρ : ℂ) * (v i : ℂ)) ∉ N := fun i x ρ k hx h1 h2 h => by
    rw [T.apply_add_int_mul] at h
    rcases hbody h with h | h
    · obtain ⟨j, ⟨s, u⟩, ⟨-, hu⟩, e⟩ := mem_iUnion.1 h
      have hn := (hnorm ρ i).symm.trans (congrArg norm (T.injective e).2.1).symm
      rw [abs_of_pos (zero_lt_one.trans h1)] at hn
      exact absurd (mem_closedBall_zero_iff.1 hu) (by rw [← hn]; exact not_le.2 h1)
    · have := hκP (ρ - 1) (by rw [abs_of_pos (sub_pos.2 h1)]; linarith) i (a i + x)
        (by rwa [add_sub_cancel_left])
      rw [add_sub_cancel] at this
      exact this h
  -- the pushed link
  set L' := bumpedLink T a θ ε κ 1 with hL'
  have happ : ∀ i x (k : ℤ), L' i (a i + x + k * (2 * π)) =
      T i (a i + x + k * (2 * π), ((bump κ ε x : ℝ) : ℂ) * (v i : ℂ)) := fun i x k => by
    rw [hL', bumpedLink_apply, one_mul, hv,
      show a i + x + k * (2 * π) - a i = x + k * (2 * π) by ring,
      bump_add_int_mul]
  have happ0 : ∀ i x, L' i (a i + x) = T i (a i + x, ((bump κ ε x : ℝ) : ℂ) * (v i : ℂ)) :=
    fun i x => by simpa using happ i x 0
  have hbb : ∀ x, 1 / 2 < bump κ ε x ∧ bump κ ε x ≤ 1 + 2 * κ := fun x => by
    obtain ⟨h1, h2⟩ := abs_le.1 (abs_bump_sub_one_le hκ.le ε x)
    constructor <;> linarith
  have hmem : ∀ i s (ρ : ℝ),
      T i (s, (ρ : ℂ) * (v i : ℂ)) ∈ L'.carrier ↔ ρ = bump κ ε (s - a i) := fun i s ρ => by
    constructor
    · intro h
      obtain ⟨j, s', e⟩ := Knot.Link.mem_carrier.1 h
      rw [hL', bumpedLink_apply, one_mul, hv] at e
      obtain ⟨rfl, hρ, k, hk⟩ := T.injective e
      rw [← Complex.ofReal_inj.1 (mul_right_cancel₀ (v j).coe_ne_zero hρ),
        show s' - a j = s - a j + k * (2 * π) by linarith, bump_add_int_mul]
    · intro h
      refine Knot.Link.mem_carrier.2 ⟨i, s, ?_⟩
      rw [hL', bumpedLink_apply, one_mul, hv, h]
  -- the second family of basepoints
  set z : Fin n → M.carrier := fun i => T i (a i + ε, (v i : ℂ))
  have hwL : ∀ i, L' i (a i - ε) = w i := fun i => by
    rw [sub_eq_add_neg, happ0, (bump_eq_one_iff hκ.ne' hε.le hεπ.le
      (by rw [abs_neg, abs_of_pos hε]; exact hεπ.le)).2 (by rw [abs_neg, abs_of_pos hε]), hw]
    simp [sub_eq_add_neg]
  have hzL : ∀ i, L' i (a i + ε) = z i := fun i => by
    rw [happ0, (bump_eq_one_iff hκ.ne' hε.le hεπ.le
      (by rw [abs_of_pos hε]; exact hεπ.le)).2 (abs_of_pos hε)]
    simp [z]
  have hlong : ∀ i x, ε ≤ x → x ≤ 2 * π - ε → T i (a i + x, (v i : ℂ)) ∉ circleSet α := by
    intro i x h1 h2 h
    rw [hα] at h
    rcases h with h | h
    · obtain ⟨j, u, hu⟩ := mem_iUnion.1 h
      obtain ⟨rfl, -, k, hk⟩ := T.injective hu
      have hk1 : (k : ℝ) < 0 := by nlinarith [Real.pi_pos]
      have hk2 : (-1 : ℝ) < k := by nlinarith [Real.pi_pos]
      have hk1' : k < 0 := by exact_mod_cast hk1
      have hk2' : (-1 : ℤ) < k := by exact_mod_cast hk2
      omega
    · obtain ⟨j, u, hu⟩ := mem_iUnion.1 h
      have h' := (Set.ext_iff.1 (preimage_tori hφ j) (sidePoint 0 u)).1
        (by rw [mem_preimage, show φ j (sidePoint 0 u) = _ from hu]
            exact mem_iUnion.2 ⟨i, _, ⟨mem_univ _, mem_sphere_zero_iff_norm.2 (v i).norm_coe⟩, rfl⟩)
      simp [sidePoint_two] at h'
  have hzoff : ∀ i, z i ∈ (N ∩ N') \ (circleSet α ∪ circleSet β) := fun i =>
    ⟨hone _ _, fun h => h.elim (hlong i ε le_rfl (by linarith))
      (hβ i _ (by rw [add_sub_cancel_left, abs_of_pos hε]))⟩
  have hzinj : Injective z := fun i j e => (T.injective e).1
  have hseg : ∀ i {b₁ b₂ : ℝ} {A : Set M.carrier}, b₁ ≤ b₂ →
      (∀ x ∈ Icc b₁ b₂, T i (a i + x, (v i : ℂ)) ∈ A) →
      T i (a i + b₂, (v i : ℂ)) ∈ connectedComponentIn A (T i (a i + b₁, (v i : ℂ))) := by
    intro i b₁ b₂ A hb hA
    exact ((isPreconnected_Icc.image (fun x => T i (a i + x, (v i : ℂ))) ((T.continuous i).comp
      ((continuous_const.add continuous_id).prodMk continuous_const)).continuousOn
      ).subset_connectedComponentIn ⟨b₁, left_mem_Icc.2 hb, rfl⟩
        (image_subset_iff.2 hA)) ⟨b₂, right_mem_Icc.2 hb, rfl⟩
  have hwe : ∀ i, w i = T i (a i + -ε, (v i : ℂ)) := fun i => by rw [hw, ← sub_eq_add_neg]
  have hwe' : ∀ i, w i = T i (a i + (2 * π - ε), (v i : ℂ)) := fun i => by
    rw [hwe, show a i + (2 * π - ε) = a i + -ε + ((1 : ℤ) : ℝ) * (2 * π) by push_cast; ring,
      T.apply_add_int_mul]
  have hP' : IsPointedHeegaardDiagram g n N N' α β z := by
    refine hD.replace_basepoints hzinj hzoff (fun i => ?_) fun i => ?_
    · have h := hseg i (b₁ := ε) (b₂ := 2 * π - ε) (A := (N ∩ N') \ circleSet α) (by linarith)
        fun x hx => ⟨hone _ _, hlong i x hx.1 hx.2⟩
      rw [← hwe'] at h
      rw [← connectedComponentIn_eq h]
      exact mem_connectedComponentIn ⟨(hzoff i).1, fun e => (hzoff i).2 (Or.inl e)⟩
    · rw [hwe]
      exact hseg i (by linarith) fun x hx => ⟨hone _ _, hβ i _ (by
        rw [add_sub_cancel_left]; exact abs_le.2 ⟨hx.1, hx.2⟩)⟩
  -- the lenses
  set G : ℝ → ℝ → ℝ := fun r p => κ * (Real.cos (r * p) - Real.cos r)
  have hG : ∀ r, Continuous (G r) := fun r => by fun_prop
  have hG0 : ∀ r p, |p| = 1 → G r p = 0 := fun r p hp => by
    rcases eq_or_eq_neg_of_abs_eq hp with rfl | rfl <;> simp [G]
  have hG1 : ∀ {r}, 0 < r → r < π → ∀ p, |p| < 1 → 0 < G r p := fun {r} h1 h2 p hp => by
    refine mul_pos hκ (sub_pos.2 ?_)
    rw [← Real.cos_abs (r * p), abs_mul, abs_of_pos h1]
    exact Real.strictAntiOn_cos ⟨by positivity, by nlinarith [abs_nonneg p]⟩ ⟨h1.le, h2.le⟩
      (by nlinarith)
  have hre : ∀ x : closedBall (0 : ℂ) 1, |(x : ℂ).re| ≤ 1 := fun x =>
    (Complex.abs_re_le_norm _).trans (mem_closedBall_zero_iff.1 x.2)
  set r₁ : ℝ := π - ε
  have hr₁ : 0 < r₁ := sub_pos.2 hεπ
  have hr₁π : r₁ < π := by linarith
  have hn₁ : ∀ p, |p| < 1 → -G r₁ p ≠ 0 := fun p hp => neg_ne_zero.2 (hG1 hr₁ hr₁π p hp).ne'
  have hn₀ : ∀ p, |p| < 1 → G ε p ≠ 0 := fun p hp => (hG1 hε hεπ p hp).ne'
  have hz₁ : ∀ p, |p| = 1 → -G r₁ p = 0 := fun p hp => by simp [hG0 r₁ p hp]
  choose D₁ hD₁e hD₁ using fun i => exists_arcDisc (G := fun p => -G r₁ p) T i (v i) (a i + π)
    hr₁ hr₁π (hG r₁).neg hz₁ hn₁
  choose D₂ hD₂e hD₂ using fun i => exists_arcDisc T i (v i) (a i) hε hεπ (hG ε) (hG0 ε) hn₀
  have hb₁ : ∀ p, bump κ ε (π + r₁ * p) = 1 + -G r₁ p := fun p => by
    simp only [bump, G, r₁, Real.cos_pi_sub, add_comm π, Real.cos_add_pi]
    ring
  have hb₀ : ∀ p, bump κ ε (ε * p) = 1 + G ε p := fun p => rfl
  have hl₁ : ∀ x : closedBall (0 : ℂ) 1,
      lens (fun p => -G r₁ p) x ∈ Icc (-(2 * κ)) 0 := fun x => by
    obtain ⟨h1, h2⟩ := div_mem_Icc (mem_closedBall_zero_iff.1 x.2)
    have h3 : 0 ≤ G r₁ (x : ℂ).re := (hre x).lt_or_eq.elim (fun h => (hG1 hr₁ hr₁π _ h).le)
      fun h => (hG0 _ _ h).ge
    have h4 := (hbb (π + r₁ * (x : ℂ).re)).1
    have h5 := abs_le.1 (abs_bump_sub_one_le hκ.le ε (π + r₁ * (x : ℂ).re))
    rw [hb₁] at h4 h5
    rw [lens]
    constructor <;> nlinarith [h5.1]
  have hl₂ : ∀ x : closedBall (0 : ℂ) 1, lens (G ε) x ∈ Icc 0 (2 * κ) := fun x => by
    obtain ⟨h1, h2⟩ := div_mem_Icc (mem_closedBall_zero_iff.1 x.2)
    have h3 : 0 ≤ G ε (x : ℂ).re := (hre x).lt_or_eq.elim (fun h => (hG1 hε hεπ _ h).le)
      fun h => (hG0 _ _ h).ge
    have h5 := abs_le.1 (abs_bump_sub_one_le hκ.le ε (ε * (x : ℂ).re))
    rw [hb₀] at h5
    rw [lens]
    constructor <;> nlinarith [h5.2]
  have hkey : ∀ p, |p| ≤ 1 → ∃ x : closedBall (0 : ℂ) 1, (x : ℂ).re = p ∧ ‖(x : ℂ)‖ = 1 ∧
      (x : ℂ).im ≤ 0 := fun p hp => by
    have h : ‖(⟨p, -√(1 - p ^ 2)⟩ : ℂ)‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← Complex.normSq_eq_norm_sq,
        Complex.normSq_mk, neg_mul_neg, Real.mul_self_sqrt (by nlinarith [sq_abs p, abs_nonneg p])]
      ring
    exact ⟨⟨_, mem_closedBall_zero_iff.2 h.le⟩, rfl, h, neg_nonpos.2 (Real.sqrt_nonneg _)⟩
  refine ⟨L', isotopicB_bumpedLink T a θ ε κ,
    ⟨⟨hD, hP'⟩, fun i => ⟨i, i, a i - ε, a i + ε, ε, hε, hwL i, hzL i, fun u hu => ?_⟩, ?_, ?_,
      ⟨D₁, fun i => ⟨hD₁e i, ?_⟩, ?_, fun i x => ?_, fun i x => ?_, ?_⟩,
      ⟨D₂, fun i => ⟨hD₂e i, ?_⟩, ?_, fun i x => ?_, fun i x => ?_, ?_⟩⟩,
    fun i => ⟨⟨_, hwL i⟩, _, hzL i⟩⟩
  · -- the crossings
    obtain ⟨hu0, huε⟩ := hu
    have hi : ∀ x, ε < |x| → |x| ≤ π → L' i (a i + x) ∉ N' := fun x h1 h2 => by
      rw [happ0]
      refine hin i _ _ ?_
      rw [abs_of_pos (by linarith [(hbb x).1])]
      refine lt_of_le_of_ne (not_lt.1 fun h => ?_) fun h => ?_
      · linarith [(one_lt_bump_iff hκ hε.le hεπ.le h2).1 h]
      · linarith [(bump_eq_one_iff hκ.ne' hε.le hεπ.le h2).1 h]
    have ho : ∀ x, |x| < ε → L' i (a i + x) ∉ N := fun x h1 => by
      rw [happ0]
      simpa using (hout i x _ 0 h1.le
        ((one_lt_bump_iff hκ hε.le hεπ.le (h1.le.trans hεπ.le)).2 h1) (hbb x).2)
    have hπ : 2 * ε < π := by linarith [Real.pi_gt_three]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [sub_sub, sub_eq_add_neg]
      exact hi _ (by rw [abs_neg, abs_of_pos] <;> linarith)
        (by rw [abs_neg, abs_of_pos] <;> linarith)
    · rw [show a i - ε + u = a i + (u - ε) by ring]
      exact ho _ (abs_lt.2 ⟨by linarith, by linarith⟩)
    · rw [show a i + ε - u = a i + (ε - u) by ring]
      exact ho _ (abs_lt.2 ⟨by linarith, by linarith⟩)
    · rw [add_assoc]
      exact hi _ (by rw [abs_of_pos] <;> linarith) (by rw [abs_of_pos] <;> linarith)
  · -- the two families are disjoint
    refine disjoint_left.2 ?_
    rintro _ ⟨i, rfl⟩ ⟨j, e⟩
    rw [hw] at e
    obtain ⟨rfl, -, k, hk⟩ := T.injective e
    have hk1 : (k : ℝ) < 1 := by nlinarith [Real.pi_gt_three]
    have hk2 : 0 < (k : ℝ) := by nlinarith [Real.pi_pos]
    have hk1' : k < 1 := by exact_mod_cast hk1
    have hk2' : 0 < k := by exact_mod_cast hk2
    omega
  · -- the link meets the surface in the basepoints
    refine subset_antisymm ?_ ?_
    · rintro y ⟨hy, hyN, hyN'⟩
      obtain ⟨i, s, rfl⟩ := Knot.Link.mem_carrier.1 hy
      obtain ⟨x, k, hx, rfl⟩ := exists_eq_add_int_mul (a i) s
      have hper : L' i (a i + x + k * (2 * π)) = L' i (a i + x) := by
        rw [happ, T.apply_add_int_mul, ← happ0]
      rw [hper, happ0] at hyN hyN'
      have hb : bump κ ε x = 1 := by
        rcases lt_trichotomy (bump κ ε x) 1 with h | h | h
        · exact absurd hyN' (hin i _ _ (by rwa [abs_of_pos (by linarith [(hbb x).1])]))
        · exact h
        · exact absurd hyN (by simpa using (hout i x _ 0
            ((one_lt_bump_iff hκ hε.le hεπ.le hx).1 h).le h (hbb x).2))
      rw [hper]
      rcases eq_or_eq_neg_of_abs_eq ((bump_eq_one_iff hκ.ne' hε.le hεπ.le hx).1 hb) with rfl | rfl
      · exact Or.inr ⟨i, (hzL i).symm⟩
      · exact Or.inl ⟨i, by rw [← sub_eq_add_neg, hwL]⟩
    · rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · exact ⟨hwL i ▸ L'.apply_mem_carrier i _, (hD.basepoint_mem i).1⟩
      · exact ⟨hzL i ▸ L'.apply_mem_carrier i _, hone _ _⟩
  · -- the lower discs lie in the body, off the lower circles
    rintro _ ⟨x, rfl⟩
    obtain ⟨h1, h2⟩ := hl₁ x
    rw [hD₁]
    refine ⟨?_, fun hA => ?_⟩
    · rcases h2.lt_or_eq with h | h
      · refine Or.inl (mem_iUnion.2 ⟨i, _, ⟨mem_univ _, ?_⟩, rfl⟩)
        rw [mem_closedBall_zero_iff, hnorm, abs_of_pos] <;> linarith
      · rw [h, add_zero, Complex.ofReal_one, one_mul]
        exact (hone _ _).1
    · rcases h2.lt_or_eq with h | h
      · obtain ⟨j, hj⟩ := mem_iUnion.1 hA
        exact hin i _ _ (by rw [abs_of_pos] <;> linarith) (hD.lower_subset j hj).2
      · rw [h, add_zero, Complex.ofReal_one, one_mul, add_assoc] at hA
        obtain ⟨a1, a2⟩ := abs_le.1 (hre x)
        exact hlong i _ (by nlinarith) (by nlinarith) hA
  · intro i j hij
    refine disjoint_left.2 ?_
    rintro _ ⟨x, rfl⟩ ⟨y, e⟩
    rw [hD₁, hD₁] at e
    exact hij (T.injective e).1.symm
  · obtain ⟨h1, h2⟩ := hl₁ x
    rw [hD₁, ← lens_eq_zero_iff hz₁ hn₁ (mem_closedBall_zero_iff.1 x.2)]
    refine ⟨fun h => le_antisymm h2 (not_lt.1 fun h' => hin i _ _ ?_ h), fun h => ?_⟩
    · rw [abs_of_pos] <;> linarith
    · rw [h, add_zero, Complex.ofReal_one, one_mul]
      exact (hone _ _).2
  · rw [hD₁, ← lens_eq_apply_iff hz₁ hn₁ (mem_closedBall_zero_iff.1 x.2), hmem, add_assoc,
      add_sub_cancel_left, hb₁, add_right_inj]
  · -- the link in the body lies on the lower discs
    rintro y ⟨hy, hyN⟩
    obtain ⟨i, s, rfl⟩ := Knot.Link.mem_carrier.1 hy
    obtain ⟨x, k, hx, rfl⟩ := exists_eq_add_int_mul (a i) s
    rw [happ, T.apply_add_int_mul] at hyN
    rw [happ, T.apply_add_int_mul]
    have hxε : ε ≤ |x| := not_lt.1 fun h => absurd hyN (by simpa using (hout i x _ 0 h.le
      ((one_lt_bump_iff hκ hε.le hεπ.le hx).2 h) (hbb x).2))
    obtain ⟨k', p, hp, hxp⟩ : ∃ (k' : ℤ) (p : ℝ), |p| ≤ 1 ∧ π + r₁ * p = x + k' * (2 * π) := by
      obtain ⟨hx1, hx2⟩ := abs_le.1 hx
      have hmk : ∀ y, ε ≤ y → y ≤ 2 * π - ε → ∃ p, |p| ≤ 1 ∧ π + r₁ * p = y := fun y h1 h2 => by
        refine ⟨(y - π) / r₁, ?_, by field_simp; ring⟩
        rw [abs_div, abs_of_pos hr₁, div_le_one hr₁, abs_le]
        constructor <;> linarith
      rcases le_abs.1 hxε with h | h
      · obtain ⟨p, hp, e⟩ := hmk x h (by linarith)
        exact ⟨0, p, hp, by simpa using e⟩
      · obtain ⟨p, hp, e⟩ := hmk (x + 2 * π) (by linarith) (by linarith)
        exact ⟨1, p, hp, by simpa using e⟩
    obtain ⟨z', hz', hz'1, hz'2⟩ := hkey p hp
    refine mem_iUnion.2 ⟨i, z', ?_⟩
    rw [hD₁, (lens_eq_apply_iff hz₁ hn₁ hz'1.le).2 ⟨hz'1, hz'2⟩, hz', ← hb₁, hxp,
      bump_add_int_mul, add_assoc, hxp, ← add_assoc, T.apply_add_int_mul]
  · -- the upper discs lie in the exterior, off the upper circles
    rintro _ ⟨x, rfl⟩
    obtain ⟨h1, h2⟩ := hl₂ x
    have hs : |ε * (x : ℂ).re| ≤ ε := by
      rw [abs_mul, abs_of_pos hε]
      exact mul_le_of_le_one_right hε.le (hre x)
    rw [hD₂]
    rcases h1.lt_or_eq with h | h
    · have hNn : T i (a i + ε * (x : ℂ).re, ((1 + lens (G ε) x : ℝ) : ℂ) * (v i : ℂ)) ∉ N := by
        simpa using (hout i _ _ 0 hs (lt_add_of_pos_right 1 h) (by linarith))
      refine ⟨subset_closure hNn, fun hB => ?_⟩
      obtain ⟨j, hj⟩ := mem_iUnion.1 hB
      exact hNn (hD.upper_subset j hj).1
    · rw [← h, add_zero, Complex.ofReal_one, one_mul]
      exact ⟨(hone _ _).2, hβ i _ (by rwa [add_sub_cancel_left])⟩
  · intro i j hij
    refine disjoint_left.2 ?_
    rintro _ ⟨x, rfl⟩ ⟨y, e⟩
    rw [hD₂, hD₂] at e
    exact hij (T.injective e).1.symm
  · obtain ⟨h1, h2⟩ := hl₂ x
    rw [hD₂, ← lens_eq_zero_iff (hG0 ε) hn₀ (mem_closedBall_zero_iff.1 x.2)]
    refine ⟨fun h => le_antisymm (not_lt.1 fun h' => ?_) h1, fun h => ?_⟩
    · have hs : |ε * (x : ℂ).re| ≤ ε := by
        rw [abs_mul, abs_of_pos hε]
        exact mul_le_of_le_one_right hε.le (hre x)
      exact absurd h (by simpa using
        (hout i _ _ 0 hs (lt_add_of_pos_right 1 h') (by linarith)))
    · rw [h, add_zero, Complex.ofReal_one, one_mul]
      exact (hone _ _).1
  · rw [hD₂, ← lens_eq_apply_iff (hG0 ε) hn₀ (mem_closedBall_zero_iff.1 x.2), hmem,
      add_sub_cancel_left, hb₀, add_right_inj]
  · -- the link in the exterior lies on the upper discs
    rintro y ⟨hy, hyN⟩
    obtain ⟨i, s, rfl⟩ := Knot.Link.mem_carrier.1 hy
    obtain ⟨x, k, hx, rfl⟩ := exists_eq_add_int_mul (a i) s
    rw [happ, T.apply_add_int_mul] at hyN
    rw [happ, T.apply_add_int_mul]
    have hxε : |x| ≤ ε := not_lt.1 fun h => hin i _ _ (by
      rw [abs_of_pos (by linarith [(hbb x).1])]
      refine lt_of_le_of_ne (not_lt.1 fun e => ?_) fun e => ?_
      · linarith [(one_lt_bump_iff hκ hε.le hεπ.le hx).1 e]
      · linarith [(bump_eq_one_iff hκ.ne' hε.le hεπ.le hx).1 e]) hyN
    obtain ⟨z', hz', hz'1, hz'2⟩ := hkey (x / ε) (by
      rw [abs_div, abs_of_pos hε, div_le_one hε]; exact hxε)
    refine mem_iUnion.2 ⟨i, z', ?_⟩
    rw [hD₂, (lens_eq_apply_iff (hG0 ε) hn₀ hz'1.le).2 ⟨hz'1, hz'2⟩, hz', ← hb₀,
      mul_div_cancel₀ _ hε.ne']

end FloerAnalysis.Link
