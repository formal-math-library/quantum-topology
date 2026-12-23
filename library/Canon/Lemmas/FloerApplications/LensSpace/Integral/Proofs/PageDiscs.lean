/-
The discs, the collar and the cut of the page off a tube with tunnels in it.
-/
import Canon.Lemmas.FloerApplications.LensSpace.Integral.PageCollar
import Canon.Lemmas.FloerApplications.LensSpace.Integral.Proofs.PageSweep
import Canon.Lemmas.FloerApplications.LensSpace.Integral.Proofs.PageStretch

/-!
# The discs in a page with tunnels

The page off the tube is cut into a disc along the middle lines of the tunnels.  What is off the
open profiles of the tunnels is a closed disc, as is its preimage under the monodromy, and that
preimage, pushed half way into a thin collar of the rim, lies in the interior of a bigger disc,
the preimage of what is off thinner profiles.

## Main results

* `FarFloer.LensSpace.IsPageTunnels.exists_pageDiscs`: the cut, the collar and the discs.
-/

open Set Metric Function Topology Knot
open FloerAnalysis.Surgery (sideSq sideSq_pos sideSq_eq_one continuous_sideSq isOpenEmbedding_chart)
open FarFloer.Contact (IsPageCut)
open scoped Manifold ContDiff Real

noncomputable section

namespace FarFloer.LensSpace

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {K : Knot.Link (𝓡 3) M 1} {d : ℕ}

/-- Twice the half width of the profile at height `z`. -/
def doubleWidth (z : ℝ) : ℝ :=
  2 * Real.sqrt (sideSq z)

/-- The width is positive over the segment. -/
theorem doubleWidth_pos {z : ℝ} (hz : |z| ≤ 1) : 0 < doubleWidth z :=
  mul_pos two_pos (Real.sqrt_pos.2 (sideSq_pos hz))

/-- The width is continuous. -/
theorem continuous_doubleWidth : Continuous doubleWidth :=
  continuous_const.mul (Real.continuous_sqrt.comp continuous_sideSq)

/-- The strips read on the standard box, with the profiles as the middle halves. -/
def profileStrip (G : Fin d → ℝ × ℝ → M) (i : Fin d) (p : ℝ × ℝ) : M :=
  G i (doubleWidth (2 * p.1 - 1) * p.2, 2 * p.1 - 1)

omit [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- The open middle halves are the open profiles and the closed ones the closed profiles. -/
theorem image_profileStrip_half (G : Fin d → ℝ × ℝ → M) :
    (⋃ i, profileStrip G i '' (Icc 0 1 ×ˢ Ioo (-(1 / 2)) (1 / 2))) = pageProfile G ∧
      (⋃ i, profileStrip G i '' (Icc 0 1 ×ˢ Icc (-(1 / 2)) (1 / 2))) = pageProfileClosure G := by
  have key : ∀ {z u : ℝ}, |z| ≤ 1 →
      ((doubleWidth z * u) ^ 2 < sideSq z ↔ u ∈ Ioo (-(1 / 2) : ℝ) (1 / 2)) ∧
      ((doubleWidth z * u) ^ 2 ≤ sideSq z ↔ u ∈ Icc (-(1 / 2) : ℝ) (1 / 2)) := fun {z u} hz => by
    have h0 := sideSq_pos hz
    have e : (doubleWidth z * u) ^ 2 = sideSq z * (2 * u) ^ 2 := by
      rw [doubleWidth, mul_pow, mul_pow, Real.sq_sqrt h0.le]
      ring
    rw [e, mul_lt_iff_lt_one_right h0, mul_le_iff_le_one_right h0, sq_lt_one_iff_abs_lt_one,
      sq_le_one_iff_abs_le_one, abs_lt, abs_le]
    exact ⟨⟨fun h => ⟨by linarith [h.1], by linarith [h.2]⟩, fun h => ⟨by linarith [h.1],
      by linarith [h.2]⟩⟩, ⟨fun h => ⟨by linarith [h.1], by linarith [h.2]⟩,
      fun h => ⟨by linarith [h.1], by linarith [h.2]⟩⟩⟩
  have hz : ∀ {s : ℝ}, s ∈ Icc (0 : ℝ) 1 → |2 * s - 1| ≤ 1 := fun hs =>
    abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hback : ∀ {q : ℝ × ℝ}, |q.2| ≤ 1 →
      ∃ p : ℝ × ℝ, p.1 ∈ Icc (0 : ℝ) 1 ∧ 2 * p.1 - 1 = q.2 ∧
        doubleWidth q.2 * p.2 = q.1 := fun {q} hq =>
    ⟨((q.2 + 1) / 2, q.1 / doubleWidth q.2), ⟨by linarith [(abs_le.1 hq).1],
      by linarith [(abs_le.1 hq).2]⟩, by ring, mul_div_cancel₀ _ (doubleWidth_pos hq).ne'⟩
  constructor <;> refine subset_antisymm (iUnion_mono fun i => ?_) (iUnion_mono fun i => ?_)
  · rintro _ ⟨p, ⟨hs, hu⟩, rfl⟩
    exact ⟨_, ⟨hz hs, (key (hz hs)).1.2 hu⟩, rfl⟩
  · rintro _ ⟨q, ⟨hq, hy⟩, rfl⟩
    obtain ⟨p, hp, e1, e2⟩ := hback hq
    exact ⟨p, ⟨hp, (key hq).1.1 (e2.symm ▸ hy)⟩, by rw [profileStrip, e1, e2]⟩
  · rintro _ ⟨p, ⟨hs, hu⟩, rfl⟩
    exact ⟨_, ⟨hz hs, (key (hz hs)).2.2 hu⟩, rfl⟩
  · rintro _ ⟨q, ⟨hq, hy⟩, rfl⟩
    obtain ⟨p, hp, e1, e2⟩ := hback hq
    exact ⟨p, ⟨hp, (key hq).2.1 (e2.symm ▸ hy)⟩, by rw [profileStrip, e1, e2]⟩

variable {T : Knot.Tube K} {θ : M → ℂ} {H : ℝ → M ≃ₜ M} {G : Fin d → ℝ × ℝ → M}

/-- The page off the tube with tunnels is cut by `Q` with sides `a`; `c` is a collar of the rim,
fixed by the monodromy; `δ₀` is the page off the open profiles, `δ₁` its preimage under the
monodromy, and the interior of `δ₂` holds `δ₁` pushed half way into the collar. -/
structure IsPageDiscs (θ : M → ℂ) (H : ℝ → M ≃ₜ M) (T : Knot.Tube K) (G : Fin d → ℝ × ℝ → M)
    (Q : ℂ → M) (a : Fin d × Bool → ℝ → ℂ) (c : M × ℝ → M) (δ₀ δ₁ δ₂ : ℂ → M) : Prop where
  /-- The page off the tube is compact. -/
  isCompact : IsCompact (cutPage θ T)
  /-- It is cut along the middle lines of the strips. -/
  isPageCut : IsPageCut (pageRim T) ((cutPage θ T).indicator fun _ => -1) Q a
    (fun i σ => G i (0, σ))
  /-- The collar is continuous. -/
  continuousOn_collar : ContinuousOn c (pageRim T ×ˢ Icc 0 1)
  /-- It is embedded. -/
  injOn_collar : InjOn c (pageRim T ×ˢ Icc 0 1)
  /-- It starts at the rim. -/
  collar_zero : ∀ q ∈ pageRim T, c (q, 0) = q
  /-- It lies in the page off the tube. -/
  mapsTo_collar : MapsTo c (pageRim T ×ˢ Icc 0 1) (cutPage θ T)
  /-- Its half open part is open there. -/
  isOpen_collar : ∃ V, IsOpen V ∧ V ∩ cutPage θ T = c '' (pageRim T ×ˢ Ico 0 1)
  /-- The monodromy fixes it. -/
  turn_collar : ∀ b ∈ pageRim T ×ˢ Icc (0 : ℝ) 1, H (2 * π) (c b) = c b
  /-- The first disc is continuous. -/
  continuousOn_zero : ContinuousOn δ₀ (closedBall 0 1)
  /-- It is embedded. -/
  injOn_zero : InjOn δ₀ (closedBall 0 1)
  /-- It is the page off the open profiles. -/
  image_zero : δ₀ '' closedBall 0 1 = cutPage θ T \ pageProfile G
  /-- Its interior is that off the rim and the closed profiles. -/
  image_zero_ball : δ₀ '' ball 0 1 = cutPage θ T \ (pageRim T ∪ pageProfileClosure G)
  /-- The second disc is continuous. -/
  continuousOn_one : ContinuousOn δ₁ (closedBall 0 1)
  /-- It is embedded. -/
  injOn_one : InjOn δ₁ (closedBall 0 1)
  /-- The monodromy carries it onto the first. -/
  turn_one : ∀ z, H (2 * π) (δ₁ z) = δ₀ z
  /-- It lies in the page off the tube. -/
  mapsTo_one : MapsTo δ₁ (closedBall 0 1) (cutPage θ T)
  /-- The middle lines miss the first disc. -/
  arc_notMem : ∀ i, ∀ σ ∈ Icc (-1 : ℝ) 1, G i (0, σ) ∉ δ₀ '' closedBall 0 1
  /-- Their ends miss the second. -/
  end_notMem : ∀ i, ∀ σ : ℝ, |σ| = 1 → G i (0, σ) ∉ δ₁ '' closedBall 0 1
  /-- The third disc is continuous. -/
  continuousOn_two : ContinuousOn δ₂ (closedBall 0 1)
  /-- It is embedded. -/
  injOn_two : InjOn δ₂ (closedBall 0 1)
  /-- It lies in the page off the tube. -/
  mapsTo_two : MapsTo δ₂ (closedBall 0 1) (cutPage θ T)
  /-- Its interior is open there. -/
  isOpen_two : ∃ V, IsOpen V ∧ V ∩ cutPage θ T = δ₂ '' ball 0 1
  /-- Its interior misses the rim. -/
  disjoint_two : Disjoint (δ₂ '' ball 0 1) (pageRim T)
  /-- It holds the second disc pushed into the collar. -/
  pushed_mem : ∀ q ∈ pageRim T, ∀ s ∈ Icc (0 : ℝ) 1, c (q, s) ∈ δ₁ '' closedBall 0 1 →
    c (q, (1 + s) / 2) ∈ δ₂ '' ball 0 1
  /-- It holds the second disc off the collar. -/
  fixed_mem : ∀ z ∈ closedBall (0 : ℂ) 1, δ₁ z ∉ c '' (pageRim T ×ˢ Icc 0 1) →
    δ₁ z ∈ δ₂ '' ball 0 1

namespace IsPageTunnels

/-- **The discs in a page with tunnels.**  Let a cut of the closed page have the middle lines of
the strips as the parts of its arcs off the tube, let these arcs be radial up to radius `R`, and
let the tube turn with the pages up to there.  Then the page off the tube has a cut along the
middle lines, a collar and the three discs. -/
theorem exists_pageDiscs (h : IsPageTunnels θ H T G) {Q : ℂ → M} {a : Fin d × Bool → ℝ → ℂ}
    {α : Fin d → ℝ → M} (hQ : IsPageCut (⋃ j, range (K j)) θ Q a α) {R : ℝ} (hR : 1 < R)
    (hturn : ∀ (u t : ℝ) (w : ℂ), ‖w‖ ≤ R → H u (T 0 (t, w)) = T 0 (t, (Circle.exp u : ℂ) * w))
    (hline : ∀ i, (fun σ => G i (0, σ)) '' Icc (-1) 1 = α i '' Icc (-1) 1 \ T.openTube)
    (hrad : ∀ i t, ∀ s ∈ Icc (0 : ℝ) R, T 0 (t, -(s : ℂ)) ∈ α i '' Icc (-1) 1 →
      ∀ s' ∈ Icc (0 : ℝ) R, T 0 (t, -(s' : ℂ)) ∈ α i '' Icc (-1) 1) :
    ∃ Q' a' c δ₀ δ₁ δ₂, IsPageDiscs θ H T G Q' a' c δ₀ δ₁ δ₂ := by
  set C := (⋃ j, range (K j)) ∪ {q | θ q = -1} with hC
  have hCc : IsCompact C := by
    rw [hC, ← hQ.image_eq]
    exact (isCompact_closedBall _ _).image_of_continuousOn hQ.continuousOn
  have hP : IsPagePush θ T R := ⟨hR, hCc.isClosed, h.angle_tube⟩
  set π' : M → ℂ := (cutPage θ T).indicator fun _ => -1 with hπ'
  have hY : pageRim T ∪ {q | π' q = -1} = cutPage θ T := by
    refine subset_antisymm (union_subset (fun q hq => (h.rim_subset hq).1) fun q hq => ?_)
      fun q hq => Or.inr (indicator_of_mem hq _)
    by_contra hn
    rw [mem_ofPred_eq, hπ', indicator_of_notMem hn] at hq
    norm_num at hq
  have hCY : cutPage θ T ⊆ C := cutPage_subset
  have hYc : IsCompact (cutPage θ T) := hCc.of_isClosed_subset h.isClosed_cutPage hCY
  -- the strips on the box
  have hGc : ∀ i, Continuous (G i) := fun i => by
    rw [show G i = fun p => pageTunnel H G i (WithLp.toLp 2 ![0, p.1, p.2]) from
      funext fun p => (h.pageTunnel_flat i p).symm]
    refine (isOpenEmbedding_chart h.isTunnelCharts i).continuous.comp
      ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => ?_))
    fin_cases j <;> simp <;> fun_prop
  have hFc : ∀ i, Continuous (profileStrip G i) := fun i =>
    (hGc i).comp (((continuous_doubleWidth.comp (by fun_prop)).mul continuous_snd).prodMk
      (by fun_prop))
  have hz : ∀ {s : ℝ}, s ∈ Icc (0 : ℝ) 1 → |2 * s - 1| ≤ 1 := fun hs =>
    abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hinj : ∀ {i j p q}, p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 →
      q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 → profileStrip G i p = profileStrip G j q →
        i = j ∧ p = q := fun {i j p q} hp _ e => by
    obtain ⟨hij, e'⟩ := h.strip_eq_strip e
    obtain ⟨e1, e2⟩ := Prod.mk.inj e'
    have e3 : p.1 = q.1 := by linarith
    rw [← e3] at e1
    exact ⟨hij, Prod.ext e3 (mul_left_cancel₀ (doubleWidth_pos (hz hp.1)).ne' e1)⟩
  have hK : ∀ i, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
      profileStrip G i p ∈ pageRim T ∪ {q | π' q = -1} := fun i p hp => by
    rw [hY]
    exact (h.strip_mem_cutPage_iff i _).1.2 (hz hp.1)
  have hrim : ∀ i (p : ℝ × ℝ), |p.2| ≤ 1 → (G i p ∈ pageRim T ↔ |p.2| = 1) := fun i p hp => by
    rw [← h.mem_rim_iff ((h.strip_mem_cutPage_iff i p).1.2 hp), (h.strip_mem_cutPage_iff i p).2]
    exact ⟨fun h1 => le_antisymm hp h1, fun h1 => h1.ge⟩
  have hB : ∀ i, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
      profileStrip G i p ∈ pageRim T ↔ p.1 = 0 ∨ p.1 = 1 := fun i p hp => by
    refine (hrim i _ (hz hp.1)).trans ?_
    show |2 * p.1 - 1| = 1 ↔ _
    rw [abs_eq zero_le_one]
    constructor <;> rintro (e | e)
    exacts [Or.inr (by linarith), Or.inl (by linarith), Or.inr (by linarith), Or.inl (by linarith)]
  have hopen : ∀ i, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1, ∃ V, IsOpen V ∧
      profileStrip G i p ∈ V ∧ V ∩ (pageRim T ∪ {q | π' q = -1}) ⊆
        profileStrip G i '' (Icc 0 1 ×ˢ Ioo (-1) 1) := fun i p hp => by
    set U : Set (EuclideanSpace ℝ (Fin 3)) := {v | |v 1| < doubleWidth (v 2)}
    have hU : IsOpen U := isOpen_lt (by fun_prop) (continuous_doubleWidth.comp (by fun_prop))
    refine ⟨_, (isOpenEmbedding_chart h.isTunnelCharts i).isOpenMap U hU,
      ⟨_, ?_, h.pageTunnel_flat i _⟩, ?_⟩
    · have h1 := doubleWidth_pos (hz hp.1)
      simp only [U, mem_ofPred_eq, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, abs_mul, abs_of_pos h1]
      exact mul_lt_of_lt_one_right h1 (abs_lt.2 hp.2)
    rintro _ ⟨⟨v, hv, rfl⟩, hm⟩
    rw [hY] at hm
    have hθ : θ (pageTunnel H G i v) = -1 := hm.1
    rw [h.eq_strip_of_pageTunnel_eq hθ] at hm ⊢
    have hz2 : |v 2| ≤ 1 := (h.strip_mem_cutPage_iff i _).1.1 hm
    refine ⟨((v 2 + 1) / 2, v 1 / doubleWidth (v 2)), ⟨⟨by linarith [(abs_le.1 hz2).1],
      by linarith [(abs_le.1 hz2).2]⟩, abs_lt.1 ?_⟩, ?_⟩
    · rw [abs_div, abs_of_pos (doubleWidth_pos hz2), div_lt_one (doubleWidth_pos hz2)]
      exact hv
    · simp only [profileStrip, show 2 * ((v 2 + 1) / 2) - 1 = v 2 by ring,
        mul_div_cancel₀ _ (doubleWidth_pos hz2).ne']
  -- the cut
  have hline' : ∀ i, (fun σ => G i (0, σ)) '' Icc (-1) 1 =
      pageRetraction T R '' (α i '' Icc (-1) 1) := fun i => by
    have hαC : α i '' Icc (-1) 1 ⊆ C := by
      rintro _ ⟨s, hs, rfl⟩
      rw [← hQ.apply_side i true s hs]
      exact hQ.image_eq.le (mem_image_of_mem Q (hQ.side_mem_closedBall _ hs))
    have hR0 := zero_lt_one.trans hR
    have hc := div_pos (sub_pos.2 hR) hR0
    rw [hline i]
    refine subset_antisymm ?_ ?_
    · rintro q ⟨hq, hqt⟩
      rcases hP.radial_or_fixed (hαC hq) with ⟨p, hp, rfl⟩ | ⟨-, e⟩
      · have h1 : 1 ≤ p.2 := not_lt.1 fun hlt => hqt (radialPoint_mem_openTube_iff.2 (by
          rwa [abs_of_nonneg hp.1]))
        have hs : (p.2 - 1) / ((R - 1) / R) ∈ Icc 0 R := by
          refine ⟨div_nonneg (sub_nonneg.2 h1) hc.le, (div_le_iff₀ hc).2 ?_⟩
          rw [mul_div_cancel₀ _ hR0.ne']
          linarith [hp.2]
        refine ⟨_, hrad i p.1 p.2 hp hq _ hs, ?_⟩
        exact (pageRetraction_radialPoint (p := (p.1, _)) hs).trans (by
          rw [div_mul_cancel₀ _ hc.ne', add_sub_cancel])
      · exact ⟨q, hq, e⟩
    · rintro _ ⟨q, hq, rfl⟩
      have hm := hP.image_pageRetraction.le (mem_image_of_mem _ (hαC hq))
      refine ⟨?_, hm.2⟩
      rcases hP.radial_or_fixed (hαC hq) with ⟨p, hp, rfl⟩ | ⟨-, e⟩
      · rw [pageRetraction_radialPoint hp]
        refine hrad i p.1 p.2 hp hq _ ⟨add_nonneg zero_le_one (mul_nonneg hp.1 hc.le), ?_⟩
        calc 1 + p.2 * ((R - 1) / R) ≤ 1 + R * ((R - 1) / R) := by gcongr; exact hp.2
          _ = R := by rw [mul_div_cancel₀ _ hR0.ne']; ring
      · rwa [e]
  obtain ⟨a', hQ'⟩ := exists_isPageCut_comp (B' := pageRim T) (π' := π') hQ
    hP.continuousOn_pageRetraction hP.injOn_pageRetraction
    (hP.image_pageRetraction.trans hY.symm) (fun q hq => hP.pageRetraction_mem_pageRim_iff hq)
    (α' := fun i σ => G i (0, σ)) (fun i => ((hGc i).comp (by fun_prop)).continuousOn)
    (fun i s _ t _ e => (Prod.mk.inj (h.strip_eq_strip e).2).2) hline'
    (fun i s hs => hrim i (0, s) (abs_le.2 hs))
  have hQ'' : IsPageCut (pageRim T) π' (pageRetraction T R ∘ Q) a'
      (fun i σ => profileStrip G i ((σ + 1) / 2, 0)) := by
    have e : (fun (i : Fin d) (σ : ℝ) => profileStrip G i ((σ + 1) / 2, 0)) =
        fun i σ => G i (0, σ) := by
      funext i σ
      simp only [profileStrip, mul_zero]
      congr 2
      ring
    rw [e]
    exact hQ'
  obtain ⟨D₀, hc₀, hi₀, him₀, hball₀⟩ := exists_stretchedDisc hQ''
    (fun i => (hFc i).continuousOn) hinj hK hopen hB (η := 1 / 2) (by norm_num)
  obtain ⟨D₂, hc₂, hi₂, him₂, hball₂⟩ := exists_stretchedDisc hQ''
    (fun i => (hFc i).continuousOn) hinj hK hopen hB (η := 1 / 4) (by norm_num)
  rw [hY, (image_profileStrip_half G).1] at him₀
  rw [hY, (image_profileStrip_half G).2] at hball₀
  rw [hY] at him₂ hball₂
  -- a collar whose half push of the first disc misses the thin profiles
  set Z := ⋃ i, profileStrip G i '' (Icc 0 1 ×ˢ Icc (-(1 / 4) : ℝ) (1 / 4))
  have hZc : IsCompact Z := isCompact_iUnion fun i =>
    (isCompact_Icc.prod isCompact_Icc).image (hFc i)
  have hZp : Z ⊆ pageProfile G := (image_profileStrip_half G).1 ▸ iUnion_mono fun i =>
    image_mono (Set.prod_mono Subset.rfl (Icc_subset_Ioo (by norm_num) (by norm_num)))
  have him₀c : IsCompact (D₀ '' closedBall 0 1) :=
    (isCompact_closedBall _ _).image_of_continuousOn hc₀
  obtain ⟨ε, hε, hεR, hpush⟩ : ∃ ε : ℝ, 0 < ε ∧ 1 + ε ≤ R ∧ ∀ t, ∀ s ∈ Icc (0 : ℝ) 1,
      ∀ s' ∈ Icc (0 : ℝ) 1, radialPoint T (t, 1 + s * ε) ∈ D₀ '' closedBall 0 1 →
        radialPoint T (t, 1 + s' * ε) ∉ Z := by
    set P : Set (ℝ × ℝ × ℝ) := (Icc 0 (2 * π) ×ˢ Icc 1 R ×ˢ Icc 1 R) ∩
      ((fun x => radialPoint T (x.1, x.2.1)) ⁻¹' (D₀ '' closedBall 0 1) ∩
        (fun x => radialPoint T (x.1, x.2.2)) ⁻¹' Z)
    have hPc : IsCompact P := (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).inter_right
      ((him₀c.isClosed.preimage ((continuous_radialPoint T).comp (by fun_prop))).inter
        (hZc.isClosed.preimage ((continuous_radialPoint T).comp (by fun_prop))))
    obtain ⟨m, hm, hmP⟩ : ∃ m > 0, ∀ x ∈ P, m ≤ x.2.1 - 1 + (x.2.2 - 1) := by
      rcases P.eq_empty_or_nonempty with e | hne
      · exact ⟨1, one_pos, by simp [e]⟩
      obtain ⟨x, hx, hmin⟩ := hPc.exists_isMinOn hne
        (show Continuous fun x : ℝ × ℝ × ℝ => x.2.1 - 1 + (x.2.2 - 1) by fun_prop).continuousOn
      refine ⟨_, ?_, fun y hy => hmin hy⟩
      obtain ⟨⟨-, h1, h2⟩, h3, h4⟩ := hx
      by_contra hle
      have e1 : x.2.1 = 1 := by linarith [h1.1, h2.1]
      have e2 : x.2.2 = 1 := by linarith [h1.1, h2.1]
      simp only [mem_preimage, e1, e2] at h3 h4
      rw [him₀] at h3
      exact h3.2 (hZp h4)
    refine ⟨min ((R - 1) / 2) (m / 3), by positivity [sub_pos.2 hR], ?_, ?_⟩
    · linarith [min_le_left ((R - 1) / 2) (m / 3)]
    intro t s hs s' hs' h1 h2
    have hε1 := min_le_left ((R - 1) / 2) (m / 3)
    have hε2 := min_le_right ((R - 1) / 2) (m / 3)
    set ε := min ((R - 1) / 2) (m / 3)
    have hε0 : 0 < ε := lt_min (by linarith) (by linarith)
    obtain ⟨u, hu, eu⟩ := exists_radialPoint_eq T (t, 1)
    have hmem : (u, 1 + s * ε, 1 + s' * ε) ∈ P := by
      refine ⟨⟨hu, ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩,
        ⟨by nlinarith [hs'.1], by nlinarith [hs'.2]⟩⟩, ?_, ?_⟩
      · rw [mem_preimage]
        exact (radialPoint_congr eu (1 + s * ε)).symm ▸ h1
      · rw [mem_preimage]
        exact (radialPoint_congr eu (1 + s' * ε)).symm ▸ h2
    have := hmP _ hmem
    nlinarith [hs.2, hs'.2]
  -- the monodromy
  set φ := H (2 * π)
  have hφfix : ∀ (t : ℝ) (s : ℝ), 0 ≤ s → s ≤ R → φ (radialPoint T (t, s)) = radialPoint T (t, s) :=
    fun t s h0 hs => by
      rw [radialPoint, hturn _ _ _ (by
        rwa [norm_neg, Complex.norm_real, Real.norm_of_nonneg h0]), Circle.exp_two_pi,
        Circle.coe_one, one_mul]
  have hφsymm : ∀ {q}, q ∈ cutPage θ T → φ.symm q ∈ cutPage θ T := fun {q} hq => by
    have e : φ.symm q = H (-(2 * π)) q := φ.injective (by
      rw [Homeomorph.apply_symm_apply, show φ = H (2 * π) from rfl, ← h.turn_add, add_neg_cancel]
      exact (h.isPageTurn.2.1 q).symm)
    rw [e]
    refine ⟨?_, fun hm => hq.2 ((h.turn_mem_tube_iff _ _).1.1 hm)⟩
    show θ (H _ q) = -1
    rw [h.angle_turn hq.1 (notMem_binding hq.2)]
    simp
  have hcol : ∀ q ∈ pageRim T, ∀ s ∈ Icc (0 : ℝ) 1, ∃ t,
      pageCollar T ε (q, s) = radialPoint T (t, 1 + s * ε) := fun q hq s _ => by
    obtain ⟨t, rfl⟩ := mem_pageRim_iff.1 hq
    exact ⟨t, pageCollar_radialPoint⟩
  have hcfix : ∀ b ∈ pageRim T ×ˢ Icc (0 : ℝ) 1, φ (pageCollar T ε b) = pageCollar T ε b := by
    rintro ⟨q, s⟩ ⟨hq, hs⟩
    obtain ⟨t, e⟩ := hcol q hq s hs
    rw [e, hφfix _ _ (by nlinarith [hs.1]) (by nlinarith [hs.2])]
  have him₂' : ∀ x, x ∈ cutPage θ T → φ x ∉ pageRim T → φ x ∉ Z →
      x ∈ (φ.symm ∘ D₂) '' ball 0 1 := fun x hx hxr hxZ => by
    rw [image_comp, hball₂]
    exact ⟨φ x, ⟨h.turn_two_pi_mem hx, not_or.2 ⟨hxr, hxZ⟩⟩, φ.symm_apply_apply x⟩
  refine ⟨pageRetraction T R ∘ Q, a', pageCollar T ε, D₀, φ.symm ∘ D₀, φ.symm ∘ D₂,
    hYc, hQ', continuousOn_pageCollar ε, injOn_pageCollar hε.ne', ?_, ?_, ?_, hcfix, hc₀, hi₀,
    him₀, hball₀, φ.symm.continuous.comp_continuousOn hc₀, φ.symm.injective.comp_injOn hi₀,
    fun z => φ.apply_symm_apply _, ?_, ?_, ?_, φ.symm.continuous.comp_continuousOn hc₂,
    φ.symm.injective.comp_injOn hi₂, ?_, ?_, ?_, ?_, ?_⟩
  · intro q hq
    obtain ⟨t, rfl⟩ := mem_pageRim_iff.1 hq
    rw [pageCollar_radialPoint, zero_mul, add_zero]
  · rintro ⟨q, s⟩ ⟨hq, hs⟩
    obtain ⟨t, e⟩ := hcol q hq s hs
    rw [e]
    exact hP.radialPoint_mem_cutPage (le_add_of_nonneg_right (mul_nonneg hs.1 hε.le))
  · exact ⟨_, T.isOpenMap 0 _ (isOpen_univ.prod isOpen_ball), (hP.image_pageCollar hε).symm⟩
  · intro z hz
    exact hφsymm (him₀.le (mem_image_of_mem D₀ hz)).1
  · intro i σ hσ hm
    rw [him₀] at hm
    refine hm.2 (mem_iUnion.2 ⟨i, (0, σ), ⟨abs_le.2 hσ, ?_⟩, rfl⟩)
    simpa using sideSq_pos (abs_le.2 hσ)
  · rintro i σ hσ ⟨z, hz, e⟩
    have hr : G i (0, σ) ∈ pageRim T := (hrim i (0, σ) (le_of_eq hσ)).2 hσ
    have h1 : G i (0, σ) ∈ D₀ '' closedBall 0 1 := by
      refine ⟨z, hz, ?_⟩
      rw [← (h.rim_subset hr).2.2, ← e]
      exact (φ.apply_symm_apply _).symm
    rw [him₀] at h1
    refine h1.2 (mem_iUnion.2 ⟨i, (0, σ), ⟨le_of_eq hσ, ?_⟩, rfl⟩)
    simpa using sideSq_pos (z := σ) (le_of_eq hσ)
  · intro z hz
    exact hφsymm (him₂.le (mem_image_of_mem D₂ hz)).1
  · refine ⟨φ ⁻¹' (pageRim T ∪ Z)ᶜ, (isCompact_pageRim.union hZc).isClosed.isOpen_compl.preimage
      φ.continuous, subset_antisymm (fun x hx => ?_) ?_⟩
    · exact him₂' x hx.2 (fun hr => hx.1 (Or.inl hr)) fun hZ => hx.1 (Or.inr hZ)
    · rintro _ ⟨z, hz, rfl⟩
      have hm := hball₂.le (mem_image_of_mem D₂ hz)
      refine ⟨?_, hφsymm hm.1⟩
      show φ (φ.symm (D₂ z)) ∉ _
      rw [φ.apply_symm_apply]
      exact hm.2
  · refine Set.disjoint_left.2 ?_
    rintro _ ⟨z, hz, rfl⟩ hr
    have hm := hball₂.le (mem_image_of_mem D₂ hz)
    refine hm.2 (Or.inl ?_)
    have e : φ (φ.symm (D₂ z)) = φ.symm (D₂ z) := (h.rim_subset hr).2.2
    rw [φ.apply_symm_apply] at e
    exact e.symm ▸ hr
  · rintro q hq s hs ⟨z, hz, e⟩
    have hs' : (1 + s) / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    obtain ⟨t, rfl⟩ := mem_pageRim_iff.1 hq
    have h0 : radialPoint T (t, 1 + s * ε) ∈ D₀ '' closedBall 0 1 := by
      refine ⟨z, hz, ?_⟩
      rw [← pageCollar_radialPoint, ← hcfix _ ⟨hq, hs⟩, ← e]
      exact (φ.apply_symm_apply _).symm
    have hfix := hcfix (radialPoint T (t, 1), (1 + s) / 2) ⟨hq, hs'⟩
    refine him₂' _ ?_ ?_ ?_
    · rw [pageCollar_radialPoint]
      exact hP.radialPoint_mem_cutPage (le_add_of_nonneg_right (mul_nonneg hs'.1 hε.le))
    · rw [hfix, pageCollar_radialPoint, radialPoint_mem_pageRim_iff]
      show ¬(1 + (1 + s) / 2 * ε = 1)
      nlinarith [hs.1]
    · rw [hfix, pageCollar_radialPoint]
      exact hpush t s hs _ hs' h0
  · intro z hz hz'
    refine him₂' _ (hφsymm (him₀.le (mem_image_of_mem D₀ hz)).1) ?_ ?_
    · intro hr
      refine hz' ?_
      rw [comp_apply] at hr ⊢
      have e : φ.symm (D₀ z) = D₀ z := φ.injective (by
        rw [φ.apply_symm_apply]
        have := (h.rim_subset hr).2.2
        rw [φ.apply_symm_apply] at this
        exact this.symm)
      rw [φ.apply_symm_apply] at hr
      refine ⟨(D₀ z, 0), ⟨hr, ⟨le_rfl, zero_le_one⟩⟩, ?_⟩
      obtain ⟨t, ht⟩ := mem_pageRim_iff.1 hr
      rw [e, ← ht, pageCollar_radialPoint, zero_mul, add_zero]
    · show φ (φ.symm (D₀ z)) ∉ Z
      rw [φ.apply_symm_apply]
      exact fun hZ => (him₀.le (mem_image_of_mem D₀ hz)).2 (hZp hZ)

end IsPageTunnels

end FarFloer.LensSpace

end
