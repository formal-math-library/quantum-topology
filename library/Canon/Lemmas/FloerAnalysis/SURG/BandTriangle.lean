/-
The two triangular regions in the strip over a band and maps of the disc into them.
-/
import Canon.Lemmas.FloerAnalysis.SURG.BandLift
import Canon.Lemmas.FloerAnalysis.Stab.SplitDisk

/-!
# Triangular regions over a band

A graph `s = C t` with `C` antitone cuts, with the core `t = 0` and a radius `s = L`, one triangle
out of the plane of the strip, however long it is.  A disc of the strip that is open inside and
has its boundary on the three lines lies in it: every other point off the lines leads to `|t| = 1`
without crossing them.  A graph `t = h s` that vanishes at `π` bounds with the core and a radius
in `(0, 2 π)` a triangle that lies inside one period.

## Main definitions

* `FloerAnalysis.Isotopy.cutTriangle`, `FloerAnalysis.Isotopy.graphTriangle`: the regions.

## Main results

* `FloerAnalysis.Isotopy.IsBand.isOpen_image_lift`: a lift of a holomorphic map is open.
* `FloerAnalysis.Isotopy.mapsTo_cutTriangle`, `mapsTo_graphTriangle`: the confinement.
-/

open Set Filter Topology Metric Function
open scoped Manifold ContDiff Real

namespace FloerAnalysis.Isotopy

/-- The triangle between the radius at `L`, the core and the curve `s = C t` through `(L, θ)`. -/
def cutTriangle (C : ℝ → ℝ) (L θ : ℝ) : Set (ℝ × ℝ) :=
  {p | p.2 ∈ uIcc 0 θ ∧ p.1 ∈ uIcc L (C p.2)}

/-- The triangle between the radius at `L`, the core and the curve `t = h s` through `(π, 0)`. -/
def graphTriangle (h : ℝ → ℝ) (L : ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ uIcc L π ∧ p.2 ∈ uIcc 0 (h p.1)}

/-- The region of a continuous curve is closed. -/
theorem isClosed_cutTriangle {C : ℝ → ℝ} (hC : Continuous C) (L θ : ℝ) :
    IsClosed (cutTriangle C L θ) :=
  (isClosed_Icc.preimage continuous_snd).inter ((isClosed_le
    (continuous_const.min (hC.comp continuous_snd)) continuous_fst).inter
    (isClosed_le continuous_fst (continuous_const.max (hC.comp continuous_snd))))

/-- **Confinement.**  A disc of the strip that is open inside and has its boundary on the radius,
the core and the curve lies in the triangle they bound. -/
theorem mapsTo_cutTriangle {C : ℝ → ℝ} {L θ : ℝ} (hC : Continuous C) (hanti : Antitone C)
    (hθ : ∀ t, C t = L ↔ t = θ) {w : ℂ → ℝ × ℝ} (hw : ContinuousOn w (closedBall 0 1))
    (hws : MapsTo w (closedBall 0 1) bandStrip) (hopen : IsOpen (w '' ball 0 1))
    (hsphere : ∀ z : ℂ, ‖z‖ = 1 → (w z).1 = L ∨ (w z).2 = 0 ∨ (w z).1 = C (w z).2) :
    MapsTo w (closedBall 0 1) (cutTriangle C L θ) := by
  have hgt : ∀ {t}, t < θ → L < C t := fun {t} ht =>
    lt_of_le_of_ne ((hθ θ).2 rfl ▸ hanti ht.le) fun h => ht.ne ((hθ t).1 h.symm)
  have hlt : ∀ {t}, θ < t → C t < L := fun {t} ht =>
    lt_of_le_of_ne ((hθ θ).2 rfl ▸ hanti ht.le) fun h => ht.ne' ((hθ t).1 h)
  set N : Set (ℝ × ℝ) := {p | p.1 = L ∨ p.2 = 0 ∨ p.1 = C p.2}
  have hA : IsClosed (w '' closedBall 0 1) :=
    ((isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn hw).isClosed
  -- a preconnected set off the lines that leaves the strip misses the disc
  have hmiss : ∀ P : Set (ℝ × ℝ), IsPreconnected P → Disjoint P N → (∃ r ∈ P, r ∉ bandStrip) →
      Disjoint P (w '' closedBall 0 1) := by
    intro P hP hPN ⟨r, hr, hrs⟩
    have hball : ∀ x ∈ P, x ∈ w '' closedBall 0 1 → x ∈ w '' ball 0 1 := by
      rintro _ hx ⟨z, hz, rfl⟩
      refine ⟨z, mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hz).lt_of_ne fun h => ?_), rfl⟩
      exact disjoint_left.1 hPN hx (hsphere z h)
    refine disjoint_left.2 fun x hx hxA => ?_
    have h := hP.subset_left_of_subset_union hopen hA.isOpen_compl
      (disjoint_compl_right.mono_left (image_mono ball_subset_closedBall))
      (fun y hy => (em (y ∈ w '' closedBall 0 1)).imp (hball y hy) id) ⟨x, hx, hball x hx hxA⟩ hr
    obtain ⟨z, hz, rfl⟩ := h
    exact hrs (hws (ball_subset_closedBall hz))
  have hseg : ∀ a b c : ℝ, IsPreconnected ((fun t => (c, t)) '' Icc a b) := fun a b c =>
    isPreconnected_Icc.image _ (Continuous.prodMk_right c).continuousOn
  have hhor : ∀ a b c : ℝ, IsPreconnected ((fun s => (s, c)) '' Icc a b) := fun a b c =>
    isPreconnected_Icc.image _ (Continuous.prodMk_left c).continuousOn
  have hend : ∀ s : ℝ, (s, (1 : ℝ)) ∉ bandStrip ∧ (s, (-1 : ℝ)) ∉ bandStrip := fun s => by
    constructor <;> norm_num [mem_bandStrip]
  -- so the points off the lines and the triangle are missed
  have hout : ∀ q : ℝ × ℝ, q ∉ N → q ∉ cutTriangle C L θ → q ∉ w '' closedBall 0 1 := by
    rintro ⟨s, t⟩ hN hT hq
    obtain ⟨hsL, ht0, hsC⟩ : s ≠ L ∧ t ≠ 0 ∧ s ≠ C t := by
      simpa [N, not_or] using hN
    have ht1 : |t| < 1 := by
      obtain ⟨z, hz, he⟩ := hq
      exact (congrArg (fun p : ℝ × ℝ => |p.2|) he) ▸ mem_bandStrip.1 (hws hz)
    rw [abs_lt] at ht1
    rcases lt_or_gt_of_ne ht0 with ht | ht <;> rcases lt_or_gt_of_ne hsC with hs | hs
    · refine disjoint_left.1 (hmiss _ (hseg (-1) t s) ?_
        ⟨_, ⟨-1, ⟨le_rfl, ht1.1.le⟩, rfl⟩, (hend s).2⟩) ⟨t, ⟨ht1.1.le, le_rfl⟩, rfl⟩ hq
      refine disjoint_left.2 ?_
      rintro _ ⟨u, hu, rfl⟩ (h | h | h)
      · exact hsL h
      · exact (hu.2.trans_lt ht).ne h
      · exact (hs.trans_le (hanti hu.2)).ne h
    · have hL : L < s := by
        refine lt_of_le_of_ne (le_of_not_gt fun h => hT ?_) hsL.symm
        have hθt : θ < t := by
          by_contra hle
          exact absurd ((hθ θ).2 rfl ▸ hanti (not_lt.1 hle)) (not_le.2 (hs.trans h))
        exact ⟨mem_uIcc.2 (Or.inr ⟨hθt.le, ht.le⟩), mem_uIcc.2 (Or.inr ⟨hs.le, h.le⟩)⟩
      set s' := max s (C (-1)) + 1 with hs'
      have hss' : s ≤ s' := by linarith [le_max_left s (C (-1))]
      have hmeet : ((fun u => (u, t)) '' Icc s s' ∩ (fun u => (s', u)) '' Icc (-1) t).Nonempty :=
        ⟨(s', t), ⟨s', ⟨hss', le_rfl⟩, rfl⟩, ⟨t, ⟨ht1.1.le, le_rfl⟩, rfl⟩⟩
      refine disjoint_left.1 (hmiss _ ((hhor s s' t).union' hmeet (hseg (-1) t s')) ?_
        ⟨_, Or.inr ⟨-1, ⟨le_rfl, ht1.1.le⟩, rfl⟩, (hend s').2⟩)
        (Or.inl ⟨s, ⟨le_rfl, hss'⟩, rfl⟩) hq
      refine disjoint_left.2 ?_
      rintro _ (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩) (h | h | h)
      · exact (hL.trans_le hu.1).ne' h
      · exact ht.ne h
      · exact (hs.trans_le hu.1).ne' h
      · exact (hL.trans_le hss').ne' h
      · exact (hu.2.trans_lt ht).ne h
      · exact ((hanti hu.1).trans_lt
          ((le_max_right s (C (-1))).trans_lt (lt_add_one _))).ne' h
    · have hL : s < L := by
        refine lt_of_le_of_ne (le_of_not_gt fun h => hT ?_) hsL
        have hθt : t < θ := by
          by_contra hle
          exact absurd ((hθ θ).2 rfl ▸ hanti (not_lt.1 hle)) (not_le.2 (h.trans hs))
        exact ⟨mem_uIcc.2 (Or.inl ⟨ht.le, hθt.le⟩), mem_uIcc.2 (Or.inl ⟨h.le, hs.le⟩)⟩
      set s' := min s (C 1) - 1 with hs'
      have hss' : s' ≤ s := by linarith [min_le_left s (C 1)]
      have hmeet : ((fun u => (u, t)) '' Icc s' s ∩ (fun u => (s', u)) '' Icc t 1).Nonempty :=
        ⟨(s', t), ⟨s', ⟨le_rfl, hss'⟩, rfl⟩, ⟨t, ⟨le_rfl, ht1.2.le⟩, rfl⟩⟩
      refine disjoint_left.1 (hmiss _ ((hhor s' s t).union' hmeet (hseg t 1 s')) ?_
        ⟨_, Or.inr ⟨1, ⟨ht1.2.le, le_rfl⟩, rfl⟩, (hend s').1⟩)
        (Or.inl ⟨s, ⟨hss', le_rfl⟩, rfl⟩) hq
      refine disjoint_left.2 ?_
      rintro _ (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩) (h | h | h)
      · exact (hu.2.trans_lt hL).ne h
      · exact ht.ne' h
      · exact (hu.2.trans_lt hs).ne h
      · exact (hss'.trans_lt hL).ne h
      · exact (ht.trans_le hu.1).ne' h
      · exact (((sub_one_lt _).trans_le (min_le_right s (C 1))).trans_le (hanti hu.2)).ne h
    · refine disjoint_left.1 (hmiss _ (hseg t 1 s) ?_
        ⟨_, ⟨1, ⟨ht1.2.le, le_rfl⟩, rfl⟩, (hend s).1⟩) ⟨t, ⟨le_rfl, ht1.2.le⟩, rfl⟩ hq
      refine disjoint_left.2 ?_
      rintro _ ⟨u, hu, rfl⟩ (h | h | h)
      · exact hsL h
      · exact (ht.trans_le hu.1).ne' h
      · exact ((hanti hu.1).trans_lt hs).ne' h
  -- an open set outside the triangle has points off the lines
  have hin : MapsTo w (ball 0 1) (cutTriangle C L θ) := by
    intro z hz
    by_contra hT
    obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1
      (hopen.inter (isClosed_cutTriangle hC L θ).isOpen_compl) (w z) ⟨mem_image_of_mem w hz, hT⟩
    obtain ⟨t, ht, ht0⟩ := (Ioo_infinite (show (w z).2 - ε < (w z).2 + ε by linarith)).exists_notMem_finset {(0 : ℝ)}
    obtain ⟨s, hs, hs'⟩ := (Ioo_infinite (show (w z).1 - ε < (w z).1 + ε by linarith)).exists_notMem_finset {L, C t}
    have hmem : (s, t) ∈ w '' ball 0 1 ∩ (cutTriangle C L θ)ᶜ := hεU (by
      rw [mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, abs_lt, abs_lt]
      exact ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, by linarith [ht.1], by linarith [ht.2]⟩)
    exact hout (s, t) (by simp_all [N]) hmem.2 (image_mono ball_subset_closedBall hmem.1)
  intro z hz
  rw [← closure_ball (0 : ℂ) one_ne_zero] at hz hw
  exact (isClosed_cutTriangle hC L θ).closure_subset
    (closure_mono hin.image_subset (hw.image_closure ⟨z, hz, rfl⟩))

/-- A connected set over the periods of the triangle under a graph lies in one of them. -/
theorem mapsTo_graphTriangle {h : ℝ → ℝ} {L : ℝ}
    (hL : L ∈ Ioo 0 (2 * π)) {X : Type*} [TopologicalSpace X] {s : Set X}
    (hs : IsPreconnected s) {w : X → ℝ × ℝ} (hw : ContinuousOn w s)
    (hper : ∀ z ∈ s, ∃ m : ℤ, ((w z).1 + m * (2 * π), (w z).2) ∈ graphTriangle h L)
    {z₀ : X} (hz₀ : z₀ ∈ s) (h₀ : w z₀ ∈ graphTriangle h L) :
    MapsTo w s (graphTriangle h L) := by
  have hsub : uIcc L π ⊆ Ioo 0 (2 * π) :=
    ordConnected_Ioo.uIcc_subset hL ⟨Real.pi_pos, by linarith [Real.pi_pos]⟩
  have hne : ∀ z ∈ s, ∀ n : ℤ, (w z).1 ≠ n * (2 * π) := by
    intro z hz n he
    obtain ⟨m, hm⟩ := hper z hz
    have := hsub hm.1
    simp only [he, ← add_mul] at this
    have hπ := Real.two_pi_pos
    have h1 : (0 : ℝ) < ((n + m : ℤ) : ℝ) := by push_cast; nlinarith [this.1]
    have h2 : ((n + m : ℤ) : ℝ) < 1 := by push_cast; nlinarith [this.2]
    have h1' : (0 : ℤ) < n + m := by exact_mod_cast h1
    have h2' : n + m < (1 : ℤ) := by exact_mod_cast h2
    omega
  have hcon := hs.image _ (continuous_fst.comp_continuousOn hw)
  intro z hz
  have hmid : (w z).1 ∈ Ioo 0 (2 * π) := by
    have hz₀' := hsub h₀.1
    refine ⟨lt_of_not_ge fun hle => ?_, lt_of_not_ge fun hle => ?_⟩
    · obtain ⟨y, hy, he⟩ := hcon.Icc_subset ⟨z, hz, rfl⟩ ⟨z₀, hz₀, rfl⟩ ⟨hle, hz₀'.1.le⟩
      exact hne y hy 0 (by simpa using he)
    · obtain ⟨y, hy, he⟩ := hcon.Icc_subset ⟨z₀, hz₀, rfl⟩ ⟨z, hz, rfl⟩ ⟨hz₀'.2.le, hle⟩
      exact hne y hy 1 (by simpa using he)
  obtain ⟨m, hm⟩ := hper z hz
  have := hsub hm.1
  have hπ := Real.two_pi_pos
  have h1 : (m : ℝ) < 1 := by nlinarith [hmid.1, this.2]
  have h2 : (-1 : ℝ) < m := by nlinarith [hmid.2, this.1]
  have h1' : m < (1 : ℤ) := by exact_mod_cast h1
  have h2' : (-1 : ℤ) < m := by exact_mod_cast h2
  obtain rfl : m = 0 := by omega
  simpa using hm

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {G : ℝ × ℝ → S}

/-- A lift to the strip of a map that is holomorphic and not constant inside the disc is open
there. -/
theorem IsBand.isOpen_image_lift (hG : IsBand G) {w : ℂ → ℝ × ℝ}
    (hw : ContinuousOn w (closedBall 0 1)) (hws : MapsTo w (closedBall 0 1) bandStrip)
    (hd : ∀ z ∈ ball (0 : ℂ) 1, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (G ∘ w) z)
    {z₁ z₂ : ℂ} (h₁ : z₁ ∈ closedBall (0 : ℂ) 1) (h₂ : z₂ ∈ closedBall (0 : ℂ) 1)
    (hne : G (w z₁) ≠ G (w z₂)) : IsOpen (w '' ball 0 1) := by
  have hGc : ContinuousOn (G ∘ w) (closedBall 0 1) :=
    hG.contMDiff.continuous.comp_continuousOn hw
  rcases eq_const_or_isOpen_image isOpen_ball (convex_ball (0 : ℂ) 1).isPreconnected hd with
    ⟨k, hk⟩ | ho
  · have h : EqOn (G ∘ w) (fun _ => k) (closedBall 0 1) :=
      EqOn.of_subset_closure hk hGc continuousOn_const ball_subset_closedBall
        (by rw [closure_ball _ one_ne_zero])
    exact absurd ((h h₁).trans (h h₂).symm) hne
  refine isOpen_iff_forall_mem_open.2 ?_
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨Φ, hzΦ, hΦ⟩ := hG.isLocalDiffeomorphAt (w z)
    (mem_bandStrip.1 (hws (ball_subset_closedBall hz)))
  set e := Φ.toOpenPartialHomeomorph
  set V := ball (0 : ℂ) 1 ∩ w ⁻¹' e.source
  have hV : IsOpen V := (hw.mono ball_subset_closedBall).isOpen_inter_preimage isOpen_ball
    e.open_source
  have himg : w '' V = e.source ∩ e ⁻¹' ((G ∘ w) '' V) := by
    ext q
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨hx.2, x, hx, hΦ hx.2⟩
    · rintro ⟨hq, x, hx, he⟩
      exact ⟨x, hx, e.injOn hx.2 hq ((hΦ hx.2).symm.trans he)⟩
  exact ⟨w '' V, image_mono inter_subset_left,
    himg ▸ e.isOpen_inter_preimage (ho V inter_subset_left hV), mem_image_of_mem w ⟨hz, hzΦ⟩⟩

end FloerAnalysis.Isotopy
