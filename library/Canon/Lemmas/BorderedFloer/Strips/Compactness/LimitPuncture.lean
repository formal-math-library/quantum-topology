/-
The limit of tautological maps meets the puncture only at limits of the heights of the punctures.
-/
import Canon.Lemmas.Analysis.Complex.NonvanishingLimit
import Canon.Lemmas.BorderedFloer.Strips.Compactness.LimitSheets
import Canon.Lemmas.BorderedFloer.Strips.Compactness.PunctureProduct

/-!
# The puncture in the limit

Near a point over which the limit passes through the puncture the products of the end coordinates
are nonvanishing holomorphic functions converging to a function with a zero, so by Hurwitz the
puncture lies in all tuples nearby.  Over the open strip this spreads to the β-edge, where all
points lie on β-circles, so it does not happen.  On the edge at one, away from the heights of the
punctures, the products have a constant phase, and reflection gives the same.

## Main results

* `BorderedFloer.Strips.IsLimitMap.mem_betaSet`: over the β-edge all points are on β-circles.
* `BorderedFloer.Strips.IsLimitMap.puncture_notMem`: over the open strip and the β-edge.
* `BorderedFloer.Strips.IsLimitMap.puncture_notMem_edge`: over the edge at one off the heights.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Filter HeegaardFloer Metric FloerAnalysis

noncomputable section

namespace BorderedFloer.Strips

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {J : H.StructureFamily} {M : ℕ} {V : Set H.Surface}

/-- Over the edge at one the points of a curve other than the puncture are on α-curves. -/
theorem IsCurveMap.mem_alphaSet {x y : H.Generator}
    {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))}
    {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
    (hw : IsCurveMap H J x y ρs M w) {z : ℂ} (hz : z.re = 1) {a : H.Surface}
    (ha : a ∈ SymmetricProductSpace.points (atPoint H w z)) : a ∈ H.alphaSet := by
  obtain ⟨X, _, _, Pm, Pp, E, u, v, n, h, -, -, hT⟩ := hw
  have := h.source.2
  obtain ⟨w', hw', hpts, -⟩ := (isSimpleCurve_of_isCurve h).exists_isTautological
  change a ∈ SymmetricProductSpace.points (stripForm w (z.re, z.im)) at ha
  rw [hT.unique hw', hpts (z.re, z.im) (by simp [hz])] at ha
  obtain ⟨q, hq, hv, rfl⟩ := ha
  rw [Complex.re_add_im] at hv
  have hb : q ∈ (𝓡∂ 2).boundary X := by
    by_contra hb
    exact ((CurveProjection.isStripMap h).re_mem_Ioo hb).2.ne (hv ▸ hz)
  by_cases hE : q ∈ E
  · exact .inl (.inl ((h.eq_puncture_iff q).2 hE))
  · rcases h.boundary q ⟨hb, fun h' => h'.elim hq hE⟩ with h1 | h1
    · exact h1.2
    · rw [hv, hz] at h1
      exact absurd h1.1 one_ne_zero

/-- The possible phases of the product over the edge at one. -/
def edgePhase (H : AnalyticBorderedDiagram Z) (f : Fin H.genus → Option (Fin (4 * k))) : ℂ :=
  ∏ i, (f i).elim 1 fun q => Complex.exp ((H.angle q : ℂ) * Complex.I)

/-- Over the edge at one the product of a tuple of points on α-curves is a positive multiple of
one of the finitely many phases. -/
theorem exists_edgePhase {ε : ℝ} (hε : ε < 1) {s : SymmetricProductSpace H.Surface H.genus}
    (hs : ∀ a ∈ SymmetricProductSpace.points s, a ∈ H.alphaSet) :
    ∃ (R : ℝ) (f : Fin H.genus → Option (Fin (4 * k))), 0 ≤ R ∧
      punctureProd H ε s = R * edgePhase H f := by
  obtain ⟨P, rfl⟩ := SymmetricProductSpace.mk_surjective s
  have key : ∀ i, ∃ (r : ℝ) (o : Option (Fin (4 * k))), 0 ≤ r ∧
      endValue H ε (P i) = r * o.elim 1 fun q => Complex.exp ((H.angle q : ℂ) * Complex.I) := by
    intro i
    by_cases hd : P i ∈ endDisc H ε
    swap
    · exact ⟨1, none, zero_le_one, by simp [endValue, hd]⟩
    obtain ⟨z, hz, hzP⟩ := hd
    have hval : endValue H ε (P i) = z := by
      rw [endValue, if_pos ⟨z, hz, hzP⟩, ← hzP,
        H.endChart.right_inv (closedBall_subset_target hε hz)]
    have hsrc : P i ∈ H.endChart.source :=
      hzP ▸ H.endChart.map_target (closedBall_subset_target hε hz)
    rcases eq_or_ne z 0 with hz0 | hz0
    · exact ⟨0, none, le_rfl, by simp [hval, hz0]⟩
    rcases hs (P i) (SymmetricProductSpace.mem_points_mk.2 ⟨i, rfl⟩) with (hp | hp) | hp
    · refine absurd ?_ hz0
      rw [mem_singleton_iff] at hp
      rw [← H.endChart.right_inv (closedBall_subset_target hε hz), hzP, hp, H.endChart_spec.2.1]
    · obtain ⟨j, hj⟩ := mem_iUnion.1 hp
      exact absurd hsrc (disjoint_left.1 (H.circle_spec.2.1 j).2 hj)
    · obtain ⟨j, hj⟩ := mem_iUnion.1 hp
      obtain h0 | ⟨q, -, hq⟩ :=
        (H.arc_rays j z (closedBall_subset_ball hε hz)).1 (hzP ▸ hj)
      · exact absurd h0 hz0
      · exact ⟨‖z‖, some q, norm_nonneg z, hval.trans hq⟩
  choose r o hr ho using key
  refine ⟨∏ i, r i, o, Finset.prod_nonneg fun i _ => hr i, ?_⟩
  rw [punctureProd_mk, edgePhase, Complex.ofReal_prod, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => ho i

namespace IsLimitMap

variable {w : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
  {W : ℝ × ℝ → SymmetricProductSpace H.Surface H.genus} {B : Set ℂ}

/-- Over the β-edge all points of the limit are on β-circles. -/
theorem mem_betaSet (h : IsLimitMap H J M w W B) (t : ℝ) {a : H.Surface}
    (ha : a ∈ SymmetricProductSpace.points (W (0, t))) : a ∈ H.betaSet := by
  choose b hb hbj using h.exists_mem_beta t
  obtain ⟨P, hP⟩ := SymmetricProductSpace.mk_surjective (W (0, t))
  choose f hf using fun j => SymmetricProductSpace.mem_points_mk.1 (hP ▸ hb j)
  have hinj : Function.Injective f := fun j j' e => by
    by_contra hne
    exact disjoint_left.1 (H.circle_spec.2.2.1 hne) (hbj j)
      (by rw [← hf j, e, hf j']; exact hbj j')
  obtain ⟨i, rfl⟩ := SymmetricProductSpace.mem_points_mk.1 (hP ▸ ha)
  obtain ⟨j, rfl⟩ := Finite.injective_iff_surjective.1 hinj i
  exact mem_iUnion.2 ⟨j, hf j ▸ hbj j⟩

/-- The limit in the coordinate of the plane is continuous. -/
theorem continuousOn_plane (h : IsLimitMap H J M w W B) :
    ContinuousOn (fun z : ℂ => W (z.re, z.im)) {z | z.re ∈ Icc (0 : ℝ) 1} :=
  h.continuousOn.comp (Complex.continuous_re.prodMk Complex.continuous_im).continuousOn
    fun _ hz => ⟨hz, mem_univ _⟩

/-- Near a point of the closed strip the tuples of late maps and of the limit miss a small circle
about the puncture, and their products converge. -/
theorem exists_product_limit (h : IsLimitMap H J M w W B) (hV : IsOpen V) (hpV : H.puncture ∈ V)
    {z : ℂ} (hz : z.re ∈ Icc (0 : ℝ) 1) :
    ∃ ε ∈ Ioo (0 : ℝ) 1, endDisc H ε ⊆ V ∧ ∃ r > 0, (∀ᶠ n in atTop, ∀ a ∈ ball z r,
        a.re ∈ Icc (0 : ℝ) 1 → atPoint H (w n) a ∈ nearPuncture H ε) ∧
      ∀ a ∈ ball z r, a.re ∈ Icc (0 : ℝ) 1 →
        Tendsto (fun x : ℕ × ℂ => punctureProd H ε (atPoint H (w x.1) x.2))
          (atTop ×ˢ 𝓝[{a | a.re ∈ Icc (0 : ℝ) 1}] a) (𝓝 (punctureProd H ε (W (a.re, a.im)))) := by
  obtain ⟨δ, hδ, hδV⟩ := Metric.mem_nhds_iff.1 ((H.endChart.continuousAt_symm
    (H.endChart_spec.2.1 ▸ H.endChart.map_source H.endChart_spec.1)).preimage_mem_nhds
    (hV.mem_nhds (show H.endChart.symm 0 ∈ V by
      rw [← H.endChart_spec.2.1, H.endChart.left_inv H.endChart_spec.1]; exact hpV)))
  obtain ⟨ε, ⟨hε0, hεδ⟩, hε, hnear⟩ := exists_mem_nearPuncture (W (z.re, z.im)) hδ
  refine ⟨ε, ⟨hε0, hε⟩, image_subset_iff.2 ((closedBall_subset_ball hεδ).trans hδV), ?_⟩
  have hop := isOpen_nearPuncture (H := H) hε
  obtain ⟨P, hP, Q, hQ, hPQ⟩ :=
    eventually_prod_iff.1 ((h.tendsto_atPoint hz).eventually (hop.mem_nhds hnear))
  obtain ⟨r₁, hr₁, hr₁Q⟩ := Metric.mem_nhdsWithin_iff.1 hQ
  obtain ⟨r₂, hr₂, hr₂W⟩ := Metric.mem_nhdsWithin_iff.1
    ((h.continuousOn_plane z hz).preimage_mem_nhdsWithin (hop.mem_nhds hnear))
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, hP.mono fun n hn a ha hre =>
    hPQ hn (hr₁Q ⟨ball_subset_ball (min_le_left _ _) ha, hre⟩), fun a ha hre => ?_⟩
  exact ((continuousOn_punctureProd hε).continuousAt (hop.mem_nhds
    (hr₂W ⟨ball_subset_ball (min_le_right _ _) ha, hre⟩))).tendsto.comp (h.tendsto_atPoint hre)

/-- **The puncture is not met inside.**  Over the open strip and over the β-edge the limit does
not pass through the puncture. -/
theorem puncture_notMem (h : IsLimitMap H J M w W B)
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V) (hV : IsOpen V)
    (hpV : H.puncture ∈ V) {z : ℂ} (hz : z.re ∈ Ico (0 : ℝ) 1) :
    H.puncture ∉ SymmetricProductSpace.points (W (z.re, z.im)) := by
  have hbeta : ∀ t : ℝ, H.puncture ∉ SymmetricProductSpace.points (W (0, t)) := fun t hp => by
    obtain ⟨j, hj⟩ := mem_iUnion.1 (h.mem_betaSet t hp)
    exact disjoint_left.1 (H.circle_spec.1 j).2 hj H.endChart_spec.1
  rcases hz.1.eq_or_lt with h0 | h0
  · rw [← h0]
    exact hbeta z.im
  intro hzp
  set S : Set ℂ := {a | a.re ∈ Ioo (0 : ℝ) 1}
  set I : Set ℂ := {a | a.re ∈ Icc (0 : ℝ) 1}
  set P : Set ℂ := {a | H.puncture ∈ SymmetricProductSpace.points (W (a.re, a.im))}
  have hSo : IsOpen S := isOpen_Ioo.preimage Complex.continuous_re
  have hSI : ∀ a ∈ S, 𝓝[I] a = 𝓝 a := fun a ha =>
    nhdsWithin_eq_nhds.2 (mem_of_superset (hSo.mem_nhds ha)
      fun c (hc : c.re ∈ Ioo (0 : ℝ) 1) => (Ioo_subset_Icc_self hc : c.re ∈ Icc (0 : ℝ) 1))
  have hopen : IsOpen {s : SymmetricProductSpace H.Surface H.genus |
      H.puncture ∉ SymmetricProductSpace.points s} := by
    convert SymmetricProductSpace.isOpen_setOf_forall_mem (d := H.genus)
      (isClosed_singleton (x := H.puncture)).isOpen_compl using 1
    ext s
    exact ⟨fun hs a ha e => hs ((mem_singleton_iff.1 e) ▸ ha), fun hs hp => hs _ hp rfl⟩
  have hout : ∀ a ∈ I, a ∉ P → Pᶜ ∈ 𝓝[I] a := fun a ha haP =>
    (h.continuousOn_plane a ha).preimage_mem_nhdsWithin (hopen.mem_nhds haP)
  have hin : ∀ a ∈ S, a ∈ P → P ∈ 𝓝 a := fun a ha haP => by
    obtain ⟨ε, hε, hεV, r, hr, hnear, hlim⟩ :=
      h.exists_product_limit hV hpV (Ioo_subset_Icc_self ha)
    obtain ⟨ρ, hρ, hρS⟩ := Metric.isOpen_iff.1 (hSo.inter isOpen_ball) a ⟨ha, mem_ball_self hr⟩
    have key := Complex.eventually_eq_zero_of_tendsto_ne_zero (l := atTop)
      (F := fun n b => punctureProd H ε (atPoint H (w n) b))
      (f := fun b => punctureProd H ε (W (b.re, b.im))) hρ
      (hnear.mono fun n hn => by
        obtain ⟨x, y, ρs, hc⟩ := h.curves n
        exact ⟨hc.differentiableOn_punctureProd hJ hε.2 hεV isOpen_ball
          (fun b hb => (hρS hb).1) fun b hb => hn b (hρS hb).2 (Ioo_subset_Icc_self (hρS hb).1),
          fun b hb e => hc.puncture_notMem (Ioo_subset_Ico_self (hρS hb).1)
            ((punctureProd_eq_zero_iff hε.1.le hε.2).1 e)⟩)
      (fun b hb => (hlim b (hρS hb).2 (Ioo_subset_Icc_self (hρS hb).1)).mono_left
        (prod_mono le_rfl (hSI b (hρS hb).1).ge))
      ((punctureProd_eq_zero_iff hε.1.le hε.2).2 haP)
    exact key.mono fun b hb => (punctureProd_eq_zero_iff hε.1.le hε.2).1 hb
  -- the set spreads over the strip and to the β-edge
  have hall : S ⊆ P := by
    intro a ha
    by_contra haP
    have hSc : IsPreconnected S := ((convex_halfSpace_gt Complex.reLm.isLinear 0).inter
      (convex_halfSpace_lt Complex.reLm.isLinear 1)).isPreconnected
    obtain ⟨b, hb, hb1, hb2⟩ := hSc (interior P) (interior Pᶜ) isOpen_interior isOpen_interior
      (fun b hb => (em (b ∈ P)).elim (fun h' => .inl (mem_interior_iff_mem_nhds.2 (hin b hb h')))
        fun h' => .inr (mem_interior_iff_mem_nhds.2
          (hSI b hb ▸ hout b (Ioo_subset_Icc_self hb) h')))
      ⟨z, ⟨h0, hz.2⟩, mem_interior_iff_mem_nhds.2 (hin z ⟨h0, hz.2⟩ hzp)⟩
      ⟨a, ha, mem_interior_iff_mem_nhds.2 (hSI a ha ▸ hout a (Ioo_subset_Icc_self ha) haP)⟩
    exact interior_subset hb2 (interior_subset hb1)
  have h00 : (0 : ℂ) ∈ I := by simp [I]
  obtain ⟨η, hη, hηP⟩ := Metric.mem_nhdsWithin_iff.1
    (hout 0 h00 fun hp => hbeta 0 (by simpa [P] using hp))
  set c : ℂ := ((min η 1 / 2 : ℝ) : ℂ)
  have hcS : c ∈ S := by
    show c.re ∈ Ioo (0 : ℝ) 1
    rw [Complex.ofReal_re]
    exact ⟨by positivity, by linarith [min_le_right η 1]⟩
  refine hηP ⟨?_, Ioo_subset_Icc_self hcS⟩ (hall hcS)
  rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  linarith [min_le_left η 1]

/-- **The puncture is met only at limit heights.**  Near a height of the edge at one about which
late maps miss the puncture, the limit misses it. -/
theorem puncture_notMem_edge (h : IsLimitMap H J M w W B)
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V) (hV : IsOpen V)
    (hpV : H.puncture ∈ V) {τ : ℝ} {η : ℝ} (hη : 0 < η)
    (hτ : ∀ᶠ n in atTop, ∀ t : ℝ, |t - τ| < η →
      H.puncture ∉ SymmetricProductSpace.points (stripForm (w n) (1, t))) :
    H.puncture ∉ SymmetricProductSpace.points (W (1, τ)) := by
  classical
  intro hp
  set b : ℂ := 1 + τ * Complex.I
  have hbre : b.re = 1 := by simp [b]
  have hbim : b.im = τ := by simp [b]
  obtain ⟨ε, hε, hεV, r, hr, hnear, hlim⟩ :=
    h.exists_product_limit hV hpV (z := b) (by simp [hbre])
  obtain ⟨ρ, hρ, hρr, hρη, hρ1⟩ : ∃ ρ > 0, ρ ≤ r ∧ ρ ≤ η ∧ ρ ≤ 1 :=
    ⟨min r (min η 1), by positivity, min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  -- the coordinate of the half plane
  set L : ℂ → ℂ := fun ζ => b + Complex.I * ζ with hL
  have hLball : ∀ ζ ∈ ball (0 : ℂ) ρ, L ζ ∈ ball b r := fun ζ hζ => by
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, one_mul]
    exact (mem_ball_zero_iff.1 hζ).trans_le hρr
  have hLre : ∀ ζ, (L ζ).re = 1 - ζ.im := fun ζ => by simp [L, hbre, sub_eq_add_neg]
  have hLim : ∀ ζ, (L ζ).im = τ + ζ.re := fun ζ => by simp [L, hbim]
  have him1 : ∀ ζ ∈ ball (0 : ℂ) ρ, ζ.im < 1 := fun ζ hζ =>
    (((le_abs_self _).trans (Complex.abs_im_le_norm ζ)).trans_lt (mem_ball_zero_iff.1 hζ)).trans_le
      hρ1
  have hLI : ∀ ζ ∈ ball (0 : ℂ) ρ, 0 ≤ ζ.im → (L ζ).re ∈ Icc (0 : ℝ) 1 := fun ζ hζ h' => by
    rw [hLre]
    exact ⟨by linarith [him1 ζ hζ], by linarith⟩
  have hLc : Continuous L := by fun_prop
  set g : ℕ → ℂ → ℂ := fun n ζ => punctureProd H ε (atPoint H (w n) (L ζ))
  set Φ : Set ℂ := range (edgePhase H)
  have hΦ : Φ.Finite := finite_range _
  -- on the edge each late product keeps one phase
  have hphase : ∀ᶠ n in atTop, ∃ c ∈ Φ, (∀ ζ ∈ ball (0 : ℂ) ρ, ζ.im = 0 →
      (conj c * g n ζ).im = 0) ∧ ‖c‖ = 1 ∧ ContinuousOn (g n) (ball 0 ρ ∩ {ζ | 0 ≤ ζ.im}) ∧
      DifferentiableOn ℂ (g n) (ball 0 ρ ∩ {ζ | 0 < ζ.im}) ∧
      ∀ ζ ∈ ball (0 : ℂ) ρ, 0 ≤ ζ.im → g n ζ ≠ 0 := by
    filter_upwards [hnear, hτ] with n hn hnτ
    obtain ⟨x, y, ρs, hc⟩ := h.curves n
    have hgc : ContinuousOn (g n) (ball 0 ρ ∩ {ζ | 0 ≤ ζ.im}) :=
      (continuousOn_punctureProd hε.2).comp ((continuousOn_atPoint (w n)).comp hLc.continuousOn
        fun ζ hζ => hLI ζ hζ.1 hζ.2) fun ζ hζ => hn _ (hLball ζ hζ.1) (hLI ζ hζ.1 hζ.2)
    have hgd : DifferentiableOn ℂ (g n) (ball 0 ρ ∩ {ζ | 0 < ζ.im}) := by
      have hsub : MapsTo L (ball 0 ρ ∩ {ζ | 0 < ζ.im}) (ball b r ∩ {a | a.re ∈ Ioo (0 : ℝ) 1}) :=
        fun ζ hζ => ⟨hLball ζ hζ.1, by
          show (L ζ).re ∈ Ioo (0 : ℝ) 1
          rw [hLre]
          exact ⟨by linarith [him1 ζ hζ.1], by linarith [show 0 < ζ.im from hζ.2]⟩⟩
      exact (hc.differentiableOn_punctureProd hJ hε.2 hεV
        (isOpen_ball.inter (isOpen_Ioo.preimage Complex.continuous_re)) inter_subset_right
        fun a ha => hn a ha.1 (Ioo_subset_Icc_self ha.2)).comp
        (((differentiable_id.const_mul Complex.I).const_add b).differentiableOn) hsub
    have hne : ∀ ζ ∈ ball (0 : ℂ) ρ, 0 ≤ ζ.im → g n ζ ≠ 0 := fun ζ hζ h' e => by
      have hp' := (punctureProd_eq_zero_iff hε.1.le hε.2).1 e
      rcases h'.eq_or_lt with h0 | h0
      · refine hnτ (L ζ).im ?_ ?_
        · rw [hLim, add_sub_cancel_left]
          exact (Complex.abs_re_le_norm ζ).trans_lt ((mem_ball_zero_iff.1 hζ).trans_le hρη)
        · have : ((L ζ).re, (L ζ).im) = (1, (L ζ).im) := by rw [hLre, ← h0, sub_zero]
          exact this ▸ hp'
      · exact hc.puncture_notMem (z := L ζ)
          (by rw [hLre]; exact ⟨by linarith [him1 ζ hζ], by linarith⟩) hp'
    -- the phases on the real diameter
    have hval : ∀ x ∈ Ioo (-ρ) ρ, g n (x : ℝ) / (‖g n (x : ℝ)‖ : ℂ) ∈ Φ := fun x hx => by
      have hxb : ((x : ℝ) : ℂ) ∈ ball (0 : ℂ) ρ := by
        rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
        exact abs_lt.2 hx
      have hα := fun a (ha : a ∈ SymmetricProductSpace.points (atPoint H (w n) (L x))) =>
        hc.mem_alphaSet (z := L x) (by simp [hLre]) ha
      obtain ⟨R, f, hR, hRf⟩ := exists_edgePhase hε.2 hα
      refine ⟨f, ?_⟩
      have hnz := hne x hxb (by simp)
      simp only [g] at hnz ⊢
      rw [hRf] at hnz ⊢
      have hR0 : R ≠ 0 := fun e => hnz (by simp [e])
      have hn1 : ‖edgePhase H f‖ = 1 := by
        rw [edgePhase, norm_prod]
        refine Finset.prod_eq_one fun i _ => ?_
        cases f i <;> simp [Complex.norm_exp_ofReal_mul_I]
      rw [norm_mul, hn1, mul_one, Complex.norm_real, Real.norm_of_nonneg hR]
      exact (mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 hR0)).symm
    have hin : ∀ x ∈ Ioo (-ρ) ρ, ((x : ℝ) : ℂ) ∈ ball (0 : ℂ) ρ ∩ {ζ : ℂ | 0 ≤ ζ.im} :=
      fun x hx => ⟨by
        rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
        exact abs_lt.2 hx, by simp⟩
    have h0 : (0 : ℝ) ∈ Ioo (-ρ) ρ := ⟨by linarith, hρ⟩
    have hcont : ContinuousOn (fun x : ℝ => g n x / (‖g n x‖ : ℂ)) (Ioo (-ρ) ρ) := by
      have := hgc.comp Complex.continuous_ofReal.continuousOn hin
      exact this.div (Complex.continuous_ofReal.comp_continuousOn this.norm) fun x hx => by
        simpa using hne x (hin x hx).1 (by simp)
    have hconst : ∀ x ∈ Ioo (-ρ) ρ, g n x / (‖g n x‖ : ℂ) = g n (0 : ℝ) / (‖g n (0 : ℝ)‖ : ℂ) :=
      fun x hx => isPreconnected_Ioo.constant_of_mapsTo hΦ.isDiscrete hcont hval hx h0
    refine ⟨_, hval 0 h0, fun ζ hζ hζ0 => ?_, ?_, hgc, hgd, hne⟩
    · have hx : ζ.re ∈ Ioo (-ρ) ρ :=
        abs_lt.1 ((Complex.abs_re_le_norm ζ).trans_lt (mem_ball_zero_iff.1 hζ))
      have e : ((ζ.re : ℝ) : ℂ) = ζ := Complex.ext rfl (by simp [hζ0])
      have := hconst ζ.re hx
      rw [e] at this
      have h2 : g n ζ = (g n (0 : ℝ) / (‖g n (0 : ℝ)‖ : ℂ)) * (‖g n ζ‖ : ℂ) := by
        rw [← this, div_mul_cancel₀]
        simpa using hne ζ hζ hζ0.ge
      rw [h2, ← mul_assoc, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul]
      exact Complex.ofReal_im _
    · rw [norm_div, Complex.norm_real, norm_norm, div_self]
      simpa using hne ((0 : ℝ) : ℂ) (hin 0 h0).1 (by simp)
  -- one phase recurs
  obtain ⟨c, hcΦ, hc⟩ : ∃ c ∈ Φ, ∃ᶠ n in atTop, (∀ ζ ∈ ball (0 : ℂ) ρ, ζ.im = 0 →
      (conj c * g n ζ).im = 0) ∧ ‖c‖ = 1 ∧ ContinuousOn (g n) (ball 0 ρ ∩ {ζ | 0 ≤ ζ.im}) ∧
      DifferentiableOn ℂ (g n) (ball 0 ρ ∩ {ζ | 0 < ζ.im}) ∧
      ∀ ζ ∈ ball (0 : ℂ) ρ, 0 ≤ ζ.im → g n ζ ≠ 0 := by
    by_contra hno
    simp only [not_exists, not_and, not_frequently] at hno
    obtain ⟨n, hn, c, hcΦ, hc⟩ := (((eventually_all_finite hΦ).2 hno).and hphase).exists
    exact hn c hcΦ hc.1 hc.2.1 hc.2.2.1 hc.2.2.2.1 hc.2.2.2.2
  obtain ⟨ψ, hψ, hψc⟩ := extraction_of_frequently_atTop hc
  have hcne : conj c ≠ 0 := fun e => by
    have := (hψc 0).2.1
    rw [← Complex.norm_conj, e, norm_zero] at this
    exact zero_ne_one this
  set f : ℂ → ℂ := fun ζ => conj c * punctureProd H ε (W ((L ζ).re, (L ζ).im))
  have key := Complex.eventually_eq_zero_of_tendsto_ne_zero_halfPlane (l := atTop)
    (F := fun m ζ => conj c * g (ψ m) ζ) (f := f) (b := 0) hρ rfl
    (.of_forall fun m => ⟨continuousOn_const.mul (hψc m).2.2.1,
      (hψc m).2.2.2.1.const_mul _, (hψc m).1,
      fun ζ hζ h' => mul_ne_zero hcne ((hψc m).2.2.2.2 ζ hζ h')⟩)
    (fun ζ hζ h' => by
      refine ((hlim (L ζ) (hLball ζ hζ) (hLI ζ hζ h')).comp ((hψ.tendsto_atTop.comp
        tendsto_fst).prodMk ((tendsto_nhdsWithin_iff.2 ⟨(hLc.tendsto ζ).mono_left
          nhdsWithin_le_nhds, ?_⟩).comp tendsto_snd))).const_mul (conj c)
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (isOpen_ball.mem_nhds hζ)]
        with a ha1 ha2 using hLI a ha2 ha1)
    (by
      show conj c * punctureProd H ε (W ((L 0).re, (L 0).im)) = 0
      rw [hLre, hLim]
      simp [(punctureProd_eq_zero_iff hε.1.le hε.2).2 hp])
  obtain ⟨δ, hδ, hδf⟩ := Metric.mem_nhdsWithin_iff.1 key
  set ζ₀ : ℂ := (min δ ρ / 2 : ℝ) * Complex.I
  have hn0 : ‖ζ₀‖ = min δ ρ / 2 := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have him0 : ζ₀.im = min δ ρ / 2 := by simp [ζ₀]
  have hpos : 0 < min δ ρ / 2 := by positivity
  have hζρ : ζ₀ ∈ ball (0 : ℂ) ρ := mem_ball_zero_iff.2 (by
    rw [hn0]; linarith [min_le_right δ ρ])
  have hz0 := hδf ⟨mem_ball_zero_iff.2 (by rw [hn0]; linarith [min_le_left δ ρ]),
    show (0 : ℝ) ≤ ζ₀.im by linarith [him0]⟩
  refine h.puncture_notMem hJ hV hpV (z := L ζ₀)
    (by rw [hLre]; exact ⟨by linarith [him1 ζ₀ hζρ], by linarith⟩) ?_
  exact (punctureProd_eq_zero_iff hε.1.le hε.2).1 ((mul_eq_zero.1 hz0).resolve_left hcne)

end IsLimitMap

end BorderedFloer.Strips

end
