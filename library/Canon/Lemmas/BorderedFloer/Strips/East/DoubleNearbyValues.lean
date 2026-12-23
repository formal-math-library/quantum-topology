/-
The values of curves near two merging sheets.
-/
import Canon.Lemmas.BorderedFloer.Strips.East.DoubleNear
import Canon.Lemmas.BorderedFloer.Strips.East.DoubleSurface
import Canon.Lemmas.BorderedFloer.Strips.East.NearbyIndex

/-!
# Values near a merged pair

Over a small half disc the sheets of a curve that start at east infinity take their values near
the puncture, in the chart there, and the other sheets away from it.  A double sheet of late
curves is connected over a half annulus of its coordinate and has one root that follows a sheet
starting at east infinity, so there its values are near the puncture too, although the two roots
need not converge to sheets at the centre.

## Main results

* `BorderedFloer.Strips.East.exists_valueRadius`: the values of the limit, with the logarithms.
* `BorderedFloer.Strips.IsApproximationOn.eventually_doubleSheet_values`: those of double sheets.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer Metric FloerAnalysis SectorPuncture

noncomputable section

namespace BorderedFloer.Strips.East

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {J : H.StructureFamily} {x y : H.Generator}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {Pm Pp E : Set X} {u : X → H.Surface}
  {v : X → ℂ}

/-- **The values of the sheets over a small half disc.**  Those starting at east infinity lie in an
open set in the chart at the puncture, where they have the form of the logarithm, and the others
in an open set disjoint from it. -/
theorem exists_valueRadius (h : IsSimpleCurve H J x y ρs Pm Pp E u v) {V : Set H.Surface}
    (hV : V ∈ 𝓝 H.puncture)
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
    {t R : ℝ} (hR : 0 < R) (hR1 : R ≤ 1) {S : Fin H.genus → ℂ → X}
    (hS : ∀ i, IsSheet Pm Pp v t R (S i)) :
    ∃ R₂ ∈ Ioc 0 R, ∃ N₀ N₁ : Set H.Surface, IsOpen N₀ ∧ IsOpen N₁ ∧ Disjoint N₀ N₁ ∧
      N₀ ⊆ V ∩ H.endChart.source ∧
      (∀ i, ∀ ζ ∈ ball (0 : ℂ) R₂ ∩ {ζ : ℂ | 0 ≤ ζ.im},
        (S i 0 ∈ E → u (S i ζ) ∈ N₀) ∧ (S i 0 ∉ E → u (S i ζ) ∈ N₁)) ∧
      ∀ i, S i 0 ∈ E → ∀ c, H.HasChord u (S i 0) c → ∃ g : ℂ → ℂ,
        DifferentiableOn ℂ g (ball 0 R₂) ∧
        (∀ z ∈ ball (0 : ℂ) R₂, z.im = 0 → (g z).im = 0) ∧
        ∀ z ∈ ball (0 : ℂ) R₂ ∩ {z : ℂ | 0 ≤ z.im}, z ≠ 0 →
          H.endChart (u (S i z)) = Complex.exp ((H.angle c.2 : ℂ) * Complex.I +
            (exponent H c : ℂ) * upperLog z + g z) := by
  classical
  obtain ⟨U, hU, hUd⟩ := ((finite_range fun i => u (S i 0)).insert H.puncture).t2_separation
  set N₀ : Set H.Surface := U H.puncture ∩ (interior V ∩ H.endChart.source)
  set N₁ : Set H.Surface := ⋃ i, ⋃ _ : S i 0 ∉ E, U (u (S i 0))
  have hN₀ : IsOpen N₀ :=
    (hU _).2.inter (isOpen_interior.inter H.endChart.open_source)
  have hN₁ : IsOpen N₁ := isOpen_iUnion fun i => isOpen_iUnion fun _ => (hU _).2
  have hdisj : Disjoint N₀ N₁ := disjoint_iUnion₂_right.2 fun i hi =>
    (hUd (mem_insert _ _) (mem_insert_of_mem _ (mem_range_self i)) fun e =>
      hi ((h.eq_puncture_iff _).1 e.symm)).mono_left inter_subset_left
  have hJV : ∀ s ∈ Icc (0 : ℝ) 1, ∀ a ∈ V, ∀ e : ℂ, (J s a e : ℂ) = Complex.I * e :=
    fun s hs a ha e => (hJ.2 s hs).2 a ha e
  have hvals : ∀ i, ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ ζ ∈ ball (0 : ℂ) r ∩ {ζ : ℂ | 0 ≤ ζ.im},
      (S i 0 ∈ E → u (S i ζ) ∈ N₀) ∧ (S i 0 ∉ E → u (S i ζ) ∈ N₁) := fun i => by
    have h0 : (0 : ℂ) ∈ ball (0 : ℂ) R ∩ {ζ : ℂ | 0 ≤ ζ.im} :=
      ⟨mem_ball_self hR, show (0 : ℝ) ≤ (0 : ℂ).im by simp⟩
    have hev : ∀ᶠ ζ in 𝓝[ball (0 : ℂ) R ∩ {ζ : ℂ | 0 ≤ ζ.im}] (0 : ℂ),
        (S i 0 ∈ E → u (S i ζ) ∈ N₀) ∧ (S i 0 ∉ E → u (S i ζ) ∈ N₁) := by
      have hc := (h.continuous.1.comp_continuousOn (hS i).continuousOn) 0 h0
      by_cases hE : S i 0 ∈ E
      · exact (hc.eventually_mem (hN₀.mem_nhds (show u (S i 0) ∈ N₀ by
          rw [(h.eq_puncture_iff _).2 hE]
          exact ⟨(hU _).1, mem_interior_iff_mem_nhds.2 hV, H.endChart_spec.1⟩))).mono
          fun ζ hζ => ⟨fun _ => hζ, fun hn => absurd hE hn⟩
      · exact (hc.eventually_mem (hN₁.mem_nhds
          (mem_iUnion₂.2 ⟨i, hE, (hU _).1⟩ : u (S i 0) ∈ N₁))).mono
          fun ζ hζ => ⟨fun hn => absurd hn hE, fun _ => hζ⟩
    obtain ⟨ρ, hρ, hρs⟩ := Metric.mem_nhdsWithin_iff.1 hev
    filter_upwards [Ioc_mem_nhdsGT (lt_min hρ hR)] with r hr ζ hζ
    exact hρs ⟨ball_subset_ball (hr.2.trans (min_le_left _ _)) hζ.1,
      ball_subset_ball (hr.2.trans (min_le_right _ _)) hζ.1, hζ.2⟩
  have hlogs : ∀ i, ∀ c, ∀ᶠ r in 𝓝[>] (0 : ℝ), S i 0 ∈ E → H.HasChord u (S i 0) c →
      ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball 0 r) ∧
        (∀ z ∈ ball (0 : ℂ) r, z.im = 0 → (g z).im = 0) ∧
        ∀ z ∈ ball (0 : ℂ) r ∩ {z : ℂ | 0 ≤ z.im}, z ≠ 0 →
          H.endChart (u (S i z)) = Complex.exp ((H.angle c.2 : ℂ) * Complex.I +
            (exponent H c : ℂ) * upperLog z + g z) := fun i c => by
    by_cases hc : S i 0 ∈ E ∧ H.HasChord u (S i 0) c
    · obtain ⟨r₀, hr₀, -, g, hg, hgi, hge⟩ :=
        (hS i).exists_log_at h.toIsCurveData hR hR1 hV hJV hc.1 hc.2
      filter_upwards [Ioc_mem_nhdsGT hr₀] with r hr _ _
      exact ⟨g, hg.mono (ball_subset_ball hr.2), fun z hz => hgi z (ball_subset_ball hr.2 hz),
        fun z hz => (hge z ⟨ball_subset_ball hr.2 hz.1, hz.2⟩).2⟩
    · exact Eventually.of_forall fun r h₁ h₂ => absurd ⟨h₁, h₂⟩ hc
  obtain ⟨R₂, hR₂, hv, hl⟩ := ((eventually_mem_set.2 (Ioc_mem_nhdsGT hR)).and
    ((eventually_all.2 hvals).and
      (eventually_all.2 fun i => eventually_all.2 (hlogs i)))).exists
  exact ⟨R₂, hR₂, N₀, N₁, hN₀, hN₁, hdisj, fun a ha => ⟨interior_subset ha.2.1, ha.2.2⟩, hv,
    fun i hi c => hl i c hi⟩

end BorderedFloer.Strips.East

namespace BorderedFloer.Strips.IsApproximationOn

open East

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {J : H.StructureFamily} {Jn : ℕ → H.StructureFamily} {x y x' y' : H.Generator} {O : Set ℂ}
  {ρs ρs' : List (Finset (Fin (4 * k) × Fin (4 * k)))} {Pm Pp E : Set X} {u : X → H.Surface}
  {v : X → ℂ} {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
  {Xn : ℕ → Type} [∀ n, TopologicalSpace (Xn n)]
  [∀ n, ChartedSpace (EuclideanHalfSpace 2) (Xn n)]
  {Pmn Ppn En : ∀ n, Set (Xn n)} {un : ∀ n, Xn n → H.Surface} {vn : ∀ n, Xn n → ℂ}

/-- **The values of late double sheets.**  If the values of the sheets lie in two disjoint open
sets and the outer root of a double sheet follows a sheet in the first, then late the double
sheet takes its values there on every small half annulus of its coordinate. -/
theorem eventually_doubleSheet_values
    (hA : IsApproximationOn H O J Jn x y ρs x' y' ρs' Pm Pp E u v w Pmn Ppn En un vn)
    {t R : ℝ} (hR1 : R ≤ 1) {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0))
    (hO : ∀ ζ ∈ ball (0 : ℂ) R ∩ {ζ : ℂ | 0 ≤ ζ.im}, StripCover.toDisc (eastPoint t ζ) ∈ O)
    {S : Fin H.genus → ℂ → X}
    (hSall : ∀ ζ ∈ ball (0 : ℂ) R ∩ {ζ : ℂ | 0 ≤ ζ.im}, ∀ q, q ∉ Pm ∪ Pp →
      v q = eastPoint t ζ → ∃ i, S i ζ = q)
    {R₂ : ℝ} (hR₂ : R₂ ≤ R) {N₀ N₁ : Set H.Surface} (hN₀ : IsOpen N₀) (hN₁ : IsOpen N₁)
    (hdisj : Disjoint N₀ N₁)
    (hval : ∀ i, ∀ ζ ∈ ball (0 : ℂ) R₂ ∩ {ζ : ℂ | 0 ≤ ζ.im},
      (S i 0 ∈ E → u (S i ζ) ∈ N₀) ∧ (S i 0 ∉ E → u (S i ζ) ∈ N₁))
    {p q : ℕ → ℝ} (hp : Tendsto p atTop (𝓝 0)) (hq : Tendsto q atTop (𝓝 0))
    {τ : ∀ n, ℂ → Xn n}
    (hτ : ∀ᶠ n in atTop,
      IsDoubleSheet (Pmn n) (Ppn n) (vn n) (t + δ n) R₂ (p n) (q n) (τ n))
    {i₀ : Fin H.genus} (hi₀ : S i₀ 0 ∈ E)
    (hlim : ∀ ζ ∈ (ball (0 : ℂ) R₂ ∩ {ζ : ℂ | 0 ≤ ζ.im}) \ {0},
      Tendsto (fun a : ℕ × ℂ => un a.1 (τ a.1 (sheetRoot (p a.1) (q a.1) true a.2)))
        (atTop ×ˢ 𝓝[ball (0 : ℂ) R₂ ∩ {ζ : ℂ | 0 ≤ ζ.im}] ζ) (𝓝 (u (S i₀ ζ))))
    {r : ℝ} (hr : 0 < r) (hrR : 3 * r ≤ R₂) :
    ∀ᶠ n in atTop, ∀ z ∈ annulus (p n * q n / r) r ∩ {z : ℂ | 0 ≤ z.im},
      un n (τ n z) ∈ N₀ := by
  classical
  set L : Set ℂ := closedBall (0 : ℂ) (5 * r / 2) ∩ {ζ | 0 ≤ ζ.im}
  have hclosed : IsClosed {ζ : ℂ | 0 ≤ ζ.im} :=
    isClosed_le continuous_const Complex.continuous_im
  have hL2 : L ⊆ ball (0 : ℂ) R₂ ∩ {ζ : ℂ | 0 ≤ ζ.im} := fun ζ hζ =>
    ⟨closedBall_subset_ball (by linarith) hζ.1, hζ.2⟩
  have hLR : L ⊆ ball (0 : ℂ) R ∩ {ζ : ℂ | 0 ≤ ζ.im} :=
    hL2.trans (inter_subset_inter_left _ (ball_subset_ball hR₂))
  -- late fibres over the compact half disc take their values in the two sets
  have hfib : ∀ᶠ n in atTop, ∀ ζ ∈ L, ∀ a, a ∉ Pmn n ∪ Ppn n →
      vn n a = eastPoint (t + δ n) ζ → un n a ∈ N₀ ∪ N₁ := by
    refine ((isCompact_closedBall _ _).inter_right hclosed).induction_on
      (p := fun s => ∀ᶠ n in atTop, ∀ ζ ∈ s, ∀ a, a ∉ Pmn n ∪ Ppn n →
        vn n a = eastPoint (t + δ n) ζ → un n a ∈ N₀ ∪ N₁)
      (by simp) (fun s s' hss hs => hs.mono fun n hn ζ hζ => hn ζ (hss hζ))
      (fun s s' hs hs' => (hs.and hs').mono fun n hn ζ hζ => hζ.elim (hn.1 ζ) (hn.2 ζ))
      fun ζ hζ => ?_
    obtain ⟨pa, hpa, pb, hpb, hab⟩ := eventually_prod_iff.1 <|
      eventually_mem_of_fibre hA hR1 hδ hO hSall (hN₀.union hN₁) (hLR hζ) fun i =>
        (em (S i 0 ∈ E)).imp (hval i ζ (hL2 hζ)).1 (hval i ζ (hL2 hζ)).2
    exact ⟨{ζ' | pb ζ'}, nhdsWithin_mono ζ hLR hpb, hpa.mono fun n hn ζ' hζ' => hab hn hζ'⟩
  -- one root over a point of the imaginary axis
  set ζ₀ : ℂ := (r / 2 : ℝ) * Complex.I
  have hn₀ : ‖ζ₀‖ = r / 2 := by simp [ζ₀, abs_of_pos hr]
  have hi₀' : (0 : ℝ) ≤ ζ₀.im := by simp [ζ₀]; linarith
  have hζ₀ : ζ₀ ∈ (ball (0 : ℂ) R₂ ∩ {ζ : ℂ | 0 ≤ ζ.im}) \ {0} :=
    ⟨⟨mem_ball_zero_iff.2 (by linarith), hi₀'⟩, fun e => by
      rw [mem_singleton_iff.1 e, norm_zero] at hn₀
      linarith⟩
  have hroot : ∀ᶠ n in atTop, un n (τ n (sheetRoot (p n) (q n) true ζ₀)) ∈ N₀ :=
    ((hlim ζ₀ hζ₀).comp (tendsto_id.prodMk (tendsto_const_pure.mono_right
      (pure_le_nhdsWithin hζ₀.1)))).eventually_mem
        (hN₀.mem_nhds ((hval i₀ ζ₀ hζ₀.1).1 hi₀))
  filter_upwards [hτ, hfib, hroot, hp.eventually (gt_mem_nhds (show 0 < r / 16 by linarith)),
    hq.eventually (gt_mem_nhds (show 0 < r / 16 by linarith))] with n hn hf hz₀ hpn hqn z hz
  obtain ⟨hp0, hq0⟩ := hn.pos
  have hsum : |q n - p n| ≤ r / 16 := abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
  set A : Set ℂ := annulus (p n * q n / r) r ∩ {z : ℂ | 0 ≤ z.im}
  have hA' : A ⊆ doubleDomain (p n) (q n) (2 * r + r / 16) :=
    annulus_subset_doubleDomain hp0 hq0 hr (by linarith)
  have hAD : A ⊆ doubleDomain (p n) (q n) R₂ := fun a ha =>
    ⟨(hA' ha).1, (hA' ha).2.1, ball_subset_ball (by linarith) (hA' ha).2.2⟩
  have himage : (fun a => un n (τ n a)) '' A ⊆ N₀ ∪ N₁ := by
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨hP, hv⟩ := hn.lifts a (hAD ha)
    exact hf _ ⟨ball_subset_closedBall (ball_subset_ball (by linarith) (hA' ha).2.2),
      doubleCover_im_nonneg hp0.le hq0.le ha.2⟩ _ hP hv
  set z₀ : ℂ := sheetRoot (p n) (q n) true ζ₀
  have hz₀A : z₀ ∈ A := by
    have h1 : p n < ‖ζ₀‖ / 8 := by linarith
    have h2 : q n < ‖ζ₀‖ / 8 := by linarith
    obtain ⟨him, hne, he, -⟩ := sheetRoot_spec hp0 hq0 h1 h2 hi₀' true
    have hlow : r / 4 < ‖z₀‖ := by
      have := le_norm_outerRoot (w := ζ₀) (by rwa [abs_of_pos hp0]) (by rwa [abs_of_pos hq0])
      change r / 4 < ‖outerRoot (p n) (q n) ζ₀‖
      linarith
    have hpq : p n * q n ≤ r / 16 * (r / 16) :=
      mul_le_mul hpn.le hqn.le hq0.le (by linarith)
    have hup : ‖z₀‖ < r := by
      have hz : z₀ = ζ₀ - ((q n - p n : ℝ) : ℂ) + ((p n * q n : ℝ) : ℂ) / z₀ := by
        conv_rhs => rw [← he, doubleCover]
        ring
      have h3 : ‖((p n * q n : ℝ) : ℂ) / z₀‖ ≤ r / 16 := by
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (mul_pos hp0 hq0).le,
          div_le_iff₀ (norm_pos_iff.2 hne)]
        nlinarith
      have h4 := norm_add_le (ζ₀ - ((q n - p n : ℝ) : ℂ)) (((p n * q n : ℝ) : ℂ) / z₀)
      have h5 := norm_sub_le ζ₀ ((q n - p n : ℝ) : ℂ)
      rw [← hz] at h4
      rw [Complex.norm_real, Real.norm_eq_abs] at h5
      linarith
    refine ⟨⟨?_, hup⟩, him⟩
    have : p n * q n / r ≤ r / 256 := by
      rw [div_le_iff₀ hr]
      linarith
    linarith
  have hconn := (isPreconnected_half_annulus (r := r) (div_pos (mul_pos hp0 hq0) hr).le).image _
    ((hA.curves n).continuous.1.comp_continuousOn (hn.continuousOn.mono hAD))
  exact hconn.subset_left_of_subset_union hN₀ hN₁ hdisj himage ⟨_, mem_image_of_mem _ hz₀A, hz₀⟩
    (mem_image_of_mem _ hz)

end BorderedFloer.Strips.IsApproximationOn
