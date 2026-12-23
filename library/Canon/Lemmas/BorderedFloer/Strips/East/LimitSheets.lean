/-
The limits of the sheets of curves whose tuples converge near east infinity.
-/
import Canon.Lemmas.BorderedFloer.Strips.East.Cluster
import Canon.Lemmas.BorderedFloer.Strips.East.LimitForm
import Canon.Lemmas.BorderedFloer.Strips.East.SheetLog

/-!
# Limits of sheets

Where the fibres over a half disc are full the sheets order the tuples of a curve, so along a
subsequence they converge with the tuples.  A sheet whose limit meets the puncture at the centre
carries punctures, boundedly many as its angles sum to less than a turn; along a subsequence their
number and chords are constant, successive chords are composable, and the limit is `exp` of a
constant argument, the logarithm with the exponent of the composed chord, and a function
holomorphic on the disc.

## Main results

* `BorderedFloer.Strips.East.exists_tuple_sheets`: the sheets order the tuples.
* `BorderedFloer.Strips.East.exists_subseq_sheets`: subsequences of sheets converge.
* `BorderedFloer.Strips.East.exists_limit_log`: the levels merged on a sheet, and the limit.
-/

open scoped Manifold ContDiff Topology Real ComplexConjugate
open Set Filter Metric HeegaardFloer FloerAnalysis SectorPuncture

noncomputable section

namespace BorderedFloer.Strips.East

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}

/-- Continuous maps on a half disc with equal values off finitely many points inside agree. -/
theorem eqOn_halfDisc_of_finite {Y : Type*} [TopologicalSpace Y] [T2Space Y] {R : ℝ}
    {F G : ℂ → Y} {B : Set ℂ} (hB : B.Finite)
    (hF : ContinuousOn F (ball (0 : ℂ) R ∩ {z | 0 ≤ z.im}))
    (hG : ContinuousOn G (ball (0 : ℂ) R ∩ {z | 0 ≤ z.im}))
    (he : ∀ z ∈ ball (0 : ℂ) R, 0 < z.im → z ∉ B → F z = G z) :
    EqOn F G (ball (0 : ℂ) R ∩ {z | 0 ≤ z.im}) := by
  intro z hz
  set c : ℝ → ℂ := fun s => z + s * Complex.I
  have hc : Tendsto c (𝓝[>] 0) (𝓝 z) := by
    have : ContinuousAt c 0 := by fun_prop
    simpa [c] using this.tendsto.mono_left nhdsWithin_le_nhds
  have hfin : {s : ℝ | c s ∈ B}.Finite := hB.preimage fun s _ s' _ e => by simpa [c] using e
  have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), c s ∈ ball (0 : ℂ) R ∧ 0 < (c s).im ∧ c s ∉ B := by
    refine (hc.eventually (isOpen_ball.mem_nhds hz.1)).and (Eventually.and ?_ ?_)
    · filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
      simp only [c, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
      linarith [show (0 : ℝ) ≤ z.im from hz.2]
    · refine ((hfin.eventually_all (p := fun b s => s ≠ b)).2 fun b _ => ?_).mono
        fun s hs hsB => hs s hsB rfl
      rcases eq_or_ne b 0 with rfl | hb
      · filter_upwards [self_mem_nhdsWithin] with s hs using ne_of_gt hs
      · exact nhdsWithin_le_nhds (eventually_ne_nhds hb.symm)
  have hc' : Tendsto c (𝓝[>] 0) (𝓝[ball (0 : ℂ) R ∩ {z | 0 ≤ z.im}] z) :=
    tendsto_nhdsWithin_iff.2 ⟨hc, hev.mono fun s hs => ⟨hs.1, hs.2.1.le⟩⟩
  exact tendsto_nhds_unique ((hF z hz).tendsto.comp hc')
    (((hG z hz).tendsto.comp hc').congr' (hev.mono fun s hs => (he _ hs.1 hs.2.1 hs.2.2).symm))

/-- Joint convergence on a compact set is uniform. -/
theorem tendstoUniformlyOn_of_joint {F : ℕ → ℂ → ℂ} {G : ℂ → ℂ} {K : Set ℂ} (hK : IsCompact K)
    (hG : ContinuousOn G K)
    (h : ∀ z ∈ K, Tendsto (fun a : ℕ × ℂ => F a.1 a.2) (atTop ×ˢ 𝓝[K] z) (𝓝 (G z))) :
    TendstoUniformlyOn F G atTop K := by
  refine (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).1
    (Metric.tendstoLocallyUniformlyOn_iff.2 fun ε hε z hz => ?_)
  obtain ⟨P, hP, Q, hQ, hPQ⟩ :=
    eventually_prod_iff.1 (Metric.tendsto_nhds.1 (h z hz) (ε / 2) (half_pos hε))
  refine ⟨{y | Q y} ∩ G ⁻¹' ball (G z) (ε / 2), inter_mem hQ
    ((hG z hz).preimage_mem_nhdsWithin (ball_mem_nhds _ (half_pos hε))),
      hP.mono fun n hn y hy => ?_⟩
  linarith [dist_triangle_right (G y) (F n y) (G z), hPQ hn hy.1, mem_ball.1 hy.2]

/-- Chord angles telescope along composable chords. -/
theorem sum_exponent_eq (H : AnalyticBorderedDiagram Z) {m : ℕ}
    (c : Fin (m + 1) → Fin (4 * k) × Fin (4 * k))
    (hc : ∀ j : Fin m, (c j.castSucc).2 = (c j.succ).1) :
    ∑ j, exponent H (c j) = (H.angle (c 0).1 - H.angle (c (Fin.last m)).2) / π := by
  induction m with
  | zero => simp [exponent]
  | succ m ih =>
    have hlast := hc (Fin.last m)
    rw [Fin.succ_last] at hlast
    rw [Fin.sum_univ_castSucc, ih (fun j => c j.castSucc) fun j => by
      have h := hc j.castSucc
      rwa [Fin.succ_castSucc] at h, exponent, Fin.castSucc_zero, hlast]
    ring

/-- A sheet carries boundedly many punctures. -/
theorem exists_card_bound (H : AnalyticBorderedDiagram Z) :
    ∃ M : ℕ, ∀ {X : Type} [TopologicalSpace X] {u : X → H.Surface} {σ : ℂ → X} {R θ : ℝ}
      {Q : Finset ℝ} {c : ℝ → Fin (4 * k) × Fin (4 * k)} {g : ℂ → ℂ},
      IsSheetLog H u σ R θ Q c g → Q.card ≤ M := by
  classical
  obtain ⟨δ, hδ, hδle⟩ : ∃ δ > (0 : ℝ), ∀ c : Fin (4 * k) × Fin (4 * k), c.1 < c.2 →
      δ ≤ exponent H c := by
    rcases (Finset.univ.filter fun c : Fin (4 * k) × Fin (4 * k) => c.1 < c.2).eq_empty_or_nonempty
      with he | hne
    · exact ⟨1, one_pos, fun c hc => absurd (Finset.mem_filter.2 ⟨Finset.mem_univ c, hc⟩)
        (by rw [he]; exact Finset.notMem_empty c)⟩
    · obtain ⟨c₀, hc₀, hmin⟩ := Finset.exists_min_image _ (exponent H) hne
      exact ⟨_, div_pos (sub_pos.2 (H.angle_spec.1 (Finset.mem_filter.1 hc₀).2)) Real.pi_pos,
        fun c hc => hmin c (Finset.mem_filter.2 ⟨Finset.mem_univ c, hc⟩)⟩
  refine ⟨⌈2 / δ⌉₊, fun {X} _ {u σ R θ Q c g} hlog => ?_⟩
  have h1 := Finset.card_nsmul_le_sum Q (fun q => exponent H (c q)) δ fun q hq =>
    hδle _ (hlog.2.2.2 q hq).2.1
  rw [nsmul_eq_mul] at h1
  have h2 : (Q.card : ℝ) < 2 / δ := (lt_div_iff₀ hδ).2 (h1.trans_lt hlog.sum_exponent_lt)
  exact_mod_cast (h2.le.trans (Nat.le_ceil _))

section OneCurve

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {J : H.StructureFamily} {x y : H.Generator}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {Pm Pp E : Set X} {u : X → H.Surface}
  {v : X → ℂ}

/-- **The sheets order the tuples.** -/
theorem exists_tuple_sheets (h : IsSimpleCurve H J x y ρs Pm Pp E u v)
    {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
    (hT : IsTautological H Pm Pp u v w) {t R : ℝ} (hR0 : 0 < R) (hR : R ≤ 1)
    (hfull : ∀ ζ ∈ ball (0 : ℂ) R ∩ {ζ : ℂ | 0 ≤ ζ.im},
      {q | q ∉ Pm ∪ Pp ∧ v q = eastPoint t ζ}.ncard = H.genus) :
    ∃ S : Fin H.genus → ℂ → X, (∀ i, IsSheet Pm Pp v t R (S i)) ∧
      (∀ ζ ∈ ball (0 : ℂ) R ∩ {ζ : ℂ | 0 ≤ ζ.im}, Function.Injective fun i => S i ζ) ∧
      (∀ ζ ∈ ball (0 : ℂ) R ∩ {ζ : ℂ | 0 ≤ ζ.im}, ∀ q, q ∉ Pm ∪ Pp → v q = eastPoint t ζ →
        ∃ i, S i ζ = q) ∧
      ∀ ζ ∈ ball (0 : ℂ) R ∩ {ζ : ℂ | 0 ≤ ζ.im},
        SymmetricProductSpace.mk (fun i => u (S i ζ)) = atPoint H w (eastPoint t ζ) := by
  classical
  obtain ⟨S, hS, hinj, hall⟩ := exists_sheets h.toIsCurveData hR0 hR hfull
  refine ⟨S, hS, hinj, hall, ?_⟩
  set D : Set ℂ := ball (0 : ℂ) R ∩ {ζ | 0 ≤ ζ.im}
  obtain ⟨B, hB, hfib⟩ := hT
  have hre : MapsTo (eastPoint t) D {z | z.re ∈ Icc (0 : ℝ) 1} := fun ζ hζ =>
    eastPoint_mem_strip t ((mem_ball_zero_iff.1 hζ.1).le.trans hR) hζ.2
  refine eqOn_halfDisc_of_finite (hB.preimage (f := fun ζ =>
    ((eastPoint t ζ).re, (eastPoint t ζ).im))
      fun a _ b _ e => eastPoint_injective t (Complex.ext (Prod.ext_iff.1 e).1
        (Prod.ext_iff.1 e).2))
    (SymmetricProductSpace.mk.continuous.comp_continuousOn (continuousOn_pi.2 fun i =>
      h.continuous.1.comp_continuousOn (hS i).continuousOn))
    ((continuousOn_atPoint w).comp (continuous_eastPoint t).continuousOn hre) fun ζ hζ hi hζB => ?_
  have hζD : ζ ∈ D := ⟨hζ, show (0 : ℝ) ≤ ζ.im from hi.le⟩
  obtain ⟨s, hs, hsw⟩ := hfib _ hζB ⟨by
      simp only [eastPoint_re]
      linarith [(le_abs_self ζ.im).trans (Complex.abs_im_le_norm ζ), mem_ball_zero_iff.1 hζ], by
      simp only [eastPoint_re]; linarith⟩
  have himg : s = Finset.univ.image fun i => S i ζ := by
    ext q
    simp only [hs, Complex.re_add_im, Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨fun ⟨h1, h2⟩ => hall ζ hζD q h1 h2, ?_⟩
    rintro ⟨i, rfl⟩
    exact (hS i).lifts ζ hζD
  refine SymmetricProductSpace.ext ?_
  rw [hsw, himg, Finset.image_val_of_injOn (hinj ζ hζD).injOn, Multiset.map_map,
    SymmetricProductSpace.points_mk, Fin.univ_val_map]
  rfl

end OneCurve

variable {X : ℕ → Type} [∀ n, TopologicalSpace (X n)]
  [∀ n, ChartedSpace (EuclideanHalfSpace 2) (X n)] {J : H.StructureFamily}
  {x y : ℕ → H.Generator} {ρs : ℕ → List (Finset (Fin (4 * k) × Fin (4 * k)))}
  {Pm Pp E : ∀ n, Set (X n)} {u : ∀ n, X n → H.Surface} {v : ∀ n, X n → ℂ}

/-- **Subsequences of sheets converge.** -/
theorem exists_subseq_sheets {M : ℕ}
    {w : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
    {W : ℝ × ℝ → SymmetricProductSpace H.Surface H.genus} {B : Set ℂ}
    (h : IsLimitMap H J M w W B)
    (hc : ∀ n, IsSimpleCurve H J (x n) (y n) (ρs n) (Pm n) (Pp n) (E n) (u n) (v n))
    (hT : ∀ n, IsTautological H (Pm n) (Pp n) (u n) (v n) (w n)) {t R : ℝ} (hR0 : 0 < R)
    (hR : R ≤ 1) (hfull : ∀ n, ∀ ζ ∈ ball (0 : ℂ) R ∩ {ζ : ℂ | 0 ≤ ζ.im},
      {q | q ∉ Pm n ∪ Pp n ∧ v n q = eastPoint t ζ}.ncard = H.genus) :
    ∃ (φ : ℕ → ℕ) (S : ∀ n, Fin H.genus → ℂ → X (φ n)) (T : ℂ → Fin H.genus → H.Surface),
      StrictMono φ ∧ (∀ n i, IsSheet (Pm (φ n)) (Pp (φ n)) (v (φ n)) t R (S n i)) ∧
      ContinuousOn T (ball (0 : ℂ) R ∩ {ζ | 0 ≤ ζ.im}) ∧
      (∀ ζ ∈ ball (0 : ℂ) R ∩ {ζ : ℂ | 0 ≤ ζ.im},
        SymmetricProductSpace.mk (T ζ) = W ((eastPoint t ζ).re, (eastPoint t ζ).im)) ∧
      ∀ ζ ∈ ball (0 : ℂ) R ∩ {ζ : ℂ | 0 ≤ ζ.im}, Tendsto
        (fun a : ℕ × ℂ => fun i => u (φ a.1) (S a.1 i a.2))
        (atTop ×ˢ 𝓝[ball (0 : ℂ) R ∩ {ζ | 0 ≤ ζ.im}] ζ) (𝓝 (T ζ)) := by
  classical
  set D : Set ℂ := ball (0 : ℂ) R ∩ {ζ | 0 ≤ ζ.im}
  choose S hS hinj hall hmk using fun n => exists_tuple_sheets (hc n) (hT n) hR0 hR (hfull n)
  obtain ⟨N, e, -, hemb, -⟩ :=
    exists_embedding_euclidean_of_compact (I := 𝓘(ℝ, ℂ)) (M := H.Surface)
  let : MetricSpace H.Surface := (hemb.isEmbedding).comapMetricSpace e
  have hDc : Convex ℝ D := (convex_ball _ _).inter (convex_halfSpace_im_ge 0)
  have : LocallyPathConnectedSpace D := hDc.locallyPathConnectedSpace
  have hre : ∀ ζ ∈ D, (eastPoint t ζ).re ∈ Icc (0 : ℝ) 1 := fun ζ hζ =>
    eastPoint_mem_strip t ((mem_ball_zero_iff.1 hζ.1).le.trans hR) hζ.2
  have hlim : ∀ ζ : D, Tendsto
      (fun a : ℕ × D => SymmetricProductSpace.mk fun i => u a.1 (S a.1 i a.2)) (atTop ×ˢ 𝓝 ζ)
      (𝓝 (W ((eastPoint t ζ).re, (eastPoint t ζ).im))) := fun ζ => by
    have h1 : Tendsto (fun a : ℕ × D => (a.1, eastPoint t a.2)) (atTop ×ˢ 𝓝 ζ)
        (atTop ×ˢ 𝓝[{z | z.re ∈ Icc (0 : ℝ) 1}] (eastPoint t ζ)) :=
      tendsto_fst.prodMk ((tendsto_nhdsWithin_iff.2 ⟨((continuous_eastPoint t).comp
        continuous_subtype_val).tendsto ζ, Eventually.of_forall fun a : D => hre a a.2⟩).comp
          tendsto_snd)
    exact ((h.tendsto_atPoint (hre ζ ζ.2)).comp h1).congr fun a => (hmk a.1 a.2 a.2.2).symm
  obtain ⟨φ, T₀, hφ, hT₀, hmk₀, hlim₀⟩ := SymmetricProductSpace.exists_subseq_tendsto_ordering
    (T := fun n (ζ : D) i => u n (S n i ζ)) (fun n => continuous_pi fun i =>
      (hc n).continuous.1.comp (hS n i).continuousOn.domRestrict) hlim
  have : Nonempty D := ⟨⟨0, mem_ball_self hR0, le_refl (0 : ℝ)⟩⟩
  refine ⟨φ, fun n => S (φ n), fun ζ => T₀ (if hζ : ζ ∈ D then ⟨ζ, hζ⟩ else Classical.arbitrary D),
    hφ, fun n i => hS _ i, ?_, fun ζ hζ => by simp only [dif_pos hζ]; exact hmk₀ ⟨ζ, hζ⟩, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    exact hT₀.congr fun ζ => by simp only [Set.domRestrict_apply, dif_pos ζ.2, Subtype.coe_eta]
  · intro ζ hζ
    rw [← map_nhds_subtype_val ⟨ζ, hζ⟩, ← Filter.map_id (f := (atTop : Filter ℕ)),
      Filter.prod_map_map_eq, tendsto_map'_iff]
    simp only [dif_pos hζ]
    exact hlim₀ ⟨ζ, hζ⟩

/-- **The levels merged on a sheet.**  Sheets that converge to a map meeting the puncture at the
centre only, with their punctures running to the centre, have along a subsequence a constant
positive number of punctures with constant composable chords, and the limit has the normal form
of the composed chord. -/
theorem exists_limit_log
    (hc : ∀ n, IsSimpleCurve H J (x n) (y n) (ρs n) (Pm n) (Pp n) (E n) (u n) (v n)) {t R : ℝ}
    (hR0 : 0 < R) (hR : R ≤ 1) {σ : ∀ n, ℂ → X n}
    (hσ : ∀ n, IsSheet (Pm n) (Pp n) (v n) t R (σ n)) {U : ℂ → H.Surface}
    (hU : ContinuousOn U (ball (0 : ℂ) R ∩ {ζ | 0 ≤ ζ.im})) (hU0 : U 0 = H.puncture)
    (hne : ∀ ζ ∈ ball (0 : ℂ) R ∩ {ζ : ℂ | 0 ≤ ζ.im}, ζ ≠ 0 → U ζ ≠ H.puncture)
    (hlim : ∀ ζ ∈ ball (0 : ℂ) R ∩ {ζ : ℂ | 0 ≤ ζ.im}, Tendsto
      (fun a : ℕ × ℂ => u a.1 (σ a.1 a.2))
      (atTop ×ˢ 𝓝[ball (0 : ℂ) R ∩ {ζ | 0 ≤ ζ.im}] ζ) (𝓝 (U ζ)))
    (hE : ∀ ε > 0, ∀ᶠ n in atTop, ∀ s : ℝ, |s| < R → σ n s ∈ E n → |s| < ε)
    {V : Set H.Surface} (hV : V ∈ 𝓝 H.puncture)
    (hJ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ a ∈ V, ∀ w : ℂ, (J s a w : ℂ) = Complex.I * w) :
    ∃ (r : ℝ) (ψ : ℕ → ℕ) (m : ℕ) (c : Fin (m + 1) → Fin (4 * k) × Fin (4 * k))
      (q : ℕ → Fin (m + 1) → ℝ) (g₀ : ℂ → ℂ), 0 < r ∧ r ≤ R ∧ StrictMono ψ ∧
      (∀ n, StrictMono (q n) ∧ (∀ j, |q n j| < r ∧
        H.HasChord (u (ψ n)) (σ (ψ n) (q n j)) (c j)) ∧
        ∀ s : ℝ, |s| < r → (σ (ψ n) s ∈ E (ψ n) ↔ ∃ j, q n j = s)) ∧
      (∀ j : Fin m, (c j.castSucc).2 = (c j.succ).1) ∧
      (∀ j, Tendsto (fun n => q n j) atTop (𝓝 0)) ∧
      DifferentiableOn ℂ g₀ (ball 0 r) ∧ (∀ ζ ∈ ball (0 : ℂ) r, g₀ (conj ζ) = conj (g₀ ζ)) ∧
      ∀ ζ ∈ ball (0 : ℂ) r ∩ {ζ : ℂ | 0 ≤ ζ.im}, U ζ ∈ H.endChart.source ∧ (ζ ≠ 0 →
        H.endChart (U ζ) = Complex.exp ((H.angle (c (Fin.last m)).2 : ℂ) * Complex.I +
          (((H.angle (c 0).1 - H.angle (c (Fin.last m)).2) / π : ℝ) : ℂ) * upperLog ζ + g₀ ζ)) := by
  classical
  set D : Set ℂ := ball (0 : ℂ) R ∩ {ζ | 0 ≤ ζ.im} with hD
  obtain ⟨hsrc, hctr, -, -, -⟩ := H.endChart_spec
  obtain ⟨V₀, hV₀V, hV₀o, hpV₀⟩ := _root_.mem_nhds_iff.1 hV
  set O := V₀ ∩ H.endChart.source
  have hO : IsOpen O := hV₀o.inter H.endChart.open_source
  have h0D : (0 : ℂ) ∈ D := ⟨mem_ball_self hR0, le_refl (0 : ℝ)⟩
  -- a radius on which the sheets lie in the chart
  obtain ⟨P, hP, Q, hQ, hPQ⟩ := eventually_prod_iff.1
    ((hlim 0 h0D).eventually (hO.mem_nhds (show U 0 ∈ O by rw [hU0]; exact ⟨hpV₀, hsrc⟩)))
  obtain ⟨δ, hδ, hδQ⟩ := Metric.mem_nhdsWithin_iff.1
    (inter_mem hQ ((hU 0 h0D).preimage_mem_nhdsWithin
      (hO.mem_nhds (show U 0 ∈ O by rw [hU0]; exact ⟨hpV₀, hsrc⟩))))
  set R₁ := min δ R
  have hR₁ : 0 < R₁ := lt_min hδ hR0
  set r := R₁ / 2 with hr_def
  have hr : 0 < r := half_pos hR₁
  have hrR₁ : r < R₁ := half_lt_self hR₁
  have hin : ∀ ζ ∈ ball (0 : ℂ) R₁ ∩ {ζ : ℂ | 0 ≤ ζ.im}, ζ ∈ D ∧ Q ζ ∧ U ζ ∈ O := fun ζ hζ =>
    have hζD : ζ ∈ D := ⟨ball_subset_ball (min_le_right _ _) hζ.1, hζ.2⟩
    ⟨hζD, hδQ ⟨ball_subset_ball (min_le_left _ _) hζ.1, hζD⟩⟩
  -- there are chords
  have hne4 : Nonempty (Fin (4 * k) × Fin (4 * k)) := by
    obtain ⟨n, hn⟩ := hP.exists
    have hζ : (0 : ℂ) ∈ ball (0 : ℂ) R₁ ∩ {ζ : ℂ | 0 ≤ ζ.im} :=
      ⟨mem_ball_self hR₁, le_refl (0 : ℝ)⟩
    have hmem := hPQ hn (hin 0 hζ).2.1
    by_cases hq : σ n 0 ∈ E n
    · obtain ⟨τ, lab, -, -, hlab⟩ := (hc n).chords
      exact ⟨(lab ⟨_, hq⟩).2⟩
    · obtain ⟨p, -⟩ := EastInfinity.exists_angle_of_mem_curves hmem.2
        (fun e => hq (((hc n).eq_puncture_iff _).1 e))
        (((hc n).boundary _ ⟨((hσ n).mem_boundary_iff (hc n).toIsCurveData hR h0D).2 rfl,
          fun h' => h'.elim ((hσ n).lifts 0 h0D).1 hq⟩).imp And.right And.right)
      exact ⟨(p, p)⟩
  -- the exact forms
  have hex : ∀ n, ∃ c : ℝ → Fin (4 * k) × Fin (4 * k),
      ∀ s : ℝ, σ n s ∈ E n → H.HasChord (u n) (σ n s) (c s) := fun n => by
    obtain ⟨τ, lab, -, -, hlab⟩ := (hc n).chords
    refine ⟨fun s => if hs : σ n s ∈ E n then (lab ⟨_, hs⟩).2 else Classical.arbitrary _,
      fun s hs => ?_⟩
    simp only [dif_pos hs]
    exact (hlab ⟨_, hs⟩).2
  choose cn hcn using hex
  have hlog : ∀ᶠ n in atTop, ∃ (Qn : Finset ℝ) (θ : ℝ) (g : ℂ → ℂ),
      (∀ s : ℝ, s ∈ Qn ↔ |s| < R₁ ∧ σ n s ∈ E n) ∧
        IsSheetLog H (u n) (σ n) R₁ θ Qn (cn n) g := hP.mono fun n hn =>
    ((hσ n).mono (min_le_right δ R)).exists_log (hc n).toIsCurveData ((min_le_right _ _).trans hR)
      (V := V₀) (fun s hs a ha => hJ s hs a (hV₀V ha))
      (fun ζ hζ => hPQ hn (hin ζ hζ).2.1) fun s _ hs => hcn n s hs
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 hlog
  choose! Qn θ g hQn hform using fun n (hn : n₀ ≤ n) => hn₀ n hn
  -- constant number of punctures and constant chords along a subsequence
  obtain ⟨M, hM⟩ := exists_card_bound H
  obtain ⟨⟨m, c⟩, hmc⟩ : ∃ a : Σ m : Fin (M + 1), Fin m → Fin (4 * k) × Fin (4 * k),
      ∃ᶠ n in atTop, n₀ ≤ n ∧ ∃ h : (Qn n).card = a.1, ∀ j,
        cn n ((Qn n).orderEmbOfFin h j) = a.2 j := by
    by_contra hno
    simp only [not_exists, not_frequently] at hno
    obtain ⟨n, hn, hall⟩ := ((eventually_ge_atTop n₀).and (eventually_all.2 hno)).exists
    exact hall ⟨⟨(Qn n).card, Nat.lt_succ_of_le (hM (hform n hn))⟩,
      fun j => cn n ((Qn n).orderEmbOfFin rfl j)⟩ ⟨hn, rfl, fun j => rfl⟩
  obtain ⟨ψ₀, hψ₀, hψ₀p⟩ := extraction_of_frequently_atTop hmc
  dsimp only at hψ₀p
  obtain ⟨m, hm⟩ := m
  change Fin m → _ at c
  -- the punctures run to the centre, inside `r`
  obtain ⟨n₁, hn₁⟩ := eventually_atTop.1 (hE r hr)
  set ψ := fun n => ψ₀ (n + n₁)
  have hψ : StrictMono ψ := fun a b hab => hψ₀ (Nat.add_lt_add_right hab _)
  have hψn₁ : ∀ n, n₁ ≤ ψ n := fun n =>
    (Nat.le_add_left _ _).trans (hψ₀.id_le (n + n₁))
  have hsub : ∀ n, n₀ ≤ ψ n := fun n => (hψ₀p (n + n₁)).1
  choose hcard hlabel using fun n => (hψ₀p (n + n₁)).2
  set q : ℕ → Fin m → ℝ := fun n j => (Qn (ψ n)).orderEmbOfFin (hcard n) j
  have hqmem : ∀ n j, q n j ∈ Qn (ψ n) := fun n j => Finset.orderEmbOfFin_mem _ _ _
  have hqE : ∀ n j, |q n j| < R₁ ∧ σ (ψ n) (q n j) ∈ E (ψ n) := fun n j =>
    (hQn _ (hsub n) _).1 (hqmem n j)
  have hqlim : ∀ j, Tendsto (fun n => q n j) atTop (𝓝 0) := fun j =>
    Metric.tendsto_nhds.2 fun ε hε => by
      filter_upwards [hψ.tendsto_atTop.eventually (hE ε hε)] with n hn
      rw [Real.dist_0_eq_abs]
      exact hn _ ((hqE n j).1.trans_le (min_le_right _ _)) (hqE n j).2
  have hcomp : ∀ n, ∀ s ∈ Qn (ψ n), ∃ j, q n j = s := fun n s hs => by
    have := Finset.range_orderEmbOfFin (Qn (ψ n)) (hcard n)
    exact this.symm.subset hs
  have hformq : ∀ n, ∀ ζ ∈ ball (0 : ℂ) R₁ ∩ {ζ : ℂ | 0 ≤ ζ.im}, (∀ j, ζ ≠ q n j) →
      H.endChart (u (ψ n) (σ (ψ n) ζ)) = Complex.exp ((θ (ψ n) : ℂ) * Complex.I +
        (∑ j, (exponent H (c j) : ℂ) * upperLog (ζ - q n j)) + g (ψ n) ζ) := by
    intro n ζ hζ hne'
    rw [(hform _ (hsub n)).2.2.1 ζ hζ fun s hs => by
      obtain ⟨j, rfl⟩ := hcomp n s hs
      exact hne' j]
    conv_lhs => rw [← Finset.map_orderEmbOfFin_univ (Qn (ψ n)) (hcard n), Finset.sum_map]
    simp only [RelEmbedding.coe_toEmbedding, q,
      show ∀ j, cn (ψ n) ((Qn (ψ n)).orderEmbOfFin (hcard n) j) = c j from hlabel n]
  have hconvU : ∀ ζ ∈ ball (0 : ℂ) R₁ ∩ {ζ : ℂ | 0 ≤ ζ.im}, Tendsto
      (fun a : ℕ × ℂ => H.endChart (u (ψ a.1) (σ (ψ a.1) a.2)))
      (atTop ×ˢ 𝓝[ball (0 : ℂ) R₁ ∩ {ζ | 0 ≤ ζ.im}] ζ) (𝓝 (H.endChart (U ζ))) := fun ζ hζ =>
    (H.endChart.continuousAt (hin ζ hζ).2.2.2).tendsto.comp ((hlim ζ (hin ζ hζ).1).comp
      ((hψ.tendsto_atTop.comp tendsto_fst).prodMk ((tendsto_id.mono_left
        (nhdsWithin_mono _ fun a ha => (hin a ha).1)).comp tendsto_snd)))
  -- the convergence on the semicircle
  set S : Set ℂ := sphere (0 : ℂ) r ∩ {z | 0 ≤ z.im}
  have hSsub : S ⊆ ball (0 : ℂ) R₁ ∩ {ζ | 0 ≤ ζ.im} := fun z hz =>
    ⟨by rw [mem_ball_zero_iff, mem_sphere_zero_iff_norm.1 hz.1]; exact hrR₁, hz.2⟩
  have hSne : ∀ z ∈ S, H.endChart (U z) ≠ 0 := fun z hz e => by
    obtain ⟨hzD, -, hzO⟩ := hin z (hSsub hz)
    refine hne z hzD (norm_pos_iff.1 ?_) (H.endChart.injOn hzO.2 hsrc (e.trans hctr.symm))
    rw [mem_sphere_zero_iff_norm.1 hz.1]
    exact hr
  have hUc : ContinuousOn (fun z => H.endChart (U z)) (ball (0 : ℂ) R₁ ∩ {ζ | 0 ≤ ζ.im}) :=
    H.endChart.continuousOn.comp (hU.mono fun z hz => (hin z hz).1) fun z hz => (hin z hz).2.2.2
  have hunif := tendstoUniformlyOn_of_joint (isCompact_isPreconnected_semicircle hr.le).1
    (hUc.mono hSsub) (F := fun n z => H.endChart (u (ψ n) (σ (ψ n) z)))
    fun z hz => (hconvU z (hSsub hz)).mono_left (prod_mono le_rfl (nhdsWithin_mono _ hSsub))
  obtain ⟨θ₀, g₀, kn, hθ, hg₀c, hg₀d, hg₀s, hgunif, -⟩ := exists_limit_form
    (κ := fun j => exponent H (c j)) (q := q) (θ := fun n => θ (ψ n)) (g := fun n => g (ψ n))
    hr hrR₁ hqlim (Eventually.of_forall fun n => ⟨(hform _ (hsub n)).1, (hform _ (hsub n)).2.1⟩)
    (hUc.mono hSsub) hSne (hunif.congr (by
      have hev : ∀ᶠ n in atTop, ∀ j, |q n j| < r := eventually_all.2 fun j => by
        filter_upwards [Metric.tendsto_nhds.1 (hqlim j) r hr] with n hn
        simpa using hn
      filter_upwards [hev] with n hn z hz
      exact hformq n z (hSsub hz) fun j e => by
        have := mem_sphere_zero_iff_norm.1 hz.1
        rw [e, Complex.norm_real, Real.norm_eq_abs] at this
        linarith [hn j]))
  have hexpθ : Tendsto (fun n => Complex.exp ((θ (ψ n) : ℂ) * Complex.I)) atTop
      (𝓝 (Complex.exp ((θ₀ : ℂ) * Complex.I))) := by
    refine (((Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)).tendsto
      θ₀).comp hθ).congr fun n => ?_
    show Complex.exp (((θ (ψ n) - kn n * (2 * π) : ℝ) : ℂ) * Complex.I) = _
    refine Complex.exp_eq_exp_iff_exists_int.2 ⟨-kn n, ?_⟩
    push_cast
    ring
  -- there is a puncture
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := by
    refine Nat.exists_eq_succ_of_ne_zero fun hm0 => ?_
    subst hm0
    have h0 : (0 : ℂ) ∈ ball (0 : ℂ) R₁ ∩ {ζ : ℂ | 0 ≤ ζ.im} :=
      ⟨mem_ball_self hR₁, le_refl (0 : ℝ)⟩
    have h1 := ((hconvU 0 h0).comp (tendsto_id.prodMk (tendsto_nhdsWithin_iff.2
      ⟨tendsto_const_nhds (x := (0 : ℂ)) (f := (atTop : Filter ℕ)), .of_forall fun _ => h0⟩)))
    rw [hU0, hctr] at h1
    have h2 : Tendsto (fun n => Complex.exp ((θ (ψ n) : ℂ) * Complex.I) *
        Complex.exp (g (ψ n) 0)) atTop
        (𝓝 (Complex.exp ((θ₀ : ℂ) * Complex.I) * Complex.exp (g₀ 0))) :=
      hexpθ.mul ((Complex.continuous_exp.tendsto _).comp
        (hgunif.tendsto_at (mem_closedBall_self hr.le)))
    refine mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)
      (tendsto_nhds_unique h2 (h1.congr fun n => ?_))
    simp only [Function.comp_apply, id_eq]
    rw [hformq n 0 h0 fun j => j.elim0]
    simp [Complex.exp_add]
  have hlink : ∀ j : Fin m, (c j.castSucc).2 = (c j.succ).1 := fun j => by
    have hlt : q 0 j.castSucc < q 0 j.succ :=
      ((Qn (ψ 0)).orderEmbOfFin (hcard 0)).strictMono j.castSucc_lt_succ
    have h1 := (hform _ (hsub 0)).composable (hqmem 0 _) (hqmem 0 _) hlt fun s hs hlt' => by
      obtain ⟨j', rfl⟩ := hcomp 0 s hs
      exact ((Qn (ψ 0)).orderEmbOfFin (hcard 0)).monotone
        (Fin.castSucc_lt_iff_succ_le.1
          (((Qn (ψ 0)).orderEmbOfFin (hcard 0)).lt_iff_lt.1 hlt'))
    rw [← hlabel 0 j.castSucc, ← hlabel 0 j.succ]
    exact h1
  have hargs : ∀ n, Complex.exp ((θ (ψ n) : ℂ) * Complex.I) =
      Complex.exp ((H.angle (c (Fin.last m)).2 : ℂ) * Complex.I) := fun n => by
    have h1 := ((hform _ (hsub n)).2.2.2 _ (hqmem n (Fin.last m))).2.2
    have hempty : (Qn (ψ n)).filter (q n (Fin.last m) < ·) = ∅ :=
      Finset.filter_eq_empty_iff.2 fun s hs hlt => by
        obtain ⟨j, rfl⟩ := hcomp n s hs
        exact absurd (((Qn (ψ n)).orderEmbOfFin (hcard n)).monotone (Fin.le_last j)) (not_le.2 hlt)
    rw [hempty, Finset.sum_empty, mul_zero, add_zero] at h1
    rw [← h1]
    exact congrArg (fun a => Complex.exp ((H.angle (Prod.snd a) : ℂ) * Complex.I)) (hlabel n _)
  refine ⟨r, ψ, m, c, q, g₀, hr, (hrR₁.le.trans (min_le_right _ _)), hψ, fun n => ⟨
      ((Qn (ψ n)).orderEmbOfFin (hcard n)).strictMono,
      fun j => ⟨hn₁ _ (hψn₁ n) _ ((hqE n j).1.trans_le (min_le_right _ _)) (hqE n j).2,
        hlabel n j ▸ hcn _ _ (hqE n j).2⟩,
      fun s hs => ⟨fun he => hcomp n s ((hQn _ (hsub n) s).2 ⟨hs.trans hrR₁, he⟩), ?_⟩⟩,
    hlink, hqlim, hg₀d,
    fun ζ hζ => hg₀s ζ (ball_subset_closedBall hζ), fun ζ hζ => ?_⟩
  · rintro ⟨j, rfl⟩
    exact (hqE n j).2
  have hζ₁ : ζ ∈ ball (0 : ℂ) R₁ ∩ {ζ : ℂ | 0 ≤ ζ.im} :=
    ⟨ball_subset_ball hrR₁.le hζ.1, hζ.2⟩
  refine ⟨(hin ζ hζ₁).2.2.2, fun hζ0 => ?_⟩
  have h1 := ((hconvU ζ hζ₁).comp (tendsto_id.prodMk (tendsto_nhdsWithin_iff.2
    ⟨tendsto_const_nhds (x := ζ) (f := (atTop : Filter ℕ)), .of_forall fun _ => hζ₁⟩)))
  have hsum : Tendsto (fun n => ∑ j, (exponent H (c j) : ℂ) * upperLog (ζ - q n j)) atTop
      (𝓝 (∑ j, (exponent H (c j) : ℂ) * upperLog ζ)) := by
    refine tendsto_finsetSum _ fun j _ => Tendsto.const_mul _ ?_
    have hq0 : Tendsto (fun n => ζ - (q n j : ℂ)) atTop (𝓝 ζ) := by
      simpa using ((Complex.continuous_ofReal.tendsto 0).comp (hqlim j)).const_sub ζ
    exact (differentiableAt_upperLog hζ.2 hζ0).continuousAt.tendsto.comp hq0
  have h2 : Tendsto (fun n => Complex.exp ((θ (ψ n) : ℂ) * Complex.I) *
      (Complex.exp (∑ j, (exponent H (c j) : ℂ) * upperLog (ζ - q n j)) *
        Complex.exp (g (ψ n) ζ))) atTop
      (𝓝 (Complex.exp ((H.angle (c (Fin.last m)).2 : ℂ) * Complex.I) *
        (Complex.exp (∑ j, (exponent H (c j) : ℂ) * upperLog ζ) * Complex.exp (g₀ ζ)))) := by
    refine Tendsto.mul ?_ (((Complex.continuous_exp.tendsto _).comp hsum).mul
      ((Complex.continuous_exp.tendsto _).comp (hgunif.tendsto_at (ball_subset_closedBall hζ.1))))
    exact tendsto_const_nhds.congr fun n => (hargs n).symm
  have hev : ∀ᶠ n in atTop, ∀ j, ζ ≠ (q n j : ℂ) := eventually_all.2 fun j =>
    (((Complex.continuous_ofReal.tendsto 0).comp (hqlim j)).eventually
      (eventually_ne_nhds (by simpa using hζ0.symm))).mono fun n hn => hn.symm
  rw [tendsto_nhds_unique h1 (h2.congr' (hev.mono fun n hn => ?_)),
    ← sum_exponent_eq H c hlink, Complex.exp_add, Complex.exp_add]
  · push_cast
    rw [Finset.sum_mul]
    ring
  · simp only [Function.comp_apply, id_eq]
    rw [hformq n ζ hζ₁ hn, Complex.exp_add, Complex.exp_add, mul_assoc]

end BorderedFloer.Strips.East
