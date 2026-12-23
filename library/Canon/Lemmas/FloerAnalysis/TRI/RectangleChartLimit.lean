/-
Limits of rectangles read in one chart, with points of concentration.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Bubble.Deficit
import Canon.Lemmas.FloerAnalysis.MINUS.Triangle.PartLimit
import Canon.Lemmas.FloerAnalysis.TRI.RectangleBoundedCharts
import Canon.Lemmas.FloerAnalysis.TRI.RectangleMeets
import Canon.Lemmas.FloerAnalysis.TRI.VertexLimit

/-!
# Limits of rectangles in one chart

For converging heights, solutions in a chart of rectangles with bounded Dirichlet integral have, at
a distance from the boundary of the chart, a subsequence with points of concentration and a limit
that solves the equation of the limit height and converges at the ends of the strip in the chart.
The chart at a middle vertex covers a punctured neighbourhood of the vertex, and rectangles
composed with its automorphism of the disc are tamed as rectangles are.

## Main results

* `FloerAnalysis.MultiAnalyticData.exists_subseq_chart_limit`: the limit.
* `FloerAnalysis.exists_forall_mem_vertexRegion`: the neighbourhood.
* `FloerAnalysis.MultiAnalyticData.exists_taming_rectangle_moved`: the constant.
-/

open Bundle Complex Set Filter Metric MeasureTheory HeegaardFloer
open scoped Manifold ContDiff Topology Real ENNReal

noncomputable section

namespace FloerAnalysis

/-- The chart at a middle vertex covers a neighbourhood of the vertex but the vertex. -/
theorem eventually_mem_vertexRegion (c δ τ : ℝ) :
    ∀ᶠ y in 𝓝[≠] heightPoint c, y ∈ vertexBack c δ ⁻¹' chartRegion (endDomain τ) := by
  set b : closedBall (0 : ℂ) 1 := endVertex (1 : Circle) (-1) (Or.inr rfl) with hb
  have hbc : (b : ℂ) = -I := by simp [hb, endVertex]
  have hM : vertexMove c δ b = heightPoint c := vertexMove_bottom c δ hbc
  have hT : Tendsto (vertexBack c δ) (𝓝[≠] heightPoint c) (𝓝[≠] b) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin.mono fun y hy h => hy ?_⟩
    · have := ((vertexBack c δ).continuous.tendsto (heightPoint c)).mono_left
        (nhdsWithin_le_nhds (s := {heightPoint c}ᶜ))
      rwa [← hM, vertexBack_vertexMove, hM] at this
    · rw [mem_singleton_iff] at h
      rw [mem_singleton_iff, ← hM, ← h, vertexMove_vertexBack]
  have hI : ∀ᶠ z : closedBall (0 : ℂ) 1 in 𝓝[≠] b, (z : ℂ) ≠ I :=
    nhdsWithin_le_nhds (continuous_subtype_val.continuousAt.eventually_ne
      (by rw [hbc]; intro h; have := congrArg Complex.im h; norm_num at this))
  filter_upwards [hT.eventually (((tendsto_stripTime_endVertex (1 : Circle)
    (Or.inr rfl : (-1 : ℝ) = 1 ∨ (-1 : ℝ) = -1)).eventually_gt_atTop τ).and
      (hI.and eventually_mem_nhdsWithin))] with y ⟨ht, hyI, hyb⟩
  refine ⟨?_, ?_⟩
  · simp only [mem_insert_iff, mem_singleton_iff, not_or]
    exact ⟨fun h => hyb (Subtype.ext (h.trans hbc.symm)), hyI⟩
  · show (stripInv (vertexBack c δ y : ℂ)).im < -τ
    simp only [Circle.coe_one, inv_one, one_mul] at ht
    linarith

/-- Near the puncture, read in the strip, the points other than the vertex are in the chart. -/
theorem exists_forall_mem_vertexRegion (c δ τ : ℝ) :
    ∃ r > 0, ∀ y : closedBall (0 : ℂ) 1, (y : ℂ) ∉ ({-I, I} : Set ℂ) → y ≠ heightPoint c →
      dist ((stripInv y).re, (stripInv y).im) ((0, c) : ℝ × ℝ) ≤ r →
      y ∈ vertexBack c δ ⁻¹' chartRegion (endDomain τ) := by
  obtain ⟨U, hU, hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1
    (eventually_mem_vertexRegion c δ τ)
  obtain ⟨t, ht, htU⟩ := (mem_nhds_subtype _ _ _).1 hU
  have hc : ContinuousAt (fun p : ℝ × ℝ => discChart 1 (p.1 + p.2 * I)) ((0, c) : ℝ × ℝ) :=
    (contDiffAt_discChart_coord (p := ((0, c) : ℝ × ℝ)) (by simp)).continuousAt
  obtain ⟨r, hr, hrt⟩ := nhds_basis_closedBall.mem_iff.1 (hc.preimage_mem_nhds (t := t)
    (by simpa [discChart, heightPoint] using ht))
  refine ⟨r, hr, fun y hy hne hd => hsub ⟨htU ?_, hne⟩⟩
  have h := hrt (mem_closedBall.2 hd)
  have e := (mem_of_mem_chartRegion (z := y) (D := univ) ⟨hy, mem_univ _⟩).2
  simp only [mem_preimage, discChart, one_mul] at h
  rwa [e] at h

/-- The chart at a middle vertex contains no vertex. -/
theorem notMem_range_of_mem_vertexRegion {c δ τ h : ℝ} (hh : 0 < h) (hc : c = 0 ∨ c = h)
    (hτ : |δ| + 2 / (1 - Real.exp (-(π * h))) ≤ Real.exp (π * τ)) {y : closedBall (0 : ℂ) 1}
    (hy : y ∈ vertexBack c δ ⁻¹' chartRegion (endDomain τ)) : y ∉ range (rectangleVertex h) := by
  obtain ⟨hp, he⟩ := mem_of_mem_chartRegion hy
  rw [← coe_mem_rectangleCorners, ← vertexMove_vertexBack c δ y,
    vertexMove_stripMap c δ (re_coord_mem hp.2) he.symm]
  exact vertexChart_notMem_rectangleCorners hh hc hτ (re_coord_mem hp.2)
    (by simpa using (show ((stripInv (vertexBack c δ y : ℂ)).im) < -τ from hp.1))

namespace MultiAnalyticData

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D)
  {P : Fin 4 → ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}
  {δ : ℝ → ℝ} {J : ℝ × ℂ → ∀ x : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}
  (hJ : IsRectangleFamily Δ.nearDiagonal Δ.metric P δ J)

include hJ in
/-- **The limit in one chart.**  Solutions on a chart `Dm` for converging heights have on an open
part `E` at the distance `ε` from its boundary a subsequence with a limit with points of
concentration, which converges at the ends of the strip in `E`. -/
theorem exists_subseq_chart_limit {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] {T₀ T₁ : Set (SymmetricProductSpace D.Surface D.d)}
    {e : SymmetricProductSpace D.Surface D.d → W}
    (he : IsStripTarget (E := Fin D.d → ℂ) T₀ T₁ e) {a b : ℝ} {Dm : Set (ℝ × ℝ)}
    (κ : ℝ → ℂ → ℂ)
    (hloc : ∀ h' : ℕ → ℝ, (∀ n, h' n ∈ Icc a b) →
      IsLocalStructureFamily T₀ T₁ Dm fun n p => J (h' n, κ (h' n) (p.1 + p.2 * I)))
    (hκ : ∀ x ∈ Icc a b, ∀ p ∈ Dm ∩ Icc (0 : ℝ) 1 ×ˢ univ,
      (x, κ x (p.1 + p.2 * I)) ∈ rectangleDomain)
    {h₀ : ℝ} (hh₀ : h₀ ∈ Icc a b)
    (hκc : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
      ContinuousWithinAt (fun x => κ x (p.1 + p.2 * I)) (Icc a b) h₀)
    {h : ℕ → ℝ} (hh : Tendsto h atTop (𝓝 h₀)) (hhI : ∀ n, h n ∈ Icc a b)
    {v : ℕ → ℝ × ℝ → SymmetricProductSpace D.Surface D.d}
    (hv : ∀ n, IsStripSolution T₀ T₁ (fun p => J (h n, κ (h n) (p.1 + p.2 * I))) Dm (v n))
    {E : Set (ℝ × ℝ)} (hE : IsOpen E) {ε : ℝ} (hε : 0 < ε)
    (hEm : ∀ p ∈ E ∩ Icc (0 : ℝ) 1 ×ˢ univ, closedBall p ε ⊆ Dm) {t₀ : ℝ}
    (ht₀ : ((1 / 2 : ℝ), t₀) ∈ E) {A : ℝ}
    (hA : ∀ n, dirichletIntegral (e ∘ v n) univ ≤ ENNReal.ofReal A) :
    ∃ (χ : ℕ → ℕ) (q : ℝ) (B : Set (ℝ × ℝ))
      (w : ℝ × ℝ → SymmetricProductSpace D.Surface D.d), StrictMono χ ∧ 0 < q ∧
      IsStripSolution T₀ T₁ (fun p => J (h₀, κ h₀ (p.1 + p.2 * I))) E w ∧
      IsPartLimit (fun n => e ∘ v (χ n)) E q B (e ∘ w) ∧
      ∀ σ R : ℝ, σ = 1 ∨ σ = -1 →
        (∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), R ≤ σ * z.2 → closedBall z 1 ⊆ E) →
        ∃ p ∈ T₀ ∩ T₁, ∀ ε' > 0, ∃ R', ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ halfLine σ R',
          dist (e (w z)) (e p) < ε' := by
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  set S : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ univ with hS
  -- one family with the limit height first
  set h' : ℕ → ℝ := fun n => n.casesOn h₀ h with hh'
  have hh'I : ∀ n, h' n ∈ Icc a b := fun n => by
    cases n
    · exact hh₀
    · exact hhI _
  obtain ⟨F, hF, hFeq⟩ := hloc h' hh'I ε hε
  have hFE : ∀ i, ∀ p ∈ E ∩ S, F i p = J (h' i, κ (h' i) (p.1 + p.2 * I)) := fun i p hp =>
    hFeq i p hp.2 (hEm p hp)
  have hsub : E ∩ S ⊆ Dm ∩ S := fun p hp =>
    ⟨hEm p hp (mem_closedBall_self hε.le), hp.2⟩
  have hIoo : E ∩ Ioo (0 : ℝ) 1 ×ˢ univ ⊆ E ∩ S :=
    inter_subset_inter_right _ (prod_mono Ioo_subset_Icc_self subset_rfl)
  have hlim : ∀ (x : SymmetricProductSpace D.Surface D.d), ∀ z ∈ E ∩ S,
      ∀ y ∈ (chartAt (Fin D.d → ℂ) x).target,
      Tendsto (fun p : ℕ × (Fin D.d → ℂ) =>
          chartCoeff (chartAt (Fin D.d → ℂ) x) (F (p.1 + 1)) (z, p.2))
        (atTop ×ˢ 𝓝 y) (𝓝 (chartCoeff (chartAt (Fin D.d → ℂ) x) (F 0) (z, y))) := by
    intro x z hz y hy
    have e' : ∀ i (y : Fin D.d → ℂ), chartCoeff (chartAt (Fin D.d → ℂ) x) (F i) (z, y) =
        chartCoeff (chartAt (Fin D.d → ℂ) x)
          (fun p => J (h' i, κ (h' i) (p.1 + p.2 * I))) (z, y) := fun i y => by
      simp only [chartCoeff, hFE i z hz]
      rfl
    simp only [e']
    exact Δ.tendsto_chartCoeff_rectangle hJ x
      (par := fun n => (h n, κ (h n) (z.1 + z.2 * I)))
      (f := fun n q => (h n, κ (h n) (q.1 + q.2 * I))) (f₀ := fun q => (h₀, κ h₀ (q.1 + q.2 * I)))
      (fun n => hκ _ (hhI n) z (hsub hz)) (hκ _ hh₀ z (hsub hz))
      (hh.prodMk_nhds ((hκc z hz.2).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨hh, Eventually.of_forall hhI⟩)))
      (fun _ => rfl) rfl hy
  have hinf : (E ∩ S).Infinite := infinite_of_mem_nhds _
    (inter_mem (hE.mem_nhds ht₀) (Icc_prod_univ_mem_nhds ⟨by norm_num, mem_univ _⟩))
  have hv' : ∀ n, IsStripSolution T₀ T₁ (F (n + 1)) E (v n) := fun n => by
    refine ⟨hE, (hv n).contMDiffOn.mono hsub, fun z hz => ?_,
      fun t ht => (hv n).edge_zero t (hsub ⟨ht, by simp [hS]⟩).1,
      fun t ht => (hv n).edge_one t (hsub ⟨ht, by simp [hS]⟩).1⟩
    rw [hFE (n + 1) z (hIoo hz)]
    exact (hv n).equation z ⟨(hsub (hIoo hz)).1, hz.2⟩
  obtain ⟨q, χ, B, w, hq, hχ, hBf, hBS, hw, hval, hder, hconc, hquiet, hwA⟩ :=
    he.exists_subseq_removed_on hE hinf hF (m := fun n => n + 1) (m' := 0) hlim hv'
      (fun z hz => (nhds_basis_closedBall.mem_iff.1 (hE.mem_nhds hz.1)).imp fun r hr =>
        ⟨hr.1, Eventually.of_forall fun _ => hr.2⟩) hA
  refine ⟨χ, q, B, w, hχ, hq, ⟨hE, hw.contMDiffOn, fun z hz => ?_, hw.edge_zero, hw.edge_one⟩,
    ⟨hBf, hBS, hval, hder, hconc, hquiet⟩, fun σ R hσ hwin => ?_⟩
  · have := hw.equation z hz
    rwa [hFE 0 z (hIoo hz)] at this
  · exact he.exists_end_of_finite hF hw hσ hwin (ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (le_trans (lintegral_mono_set (s := Ioo (0 : ℝ) 1 ×ˢ halfLine σ R)
        (t := Ioo (0 : ℝ) 1 ×ˢ univ ∩ E) fun z hz => ⟨⟨hz.1, mem_univ _⟩,
          hwin z ⟨Ioo_subset_Icc_self hz.1, mem_univ _⟩ hz.2 (mem_closedBall_self zero_le_one)⟩)
        hwA))

omit Δ in
/-- The translate by no time. -/
theorem _root_.FloerAnalysis.Bubble.shiftTime_zero {X : Type*} (v : ℝ × ℝ → X) :
    Bubble.shiftTime v 0 = v :=
  funext fun z => by simp [Bubble.shiftTime]

omit Δ in
/-- Taming depends only on the map near the point. -/
theorem _root_.FloerAnalysis.IsTamedAt.congr_of_eventuallyEq {S : Type*} [TopologicalSpace S]
    [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] {d : ℕ}
    {g : ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p} {C : ℝ}
    {v v' : ℝ × ℝ → SymmetricProductSpace S d} {z : ℝ × ℝ} (h : IsTamedAt g C v z)
    (hv : v' =ᶠ[𝓝 z] v) : IsTamedAt g C v' z := by
  intro p x y hp hinj hx hy
  have e : planeVel v' z = planeVel v z := hv.mfderiv_eq
  exact h p x y (hp.trans hv.eq_of_nhds) hinj (e ▸ hx) (e ▸ hy)

include hJ in
/-- **One constant in the moved charts too.**  Rectangles, and rectangles composed with the
automorphisms at the middle vertices, read in translates of the chart of the strip are tamed with
one constant and meet the diagonal at isolated points. -/
theorem exists_taming_rectangle_moved
    (hP : ∀ m, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (P m))
    (G : ContMDiffRiemannianMetric 𝓘(ℝ, Fin D.d → ℂ) ∞ (Fin D.d → ℂ)
      fun p : SymmetricProductSpace D.Surface D.d => TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p)
    {a b : ℝ} (ha : 0 < a) :
    ∃ C > 0, ∀ h ∈ Icc a b, ∀ {i j k l : Fin N}
      {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)},
      IsHolomorphicRectangle (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
        (torus (range ∘ D.curve k)) (torus (range ∘ D.curve l)) h (fun z => J (h, z))
        (diskExtension u) →
      ∀ τ : ℝ, ∀ z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
        (IsTamedAt Δ.metric C (Bubble.shiftTime (cornerForm 1 (diskExtension u)) τ) z ∧
          ∀ᶠ w in 𝓝[≠] z, (SymmetricProductSpace.points
            (Bubble.shiftTime (cornerForm 1 (diskExtension u)) τ w)).Nodup) ∧
        ∀ c d : ℝ, IsTamedAt Δ.metric C
            (Bubble.shiftTime (cornerForm 1 (diskExtension (u.comp (vertexMove c d)))) τ) z ∧
          ∀ᶠ w in 𝓝[≠] z, (SymmetricProductSpace.points (Bubble.shiftTime
            (cornerForm 1 (diskExtension (u.comp (vertexMove c d)))) τ w)).Nodup := by
  obtain ⟨C, hC, h⟩ := Δ.exists_taming_rectangle hJ hP G (b := b) ha
  refine ⟨C, hC, fun r hr {i j k l u} hu τ z hz => ?_⟩
  have key : ∀ {κ : ℂ → ℂ}, (∀ w : ℂ, w.re ∈ Ioo (0 : ℝ) 1 → κ w ∈ ball (0 : ℂ) 1) →
      (∀ w : ℂ, w.re ∈ Ioo (0 : ℝ) 1 → DifferentiableAt ℂ κ w) →
      InjOn κ {w : ℂ | w.re ∈ Ioo (0 : ℝ) 1} →
      ∀ {v : ℝ × ℝ → SymmetricProductSpace D.Surface D.d},
      (∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ), v p = diskExtension u (κ (p.1 + p.2 * I))) →
      IsTamedAt Δ.metric C (Bubble.shiftTime v τ) z ∧
        ∀ᶠ w in 𝓝[≠] z, (SymmetricProductSpace.points (Bubble.shiftTime v τ w)).Nodup := by
    intro κ hball hd hinj v hv
    have hre : ∀ {w : ℂ}, w.re ∈ Ioo (0 : ℝ) 1 → (w + (τ : ℂ) * I).re ∈ Ioo (0 : ℝ) 1 :=
      fun hw => by simpa using hw
    obtain ⟨h₁, h₂⟩ := h r hr hu (κ := fun w => κ (w + (τ : ℂ) * I)) (fun w hw => hball _ (hre hw))
      (fun w hw => (hd _ (hre hw)).comp w (differentiableAt_id.add (differentiableAt_const _)))
      (fun w hw w' hw' e => add_right_cancel (hinj (hre hw) (hre hw') e)) z hz
    have heq : ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ), Bubble.shiftTime v τ p =
        diskExtension u (κ (((p.1 : ℂ) + p.2 * I) + (τ : ℂ) * I)) := fun p hp => by
      rw [Bubble.shiftTime, hv (p.1, p.2 + τ) ⟨hp.1, mem_univ _⟩]
      push_cast
      ring_nf
    have hev := (isOpen_Ioo.prod isOpen_univ).mem_nhds hz
    refine ⟨h₁.congr_of_eventuallyEq (eventually_of_mem hev heq), ?_⟩
    filter_upwards [h₂, nhdsWithin_le_nhds hev] with w hw hwΩ
    rwa [heq w hwΩ]
  refine ⟨key (κ := discChart 1)
    (fun w hw => mem_ball_zero_iff.2 (norm_discChart_lt norm_one hw))
    (fun w hw => (exists_hasDerivAt_discChart norm_one (Ioo_subset_Icc_self hw)).elim
      fun _ hc => hc.2.differentiableAt)
    (injOn_discChart one_ne_zero) fun p _ => rfl, fun c d => ?_⟩
  refine key (κ := vertexChart c d) (fun w hw => mem_ball_zero_iff.2 (norm_vertexChart_lt c d hw))
    (fun w hw => differentiableAt_vertexChart c d (Ioo_subset_Icc_self hw)) ?_
    fun p hp => cornerForm_comp_vertexMove u c d ⟨Ioo_subset_Icc_self hp.1, mem_univ _⟩
  intro w hw w' hw' e
  have hw₁ : w.re ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hw
  have hw₂ : w'.re ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hw'
  let y : closedBall (0 : ℂ) 1 := ⟨_, StripDisc.stripMap_mem_closedBall hw₁⟩
  let y' : closedBall (0 : ℂ) 1 := ⟨_, StripDisc.stripMap_mem_closedBall hw₂⟩
  have e' : vertexMove c d y = vertexMove c d y' := Subtype.ext (by
    rw [vertexMove_stripMap c d hw₁ (z := y) rfl, vertexMove_stripMap c d hw₂ (z := y') rfl, e])
  have e'' : y = y' := by simpa only [vertexBack_vertexMove] using congrArg (vertexBack c d) e'
  rw [← stripInv_stripMap hw₁, ← stripInv_stripMap hw₂]
  exact congrArg stripInv (congrArg Subtype.val e'')

end MultiAnalyticData

end FloerAnalysis
