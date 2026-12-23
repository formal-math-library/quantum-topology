/-
Rectangles in charts are tamed with one constant, and meeting a region passes between charts.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Triangle.Meets
import Canon.Lemmas.FloerAnalysis.TRI.RectangleSmallEnergy
import Canon.Lemmas.FloerAnalysis.TRI.RectangleFamily
import Canon.Lemmas.FloerAnalysis.TRI.RectangleVertexMove
import Canon.Lemmas.FloerAnalysis.TRI.DiscLimit

/-!
# Rectangles where energy concentrates

For heights in a compact interval holomorphic rectangles are, in every holomorphic chart of the
open disc, tamed with one constant and meet the diagonal at isolated points: the hypotheses under
which a point of concentration meets the region of a basepoint.  If maps composed with converging
maps of the disc meet a region near a point, the maps meet it near the image of that point.

## Main results

* `FloerAnalysis.MultiAnalyticData.exists_taming_rectangle`: the constant.
* `FloerAnalysis.MultiAnalyticData.MeetsNear.of_moved`: the change of chart.
-/

open Bundle Complex Set Filter Metric HeegaardFloer
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace FloerAnalysis

namespace MultiAnalyticData

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D)

/-- A rectangle meets the diagonal at isolated points of every chart of the open disc. -/
theorem eventually_nodup_rectangle {i j k l : Fin N} {h : ℝ}
    {J : ℂ → ∀ x : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}
    {f : ℂ → SymmetricProductSpace D.Surface D.d}
    (hf : IsHolomorphicRectangle (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve k)) (torus (range ∘ D.curve l)) h J f)
    (hJ : ∀ z ∈ ball (0 : ℂ) 1, ∀ x ∈ Δ.nearDiagonal, ∀ a : Fin D.d → ℂ, J z x a = I • a)
    {κ : ℂ → ℂ} (hball : ∀ w : ℂ, w.re ∈ Ioo (0 : ℝ) 1 → κ w ∈ ball (0 : ℂ) 1)
    (hd : ∀ w : ℂ, w.re ∈ Ioo (0 : ℝ) 1 → DifferentiableAt ℂ κ w)
    (hinj : InjOn κ {w : ℂ | w.re ∈ Ioo (0 : ℝ) 1}) {z : ℝ × ℝ}
    (hz : z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) :
    ∀ᶠ w in 𝓝[≠] z, (SymmetricProductSpace.points (f (κ (w.1 + w.2 * I)))).Nodup := by
  obtain ⟨hV, hdiag, -, -⟩ := Δ.data_conditions
  set Ω : Set (ℝ × ℝ) := Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) with hΩ
  have hΩo : IsOpen Ω := isOpen_Ioo.prod isOpen_univ
  have hre : ∀ {p : ℝ × ℝ}, p ∈ Ω → ((p.1 : ℂ) + p.2 * I).re ∈ Ioo (0 : ℝ) 1 :=
    fun hp => by simpa using hp.1
  set F : ℝ × ℝ → ℝ × ℝ := fun p => ((stripInv (κ (p.1 + p.2 * I))).re,
    (stripInv (κ (p.1 + p.2 * I))).im) with hF
  have hFΩ : ∀ {p}, p ∈ Ω → F p ∈ Ω ∧ discChart 1 ((F p).1 + (F p).2 * I) = κ (p.1 + p.2 * I) :=
    fun {p} hp => by
    have hn := mem_ball_zero_iff.1 (hball _ (hre hp))
    refine ⟨⟨⟨re_stripInv_pos hn, re_stripInv_lt_one hn⟩, mem_univ _⟩, ?_⟩
    simp only [hF, discChart, one_mul, re_add_im, stripMap_stripInv hn]
  have hFc : ContinuousAt F z := by
    have hn := hball _ (hre hz)
    have h1 : ContinuousAt stripInv (κ (z.1 + z.2 * I)) :=
      continuousOn_stripInv.continuousAt (mem_of_superset (isOpen_ball.mem_nhds hn) fun w hw =>
        ⟨ball_subset_closedBall hw, fun h => by
          simp only [mem_insert_iff, mem_singleton_iff] at h
          rcases h with h | h <;> simp [h] at hw⟩)
    have h2 : ContinuousAt (fun p : ℝ × ℝ => κ (p.1 + p.2 * I)) z :=
      (hd _ (hre hz)).continuousAt.comp (f := fun p : ℝ × ℝ => (p.1 : ℂ) + p.2 * I) (by fun_prop)
    exact ((Complex.continuous_re.prodMk Complex.continuous_im).continuousAt).comp
      (f := fun p : ℝ × ℝ => stripInv (κ (p.1 + p.2 * I)))
      (h1.comp (f := fun p : ℝ × ℝ => κ (p.1 + p.2 * I)) h2)
  have hFinj : InjOn F Ω := fun p hp q hq e => by
    have e' : κ (p.1 + p.2 * I) = κ (q.1 + q.2 * I) := by rw [← (hFΩ hp).2, ← (hFΩ hq).2, e]
    have e'' := hinj (hre hp) (hre hq) e'
    exact Prod.ext (by simpa using congrArg Complex.re e'') (by simpa using congrArg Complex.im e'')
  have hsol := hf.isStripSolution_lower
  have hDeq : lowerDomain ∩ Ω = Ω := inter_eq_right.2 fun p hp => Or.inl hp.1.1
  have hnd : ∀ᶠ w in 𝓝[≠] F z, (SymmetricProductSpace.points (cornerForm 1 f w)).Nodup := by
    refine eventually_nodup_strip hV hdiag (D.curve_disjoint j) isOpen_lowerDomain
      (by rw [hDeq]; exact ((convex_Ioo (0 : ℝ) 1).prod convex_univ).isPreconnected)
      hsol.contMDiffOn (fun w hw hwV => ?_) (c := (0, -1)) (Or.inr (by norm_num)) (Or.inl rfl)
      (hsol.edge_zero (-1) (Or.inr (by norm_num))) (by rw [hDeq]; exact (hFΩ hz).1)
    have hw' : discChart 1 ((w.1 : ℂ) + w.2 * I) ∈ ball (0 : ℂ) 1 :=
      mem_ball_zero_iff.2 (norm_discChart_lt norm_one (hre hw.2))
    exact (eq_apply_of_add_apply_eq_zero _ (hf.sq _ hw' _) (hsol.equation w hw)).trans
      (hJ _ hw' _ hwV _)
  have hne : Tendsto F (𝓝[≠] z) (𝓝[≠] F z) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (hFc.tendsto.mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [nhdsWithin_le_nhds (hΩo.mem_nhds hz), self_mem_nhdsWithin] with w hw hwz
    exact fun e => hwz (hFinj hw hz e)
  filter_upwards [hne.eventually hnd, nhdsWithin_le_nhds (hΩo.mem_nhds hz)] with w hw hwΩ
  simpa only [cornerForm, (hFΩ hwΩ).2] using hw

/-- **One constant in all charts.**  For heights in a compact interval rectangles are tamed with
one constant in every holomorphic chart of the open disc and meet the diagonal at isolated
points. -/
theorem exists_taming_rectangle
    {P : Fin 4 → ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}
    {δ : ℝ → ℝ} {J : ℝ × ℂ → ∀ x : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}
    (hJ : IsRectangleFamily Δ.nearDiagonal Δ.metric P δ J)
    (hP : ∀ m, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (P m))
    (G : ContMDiffRiemannianMetric 𝓘(ℝ, Fin D.d → ℂ) ∞ (Fin D.d → ℂ)
      fun p : SymmetricProductSpace D.Surface D.d => TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p)
    {a b : ℝ} (ha : 0 < a) :
    ∃ C > 0, ∀ h ∈ Icc a b, ∀ {i j k l : Fin N} {f : ℂ → SymmetricProductSpace D.Surface D.d},
      IsHolomorphicRectangle (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
        (torus (range ∘ D.curve k)) (torus (range ∘ D.curve l)) h (fun z => J (h, z)) f →
      ∀ {κ : ℂ → ℂ}, (∀ w : ℂ, w.re ∈ Ioo (0 : ℝ) 1 → κ w ∈ ball (0 : ℂ) 1) →
      (∀ w : ℂ, w.re ∈ Ioo (0 : ℝ) 1 → DifferentiableAt ℂ κ w) →
      InjOn κ {w : ℂ | w.re ∈ Ioo (0 : ℝ) 1} → ∀ z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
        IsTamedAt Δ.metric C (fun p : ℝ × ℝ => f (κ (p.1 + p.2 * I))) z ∧
          ∀ᶠ w in 𝓝[≠] z, (SymmetricProductSpace.points (f (κ (w.1 + w.2 * I)))).Nodup := by
  obtain ⟨hV, hdiag, -, hg⟩ := Δ.data_conditions
  obtain ⟨C, hC, htame⟩ := hJ.exists_isTamedField (G := G) hg hP hV hdiag (b := b) ha
  refine ⟨C * C + 2, by positivity, fun h hh {i j k l f} hf {κ} hball hd hinj z hz => ?_⟩
  have hmem : ∀ y ∈ ball (0 : ℂ) 1, (h, y) ∈ rectangleDomain := fun y hy =>
    ⟨ha.trans_le hh.1, ball_subset_closedBall hy,
      disjoint_left.1 (disjoint_ball_rectangleCorners _) hy⟩
  have hI : ∀ y ∈ ball (0 : ℂ) 1, ∀ x ∈ Δ.nearDiagonal, ∀ a : Fin D.d → ℂ,
      J (h, y) x a = I • a := fun y hy =>
    (hJ.nearlySymmetric _ (hmem y hy)).2.1 0 (left_mem_Icc.2 zero_le_one)
  have hre : ((z.1 : ℂ) + z.2 * I).re ∈ Ioo (0 : ℝ) 1 := by simpa using hz.1
  refine ⟨isTamedAt_of_equation (fun p hp x y hxy =>
    (htame h hh _ (hmem _ (hball _ hre))).sum_sq_le_taming hC.le hg (hI _ (hball _ hre)) hp hxy)
    (eq_apply_of_add_apply_eq_zero _ (hf.sq _ (hball _ hre) _)
      (mfderiv_comp_chart_equation hf.sq (hf.smooth.mono fun y hy =>
        ⟨ball_subset_closedBall hy, disjoint_left.1 (disjoint_ball_rectangleCorners _) hy⟩)
        hf.holomorphic (hball _ hre) (hd _ hre))), ?_⟩
  exact Δ.eventually_nodup_rectangle hf hI hball hd hinj hz

/-- **Meeting a region in another chart.**  If the maps composed with maps of the disc that
converge to `M₀` meet a region near `p`, they meet it near the point to which `M₀` carries `p`. -/
theorem MeetsNear.of_moved {w₀ : D.Surface}
    {u : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    {M : ℕ → C(closedBall (0 : ℂ) 1, closedBall (0 : ℂ) 1)}
    {M₀ : C(closedBall (0 : ℂ) 1, closedBall (0 : ℂ) 1)} {p : ℝ × ℝ}
    (h : Δ.MeetsNear w₀ (fun n => cornerForm 1 (diskExtension ((u n).comp (M n)))) p)
    (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) (hM : Tendsto M atTop (𝓝 M₀))
    {a b : closedBall (0 : ℂ) 1}
    (ha : (a : ℂ) = discChart 1 (p.1 + p.2 * I)) (hb : M₀ a = b)
    (hne : (b : ℂ) ∉ ({-I, I} : Set ℂ)) :
    Δ.MeetsNear w₀ (fun n => cornerForm 1 (diskExtension (u n)))
      ((stripInv b).re, (stripInv b).im) := by
  intro P hP hPne d hd
  set q : ℝ × ℝ := ((stripInv b).re, (stripInv b).im)
  have hbR : b ∈ chartRegion univ := ⟨hne, mem_univ _⟩
  obtain ⟨O, hOsub, hOo, hbO⟩ := _root_.mem_nhds_iff.1 (inter_mem
    ((isOpen_chartRegion isOpen_univ).mem_nhds hbR)
    ((continuousOn_stripInv_coord.continuousAt
      ((finite_singleton I |>.insert (-I)).isClosed.isOpen_compl.preimage
        continuous_subtype_val |>.mem_nhds hne)).tendsto.eventually (closedBall_mem_nhds q hd)))
  -- a neighbourhood of `a` that the maps carry into `O`
  obtain ⟨K, hKn, hKO, hK⟩ := local_compact_nhds
    ((hOo.preimage M₀.continuous).mem_nhds (x := a) (by simpa [hb] using hbO))
  obtain ⟨t, ht, htK⟩ := (mem_nhds_subtype _ _ _).1 hKn
  have hc : ContinuousAt (fun y : ℝ × ℝ => discChart 1 (y.1 + y.2 * I)) p :=
    (contDiffAt_discChart_coord hp.1).continuousAt
  obtain ⟨r, hr, hrt⟩ := nhds_basis_closedBall.mem_iff.1 (hc.preimage_mem_nhds (by
    rw [← ha]; exact ht))
  filter_upwards [h P hP hPne r hr,
    hM.eventually ((ContinuousMap.isOpen_setOfPred_mapsTo hK hOo).mem_nhds
      (fun y hy => hKO hy : MapsTo M₀ K O))] with n ⟨y, hy, x, hxP, hxy⟩ hn
  have hre : ((y.1 : ℂ) + y.2 * I).re ∈ Icc (0 : ℝ) 1 := re_coord_mem hy.2
  have hm : discChart 1 ((y.1 : ℂ) + y.2 * I) ∈ closedBall (0 : ℂ) 1 :=
    mem_closedBall_zero_iff.2 (norm_discChart_le norm_one hre)
  obtain ⟨hR, hnear⟩ := hOsub (hn (htK (a := ⟨_, hm⟩) (hrt hy.1)))
  refine ⟨_, ⟨hnear, (mem_of_mem_chartRegion hR).1.2⟩, x, hxP, ?_⟩
  rw [cornerForm_one_stripInv _ hR]
  simpa only [cornerForm, StripDisc.diskExtension_apply hm, ContinuousMap.comp_apply] using hxy

end MultiAnalyticData

end FloerAnalysis
