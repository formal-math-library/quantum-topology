/-
The sheets of a limit of tautological maps over the open strip.
-/
import Canon.Lemmas.BorderedFloer.Strips.Compactness.Entries
import Canon.Lemmas.BorderedFloer.CurveBootstrap.CurveLimit
import Canon.Lemmas.RiemannSurface.Similarity.Coincidence
import Canon.Lemmas.SymmetricProduct.OrderingLimit
import Canon.Lemmas.Topology.SurfaceHomogeneous
import Canon.Lemmas.Topology.FinsetSubsequence

/-!
# Sheets of the limit

Let the tautological maps converge on compact parts of the closed strip and have tuples of
distinct points off a bounded number of points.  Along a subsequence these accumulate at finitely
many points only.  Away from them the limit is locally an ordered tuple of curves into the
surface; two of these that meet coincide, so the tuples of distinct points form an open and closed
set, which is everything as on the β-edge the points lie on different circles.

## Main definitions

* `BorderedFloer.Strips.IsLimitMap`: a limit of tautological maps with exceptional points.

## Main results

* `BorderedFloer.Strips.exists_isLimitMap`: subsequences have limits.
* `BorderedFloer.Strips.isSurfaceCurveOn_limit`: limits of curves over the strip are curves.
* `BorderedFloer.Strips.IsLimitMap.exists_sheets`: the sheets.
* `BorderedFloer.Strips.IsLimitMap.nodup`: the points of the limit tuple are distinct.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer Metric FloerAnalysis CauchyTransform

noncomputable section

namespace BorderedFloer.Strips

variable {k : ℕ} {Z : PointedMatchedCircle k}

variable (H : AnalyticBorderedDiagram Z) in
/-- The map `W` of the closed strip is the limit of tautological maps `w n` of curves with
multiplicities at most `M`, and off the finite set `B` the late tuples are of distinct points,
near every point of the open strip. -/
structure IsLimitMap (J : H.StructureFamily) (M : ℕ)
    (w : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus))
    (W : ℝ × ℝ → SymmetricProductSpace H.Surface H.genus) (B : Set ℂ) : Prop where
  /-- The maps are tautological maps of curves. -/
  curves : ∀ n, ∃ x y ρs, IsCurveMap H J x y ρs M (w n)
  /-- The limit is continuous. -/
  continuousOn : ContinuousOn W closedStrip
  /-- The convergence. -/
  tendsto : ∀ p ∈ closedStrip, Tendsto (fun a : ℕ × (ℝ × ℝ) => stripForm (w a.1) a.2)
    (atTop ×ˢ 𝓝[closedStrip] p) (𝓝 (W p))
  /-- The exceptional points are finitely many. -/
  finite : B.Finite
  /-- Away from them the late tuples are of distinct points. -/
  eventually_nodup : ∀ z : ℂ, z.re ∈ Ioo (0 : ℝ) 1 → z ∉ B → ∃ U ∈ 𝓝 z, ∀ᶠ n in atTop,
    ∀ z' ∈ U, z'.re ∈ Ioo (0 : ℝ) 1 → (SymmetricProductSpace.points (atPoint H (w n) z')).Nodup
  /-- Away from them the late tuples miss the puncture over the edge at one. -/
  eventually_ne_puncture : ∀ τ : ℝ, (1 + τ * Complex.I : ℂ) ∉ B → ∃ η > 0, ∀ᶠ n in atTop,
    ∀ t : ℝ, |t - τ| < η → H.puncture ∉ SymmetricProductSpace.points (stripForm (w n) (1, t))

variable {H : AnalyticBorderedDiagram Z} {J : H.StructureFamily} {M : ℕ} {V : Set H.Surface}

/-- **Limits exist.**  A sequence of tautological maps of curves with bounded multiplicities and
boundedly many values with coincident points or, on the edge at one, with the puncture has a
subsequence with a limit. -/
theorem exists_isLimitMap
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V) {N : ℕ}
    {w : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
    (hw : ∀ n, ∃ x y ρs, IsCurveMap H J x y ρs M (w n))
    (hB : ∀ n, ∃ S : Set ℂ, S.Finite ∧ S.ncard ≤ N ∧
      (∀ z : ℂ, z.re ∈ Ioo (0 : ℝ) 1 → z ∉ S →
        (SymmetricProductSpace.points (atPoint H (w n) z)).Nodup) ∧
      ∀ t : ℝ, (1 + t * Complex.I : ℂ) ∉ S →
        H.puncture ∉ SymmetricProductSpace.points (stripForm (w n) (1, t))) :
    ∃ (φ : ℕ → ℕ) (W : ℝ × ℝ → SymmetricProductSpace H.Surface H.genus) (B : Set ℂ),
      StrictMono φ ∧ B.ncard ≤ N ∧ IsLimitMap H J M (fun n => w (φ n)) W B := by
  obtain ⟨φ, W, hφ, hW, hlim⟩ := exists_subseq_tendsto hJ M hw
  choose S hSf hSN hS hSp using hB
  obtain ⟨ψ, B, hψ, hBf, hBN, hmiss⟩ :=
    FiniteSets.exists_subseq_disjoint (fun n => hSf (φ n)) fun n => hSN (φ n)
  refine ⟨φ ∘ ψ, W, B, hφ.comp hψ, hBN, ⟨fun n => hw _, hW, fun p hp => ?_, hBf,
    fun z _ hz => ?_, fun τ hτ => ?_⟩⟩
  · exact (hlim p hp).comp ((hψ.tendsto_atTop.comp tendsto_fst).prodMk tendsto_snd)
  · obtain ⟨U, hU, hev⟩ := hmiss z hz
    exact ⟨U, hU, hev.mono fun n hn z' hz' hre => hS _ z' hre (disjoint_left.1 hn hz')⟩
  · obtain ⟨U, hU, hev⟩ := hmiss _ hτ
    obtain ⟨η, hη, hηU⟩ := Metric.mem_nhds_iff.1 hU
    refine ⟨η, hη, hev.mono fun n hn t ht => hSp _ t (disjoint_left.1 hn (hηU ?_))⟩
    rw [mem_ball_iff_norm, show (1 + t * Complex.I : ℂ) - (1 + τ * Complex.I) =
      ((t - τ : ℝ) : ℂ) * Complex.I by push_cast; ring, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs]
    exact ht

/-- **Limits of curves over the strip are curves.**  If curves over an open piece of the open
strip converge, near every point uniformly, the limit is a curve. -/
theorem isSurfaceCurveOn_limit
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V) {D : Set ℂ}
    (hD : IsOpen D) (hDs : ∀ z ∈ D, z.re ∈ Ioo (0 : ℝ) 1) {U : ℕ → ℂ → H.Surface}
    {U₀ : ℂ → H.Surface} (hU : ∀ n, IsSurfaceCurveOn J (U n) id D)
    (hlim : ∀ z ∈ D, Tendsto (fun a : ℕ × ℂ => U a.1 a.2) (atTop ×ˢ 𝓝 z) (𝓝 (U₀ z))) :
    IsSurfaceCurveOn J U₀ id D := by
  have hloc : ∀ z₀ ∈ D, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ U₀ z₀ ∧
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) U₀ z₀ Complex.I =
        J z₀.re (U₀ z₀) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) U₀ z₀ (1 : ℂ)) := by
    intro z₀ hz₀
    obtain ⟨ρ, hρ, hρD⟩ := Metric.isOpen_iff.1 hD z₀ hz₀
    -- the coordinate `ζ ↦ z₀ - iρ + ζ` takes a disc of the upper half plane to the disc about `z₀`
    set a : ℂ := z₀ - Complex.I * ρ
    set c : ℂ := Complex.I * ρ
    have hac : a + c = z₀ := sub_add_cancel _ _
    have hmem : ∀ ζ ∈ ball c ρ, a + ζ ∈ D := fun ζ hζ => hρD (by
      rw [mem_ball, dist_eq_norm, show a + ζ - z₀ = ζ - c by simp only [a, c]; ring, ← dist_eq_norm]
      exact hζ)
    have him : ∀ ζ ∈ ball c ρ, 0 < ζ.im := fun ζ hζ => by
      have := (Complex.abs_im_le_norm (ζ - c)).trans_lt (mem_ball_iff_norm.1 hζ)
      simp only [c, Complex.sub_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
        zero_mul, one_mul, zero_add] at this
      linarith [(abs_lt.1 this).1]
    have hd : ∀ ζ : ℂ, HasFDerivAt (fun b => a + b) (ContinuousLinearMap.id ℝ ℂ) ζ :=
      fun ζ => (hasFDerivAt_id ζ).const_add a
    have hshift : ∀ (f : ℂ → H.Surface) (ζ : ℂ), MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f (a + ζ) →
        ∀ v : ℂ, mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun b => f (a + b)) ζ v =
          mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f (a + ζ) v := fun f ζ hf v => by
      show mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (f ∘ fun b => a + b) ζ v = _
      rw [mfderiv_comp ζ hf (hd ζ).differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv,
        (hd ζ).fderiv]
      rfl
    have hshd : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ fun b : ℂ => a + b :=
      (contDiff_const.add contDiff_id).contMDiff
    set φ₀ := chartAt ℂ (U₀ z₀)
    have hlimi : ∀ ζ ∈ ball c ρ, Tendsto (fun x : ℕ × ℂ => U x.1 (a + x.2)) (atTop ×ˢ 𝓝 ζ)
        (𝓝 (U₀ (a + ζ))) := fun ζ hζ =>
      (hlim _ (hmem ζ hζ)).comp
        (tendsto_fst.prodMk (((continuous_const_add a).tendsto ζ).comp tendsto_snd))
    obtain ⟨ρ', hρ', hsub, hmap, hsm, heqn, -, -⟩ :=
      CurveBootstrap.exists_tendsto_derivs_halfPlane
        (P := fun _ => (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface)) (P₀ := J) (O := ball c ρ)
        (W := fun _ ζ => a + ζ) (W₀ := fun ζ => a + ζ) (U := fun n ζ => U n (a + ζ))
        (U₀ := fun ζ => U₀ (a + ζ)) (z₀ := c) (φ := φ₀) tendsto_const_nhds (fun _ => hJ.1) hJ.1
        (fun _ _ ht => area_nonneg hJ ht) isOpen_ball (fun _ => differentiableOn_id.const_add a)
        (fun u hu x _ => ⟨univ, univ_mem, .of_forall fun _ _ _ => refl_mem_uniformity hu⟩)
        (fun _ ζ hζ _ => Ioo_subset_Icc_self (hDs _ (hmem ζ hζ)))
        (fun n => (hU n).smooth.comp hshd.contMDiffOn fun ζ hζ => hmem ζ hζ.1)
        (fun n ζ hζ _ => by
          have hm : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (U n) (a + ζ) :=
            (((hU n).smooth _ (hmem ζ hζ)).contMDiffAt
              (hD.mem_nhds (hmem ζ hζ))).mdifferentiableAt (by simp)
          rw [hshift _ ζ hm, hshift _ ζ hm]
          exact (hU n).equation _ (hmem ζ hζ))
        (fun ζ hζ _ => (hlimi ζ hζ).comp (tendsto_id.prodMk tendsto_const_nhds))
        (mem_ball_self hρ) (him c (mem_ball_self hρ)).le
        ((hlimi c (mem_ball_self hρ)).mono_left (prod_mono le_rfl nhdsWithin_le_nhds))
        (IsManifold.chart_mem_maximalAtlas _) (by rw [hac]; exact mem_chart_source ℂ _)
        (fun h0 => absurd h0 (him c (mem_ball_self hρ)).ne')
    have hsub' : ball c ρ' ⊆ {z | 0 ≤ z.im} := fun ζ hζ => (him ζ (hsub hζ)).le
    rw [inter_eq_left.2 hsub'] at hsm hmap
    have hUc : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun ζ => U₀ (a + ζ)) c := by
      refine ContMDiffAt.congr_of_eventuallyEq (f := φ₀.symm ∘ (φ₀ ∘ fun ζ => U₀ (a + ζ))) ?_
        (eventually_of_mem (ball_mem_nhds c hρ') fun ζ hζ => (φ₀.left_inv (hmap hζ)).symm)
      exact ((contMDiffOn_chart_symm (I := 𝓘(ℝ, ℂ)) (n := ∞)).contMDiffAt
        (φ₀.open_target.mem_nhds (φ₀.map_source (hmap (mem_ball_self hρ'))))).comp c
        (hsm.contDiffAt (ball_mem_nhds c hρ')).contMDiffAt
    have hT : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ U₀ z₀ := by
      have h1 : U₀ = (fun ζ => U₀ (a + ζ)) ∘ fun z => z - a := by funext z; simp
      rw [h1]
      refine ContMDiffAt.comp z₀ ?_ (contDiff_id.sub contDiff_const).contMDiff.contMDiffAt
      rwa [show z₀ - a = c by rw [← hac]; ring]
    refine ⟨hT, ?_⟩
    have he := heqn c (mem_ball_self hρ') (him c (mem_ball_self hρ))
    have hd1 := hshift U₀ c (by rw [hac]; exact hT.mdifferentiableAt (by simp))
    rw [hd1, hd1] at he
    rw [hac] at he
    exact he
  exact ⟨hJ.1, fun t ht a e he => (hJ.2 t ht).1 a e he, hD,
    fun z hz => (hloc z hz).1.contMDiffWithinAt, differentiableOn_id, hDs,
    fun z hz => (hloc z hz).2⟩

namespace IsLimitMap

variable {w : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
  {W : ℝ × ℝ → SymmetricProductSpace H.Surface H.genus} {B : Set ℂ}

/-- The limit in the coordinate of the plane. -/
theorem tendsto_atPoint (h : IsLimitMap H J M w W B) {z : ℂ} (hz : z.re ∈ Icc (0 : ℝ) 1) :
    Tendsto (fun a : ℕ × ℂ => atPoint H (w a.1) a.2)
      (atTop ×ˢ 𝓝[{z | z.re ∈ Icc (0 : ℝ) 1}] z) (𝓝 (W (z.re, z.im))) := by
  have h1 : Tendsto (fun a : ℂ => (a.re, a.im)) (𝓝[{z | z.re ∈ Icc (0 : ℝ) 1}] z)
      (𝓝[closedStrip] (z.re, z.im)) :=
    tendsto_nhdsWithin_iff.2 ⟨((Complex.continuous_re.prodMk Complex.continuous_im).tendsto
      z).mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun a ha => ⟨ha, mem_univ _⟩⟩
  have h2 : Tendsto (fun a : ℕ × ℂ => (a.1, (a.2.re, a.2.im)))
      (atTop ×ˢ 𝓝[{z | z.re ∈ Icc (0 : ℝ) 1}] z) (atTop ×ˢ 𝓝[closedStrip] (z.re, z.im)) :=
    tendsto_fst.prodMk (h1.comp tendsto_snd)
  have h3 := Filter.Tendsto.comp (h.tendsto (z.re, z.im) (mk_mem_prod hz (mem_univ z.im))) h2
  simp only [Function.comp_def] at h3
  exact h3

/-- **The sheets.**  About each unexceptional point of the open strip the limit is an ordered
tuple of curves into the surface, the limit of orderings along a subsequence. -/
theorem exists_sheets (h : IsLimitMap H J M w W B)
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V) {p : ℂ}
    (hp : p.re ∈ Ioo (0 : ℝ) 1) (hpB : p ∉ B) :
    ∃ r > 0, ball p r ⊆ {z | z.re ∈ Ioo (0 : ℝ) 1} \ B ∧
      ∃ (φ : ℕ → ℕ) (Tn : ℕ → ℂ → Fin H.genus → H.Surface) (T : ℂ → Fin H.genus → H.Surface),
        StrictMono φ ∧ (∀ z ∈ ball p r, SymmetricProductSpace.mk (T z) = W (z.re, z.im)) ∧
        (∀ i, IsSurfaceCurveOn J (fun z => T z i) id (ball p r)) ∧
        (∀ n, ContinuousOn (Tn n) (ball p r) ∧ ∀ z ∈ ball p r,
          SymmetricProductSpace.mk (Tn n z) = atPoint H (w (φ n)) z ∧
            Function.Injective (Tn n z)) ∧
        ∀ z ∈ ball p r, Tendsto (fun a : ℕ × ℂ => Tn a.1 a.2) (atTop ×ˢ 𝓝 z) (𝓝 (T z)) := by
  classical
  obtain ⟨U, hU, hev⟩ := h.eventually_nodup p hp hpB
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 hev
  have hSo : IsOpen ({z : ℂ | z.re ∈ Ioo (0 : ℝ) 1} \ B) :=
    (isOpen_Ioo.preimage Complex.continuous_re).sdiff h.finite.isClosed
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.1 (inter_mem hU (hSo.mem_nhds ⟨hp, hpB⟩))
  refine ⟨r, hr, fun z hz => (hrU hz).2, ?_⟩
  set D := ball p r
  have hDre : ∀ z ∈ D, z.re ∈ Ioo (0 : ℝ) 1 := fun z hz => (hrU hz).2.1
  have hDIcc : ∀ z ∈ D, z.re ∈ Icc (0 : ℝ) 1 := fun z hz => Ioo_subset_Icc_self (hDre z hz)
  -- orderings of the late tuples
  have hord : ∀ n, ∃ T : ℂ → Fin H.genus → H.Surface, ContinuousOn T D ∧
      ∀ z ∈ D, SymmetricProductSpace.mk (T z) = atPoint H (w (n + n₀)) z ∧
        Function.Injective (T z) := fun n => by
    have hnd : ∀ z ∈ D, (SymmetricProductSpace.points (atPoint H (w (n + n₀)) z)).Nodup :=
      fun z hz => hn₀ _ (Nat.le_add_left _ _) z (hrU hz).1 (hDre z hz)
    obtain ⟨q, hq⟩ := SymmetricProductSpace.mk_surjective (atPoint H (w (n + n₀)) p)
    obtain ⟨T, hT, -, hmk⟩ := SymmetricProductSpace.exists_continuousOn_ordering
      (convex_ball p r) ((continuousOn_atPoint _).mono hDIcc) hnd (mem_ball_self hr) hq
    exact ⟨T, hT, fun z hz => ⟨hmk z hz, SymmetricProductSpace.nodup_points_mk.1
      ((hmk z hz).symm ▸ hnd z hz)⟩⟩
  choose T₁ hT₁ hmk₁ using hord
  -- a subsequence converges
  obtain ⟨N, e, -, hemb, -⟩ :=
    exists_embedding_euclidean_of_compact (I := 𝓘(ℝ, ℂ)) (M := H.Surface)
  let : MetricSpace H.Surface := (hemb.isEmbedding).comapMetricSpace e
  have : LocallyConnectedSpace D := isOpen_ball.locallyConnectedSpace
  have hnhds : ∀ z : D, map Subtype.val (𝓝 z) = 𝓝 (z : ℂ) := fun z =>
    isOpen_ball.isOpenEmbedding_subtypeVal.map_nhds_eq z
  have hlim : ∀ z : D, Tendsto (fun a : ℕ × D => SymmetricProductSpace.mk (T₁ a.1 a.2))
      (atTop ×ˢ 𝓝 z) (𝓝 (W ((z : ℂ).re, (z : ℂ).im))) := fun z => by
    have h1 : Tendsto (fun a : ℕ × D => (a.1 + n₀, (a.2 : ℂ))) (atTop ×ˢ 𝓝 z)
        (atTop ×ˢ 𝓝[{z | z.re ∈ Icc (0 : ℝ) 1}] (z : ℂ)) :=
      ((tendsto_add_atTop_nat n₀).comp tendsto_fst).prodMk
        ((tendsto_nhdsWithin_iff.2 ⟨continuous_subtype_val.tendsto z,
          Eventually.of_forall fun a => hDIcc a a.2⟩).comp tendsto_snd)
    refine ((h.tendsto_atPoint (hDIcc z z.2)).comp h1).congr fun a => ?_
    exact (hmk₁ a.1 a.2 a.2.2).1.symm
  obtain ⟨φ, T₀, hφ, hT₀, hmk₀, hlim₀⟩ := SymmetricProductSpace.exists_subseq_tendsto_ordering
    (T := fun n (z : D) => T₁ n z) (fun n => (hT₁ n).domRestrict) hlim
  refine ⟨fun n => φ n + n₀, fun n => T₁ (φ n),
    fun z => if hz : z ∈ D then T₀ ⟨z, hz⟩ else T₁ 0 z, hφ.add_const n₀,
    fun z hz => by simp only [dif_pos hz]; exact hmk₀ ⟨z, hz⟩, ?_,
    fun n => ⟨hT₁ _, hmk₁ _⟩, ?_⟩
  swap
  · intro z hz
    rw [← hnhds ⟨z, hz⟩, ← Filter.map_id (f := (atTop : Filter ℕ)), Filter.prod_map_map_eq,
      tendsto_map'_iff]
    simp only [dif_pos hz]
    exact hlim₀ ⟨z, hz⟩
  refine fun i => isSurfaceCurveOn_limit hJ isOpen_ball hDre (U := fun n z => T₁ (φ n) z i)
    (fun n => ?_) fun z hz => ?_
  · obtain ⟨x, y, ρs, hc⟩ := h.curves (φ n + n₀)
    exact hc.isSurfaceCurveOn_entry hJ isOpen_ball hDre (hT₁ _) (fun z hz => (hmk₁ _ z hz).1)
      (fun z hz => (hmk₁ _ z hz).2) i
  · refine ((continuous_apply i).tendsto _).comp ?_
    rw [← hnhds ⟨z, hz⟩, ← Filter.map_id (f := (atTop : Filter ℕ)), Filter.prod_map_map_eq,
      tendsto_map'_iff, dif_pos hz]
    exact hlim₀ ⟨z, hz⟩

/-- On the β-edge the points of the limit lie one on each β-circle. -/
theorem exists_mem_beta (h : IsLimitMap H J M w W B) (t : ℝ) (j : Fin H.genus) :
    ∃ a ∈ SymmetricProductSpace.points (W (0, t)), a ∈ range (H.beta j) := by
  set K : Set (SymmetricProductSpace H.Surface H.genus) :=
    SymmetricProductSpace.mk '' {P | ∃ i, P i ∈ range (H.beta j)}
  have hK : IsClosed K := by
    refine SymmetricProductSpace.isClosedMap_mk _ ?_
    rw [show {P : Fin H.genus → H.Surface | ∃ i, P i ∈ range (H.beta j)} =
      ⋃ i, (fun P => P i) ⁻¹' range (H.beta j) by ext P; simp]
    exact isClosed_iUnion_of_finite fun i => (isCompact_range
      (H.circle_spec.1 j).1.isEmbedding.continuous).isClosed.preimage (continuous_apply i)
  have hmem : ∀ {S : SymmetricProductSpace H.Surface H.genus},
      S ∈ K ↔ ∃ a ∈ SymmetricProductSpace.points S, a ∈ range (H.beta j) := fun {S} => by
    refine ⟨fun ⟨P, ⟨i, hi⟩, hP⟩ => ⟨P i, hP ▸ SymmetricProductSpace.mem_points_mk.2 ⟨i, rfl⟩, hi⟩,
      fun ⟨a, ha, hb⟩ => ?_⟩
    obtain ⟨P, rfl⟩ := SymmetricProductSpace.mk_surjective S
    obtain ⟨i, rfl⟩ := SymmetricProductSpace.mem_points_mk.1 ha
    exact ⟨P, ⟨i, hb⟩, rfl⟩
  have h0 : ((0 : ℝ), t) ∈ closedStrip := ⟨left_mem_Icc.2 zero_le_one, mem_univ t⟩
  refine hmem.1 (hK.mem_of_tendsto ((h.tendsto _ h0).comp (tendsto_id.prodMk
    (tendsto_const_nhds (x := ((0 : ℝ), t)) |> fun hc => tendsto_nhdsWithin_iff.2
      ⟨hc, .of_forall fun _ => h0⟩))) (.of_forall fun n => hmem.2 ?_))
  obtain ⟨x, y, ρs, X, _, _, Pm, Pp, E, u, v, m, hc, -, -, hT⟩ := h.curves n
  obtain ⟨w', hw', hpts, -⟩ := (isSimpleCurve_of_isCurve hc).exists_isTautological
  obtain ⟨q, ⟨hq, hv, hu⟩, -⟩ := (hc.monotone t).1 j
  refine ⟨u q, ?_, hu⟩
  show u q ∈ SymmetricProductSpace.points (stripForm (w n) (0, t))
  rw [hT.unique hw', hpts (0, t) (left_mem_Icc.2 zero_le_one)]
  exact ⟨q, hq, by simp [hv], rfl⟩

/-- On the β-edge the points of the limit are distinct. -/
theorem nodup_beta (h : IsLimitMap H J M w W B) (t : ℝ) :
    (SymmetricProductSpace.points (W (0, t))).Nodup := by
  choose a ha hb using h.exists_mem_beta t
  obtain ⟨P, hP⟩ := SymmetricProductSpace.mk_surjective (W (0, t))
  rw [← hP, SymmetricProductSpace.nodup_points_mk]
  choose f hf using fun j => SymmetricProductSpace.mem_points_mk.1 (hP ▸ ha j)
  have hdisj : ∀ {j j'}, P (f j) = P (f j') → j = j' := fun {j j'} e => by
    by_contra hne
    rw [hf, hf] at e
    exact disjoint_left.1 (H.circle_spec.2.2.1 hne) (hb j) (e ▸ hb j')
  have hsurj : Function.Surjective f := Finite.injective_iff_surjective.1 fun j j' e =>
    hdisj (congrArg P e)
  intro i i' e
  obtain ⟨j, rfl⟩ := hsurj i
  obtain ⟨j', rfl⟩ := hsurj i'
  rw [hdisj e]

/-- **The points of the limit are distinct.**  At every unexceptional point of the open strip the
limit tuple consists of distinct points. -/
theorem nodup (h : IsLimitMap H J M w W B)
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V) {p : ℂ}
    (hp : p.re ∈ Ioo (0 : ℝ) 1) (hpB : p ∉ B) :
    (SymmetricProductSpace.points (W (p.re, p.im))).Nodup := by
  set S : Set ℂ := {z | z.re ∈ Ioo (0 : ℝ) 1}
  have hSo : IsOpen S := isOpen_Ioo.preimage Complex.continuous_re
  have hSc : IsPreconnected (S \ B) := SurfaceHomogeneous.isPreconnected_diff_finite hSo
    ((convex_halfSpace_gt Complex.reLm.isLinear 0).inter
      (convex_halfSpace_lt Complex.reLm.isLinear 1)).isPreconnected h.finite
  set F : ℂ → SymmetricProductSpace H.Surface H.genus := fun z => W (z.re, z.im)
  have hFc : ContinuousOn F {z | z.re ∈ Icc (0 : ℝ) 1} :=
    h.continuousOn.comp (Complex.continuous_re.prodMk Complex.continuous_im).continuousOn
      fun z hz => ⟨hz, mem_univ _⟩
  set O : Set ℂ := {z | (SymmetricProductSpace.points (F z)).Nodup}
  have hO : ∀ z ∈ S \ B, z ∈ O → O ∈ 𝓝 z := fun z hz hzO =>
    ((hFc.mono fun a (ha : a ∈ S) => Ioo_subset_Icc_self ha).continuousAt
      (hSo.mem_nhds hz.1)).preimage_mem_nhds
      (SymmetricProductSpace.isOpen_setOf_nodup.mem_nhds hzO)
  -- two sheets that meet coincide
  have hOc : ∀ z ∈ S \ B, z ∉ O → Oᶜ ∈ 𝓝 z := fun z hz hzO => by
    obtain ⟨r, hr, -, φ, Tn, T, -, hmk, hcurve, hTn, hlim⟩ := h.exists_sheets hJ hz.1 hz.2
    obtain ⟨i, i', e, hne⟩ : ∃ i i', T z i = T z i' ∧ i ≠ i' :=
      Function.not_injective_iff.1 fun hinj => hzO <| by
        show (SymmetricProductSpace.points (F z)).Nodup
        rw [show F z = _ from (hmk z (mem_ball_self hr)).symm,
          SymmetricProductSpace.nodup_points_mk]
        exact hinj
    have heq := eqOn_of_limit_of_ne (hcurve i) (hcurve i')
      (convex_ball z r).isPreconnected (U₁' := fun n a => Tn n a i)
      (U₂' := fun n a => Tn n a i')
      (fun a ha => ((continuous_apply i).tendsto _).comp (hlim a ha))
      (fun a ha => ((continuous_apply i').tendsto _).comp (hlim a ha))
      (fun a ha => ⟨ball z r, isOpen_ball.mem_nhds ha, .of_forall fun n =>
        ⟨(continuous_apply i).comp_continuousOn (hTn n).1,
          (continuous_apply i').comp_continuousOn (hTn n).1,
          fun y hy e' => hne (((hTn n).2 y hy).2 e')⟩⟩) (mem_ball_self hr) e
    refine mem_of_superset (ball_mem_nhds z hr) fun a ha hnd => hne ?_
    have := hmk a ha
    exact SymmetricProductSpace.nodup_points_mk.1 (this ▸ hnd) (heq ha)
  -- distinct points occur, near the β-edge
  obtain ⟨a, ha, haO⟩ : ∃ a ∈ S \ B, a ∈ O := by
    have h1 : ∀ᶠ z in 𝓝[{z | z.re ∈ Icc (0 : ℝ) 1}] (0 : ℂ), z ∈ O :=
      (hFc 0 (by simp)).preimage_mem_nhdsWithin
        (SymmetricProductSpace.isOpen_setOf_nodup.mem_nhds (by simpa [F] using h.nodup_beta 0))
    obtain ⟨η, hη, hηO⟩ := Metric.mem_nhdsWithin_iff.1 h1
    have hne : (ball (0 : ℂ) η ∩ S).Nonempty :=
      ⟨(min η 1 / 2 : ℝ), by
        rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        linarith [min_le_left η 1], by
        show (((min η 1 / 2 : ℝ) : ℂ)).re ∈ Ioo (0 : ℝ) 1
        rw [Complex.ofReal_re]
        exact ⟨by positivity, by linarith [min_le_right η 1]⟩⟩
    obtain ⟨a, ⟨ha1, ha2⟩, haB⟩ := ((infinite_of_mem_nhds hne.some ((isOpen_ball.inter hSo).mem_nhds
      hne.some_mem)).sdiff h.finite).nonempty
    exact ⟨a, ⟨ha2, haB⟩, hηO ⟨ha1, Ioo_subset_Icc_self ha2⟩⟩
  by_contra hcon
  obtain ⟨z, hz, hz1, hz2⟩ := hSc (interior O) (interior Oᶜ) isOpen_interior isOpen_interior
    (fun z hz => (em (z ∈ O)).elim (fun hzO => .inl (mem_interior_iff_mem_nhds.2 (hO z hz hzO)))
      fun hzO => .inr (mem_interior_iff_mem_nhds.2 (hOc z hz hzO)))
    ⟨a, ha, mem_interior_iff_mem_nhds.2 (hO a ha haO)⟩
    ⟨p, ⟨hp, hpB⟩, mem_interior_iff_mem_nhds.2 (hOc p ⟨hp, hpB⟩ hcon)⟩
  exact interior_subset hz2 (interior_subset hz1)

end IsLimitMap

end BorderedFloer.Strips

end
