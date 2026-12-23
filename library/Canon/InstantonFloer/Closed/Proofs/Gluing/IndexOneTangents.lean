/-
The positive tangents along the curves of the moduli spaces of index one.
-/
import Canon.InstantonFloer.Closed.Proofs.Gluing.ContinuationChain
import Canon.InstantonFloer.Closed.Proofs.Gluing.HomotopySplicedTheory
import Canon.InstantonFloer.Closed.Proofs.Gluing.IndexOneCurve
import Canon.InstantonFloer.Closed.Proofs.Gluing.IndexOneNear
import Canon.InstantonFloer.Closed.Proofs.Gluing.IndexTwoCurves
import Canon.InstantonFloer.Closed.Proofs.Gluing.ModuliPhaseUnique
import Canon.InstantonFloer.Closed.Proofs.Gluing.ModuliTangents
import Canon.InstantonFloer.Closed.Proofs.Grading.ReducibleValue

/-!
# Curves along the positive tangents

Each point of a moduli space of index one has a curve with a kernel vector at its origin, which we
turn to the positive one.  Near the origin a gradient reading which is positive on that vector is
positive on the positive vectors of the points and increases along the curve.  Read by it, the
curve of such a point is a change of parameter of the first one with positive speed, so the
readings along the first curve have positive kernel vectors as derivatives.

## Main results

* `FarTopology.InstantonClosed.exists_hasDerivAt_parameter`: the change of parameter.
* `FarTopology.InstantonClosed.exists_positiveCurve`: the curve along positive tangents.
-/

open scoped Manifold ContDiff Quaternion Topology RealInnerProductSpace
open Set Filter MeasureTheory InstantonFloer.Closed FarTopology.InstantonClosed.Cylinder

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

/-- **Two curves in one image differ by a differentiable change of parameter**: where the image of
an injective curve is a neighbourhood of a point of another curve, and one function has a non-zero
derivative along the first, the parameter of the second on the first has the quotient of the two
derivatives as its own. -/
theorem exists_hasDerivAt_parameter {Y : Type*} [TopologicalSpace Y] [T2Space Y] {F G : ℝ → Y}
    {r : ℝ} (hF : ContinuousOn F (Icc (-1) 1)) (hFi : InjOn F (Icc (-1) 1)) (h0 : F 0 = G r)
    (hFn : F '' Ioo (-1) 1 ∈ 𝓝 (G r)) (hG : ContinuousAt G r) (R : Y → ℝ) {a b : ℝ} (ha : a ≠ 0)
    (hRF : HasDerivAt (fun s => R (F s)) a 0) (hRG : HasDerivAt (fun s => R (G s)) b r) :
    ∃ φ : ℝ → ℝ, φ r = 0 ∧ HasDerivAt φ (b / a) r ∧ ∀ᶠ s in 𝓝 r, G s = F (φ s) := by
  classical
  choose φ hφ using fun s => show ∃ u : ℝ, G s ∈ F '' Ioo (-1) 1 → u ∈ Ioo (-1 : ℝ) 1 ∧ F u = G s
    from if h : G s ∈ F '' Ioo (-1) 1 then h.elim fun u hu => ⟨u, fun _ => hu⟩
      else ⟨0, fun h' => absurd h' h⟩
  have hev : ∀ᶠ s in 𝓝 r, φ s ∈ Ioo (-1 : ℝ) 1 ∧ F (φ s) = G s :=
    (hG.eventually_mem hFn).mono hφ
  have hφr : φ r = 0 := hFi (Ioo_subset_Icc_self hev.self_of_nhds.1) (by norm_num)
    (hev.self_of_nhds.2.trans h0.symm)
  -- continuity
  have hcont : ContinuousAt φ r := by
    rw [ContinuousAt, hφr]
    refine isCompact_Icc.tendsto_nhds_of_unique_mapClusterPt
      (hev.mono fun s hs => Ioo_subset_Icc_self hs.1) fun u hu hcl => ?_
    refine hFi hu (by norm_num) ?_
    by_contra hne
    rw [h0] at hne
    obtain ⟨V₁, V₂, hV₁, hV₂, hu₁, hr₂, hd⟩ := t2_separation hne
    obtain ⟨W, hW, hWV⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1
      ((hF u hu) (hV₁.mem_nhds hu₁))
    obtain ⟨s, hsW, hs, hsG⟩ := ((hcl.frequently hW).and_eventually
      (hev.and (hG.eventually_mem (hV₂.mem_nhds hr₂)))).exists
    exact Set.disjoint_left.1 hd (hWV ⟨hsW, Ioo_subset_Icc_self hs.1⟩) (hs.2 ▸ hsG)
  refine ⟨φ, hφr, ?_, hev.mono fun s hs => hs.2.symm⟩
  have h : (fun s => R (G s)) =ᶠ[𝓝 r] fun s => R (F (φ s)) :=
    hev.mono fun s hs => congrArg R hs.2.symm
  -- the derivative is that of the composite over that of the curve
  refine hasDerivAt_iff_isLittleO.2 (Asymptotics.isLittleO_iff.2 fun ε hε => ?_)
  have hF' := (hasDerivAt_iff_isLittleO.1 hRF)
  have hG' := (hasDerivAt_iff_isLittleO.1 (hRG.congr_of_eventuallyEq h.symm))
  simp only [hφr, sub_zero, h0, smul_eq_mul] at hF' hG' ⊢
  set K := |b / a| + 1
  have ha' : 0 < |a| := abs_pos.2 ha
  obtain ⟨η, hη, hη₂, hηε⟩ : ∃ η > 0, 2 * η ≤ |a| ∧ η * (2 * K + 1) ≤ ε * |a| := by
    refine ⟨min (|a| / 2) (ε * |a| / (2 * K + 1)), lt_min (by positivity) (by positivity), ?_, ?_⟩
    · linarith [min_le_left (|a| / 2) (ε * |a| / (2 * K + 1))]
    · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans_eq
        (div_mul_cancel₀ _ (by positivity))
  filter_upwards [(hcont.tendsto.mono_right (by rw [hφr])).eventually (hF'.def hη),
    hG'.def hη] with s h1 h2
  simp only [Real.norm_eq_abs] at h1 h2 ⊢
  have h3 : |a * φ s - b * (s - r)| ≤ η * |φ s| + η * |s - r| := by
    have e : a * φ s - b * (s - r) = (R (F (φ s)) - R (G r) - (s - r) * b) -
        (R (F (φ s)) - R (G r) - φ s * a) := by ring
    rw [e]
    exact (abs_sub _ _).trans (by linarith)
  have h4 : |a| * |φ s - (s - r) * (b / a)| ≤ η * |φ s| + η * |s - r| := by
    rw [← abs_mul]
    refine le_of_eq_of_le (congrArg abs ?_) h3
    field_simp
  have h5 : |φ s| ≤ |φ s - (s - r) * (b / a)| + |b / a| * |s - r| :=
    calc |φ s| = |(φ s - (s - r) * (b / a)) + (b / a) * (s - r)| := by ring_nf
      _ ≤ _ := (abs_add_le _ _).trans_eq (by rw [abs_mul])
  set D := |φ s - (s - r) * (b / a)|
  have hD : 0 ≤ D := abs_nonneg _
  have hsr := abs_nonneg (s - r)
  have h6 : |a| * D ≤ η * D + η * K * |s - r| := by
    nlinarith [mul_le_mul_of_nonneg_left h5 hη.le, h4]
  have h7 : |a| * D ≤ 2 * η * K * |s - r| := by
    nlinarith [mul_le_mul_of_nonneg_right hη₂ hD]
  refine le_of_mul_le_mul_left (a := |a|) ?_ ha'
  nlinarith [mul_le_mul_of_nonneg_right hηε hsr, mul_nonneg hη.le hsr]

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}
  {P : PerturbationFamily e} {π : P.Element} {P' : PerturbationFamily e'} {π' : P'.Element}
  {H : Homotopy P π P' π'} {d : OrientationData P π} {d' : OrientationData P' π'}
  {a : IrreducibleCriticalClass P π} {c : IrreducibleCriticalClass P' π'}
  (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M) (hπ : IsAdmissible P π)
  (hπ' : IsAdmissible P' π') (hreg : H.IsRegular)
  (hT' : HasSwitchTheory P' π')
  (hspl' : HasSplicedSwitchTheory P π P' π' P' π' H.operatorAt (fun _ => hessian P' π')
    (fun _ => H.operatorAt) (-1))

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] [ConnectedSpace M] in
/-- The forms of a section are connections at each time. -/
theorem isConnection_snd_of_mem_sections {k : PairPath M} (hk : k ∈ sections e) (t : ℝ) :
    IsConnection (k t).2 := fun i =>
  ⟨contMDiff_slice (F := fun s x => (k s).2 i x) (hk.2.1 i) t, fun x => (hk.2.2.1 t x).2 i⟩

include hM hπ hπ' hreg hT' hspl' in
/-- **The positive vectors nearby are near** in square mean at each time. -/
theorem exists_isPositiveKernelVector_near (x : moduliSpace H d d' a c) {k : PairPath M}
    (hk : IsPositiveKernelVector x k) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ > 0, ∀ y : moduliSpace H d d' a c, (∀ t z i, ‖y.1 (t, z) i - x.1 (t, z) i‖ ≤ ρ) →
      ∃ w, IsPositiveKernelVector y w ∧
        (∀ u ∈ orientationSubmodule e, H.linearizedOperator (pathForm y.1) u = 0 →
          ∃ r : ℝ, u = r • w) ∧
        ∀ t, l2Inner e ((w t).2 - (k t).2) ((w t).2 - (k t).2) ≤ ε := by
  have := SeibergWitten.isFiniteMeasure_frameVolume (e := e.toFun) e.isFrame
  obtain ⟨A, g₀, hg₀, hone, hxA⟩ := x.2
  have hx : pathForm x.1 = A := funext fun t => funext fun i => funext fun z => hxA t z i
  have hend : moduliEnd x.1 = gaugeTransform e' g₀ (d'.rep c) := moduliEnd_eq hone.1 hxA
  obtain ⟨ρ, hρ, hnear⟩ := exists_radius_isIndexOneSign_near
    (hasMovingSwitchTheory_homotopy H hπ hπ') (isEndPath_of_homotopy_isFlowLine hone.1) hM
    hπ hπ' hreg hT' hspl' (D := d) (D' := d') (a := a) (c := c)
    rfl hg₀ rfl hone hk.1 hk.2.1 (hx ▸ hk.2.2.1) isUnit_one
    (by rw [← hend, ← hx]; exact hk.2.2.2) hε
  refine ⟨ρ, hρ, fun y hy => ?_⟩
  obtain ⟨B, g, hg, hB, hyB⟩ := y.2
  have hgy : pathForm y.1 = B := funext fun t => funext fun i => funext fun z => hyB t z i
  set h : M → ℍ[ℝ] := fun z => star (g₀ z) * g z
  have hh : h ∈ gaugeGroup M := mul_mem_gaugeGroup (star_mem_gaugeGroup hg₀) hg
  have hgh : gaugeTransform e' h (gaugeTransform e' g₀ (d'.rep c)) =
      gaugeTransform e' g (d'.rep c) := by
    rw [← gaugeTransform_mul e' hg₀ hh]
    congr 1
    funext z
    simp only [h, ← mul_assoc, mul_star_of_mem_gaugeGroup hg₀, one_mul]
  obtain ⟨w, hw, hw0, hwL, hline, hwn, hws⟩ := hnear h hh B
    (hgh.symm ▸ isEndPath_of_homotopy_isFlowLine hB.1) fun t i z => by
      rw [← hyB, ← hxA]; exact hy t z i
  rw [hgh, ← moduliEnd_eq hB.1 hyB, ← hgy] at hws
  rw [← hgy] at hwL hline
  refine ⟨w, ⟨hw, hw0, hwL, hws⟩, hline, fun t => le_trans ?_ (hwn t)⟩
  refine le_of_le_of_eq (b := ∫ z, pairInner (w t - k t) (w t - k t) z
    ∂Manifold.frameVolume e.toFun) ?_ rfl
  have hwc := isConnection_snd_of_mem_sections hw t
  have hkc := isConnection_snd_of_mem_sections hk.1 t
  have hw1 : Continuous (w t).1 := (contMDiff_slice (F := fun s x => (w s).1 x) hw.1 t).continuous
  have hk1 : Continuous (k t).1 :=
    (contMDiff_slice (F := fun s x => (k s).1 x) hk.1.1 t).continuous
  refine integral_mono (Continuous.integrable_of_hasCompactSupport ?_ (.of_compactSpace _))
    (Continuous.integrable_of_hasCompactSupport ?_ (.of_compactSpace _)) fun z => ?_
  · exact continuous_finsetSum _ fun i _ => (((hwc i).1.continuous.sub (hkc i).1.continuous).inner
      ((hwc i).1.continuous.sub (hkc i).1.continuous))
  · exact ((hw1.sub hk1).inner (hw1.sub hk1)).add (continuous_finsetSum _ fun i _ =>
      (((hwc i).1.continuous.sub (hkc i).1.continuous).inner
        ((hwc i).1.continuous.sub (hkc i).1.continuous)))
  · simp only [pairInner, Prod.snd_sub, Pi.sub_apply]
    exact le_add_of_nonneg_left real_inner_self_nonneg

omit [CompactSpace M] [T2Space M] [ConnectedSpace M] in
/-- The pairing with a negated form. -/
theorem l2Inner_neg_snd (g : OrientedFrame o) (u v : Form M) :
    l2Inner g (-u) v = -l2Inner g u v := by
  simp [l2Inner, inner_neg_left, Finset.sum_neg_distrib, integral_neg]

include hM hπ hπ' hreg hT' in
/-- **The curve along positive tangents** through a point of a moduli space of index one: its
vector at the origin is positive, and near the origin the readings by forms orthogonal to the
orbits have a positive vector of the point as derivative. -/
theorem exists_positiveCurve (x : moduliSpace H d d' a c) :
    ∃ (G : ℝ → moduliSpace H d d' a c) (k : PairPath M),
      ContinuousOn G (Icc (-1) 1) ∧ InjOn G (Icc (-1) 1) ∧ G 0 = x ∧ IsPositiveKernelVector x k ∧
      (∀ (g : OrientedFrame o) (ρ : ℝ → ℝ) (R κ : ℝ) (V : ℝ → ℝ → Form M) (T : ℝ),
        Continuous ρ → (∀ s, R < |s| → ρ s = 0) →
        (∀ i, Continuous fun q : ℝ × M => V T q.1 i q.2) →
        (∀ s, |s| ≤ R → IsConnection (V T (κ * T + s)) ∧
          ∀ ψ : M → ℍ[ℝ], ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ψ → l2Inner g (fun i y =>
            covDeriv (H.frame (κ * T + s)) (pathForm x.1 (κ * T + s)) ψ i y)
              (V T (κ * T + s)) = 0) →
        HasDerivAt (fun s => neckPhase g ρ κ V T (G s).1)
          (-κ * ∫ s, ρ s * l2Inner g (k (κ * T + s)).2 (V T (κ * T + s))) 0) ∧
      ∀ᶠ r in 𝓝 (0 : ℝ), ∃ k', IsPositiveKernelVector (G r) k' ∧ ∀ (t : ℝ) (h : Form M),
        IsConnection h → (∀ ψ : M → ℍ[ℝ], ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ψ →
          l2Inner e (fun i y => covDeriv (H.frame t) (pathForm (G r).1 t) ψ i y) h = 0) →
        HasDerivAt (fun s => l2Inner e (pathForm (G s).1 t) h) (l2Inner e (k' t).2 h) r := by
  have := SeibergWitten.isFiniteMeasure_frameVolume (e := e.toFun) e.isFrame
  obtain ⟨f, f', hp⟩ := exists_isFlowPotentialPair_of_isAdmissible H hM hreg hπ hπ'
  have hH := hasMovingSwitchTheory_homotopy H hπ hπ'
  have hspl' := hasSplicedSwitchTheory_homotopy_hessian H hπ hπ'
  have hindex : ∀ g ∈ gaugeGroup M, ∀ w,
      H.IsFlowLine (d.rep a) (gaugeTransform e' g (d'.rep c)) w →
        IsIndexOneSolution H (d.rep a) (gaugeTransform e' g (d'.rep c)) w →
          f (d.rep a) - f' (d'.rep c) + 8 * (perturbedChernSimons P π (d.rep a) -
            perturbedChernSimons P' π' (gaugeTransform e' g (d'.rep c))) = 1 :=
    fun g hg w hw => (hp.isIndexOneSolution_rep_iff d d' a c g hg w hw).1
  have hdec := fun (A : ℕ → ℝ → Form M) (hA : ∀ n : ℕ, ∃ g ∈ gaugeGroup M,
      IsIndexOneSolution H (d.rep a) (gaugeTransform e' g (d'.rep c)) (A n)) =>
    exists_subseq_decay_of_index_one hπ hπ' H d d' hp.invariant hp.invariant' hp.one_le
      hp.one_le' hp.nonneg a c (A := A) (g := fun n => (hA n).choose)
      (fun n => (hA n).choose_spec.1) (fun n => (hA n).choose_spec.2.1)
      fun n => (hindex _ (hA n).choose_spec.1 _ (hA n).choose_spec.2.1 (hA n).choose_spec.2).le
  have := finite_irreducibleCriticalClass_of_isGeneric P π hπ.2
  have := finite_irreducibleCriticalClass_of_isGeneric P' π' hπ'.2
  obtain ⟨δ₁, hδ₁⟩ := exists_isShift P π fun A hA _ => hπ.2.1 A hA
  obtain ⟨δ₂, hδ₂⟩ := exists_isShift P' π' fun A hA _ => hπ'.2.1 A hA
  -- the curve of a point, turned to the positive vector
  obtain ⟨G₀, k₀, β₀, hc₀, hi₀, h0₀, hks₀, hne₀, hker₀, hβ0₀, hβn₀, hd₀⟩ :=
    exists_indexOneCurve H hM hδ₁ hδ₂ hreg hp x
  obtain ⟨G, k, β, hc, hi, h0, hk, hβ0, hβn, hd⟩ :
      ∃ (G : ℝ → moduliSpace H d d' a c) (k : PairPath M) (β : ℝ → ℝ → Form M),
      ContinuousOn G (Icc (-1) 1) ∧ InjOn G (Icc (-1) 1) ∧ G 0 = x ∧ IsPositiveKernelVector x k ∧
      (β 0 = fun t => (k t).2) ∧
      (∀ ε > 0, ∀ᶠ r in 𝓝 (0 : ℝ), ∀ t i y, ‖β r t i y - (k t).2 i y‖ ≤ ε) ∧
      ∀ r ∈ Ioo (-1 : ℝ) 1,
        (∀ i, Continuous fun q : ℝ × M => β r q.1 i q.2) ∧
        (∀ (g : OrientedFrame o) t (h : Form M), IsConnection h →
          (∀ ψ : M → ℍ[ℝ], ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ψ →
            l2Inner g (fun i y => covDeriv (H.frame t) (pathForm (G r).1 t) ψ i y) h = 0) →
          HasDerivAt (fun s => l2Inner g (pathForm (G s).1 t) h) (l2Inner g (β r t) h) r) ∧
        ∀ (g : OrientedFrame o) (ρ : ℝ → ℝ) (R κ : ℝ) (V : ℝ → ℝ → Form M) (T : ℝ),
          Continuous ρ → (∀ s, R < |s| → ρ s = 0) →
          (∀ i, Continuous fun q : ℝ × M => V T q.1 i q.2) →
          (∀ s, |s| ≤ R → IsConnection (V T (κ * T + s)) ∧
            ∀ ψ : M → ℍ[ℝ], ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ψ → l2Inner g (fun i y =>
              covDeriv (H.frame (κ * T + s)) (pathForm (G r).1 (κ * T + s)) ψ i y)
                (V T (κ * T + s)) = 0) →
          HasDerivAt (fun s => neckPhase g ρ κ V T (G s).1)
            (-κ * ∫ s, ρ s * l2Inner g (β r (κ * T + s)) (V T (κ * T + s))) r := by
    rcases isPositiveKernelVector_or_neg hH hM hπ hπ' hreg x hks₀ hne₀ hker₀ with hpos | hpos
    · exact ⟨G₀, k₀, β₀, hc₀, hi₀, h0₀, hpos, hβ0₀, hβn₀, hd₀⟩
    have hneg : MapsTo (fun r : ℝ => -r) (Icc (-1) 1) (Icc (-1) 1) := fun r hr =>
      ⟨neg_le_neg hr.2, neg_le.1 hr.1⟩
    refine ⟨fun r => G₀ (-r), -k₀, fun r t => -β₀ (-r) t, hc₀.comp continuous_neg.continuousOn hneg,
      fun r hr s hs hrs => neg_injective (hi₀ (hneg hr) (hneg hs) hrs), by simp [h0₀], hpos, ?_,
      fun ε hε => ?_, fun r hr => ?_⟩
    · funext t i y
      simp [hβ0₀]
    · filter_upwards [(continuous_neg.tendsto' (0 : ℝ) 0 neg_zero).eventually (hβn₀ ε hε)]
        with r hr t i y
      simp only [Pi.neg_apply, Prod.snd_neg, neg_sub_neg]
      rw [norm_sub_rev]
      exact hr t i y
    · obtain ⟨hcont, hread, hphase⟩ := hd₀ (-r) ⟨neg_lt_neg hr.2, neg_lt.1 hr.1⟩
      refine ⟨fun i => (hcont i).neg, fun g t h hh horth => ?_,
        fun g ρ R κ V T hρ hρs hV horth => ?_⟩
      · exact ((hread g t h hh horth).comp r (hasDerivAt_neg r)).congr_deriv (by
          rw [l2Inner_neg_snd]; ring)
      · exact ((hphase g ρ R κ V T hρ hρs hV horth).comp r (hasDerivAt_neg r)).congr_deriv (by
          simp [l2Inner_neg_snd, integral_neg])
  refine ⟨G, k, hc, hi, h0, hk, fun g ρ R κ V T hρ hρs hV horth => ?_, ?_⟩
  · exact ((hd 0 (by norm_num)).2.2 g ρ R κ V T hρ hρs hV (h0.symm ▸ horth)).congr_deriv (by
      simp only [hβ0])
  -- a reading positive on the vector
  obtain ⟨t₀, b, hb, hborth, hbpos⟩ := exists_readingForm (isIndexOneSolution_pathForm x).1
    (isConnection_rep d a) (isEndFraming_moduliEnd x).1.1 (isIrreducible_rep d a) hk.1 hk.2.2.1
    hk.2.1
  obtain ⟨Q⟩ := InstantonFloer.Closed.nonempty_perturbationSpace (e := e)
  have hconn := fun y : moduliSpace H d d' a c => isConnection_pathForm_of_mem H d d' y.1 y.2 t₀
  have hkc := isConnection_snd_of_mem_sections hk.1 t₀
  obtain ⟨ρ, hρ⟩ := exists_gradientReading_pos (H.frame t₀) Q (hconn x)
    (isIrreducible_solution_of_start H (isIndexOneSolution_pathForm x).1 (isConnection_rep d a)
      (isEndFraming_moduliEnd x).1.1 (isIrreducible_rep d a) t₀) hkc (by
      rintro ⟨ψ, hψ, -, hψe⟩
      exact hbpos.ne' (by rw [hψe]; exact hborth ψ hψ))
  set γ := fun y : moduliSpace H d d' a c =>
    gradientReading Q.toPerturbationFamily (H.frame t₀) ρ (pathForm y.1 t₀)
  have hγc := fun y => isConnection_gradientReading Q.toPerturbationFamily (H.frame t₀) ρ (hconn y)
  obtain ⟨Λ, -, hΛ⟩ := exists_abs_transition_from_frame_le (H := H)
  obtain ⟨C, hC0, hC⟩ := exists_bound_gradientReading Q.toPerturbationFamily ρ Λ
  have hγb : ∀ y, ∀ i z, ‖γ y i z‖ ≤ C := fun y => (hC _ (hΛ t₀) _ (hconn y)).1
  have hnearx : ∀ ε > 0, ∀ᶠ y in 𝓝 x, ∀ t z i, ‖y.1 (t, z) i - x.1 (t, z) i‖ ≤ ε :=
    fun ε hε => eventually_norm_sub_le_moduliSpace hdec hindex x hε
  have hγn : ∀ ε > 0, ∀ᶠ y in 𝓝 x, ∀ i z, ‖γ y i z - γ x i z‖ ≤ ε := fun ε hε => by
    filter_upwards [hnearx (ε / (C + 1)) (by positivity)] with y hy i z
    have h1 := ((hC _ (hΛ t₀) _ (hconn x)).2 (pathForm y.1 t₀ - pathForm x.1 t₀) (ε / (C + 1))
      ((hconn y).sub (hconn x)) (by positivity) fun i z => hy t₀ z i).1 i z
    rw [add_sub_cancel] at h1
    refine h1.trans ?_
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  set q := l2Inner e (k t₀).2 (γ x)
  have hq : 0 < q := hρ
  have hA := tendsto_l2Inner_of_norm_sub_le (e := e) hkc (hγc x)
    (.of_forall fun _ : moduliSpace H d d' a c => hkc) (.of_forall hγc)
    (fun ε hε => .of_forall fun _ i z => by simp [hε.le]) hγn
  have hN := tendsto_l2Inner_of_norm_sub_le (e := e) (hγc x) (hγc x) (.of_forall hγc)
    (.of_forall hγc) hγn hγn
  set W := √(l2Inner e (γ x) (γ x) + 1)
  obtain ⟨ρ₁, hρ₁, hvec⟩ := exists_isPositiveKernelVector_near hM hπ hπ' hreg hT' hspl' x hk
    (show 0 < (q / (4 * (W + 1))) ^ 2 by positivity)
  have hx0 : Tendsto G (𝓝 0) (𝓝 x) :=
    h0 ▸ (hc.continuousAt (Icc_mem_nhds (by norm_num) one_pos)).tendsto
  have hlin : ∀ {u v w : Form M}, (∀ i, Continuous (u i)) → (∀ i, Continuous (v i)) →
      (∀ i, Continuous (w i)) → l2Inner e (u - v) w = l2Inner e u w - l2Inner e v w :=
    fun {u v w} hu hv hw => by
      rw [show u - v = (1 : ℝ) • u + (-1 : ℝ) • v by module,
        l2Inner_add_smul_left e hu hv hw]
      ring
  set vol := (Manifold.frameVolume e.toFun).real univ
  filter_upwards [Ioo_mem_nhds (show (-1 : ℝ) < 0 by norm_num) one_pos,
    hx0.eventually (hnearx ρ₁ hρ₁),
    hx0.eventually (hA.eventually (lt_mem_nhds (show q * (3 / 4) < q by linarith))),
    hx0.eventually (hN.eventually (gt_mem_nhds (lt_add_one _))),
    hβn (q / (4 * (3 * (C + 1) * vol + 1))) (by positivity)] with r hr hy hAy hNy hβr
  set y := G r
  have hγy : ∀ i, Continuous (γ y i) := fun i => (hγc y i).1.continuous
  obtain ⟨w, hw, hline, hwk⟩ := hvec y hy
  have hwc := isConnection_snd_of_mem_sections hw.1 t₀
  set qw := l2Inner e (w t₀).2 (γ y)
  have hqw : 0 < qw := by
    have h1 : |qw - l2Inner e (k t₀).2 (γ y)| ≤ q / (4 * (W + 1)) * W := by
      rw [← hlin (fun i => (hwc i).1.continuous) (fun i => (hkc i).1.continuous) hγy]
      refine (abs_l2Inner_le_sqrt_mul (hwc.sub hkc) (hγc y)).trans
        (mul_le_mul ?_ (Real.sqrt_le_sqrt hNy.le) (Real.sqrt_nonneg _) (by positivity))
      rw [← Real.sqrt_sq (show 0 ≤ q / (4 * (W + 1)) by positivity)]
      exact Real.sqrt_le_sqrt (hwk t₀)
    have h2 : q / (4 * (W + 1)) * W ≤ q / 4 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [Real.sqrt_nonneg (l2Inner e (γ x) (γ x) + 1)]
    linarith [(abs_le.1 h1).1]
  obtain ⟨hβc, hread, -⟩ := hd r hr
  set p := l2Inner e (β r t₀) (γ y)
  have hp' : 0 < p := by
    have hβ' : ∀ i, Continuous (β r t₀ i) := fun i =>
      (hβc i).comp (Continuous.prodMk_right t₀)
    have h1 : |p - l2Inner e (k t₀).2 (γ y)| ≤ q / 4 := by
      rw [← hlin hβ' (fun i => (hkc i).1.continuous) hγy]
      refine (abs_l2Inner_le (R := C + 1) (by positivity) (fun i z => hβr t₀ i z)
        fun i z => (hγb y i z).trans (le_add_of_nonneg_right zero_le_one)).trans ?_
      rw [show ∀ ε : ℝ, 3 * ε * (C + 1) * vol = ε * (3 * (C + 1) * vol) from fun ε => by ring,
        div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [show 0 ≤ vol from measureReal_nonneg]
    linarith [(abs_le.1 h1).1]
  have horth : ∀ ψ : M → ℍ[ℝ], ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ψ →
      l2Inner e (fun i z => covDeriv (H.frame t₀) (pathForm y.1 t₀) ψ i z) (γ y) = 0 :=
    fun ψ hψ => l2Inner_covDeriv_gradientReading Q.toPerturbationFamily (H.frame t₀) ρ (hconn y) hψ
  -- the curve of the nearby point
  obtain ⟨F, ky, βy, hcy, hiy, h0y, hkys, hkyne, hkyL, hβy0, -, hdy⟩ :=
    exists_indexOneCurve H hM hδ₁ hδ₂ hreg hp y
  obtain ⟨c₀, hc₀⟩ := hline ky (sectionsSubmodule_le_orientationSubmodule (by
    rw [← SetLike.mem_coe, coe_sectionsSubmodule]; exact hkys)) hkyL
  have hc₀0 : c₀ ≠ 0 := fun h => hkyne (by rw [hc₀, h, zero_smul])
  have hFread : ∀ t h, IsConnection h →
      (∀ ψ : M → ℍ[ℝ], ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ψ →
        l2Inner e (fun i z => covDeriv (H.frame t) (pathForm y.1 t) ψ i z) h = 0) →
      HasDerivAt (fun s => l2Inner e (pathForm (F s).1 t) h) (c₀ * l2Inner e (w t).2 h) 0 :=
    fun t h hh horth => ((hdy 0 (by norm_num)).2.1 e t h hh (h0y.symm ▸ horth)).congr_deriv (by
      rw [hβy0, hc₀, l2Inner_smul_snd])
  obtain ⟨φ, hφr, hφ, hGF⟩ := exists_hasDerivAt_parameter hcy hiy h0y
    (image_Ioo_mem_nhds_moduliSpace hM hπ hπ' hreg hindex hdec hcy hiy h0y one_pos)
    (hc.continuousAt (Icc_mem_nhds hr.1 hr.2)) (fun z => l2Inner e (pathForm z.1 t₀) (γ y))
    (mul_ne_zero hc₀0 hqw.ne') (hFread t₀ _ (hγc y) horth) (hread e t₀ _ (hγc y) horth)
  refine ⟨(p / qw) • w, hw.pos_smul (div_pos hp' hqw), fun t h hh horth' => ?_⟩
  have hd0 := hFread t h hh horth'
  rw [← hφr] at hd0
  refine ((hd0.comp r hφ).congr_of_eventuallyEq (hGF.mono fun s hs => ?_)).congr_deriv ?_
  · simp only [Function.comp_apply, hs]
  · rw [l2Inner_smul_snd]
    show c₀ * l2Inner e (w t).2 h * (p / (c₀ * qw)) = _
    field_simp

end FarTopology.InstantonClosed

end
