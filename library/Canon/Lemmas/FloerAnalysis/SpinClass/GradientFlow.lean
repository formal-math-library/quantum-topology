/-
The flow of a gradient-like field: limits of trajectories and their shape near standard zeros.
-/
import Canon.HeegaardFloer.SpinClass
import Canon.Lemmas.Manifold.SmoothFlow
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Geometry.Manifold.IntegralCurve.Transform
import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime

/-!
# The flow of a gradient-like field

A field along which a function increases away from its finitely many zeros has trajectories that
tend to zeros in both directions.  Near a zero where a chart makes the field linear and diagonal
the trajectories are exponentials in the coordinates, so a trajectory tending to the zero lies
on a straight ray there.

## Main results

* `FloerAnalysis.SpinClass.exists_flow`: the flow on a compact manifold.
* `FloerAnalysis.SpinClass.exists_tendsto_atTop`, `FloerAnalysis.SpinClass.exists_tendsto_atBot`:
  the limits.
* `FloerAnalysis.SpinClass.exists_ray_atBot`, `FloerAnalysis.SpinClass.exists_ray_atTop`: the
  straight rays.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric

noncomputable section

namespace FloerAnalysis

namespace SpinClass

/-- Euclidean three-space. -/
abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace R3 M] [IsManifold (𝓡 3) ∞ M]
  {w : ∀ q : M, TangentSpace (𝓡 3) q} {γ : ℝ → M}

/-- The flow of a smooth field on a compact manifold, with every trajectory one of its orbits. -/
theorem exists_flow [T2Space M] [CompactSpace M]
    (hw : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun q => (⟨q, w q⟩ : TangentBundle (𝓡 3) M)) :
    ∃ Θ : ℝ → M → M, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun p : ℝ × M => Θ p.1 p.2) ∧
      (∀ q, Θ 0 q = q) ∧ (∀ q, IsMIntegralCurve (fun t => Θ t q) w) ∧
      (∀ s t q, Θ (s + t) q = Θ s (Θ t q)) ∧
      ∀ γ : ℝ → M, IsMIntegralCurve γ w → ∀ t, γ t = Θ t (γ 0) := by
  obtain ⟨Θ, h1, h2, h3, h4, -, -, h7⟩ := Manifold.exists_contMDiff_flow hw isCompact_univ
    (fun q _ => BoundarylessManifold.isInteriorPoint) fun q hq => absurd (mem_univ q) hq
  exact ⟨Θ, h1, h2, h3, h4, fun γ hγ t => h7 γ (-(|t| + 1)) (|t| + 1)
    ⟨by linarith [abs_nonneg t], by linarith [abs_nonneg t]⟩ (hγ.isMIntegralCurveOn _) t
    (abs_lt.1 (by linarith [abs_nonneg t]) : -(|t| + 1) < t ∧ t < |t| + 1)⟩

omit [IsManifold (𝓡 3) ∞ M] in
/-- The flow carries the field to itself. -/
theorem mfderiv_flow_field {Θ : ℝ → M → M} (hd : ∀ t, MDifferentiable (𝓡 3) (𝓡 3) (Θ t))
    (h0 : ∀ q, Θ 0 q = q) (hint : ∀ q, IsMIntegralCurve (fun t => Θ t q) w)
    (hadd : ∀ s t q, Θ (s + t) q = Θ s (Θ t q)) (t : ℝ) (q : M) :
    mfderiv (𝓡 3) (𝓡 3) (Θ t) q (w q) = w (Θ t q) := by
  have h1 := ((hint q).comp_add t) 0
  have h2 := (hd t (Θ 0 q)).hasMFDerivAt.comp (0 : ℝ) (hint q 0)
  rw [show Θ t ∘ (fun s => Θ s q) = fun s => Θ t (Θ s q) from rfl] at h2
  rw [show ((fun t => Θ t q) ∘ fun s => s + t) = fun s => Θ t (Θ s q) from
    funext fun s => by rw [Function.comp_apply, add_comm, hadd]] at h1
  have h3 : mfderiv (𝓡 3) (𝓡 3) (Θ t) (Θ 0 q) ((1 : ℝ) • w (Θ 0 q)) = (1 : ℝ) • w (Θ t (Θ 0 q)) :=
    congrArg (fun L => L (1 : ℝ)) (h2.mfderiv.symm.trans h1.mfderiv)
  have key : ∀ q', q' = q →
      mfderiv (𝓡 3) (𝓡 3) (Θ t) q' ((1 : ℝ) • w q') = (1 : ℝ) • w (Θ t q') →
      mfderiv (𝓡 3) (𝓡 3) (Θ t) q (w q) = w (Θ t q) := by
    rintro q' rfl e
    rwa [one_smul, one_smul] at e
  exact key _ (h0 q) h3

/-- A curve in a vector space with a manifold derivative has that derivative. -/
theorem hasDerivAt_of_hasMFDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : ℝ → E}
    {L : ℝ →L[ℝ] E} {t : ℝ} (h : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) g t L) : HasDerivAt g (L 1) t :=
  (show HasFDerivAt g L t from hasMFDerivAt_iff_hasFDerivAt.1 h).hasDerivAt

omit [IsManifold (𝓡 3) ∞ M] in
/-- A smooth function along a trajectory has the derivative of the function along the field. -/
theorem hasDerivAt_comp {f : M → ℝ} (hf : MDifferentiable (𝓡 3) 𝓘(ℝ, ℝ) f)
    (hγ : IsMIntegralCurve γ w) (t : ℝ) :
    HasDerivAt (f ∘ γ) (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f (γ t) (w (γ t))) t := by
  refine (hasDerivAt_of_hasMFDerivAt ((hf (γ t)).hasMFDerivAt.comp t (hγ t))).congr_deriv ?_
  show mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f (γ t) ((1 : ℝ) • w (γ t)) = _
  rw [one_smul]

section Limits

variable [T2Space M] [CompactSpace M] {f : M → ℝ} {Z : Set M}

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] in
/-- A function increasing along the field off its zeros increases along every trajectory which
meets no zero. -/
theorem strictMono_comp (hf : MDifferentiable (𝓡 3) 𝓘(ℝ, ℝ) f)
    (hpos : ∀ q, w q ≠ 0 → 0 < (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f q (w q)))
    (hγ : IsMIntegralCurve γ w) (h0 : ∀ t, w (γ t) ≠ 0) : StrictMono (f ∘ γ) :=
  strictMono_of_deriv_pos fun t => by
    rw [(hasDerivAt_comp hf hγ t).deriv]
    exact hpos _ (h0 t)

omit [CompactSpace M] in
/-- A trajectory through a zero stays there. -/
theorem eq_const_of_zero
    (hw : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun q => (⟨q, w q⟩ : TangentBundle (𝓡 3) M))
    (hγ : IsMIntegralCurve γ w) {t₀ : ℝ} (h : w (γ t₀) = 0) (t : ℝ) : γ t = γ t₀ :=
  congrFun (isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless
    (hw.of_le (by norm_num)) hγ (isMIntegralCurve_const h) (t₀ := t₀) rfl) t

/-- **Forward limits.**  A trajectory tends to a zero, from below for the function. -/
theorem exists_tendsto_atTop
    (hw : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun q => (⟨q, w q⟩ : TangentBundle (𝓡 3) M))
    (hf : MDifferentiable (𝓡 3) 𝓘(ℝ, ℝ) f) (hZ : Z.Finite) (hzero : ∀ q, w q = 0 ↔ q ∈ Z)
    (hpos : ∀ q, w q ≠ 0 → 0 < (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f q (w q)))
    (hγ : IsMIntegralCurve γ w) (h0 : w (γ 0) ≠ 0) :
    ∃ p ∈ Z, Tendsto γ atTop (𝓝 p) ∧ ∀ t, f (γ t) < f p := by
  have hne : ∀ t, w (γ t) ≠ 0 := fun t h => h0 (by rw [eq_const_of_zero hw hγ h 0]; exact h)
  have hmono := strictMono_comp hf hpos hγ hne
  obtain ⟨Θ, hΘ, hΘ0, hint, hadd, huniq⟩ := exists_flow hw
  obtain ⟨C, hC⟩ := (isCompact_univ (X := M)).bddAbove_image hf.continuous.continuousOn
  have hb : BddAbove (range (f ∘ γ)) :=
    ⟨C, forall_mem_range.2 fun t => hC ⟨γ t, mem_univ _, rfl⟩⟩
  set L := ⨆ t, (f ∘ γ) t
  have hL : Tendsto (f ∘ γ) atTop (𝓝 L) := tendsto_atTop_ciSup hmono.monotone hb
  have hlt : ∀ t, f (γ t) < L := fun t =>
    lt_of_lt_of_le (hmono (lt_add_one t)) (le_ciSup hb (t + 1))
  -- the cluster points are zeros
  have hclus : ∀ p, MapClusterPt p atTop γ → p ∈ Z ∧ f p = L := by
    intro p hp
    have hval : f p = L :=
      eq_of_nhds_neBot ((hp.continuousAt_comp hf.continuous.continuousAt).clusterPt.mono hL)
    refine ⟨(hzero p).1 (by_contra fun hwp => ?_), hval⟩
    have hp' : ∀ s, f (Θ s p) ≤ L := fun s => by
      have hc : Continuous fun q => f (Θ s q) :=
        hf.continuous.comp (hΘ.continuous.comp (continuous_const.prodMk continuous_id))
      by_contra h
      obtain ⟨t, ht⟩ :=
        ((hp.continuousAt_comp hc.continuousAt).frequently (lt_mem_nhds (not_le.1 h))).exists
      refine absurd (hlt (s + t)) (not_lt.2 ?_)
      rw [huniq γ hγ, hadd, ← huniq γ hγ]
      exact ht.le
    have hne' : ∀ s, w (Θ s p) ≠ 0 := fun s h => hwp (by
      have := eq_const_of_zero hw (hint p) h 0
      simp only [hΘ0] at this
      rwa [this])
    have := strictMono_comp hf hpos (hint p) hne' (zero_lt_one' ℝ)
    simp only [Function.comp_apply, hΘ0, hval] at this
    exact (hp' 1).not_gt this
  -- hence there is one of them
  obtain ⟨p, hp : MapClusterPt p atTop γ⟩ := exists_clusterPt_of_compactSpace (map γ atTop)
  obtain ⟨hpZ, hpL⟩ := hclus p hp
  refine ⟨p, hpZ, ?_, fun t => hpL ▸ hlt t⟩
  obtain ⟨U, V, hU, hV, hpU, hVZ, hUV⟩ := SeparatedNhds.of_isCompact_isCompact isCompact_singleton
    (hZ.sdiff (t := {p})).isCompact (disjoint_singleton_left.2 fun h => h.2 rfl)
  have hev : ∀ᶠ t in atTop, γ t ∈ U ∪ V := by
    by_contra h
    have hfr : ∃ᶠ t in atTop, γ t ∈ (U ∪ V)ᶜ := not_eventually.1 h
    obtain ⟨q, hq, hqc⟩ := ((hU.union hV).isClosed_compl.isCompact).exists_mapClusterPt_of_frequently hfr
    refine hq ?_
    by_cases e : q = p
    · exact Or.inl (hpU e)
    · exact Or.inr (hVZ ⟨(hclus q hqc).1, e⟩)
  obtain ⟨T, hT⟩ := eventually_atTop.1 hev
  have hin : ∀ t ≥ T, γ t ∈ U := by
    have hsub : γ '' Ici T ⊆ U ∪ V := image_subset_iff.2 hT
    obtain ⟨t, htT, htU⟩ := ((hp.frequently (hU.mem_nhds (hpU rfl))).and_eventually
      (eventually_ge_atTop T)).exists |> fun ⟨t, h⟩ => (⟨t, h.2, h.1⟩ : ∃ t, T ≤ t ∧ γ t ∈ U)
    exact fun s hs => (isPreconnected_Ici.image γ hγ.continuous.continuousOn).subset_left_of_subset_union
      hU hV hUV hsub ⟨γ t, mem_image_of_mem γ htT, htU⟩ (mem_image_of_mem γ hs)
  refine (tendsto_nhds_of_unique_mapClusterPt fun q hq => ?_)
  by_contra e
  obtain ⟨t, htV, htT⟩ := ((hq.frequently (hV.mem_nhds (hVZ ⟨(hclus q hq).1, e⟩))).and_eventually
    (eventually_ge_atTop T)).exists
  exact Set.disjoint_left.1 hUV (hin t htT) htV

/-- **Backward limits.**  A trajectory tends backwards to a zero, from above for the function. -/
theorem exists_tendsto_atBot
    (hw : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun q => (⟨q, w q⟩ : TangentBundle (𝓡 3) M))
    (hf : MDifferentiable (𝓡 3) 𝓘(ℝ, ℝ) f) (hZ : Z.Finite) (hzero : ∀ q, w q = 0 ↔ q ∈ Z)
    (hpos : ∀ q, w q ≠ 0 → 0 < (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f q (w q)))
    (hγ : IsMIntegralCurve γ w) (h0 : w (γ 0) ≠ 0) :
    ∃ p ∈ Z, Tendsto γ atBot (𝓝 p) ∧ ∀ t, f p < f (γ t) := by
  have hγ' : IsMIntegralCurve (γ ∘ fun t => t * -1) (-w) := by
    have := hγ.comp_mul (-1)
    rwa [neg_one_smul] at this
  obtain ⟨p, hp, ht, hlt⟩ := exists_tendsto_atTop (w := -w) (f := fun q => -f q) (ContMDiff.neg_section hw)
    hf.neg hZ (fun q => by simpa using hzero q)
    (fun q hq => by
      have h := hpos q (by simpa using hq)
      have e : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun q => -f q) q = -mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f q := mfderiv_neg
      rw [e]
      show (0 : ℝ) < -(show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f q (-w q))
      rw [map_neg]
      show (0 : ℝ) < - -(show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f q (w q))
      linarith)
    hγ' (by
      rw [Function.comp_apply, zero_mul]
      simpa using h0)
  refine ⟨p, hp, ?_, fun t => by simpa using hlt (-t)⟩
  have := ht.comp tendsto_neg_atBot_atTop
  simpa [Function.comp_def] using this

end Limits

/-! ### Linear charts -/

/-- The exponential of the diagonal field `y ↦ (εᵢ yᵢ)`. -/
def expDiag (ε : Fin 3 → ℝ) (t : ℝ) (y : R3) : R3 :=
  WithLp.toLp 2 fun i => Real.exp (ε i * t) * y i

/-- The chart `e` makes the field linear with the diagonal `ε`. -/
def IsLinearIn (w : ∀ q : M, TangentSpace (𝓡 3) q) (e : OpenPartialHomeomorph M R3)
    (ε : Fin 3 → ℝ) : Prop :=
  e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M ∧ ∀ q ∈ e.source,
    (show R3 from mfderiv (𝓡 3) (𝓡 3) e q (w q)) = WithLp.toLp 2 fun i => ε i * e q i

variable {e : OpenPartialHomeomorph M R3} {ε : Fin 3 → ℝ}

omit [IsManifold (𝓡 3) ∞ M] in
/-- The exponentials solve the linear equation. -/
theorem hasDerivAt_expDiag (ε : Fin 3 → ℝ) (y : R3) (t : ℝ) :
    HasDerivAt (fun t => expDiag ε t y) (WithLp.toLp 2 fun i => ε i * expDiag ε t y i) t := by
  have h : HasDerivAt (fun t => fun i => Real.exp (ε i * t) * y i)
      (fun i => ε i * (Real.exp (ε i * t) * y i)) t := hasDerivAt_pi.2 fun i => by
    have h1 := (((hasDerivAt_id t).const_mul (ε i)).exp.mul_const (y i))
    simpa [mul_comm, mul_left_comm, mul_assoc] using h1
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.hasFDerivAt.comp_hasDerivAt t h

omit [IsManifold (𝓡 3) ∞ M] in
/-- A standard zero gives a linear chart. -/
theorem exists_isLinearIn {p : M} {k : ℕ}
    (h : HeegaardFloer.IsGeneratorSpinClass.HasStandardZero w p k) :
    ∃ e : OpenPartialHomeomorph M R3, p ∈ e.source ∧ e p = 0 ∧
      IsLinearIn w e fun i => if (i : ℕ) < k then -1 else 1 := by
  obtain ⟨e, he, hp, h0, hw⟩ := h
  exact ⟨e, hp, h0, he, hw⟩

omit [IsManifold (𝓡 3) ∞ M] in
/-- Inside a linear chart a trajectory is an exponential. -/
theorem IsLinearIn.eq_expDiag (he : IsLinearIn w e ε) (hγ : IsMIntegralCurve γ w) {s t : ℝ}
    (hmem : ∀ r ∈ uIcc s t, γ r ∈ e.source) : e (γ t) = expDiag ε (t - s) (e (γ s)) := by
  have hd : ∀ r ∈ uIcc s t,
      HasDerivAt (fun r => e (γ r)) (WithLp.toLp 2 fun i => ε i * e (γ r) i) r := fun r hr => by
    have hd' : MDifferentiableAt (𝓡 3) (𝓡 3) e (γ r) :=
      mdifferentiableAt_of_mem_maximalAtlas (IsManifold.maximalAtlas_subset_of_le (by simp) he.1)
        (hmem r hr)
    refine (hasDerivAt_of_hasMFDerivAt (hd'.hasMFDerivAt.comp r (hγ r))).congr_deriv ?_
    show mfderiv (𝓡 3) (𝓡 3) e (γ r) ((1 : ℝ) • w (γ r)) = _
    rw [one_smul]
    exact he.2 _ (hmem r hr)
  ext i
  have hi : ∀ r ∈ uIcc s t, HasDerivWithinAt (fun r => e (γ r) i * Real.exp (-(ε i * r))) 0
      (uIcc s t) r := fun r hr => by
    have h1 := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt r (hd r hr)
    have h2 := h1.mul (((hasDerivAt_id r).const_mul (ε i)).neg.exp)
    refine (h2.congr_deriv ?_).hasDerivWithinAt
    simp
    ring
  have hconst := (convex_uIcc s t).is_const_of_fderivWithin_eq_zero
    (fun r hr => (hi r hr).differentiableWithinAt)
    (fun r hr => by
      by_cases hst : s = t
      · subst hst
        rw [uIcc_self] at hr ⊢
        exact fderivWithin_zero_of_not_accPt (by
          rintro h
          rw [accPt_iff_frequently] at h
          obtain ⟨y, hy1, hy2⟩ := h.exists
          rw [mem_singleton_iff] at hy2 hr
          exact hy1 (hy2.trans hr.symm))
      · rw [(hi r hr).hasFDerivWithinAt.fderivWithin
          (uniqueDiffOn_Icc (min_lt_max.2 hst) r hr)]
        simp)
    left_mem_uIcc right_mem_uIcc
  have he1 : Real.exp (-(ε i * t)) ≠ 0 := Real.exp_ne_zero _
  simp only [expDiag, PiLp.toLp_apply]
  refine mul_right_cancel₀ he1 ?_
  rw [← hconst, mul_right_comm, ← Real.exp_add]
  ring_nf

/-- A trajectory starting in a linear chart is the exponential as long as that stays in it. -/
theorem IsLinearIn.eq_symm [T2Space M] (he : IsLinearIn w e ε)
    (hw : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun q => (⟨q, w q⟩ : TangentBundle (𝓡 3) M))
    (hγ : IsMIntegralCurve γ w) {u : R3} {a b t₀ : ℝ} (ht₀ : t₀ ∈ Ioo a b)
    (hu : γ t₀ = e.symm u) (hmem : ∀ t ∈ Ioo a b, expDiag ε (t - t₀) u ∈ e.target) :
    ∀ t ∈ Ioo a b, γ t = e.symm (expDiag ε (t - t₀) u) := by
  refine isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless ht₀ (hw.of_le (by norm_num))
    (hγ.isMIntegralCurveOn _) (fun t ht => HasMFDerivAt.hasMFDerivWithinAt ?_)
    (by rw [hu]; simp [expDiag])
  have hdy := ((hasDerivAt_expDiag ε u (t - t₀)).comp_sub_const t t₀).hasFDerivAt.hasMFDerivAt
  have hdiff : e.MDifferentiable (𝓡 3) (𝓡 3) :=
    ⟨(contMDiffOn_of_mem_maximalAtlas he.1).mdifferentiableOn (by simp),
      (contMDiffOn_symm_of_mem_maximalAtlas he.1).mdifferentiableOn (by simp)⟩
  refine ((hdiff.mdifferentiableAt_symm (hmem t ht)).hasMFDerivAt.comp t hdy).congr_mfderiv ?_
  refine ContinuousLinearMap.ext fun r => ?_
  set y := expDiag ε (t - t₀) u
  have hys : e.symm y ∈ e.source := e.map_target (hmem t ht)
  have h1 : mfderiv (𝓡 3) (𝓡 3) e (e.symm y) (w (e.symm y)) =
      (WithLp.toLp 2 fun i => ε i * y i : R3) := by
    have h1' := he.2 _ hys
    rwa [e.right_inv (hmem t ht)] at h1'
  have h2' : mfderiv (𝓡 3) (𝓡 3) e.symm (e (e.symm y))
      (mfderiv (𝓡 3) (𝓡 3) e (e.symm y) (w (e.symm y))) = w (e.symm y) :=
    congrArg (fun L => L (w (e.symm y))) (hdiff.symm_comp_deriv hys)
  rw [h1] at h2'
  have key0 : ∀ y', y' = y → mfderiv (𝓡 3) (𝓡 3) e.symm y' (WithLp.toLp 2 fun i => ε i * y i : R3)
      = w (e.symm y) → mfderiv (𝓡 3) (𝓡 3) e.symm y (WithLp.toLp 2 fun i => ε i * y i : R3)
      = w (e.symm y) := by
    rintro y' rfl e'
    exact e'
  have h2 := key0 _ (e.right_inv (hmem t ht)) h2'
  have key : ∀ c : ℝ, mfderiv (𝓡 3) (𝓡 3) e.symm y (c • (WithLp.toLp 2 fun i => ε i * y i : R3)) =
      c • w (e.symm y) := fun c =>
    ((mfderiv (𝓡 3) (𝓡 3) e.symm y).map_smul c _).trans (congrArg (c • ·) h2)
  exact key r

omit [IsManifold (𝓡 3) ∞ M] in
/-- For one exponent the exponential is a multiple. -/
theorem expDiag_eq_smul {ε : Fin 3 → ℝ} {c : ℝ} {y : R3} (h : ∀ i, ε i = c ∨ y i = 0) (t : ℝ) :
    expDiag ε t y = Real.exp (c * t) • y := by
  ext i
  rcases h i with e | e <;> simp [expDiag, e]

omit [IsManifold (𝓡 3) ∞ M] in
/-- **The backward ray.**  A trajectory which tends backwards to a zero with a linear chart and
exponents `±1` lies in the end on a straight ray of the unstable coordinates. -/
theorem exists_ray_atBot (he : IsLinearIn w e ε) (hε : ∀ i, ε i = 1 ∨ ε i = -1) {p : M}
    (hp : p ∈ e.source) (h0 : e p = 0) (hγ : IsMIntegralCurve γ w)
    (hlim : Tendsto γ atBot (𝓝 p)) :
    ∃ T, (∀ i, ε i = -1 → e (γ T) i = 0) ∧
      ∀ t ≤ T, γ t ∈ e.source ∧ e (γ t) = Real.exp (t - T) • e (γ T) := by
  obtain ⟨T, hT⟩ := eventually_atBot.1 (hlim.eventually (e.open_source.mem_nhds hp))
  have heq : ∀ t ≤ T, e (γ t) = expDiag ε (t - T) (e (γ T)) := fun t ht =>
    he.eq_expDiag hγ fun r hr => hT r ((mem_uIcc.1 hr).elim (fun h => by linarith [h.2])
      fun h => h.2)
  have hzero : ∀ i, ε i = -1 → e (γ T) i = 0 := fun i hi => by
    by_contra hne
    have hlim' : Tendsto (fun t => e (γ t) i) atBot (𝓝 0) := by
      have := ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.tendsto (e p)).comp
        (((e.continuousAt hp).tendsto).comp hlim)
      rw [h0] at this
      simpa [Function.comp_def] using this
    obtain ⟨t, ht1, ht2⟩ := ((hlim'.eventually (ball_mem_nhds 0 (abs_pos.2 hne))).and
      (eventually_le_atBot T)).exists
    replace ht1 : |e (γ t) i| < |e (γ T) i| := by simpa using ht1
    rw [heq t ht2] at ht1
    simp only [expDiag, PiLp.toLp_apply, hi, abs_mul, Real.abs_exp] at ht1
    nlinarith [Real.one_le_exp (show (0 : ℝ) ≤ -1 * (t - T) by linarith), abs_nonneg (e (γ T) i)]
  refine ⟨T, hzero, fun t ht => ⟨hT t ht, ?_⟩⟩
  rw [heq t ht, expDiag_eq_smul (c := 1) fun i => ?_, one_mul]
  rcases hε i with h | h
  exacts [Or.inl h, Or.inr (hzero i h)]

omit [IsManifold (𝓡 3) ∞ M] in
/-- The opposite field is linear with the opposite exponents. -/
theorem IsLinearIn.neg (he : IsLinearIn w e ε) :
    IsLinearIn (-w) e fun i => -ε i := by
  refine ⟨he.1, fun q hq => ?_⟩
  show mfderiv (𝓡 3) (𝓡 3) e q (-w q) = _
  rw [map_neg]
  show -(show R3 from mfderiv (𝓡 3) (𝓡 3) e q (w q)) = _
  rw [he.2 q hq]
  ext i
  simp

omit [IsManifold (𝓡 3) ∞ M] in
/-- **The forward ray.**  A trajectory which tends forwards to a zero with a linear chart and
exponents `±1` lies in the end on a straight ray of the stable coordinates. -/
theorem exists_ray_atTop (he : IsLinearIn w e ε) (hε : ∀ i, ε i = 1 ∨ ε i = -1) {p : M}
    (hp : p ∈ e.source) (h0 : e p = 0) (hγ : IsMIntegralCurve γ w)
    (hlim : Tendsto γ atTop (𝓝 p)) :
    ∃ T, (∀ i, ε i = 1 → e (γ T) i = 0) ∧
      ∀ t, T ≤ t → γ t ∈ e.source ∧ e (γ t) = Real.exp (T - t) • e (γ T) := by
  obtain ⟨T, hT0, hT⟩ := exists_ray_atBot he.neg (fun i => (hε i).symm.imp (by simp [·]) (by simp [·]))
    hp h0 (γ := γ ∘ fun t => t * -1) (by
      have := hγ.comp_mul (-1)
      rwa [neg_one_smul] at this) (by
      have := hlim.comp tendsto_neg_atBot_atTop
      simpa [Function.comp_def] using this)
  refine ⟨-T, fun i hi => ?_, fun t ht => ?_⟩
  · simpa using hT0 i (by simp [hi])
  · have := hT (-t) (by linarith)
    simpa [sub_eq_add_neg, add_comm] using this

end SpinClass

end FloerAnalysis
