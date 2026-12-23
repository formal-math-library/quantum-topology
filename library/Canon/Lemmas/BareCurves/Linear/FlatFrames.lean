/-
Flat frames of the normal bundle of a holomorphic curve.
-/
import Canon.Lemmas.BareCurves.Linear.BoundaryFrames
import Canon.Lemmas.BareCurves.Linear.BundleFunctions
import Canon.Lemmas.BareCurves.Linear.ChartChange
import Canon.Lemmas.BareCurves.Linear.NormalBundle
import Canon.Lemmas.BareCurves.Linear.Summand
import Canon.Lemmas.BareCurves.Linear.VolumeForms

/-!
# Flat frames of the normal bundle

The normal bundle of a compact immersed holomorphic curve with boundary on a totally real threefold
has a real section `e` without zeros.  With a complex volume form, its complement is the bundle of
the differentials of coordinates.  So there is a Cauchy-Riemann operator of the normal bundle that
kills `e` and the sections that belong to coordinates.

## Main results

* `BareCurves.IsSummand.exists_section`: the section without zeros.
* `BareCurves.IsSummand.exists_dualSection`: the section that belongs to a coordinate.
* `BareCurves.exists_flatFrames`: the operator.
-/

open Function Manifold Module Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type*}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {S : Type*} [TopologicalSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [BorderedRiemannSurface S] {M : Type*}
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} {i : M → X} {u : S → X}
  {Ω : S → E [⋀^Fin 3]→L[ℝ] ℂ} {π : S → E →L[ℝ] E} {n : ℕ} {a : S → E →L[ℝ] (Fin n → ℂ)}
  {b : S → (Fin n → ℂ) →L[ℝ] E}

private theorem smul_eq_re_add_im {V : Type*} [AddCommGroup V] [Module ℂ V] (c : ℂ) (x : V) :
    c • x = c.re • x + c.im • Complex.I • x := by
  conv_lhs => rw [← Complex.re_add_im c, add_smul, mul_smul]
  rfl

omit [BorderedRiemannSurface S] in
/-- A normal vector is determined by its parts for a linear form and a volume form. -/
theorem IsRealVolume.eq_zero (hΩ : IsRealVolume J i u Ω) (h : IsSummand J i u π a b)
    (hu : IsBorderedCurve J i u) (hπ : ∀ p x, π p x = 0 ↔ x ∈ range (curveDeriv (E := E) u p))
    {p : S} {v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0) {x y : Fin n → ℂ} (hx : a p (b p x) = x)
    (hy : a p (b p y) = y) {μ : (Fin n → ℂ) →L[ℂ] ℂ} (hμx : μ x = 1) (hμy : μ y = 0)
    (h0 : Ω p ![curveDeriv u p v, b p x, b p y] = 0) : y = 0 := by
  by_contra hy0
  refine hΩ.apply_ne_zero hu.finrank_eq p (fun c d hcd => ?_) h0
  have hau : ∀ v, a p (curveDeriv u p v) = 0 := fun v => by
    rw [← (h.apply_apply p _).2.1, (hπ p _).2 (mem_range_self v), map_zero]
  have h1 := congrArg (a p) hcd
  simp only [Fin.sum_univ_three, map_add, map_smul, (h.apply_apply p _).2.2, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, hau, hx, hy, smul_zero, zero_add, map_zero] at h1
  have h2 (k : Fin 3) (z : Fin n → ℂ) : c k • z + d k • Complex.I • z = (⟨c k, d k⟩ : ℂ) • z :=
    (smul_eq_re_add_im ⟨c k, d k⟩ z).symm
  rw [h2, h2] at h1
  have h3 : (⟨c 1, d 1⟩ : ℂ) = 0 := by
    have h3 := congrArg μ h1
    rwa [map_add, ContinuousLinearMap.map_smul μ, ContinuousLinearMap.map_smul μ, hμx, hμy,
      smul_zero, add_zero, smul_eq_mul, mul_one, map_zero] at h3
  rw [h3, zero_smul, zero_add] at h1
  have h4 := (smul_eq_zero.1 h1).resolve_right hy0
  obtain ⟨hc1, hd1⟩ : c 1 = 0 ∧ d 1 = 0 := ⟨congrArg Complex.re h3, congrArg Complex.im h3⟩
  obtain ⟨hc2, hd2⟩ : c 2 = 0 ∧ d 2 = 0 := ⟨congrArg Complex.re h4, congrArg Complex.im h4⟩
  have h5 : curveDeriv (E := E) u p (c 0 • v + d 0 • turn v) = 0 := by
    rw [← hcd, Fin.sum_univ_three]
    simp [hu.isHolomorphic, hc1, hd1, hc2, hd2]
  have h6 := congrArg planeEquiv ((map_eq_zero_iff _ (hu.injective p)).1 h5)
  rw [map_add, map_smul, map_smul, planeEquiv_turn, ← smul_eq_mul, ← smul_eq_re_add_im ⟨c 0, d 0⟩,
    map_zero, smul_eq_zero] at h6
  have h7 := h6.resolve_right (planeEquiv.map_ne_zero_iff.2 hv)
  refine ⟨funext fun k => ?_, funext fun k => ?_⟩
  · fin_cases k
    exacts [congrArg Complex.re h7, hc1, hc2]
  · fin_cases k
    exacts [congrArg Complex.im h7, hd1, hd2]

/-- **A real section without zeros** of the normal bundle, and a dual linear form that is real at
the boundary. -/
theorem IsSummand.exists_section [CompactSpace S] (h : IsSummand J i u π a b)
    (hu : IsBorderedCurve J i u)
    (hπ : ∀ p x, π p x = 0 ↔ x ∈ range (curveDeriv (E := E) u p)) :
    ∃ (e : S → Fin n → ℂ) (μ : S → (Fin n → ℂ) →L[ℂ] ℂ), e ∈ realFunctions S n ∧
      (∀ p, a p (b p (e p)) = e p) ∧ ContMDiff (𝓡∂ 2) 𝓘(ℝ, (Fin n → ℂ) →L[ℂ] ℂ) ∞ μ ∧
      (∀ p, μ p (e p) = 1) ∧
      ∀ p ∈ (𝓡∂ 2).boundary S, ∀ z : Fin n → ℂ, (∀ k, (z k).im = 0) → (μ p z).im = 0 := by
  have : SecondCountableTopology (EuclideanHalfSpace 2) :=
    inferInstanceAs (SecondCountableTopology {x : EuclideanSpace ℝ (Fin 2) // 0 ≤ x 0})
  have : SecondCountableTopology S :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 2) S
  have haba : ∀ p v, a p (b p (a p v)) = a p v := fun p v => by
    rw [(h.apply_apply p v).1, (h.apply_apply p v).2.1]
  obtain ⟨w, hw, hwb⟩ := hu.exists_transverseField
  have hB : IsClosed ((𝓡∂ 2).boundary S) := (𝓡∂ 2).isClosed_boundary (n := ∞) (by simp)
  obtain ⟨χ, hχs, hχ, -⟩ := hB.isOpen_compl.exists_contMDiff_support_eq (n := ⊤) (𝓡∂ 2)
  have hχ0 : ∀ p, χ p ≠ 0 ↔ p ∉ (𝓡∂ 2).boundary S := fun p => Set.ext_iff.1 hχs p
  have hL : ∀ c, ContMDiff (𝓡∂ 2) 𝓘(ℝ, Fin n → ℂ) ∞ fun p => a p (b p c) := fun c =>
    h.contMDiff _ (h.isSmoothAlong _ (contMDiff_const (c := c)))
  have hz := h.contMDiff w hw
  obtain ⟨c, hc⟩ := (dense_setOf_forall_add_smul_ne_zero (I := 𝓡∂ 2)
    (L := fun p => (a p).comp (b p)) (fun c => (hL c).of_le (by simp)) (hz.of_le (by simp))
    (hχ.of_le (by simp)) (fun p hp => (𝓡∂ 2).compl_boundary (M := S) ▸ (hχ0 p).1 hp)
    fun p _ => by
      have h1 : LinearMap.range (a p).toLinearMap ≤
          LinearMap.range ((a p).comp (b p)).toLinearMap := by
        rintro _ ⟨v, rfl⟩
        exact ⟨a p v, haba p v⟩
      have h2 : LinearMap.ker (a p).toLinearMap ≤
          LinearMap.range (curveDeriv (E := E) u p).toLinearMap := fun v hv =>
        (hπ p v).1 (by rw [← (h.apply_apply p v).1, show a p v = 0 from hv, map_zero])
      have h3 := (a p).toLinearMap.finrank_range_add_finrank_ker
      have h4 := (Submodule.finrank_mono h2).trans (LinearMap.finrank_range_le _)
      have h5 := Submodule.finrank_mono h1
      rw [hu.finrank_eq] at h3
      rw [finrank_euclideanSpace_fin] at h4 ⊢
      omega).nonempty
  let e : S → Fin n → ℂ := fun p => a p (w p) + χ p • a p (b p c)
  have he : ContMDiff (𝓡∂ 2) 𝓘(ℝ, Fin n → ℂ) ∞ e := hz.add (hχ.smul (hL c))
  have heb : ∀ p ∈ (𝓡∂ 2).boundary S, e p = a p (w p) := fun p hp => by
    have h1 : χ p = 0 := by
      by_contra h1
      exact (hχ0 p).1 h1 hp
    simp [e, h1]
  have he0 : ∀ p, e p ≠ 0 := fun p => by
    by_cases hp : p ∈ (𝓡∂ 2).boundary S
    · rw [heb p hp]
      intro h1
      obtain ⟨m, hm⟩ := hu.mapsTo hp
      exact (hwb p hp m hm).2 ((hπ p _).1 (by rw [← (h.apply_apply p _).1, h1, map_zero]))
    · exact hc p ((hχ0 p).2 hp)
  have her : ∀ p ∈ (𝓡∂ 2).boundary S, ∀ k, (e p k).im = 0 := fun p hp k => by
    obtain ⟨m, hm⟩ := hu.mapsTo hp
    obtain ⟨v, hv⟩ := (hwb p hp m hm).1
    rw [heb p hp, ← hv]
    exact (h.real p hp m hm).1 v k
  let t : S → Set ((Fin n → ℂ) →L[ℂ] ℂ) := fun p => {μ | μ (e p) = 1 ∧ (p ∈ (𝓡∂ 2).boundary S →
    ∀ z : Fin n → ℂ, (∀ k, (z k).im = 0) → (μ z).im = 0)}
  have ht : ∀ p, Convex ℝ (t p) := fun p μ hμ ν hν r s _ _ hrs => by
    refine ⟨?_, fun hp z hz => ?_⟩
    · simp [hμ.1, hν.1, ← Complex.ofReal_add, hrs]
    · simp [hμ.2 hp z hz, hν.2 hp z hz]
  obtain ⟨μ, hμ⟩ := exists_contMDiffMap_forall_mem_convex_of_local (𝓡∂ 2) (n := ⊤) ht fun p₀ => by
    obtain ⟨k, hk⟩ := Function.ne_iff.1 (he0 p₀)
    have hek : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ fun p => e p k := contMDiff_pi_space.1 he k
    refine ⟨{p | e p k ≠ 0}, (isOpen_ne.preimage hek.continuous).mem_nhds hk,
      fun p => (e p k)⁻¹ • ContinuousLinearMap.proj k, contMDiffOn_complex_smul (fun p hp =>
        ((contDiffAt_inv ℝ hp).contMDiffAt.comp p (hek p)).contMDiffWithinAt) contMDiffOn_const,
      fun p hp => ⟨?_, fun h1 z hz => ?_⟩⟩
    · simp [inv_mul_cancel₀ (show e p k ≠ 0 from hp)]
    · simp [hz k, her p h1 k]
  exact ⟨e, μ, ⟨he, her⟩, fun p => by simp only [e, map_add, map_smul, haba], μ.contMDiff,
    fun p => (hμ p).1, fun p hp => (hμ p).2 hp⟩

/-- **A second section** of the normal bundle, on which the volume form is the differential of the
coordinate at `q`. -/
theorem IsSummand.exists_dualSection (h : IsSummand J i u π a b)
    (hu : IsBorderedCurve J i u) (hπ : ∀ p x, π p x = 0 ↔ x ∈ range (curveDeriv (E := E) u p))
    (hΩ : IsRealVolume J i u Ω) {e : S → Fin n → ℂ} {μ : S → (Fin n → ℂ) →L[ℂ] ℂ}
    (he : e ∈ realFunctions S n) (hae : ∀ p, a p (b p (e p)) = e p)
    (hμ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, (Fin n → ℂ) →L[ℂ] ℂ) ∞ μ) (hμe : ∀ p, μ p (e p) = 1)
    (hμr : ∀ p ∈ (𝓡∂ 2).boundary S, ∀ z : Fin n → ℂ, (∀ k, (z k).im = 0) → (μ p z).im = 0)
    (q : S) : ∃ f ∈ realFunctions S n, (∀ p, a p (b p (f p)) = f p) ∧ (∀ p, μ p (f p) = 0) ∧
      ∀ᶠ p in 𝓝 q, ∀ v,
        Ω p ![curveDeriv u p v, b p (e p), b p (f p)] = chartDeriv q p v := by
  have haba : ∀ p v, a p (b p (a p v)) = a p v := fun p v => by
    rw [(h.apply_apply p v).1, (h.apply_apply p v).2.1]
  have hker : ∀ p x, a p x = 0 → x ∈ range (curveDeriv (E := E) u p) := fun p x hx =>
    (hπ p x).1 (by rw [← (h.apply_apply p x).1, hx, map_zero])
  -- a vector that is not a multiple of the section
  obtain ⟨x, hx, hxq⟩ : ∃ x : E,
      (q ∈ (𝓡∂ 2).boundary S → ∃ m, i m = u q ∧ ∃ v, x = threefoldDeriv i m v) ∧
      a q x - μ q (a q x) • e q ≠ 0 := by
    by_contra! h0
    by_cases hq : q ∈ (𝓡∂ 2).boundary S
    · obtain ⟨m, hm⟩ := hu.mapsTo hq
      have h1 (v) := h0 (threefoldDeriv i m v) fun _ => ⟨m, hm, v, rfl⟩
      let Φ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := Complex.reCLM.comp
        (((μ q).restrictScalars ℝ).comp ((a q).comp (threefoldDeriv i m)))
      have h2 := hu.two_le_finrank_range hq hm (Φ := Φ) fun v hv => hker q _ (by
        have h3 : μ q (a q (threefoldDeriv i m v)) = 0 :=
          Complex.ext hv (hμr q hq _ ((h.real q hq m hm).1 v))
        simpa [h3] using h1 v)
      have h3 := Submodule.finrank_le (LinearMap.range Φ.toLinearMap)
      rw [finrank_self] at h3
      omega
    · have h1 (x) := h0 x fun h => absurd h hq
      let Φ : E →L[ℝ] ℂ := ((μ q).restrictScalars ℝ).comp (a q)
      have h2 : LinearMap.ker Φ.toLinearMap ≤
          LinearMap.range (curveDeriv (E := E) u q).toLinearMap := fun x hx => hker q x (by
        have h3 : μ q (a q x) = 0 := hx
        simpa [h3] using h1 x)
      have h3 := Φ.toLinearMap.finrank_range_add_finrank_ker
      have h4 := (Submodule.finrank_mono h2).trans (LinearMap.finrank_range_le _)
      have h5 := Submodule.finrank_le (LinearMap.range Φ.toLinearMap)
      rw [hu.finrank_eq] at h3
      rw [finrank_euclideanSpace_fin] at h4
      rw [Complex.finrank_real_complex] at h5
      omega
  obtain ⟨w, hw, rfl, hwb⟩ := exists_field_eq hu hx
  -- the section
  let s : S → Fin n → ℂ := fun p => a p (w p) - μ p (a p (w p)) • e p
  have haw := h.contMDiff w hw
  have hμa : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ fun p => μ p (a p (w p)) :=
    ((isBoundedBilinearMap_apply (𝕜 := ℂ)).contDiff.restrict_scalars ℝ).contMDiff.comp
      (hμ.prodMk_space haw)
  have hs : ContMDiff (𝓡∂ 2) 𝓘(ℝ, Fin n → ℂ) ∞ s :=
    haw.sub ((contDiff_smul (𝕜 := ℝ) (𝕜' := ℂ)).contMDiff.comp (hμa.prodMk_space he.1))
  have hbc (p) (c : ℂ) (z : Fin n → ℂ) :
      b p (c • z) = c.re • b p z + c.im • structureAt J (u p) (b p z) := by
    rw [smul_eq_re_add_im, map_add, map_smul, map_smul, (h.proj_apply p z).2]
  have hac (p) (c : ℂ) (z : Fin n → ℂ) : a p (b p (c • z)) = c • a p (b p z) := by
    rw [hbc, map_add, map_smul, map_smul, (h.apply_apply p _).2.2, ← smul_eq_re_add_im]
  have has (p) : a p (b p (s p)) = s p := by
    simp only [s, map_sub, haba, hac, hae]
  have hμs (p) : μ p (s p) = 0 := by
    simp only [s]
    rw [map_sub, ContinuousLinearMap.map_smul (μ p), hμe, smul_eq_mul, mul_one, sub_self]
  have hawr : ∀ p ∈ (𝓡∂ 2).boundary S, ∀ k, (a p (w p) k).im = 0 := fun p hp k => by
    obtain ⟨m, hm, v, hv⟩ := hwb p hp
    rw [hv]
    exact (h.real p hp m hm).1 v k
  have hsr : ∀ p ∈ (𝓡∂ 2).boundary S, ∀ k, (s p k).im = 0 := fun p hp k => by
    simp [s, hawr p hp k, he.2 p hp k, hμr p hp _ (hawr p hp)]
  obtain ⟨V, hV, hVq⟩ := exists_unitField q
  have hduV := isSmoothAlong_curveDeriv hu.contMDiff hV
  let g : S → ℂ := fun p => Ω p ![curveDeriv u p (V p), b p (e p), b p (s p)]
  have hg : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ g := by
    refine (hΩ.contMDiff ![fun p => curveDeriv u p (V p), fun p => b p (e p), fun p => b p (s p)]
      fun k => ?_).congr fun p => congrArg (Ω p) (funext fun k => ?_)
    · fin_cases k
      exacts [hduV, h.isSmoothAlong _ he.1, h.isSmoothAlong _ hs]
    · fin_cases k <;> rfl
  have hgq : g q ≠ 0 := fun h0 => hxq (hΩ.eq_zero h hu hπ (fun h1 => ?_) (hae q) (has q) (hμe q)
    (hμs q) h0)
  swap
  · have h2 := chartDeriv_unitVector (mem_extChartAt_source (I := 𝓡∂ 2) q)
    rw [← hVq.self_of_nhds.2, h1, map_zero] at h2
    exact zero_ne_one h2
  have hππ (p x) : π p (π p x) = π p x := by
    rw [← (h.apply_apply p (π p x)).1, (h.apply_apply p x).2.1, (h.apply_apply p x).1]
  have hgr : ∀ᶠ p in 𝓝 q, p ∈ (𝓡∂ 2).boundary S → (g p).im = 0 := by
    filter_upwards [hVq] with p h1 hp
    have h2 (z : Fin n → ℂ) (hz : ∀ k, (z k).im = 0) {m : M} (hm : i m = u p) :
        ∃ v, b p z = π p (threefoldDeriv i m v) := by
      obtain ⟨v, hv⟩ := (h.real p hp m hm).2 fun k => (z k).re
      exact ⟨v, hv ▸ congrArg (b p) (funext fun k => Complex.ext rfl (hz k))⟩
    obtain ⟨m, hm⟩ := hu.mapsTo hp
    obtain ⟨v₀, h3⟩ := hu.exists_threefoldDeriv_eq hp hm
    obtain ⟨v₁, h4⟩ := h2 _ (he.2 p hp) hm
    obtain ⟨v₂, h5⟩ := h2 _ (hsr p hp) hm
    obtain ⟨r, -, h6⟩ := exists_tangentCoordChange_single (p := q) (q := p)
      (by rw [← extChartAt_source (𝓡∂ 2)]; exact h1.1) hp
    have h7 : V p = r • EuclideanSpace.single 1 1 := by
      have h8 : planeEquiv.symm 1 = (EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 2)) := by
        rw [ContinuousLinearEquiv.symm_apply_eq, planeEquiv_apply]
        apply Complex.ext <;> simp
      rw [h1.2, unitVector, h8, h6]
      ext k
      fin_cases k <;> simp
    have h8 := hΩ.im_eq_zero p hp m hm ![r • v₀, v₁, v₂]
    simp only [g]
    rw [h4, h5, hΩ.apply_proj hu hπ hππ, h7, map_smul, ← h3, ← map_smul, ← h8]
    refine congrArg (fun w => (Ω p w).im) (funext fun k => ?_)
    fin_cases k <;> rfl
  obtain ⟨χ, -, hχ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡∂ 2) q).mem_iff.1
    (hgr.and (hg.continuous.continuousAt.eventually_ne hgq))
  refine ⟨fun p => χ p • (g p)⁻¹ • s p, ⟨fun p => contMDiffAt_smul_of_tsupport χ.contMDiffAt
    fun hp => ?_, fun p hp k => ?_⟩, fun p => ?_, fun p => ?_, ?_⟩
  · exact (contDiff_smul (𝕜 := ℝ) (𝕜' := ℂ)).contMDiff.contMDiffAt.comp p
      (((contDiffAt_inv ℝ (hχ hp).2).contMDiffAt.comp p (hg p)).prodMk_space (hs p))
  · by_cases h1 : p ∈ tsupport χ
    · simp [hsr p hp k, (hχ h1).1 hp]
    · simp [image_eq_zero_of_notMem_tsupport h1]
  · rw [map_smul, map_smul, hac, has]
  · rw [ContinuousLinearMap.map_smul_of_tower, ContinuousLinearMap.map_smul (μ p), hμs, smul_zero,
      smul_zero]
  · filter_upwards [χ.eventuallyEq_one, hVq, hg.continuous.continuousAt.eventually_ne hgq]
      with p h1 h2 h3 v
    rw [h1, Pi.one_apply, one_smul]
    have h4 := hΩ.apply_update_smul p ![curveDeriv u p v, b p (e p), b p (s p)] 2 (g p)⁻¹
    have h7 : Ω p ![curveDeriv u p v, b p (e p), b p (s p)] = chartDeriv q p v * g p := by
      rw [hΩ.apply_eq_mul hu h2.1, ← h2.2]
    rw [h7, mul_comm, mul_assoc, mul_inv_cancel₀ h3, mul_one] at h4
    refine Eq.trans (congrArg (Ω p) (funext fun k => ?_)) h4
    fin_cases k
    exacts [rfl, rfl, hbc p _ _]

omit [FiniteDimensional ℝ E] [BorderedRiemannSurface S] in
/-- The vectors without a normal part are the tangent vectors of the curve. -/
theorem neg_comp_apply_eq_zero_iff {I : S → E →L[ℝ] E} (hI : IsNormalRotation J u I)
    (p : S) (x : E) : (-(I p).comp (I p)) x = 0 ↔ x ∈ range (curveDeriv (E := E) u p) := by
  rw [← (hI.2 p x).1]
  refine ⟨fun h => ?_, fun h => by simp [h]⟩
  have h1 := (hI.2 p x).2.1
  rw [show I p (I p x) = 0 from neg_eq_zero.1 h, map_zero] at h1
  exact neg_eq_zero.1 h1.symm

/-- **Flat frames.** The normal bundle has an operator with flat frames near all points, on which
the volume form is the differential of the coordinate. -/
theorem exists_flatFrames [CompactSpace S] {I : S → E →L[ℝ] E} (hu : IsBorderedCurve J i u)
    (hI : IsNormalRotation J u I) (hΩ : IsRealVolume J i u Ω) :
    ∃ A ∈ bundlePotentials J u (fun p => -(I p).comp (I p)), ∀ q : S, ∃ e : Fin 2 → S → E,
      (∀ k, e k ∈ normalSections u i I) ∧ ∀ᶠ p in 𝓝 q,
        (∀ k, bundleOperator J u (fun p => -(I p).comp (I p)) A (e k) p = 0 ∧
          bundleOperator J u (fun p => -(I p).comp (I p)) A
            (fun r => structureAt J (u r) (e k r)) p = 0) ∧
        ∀ v, Ω p ![curveDeriv u p v, e 0 p, e 1 p] = chartDeriv q p v := by
  obtain ⟨hsub, hsec, -⟩ := isSubbundle_normal hu hI
  have hker := neg_comp_apply_eq_zero_iff hI
  rw [hsec]
  obtain ⟨n, a, b, ha, hb, hab, hba, hr⟩ := exists_isSummand hu hsub
  have h : IsSummand J i u (fun p => -(I p).comp (I p)) a b := ⟨ha, hb, hab, hba, hr⟩
  obtain ⟨e, μ, he, hae, hμ, hμe, hμr⟩ := h.exists_section hu hker
  choose f hf hfa hμf hΩf using h.exists_dualSection hu hker hΩ he hae hμ hμe hμr
  choose V hV hVq using fun q : S => exists_unitField q
  obtain ⟨B, -, -, hBD, -⟩ := h.exists_potential hu hsub (A := 0) fun w _ =>
    (formSpace hu _).zero_mem
  have hac (p) (c : ℂ) (z : Fin n → ℂ) :
      b p (c • z) = c.re • b p z + c.im • structureAt J (u p) (b p z) := by
    rw [smul_eq_re_add_im, map_add, map_smul, map_smul, (hba p z).2]
  have hVq' (q) : ∀ᶠ p in 𝓝 q, V q p ≠ 0 := by
    filter_upwards [hVq q] with p h1 h2
    have h3 := chartDeriv_unitVector h1.1
    rw [← h1.2, h2, map_zero] at h3
    exact zero_ne_one h3
  -- the second coordinate in the chart at `q`
  let ν : S → S → (Fin n → ℂ) →L[ℝ] ℂ := fun q p =>
    ((Ω p).toContinuousMultilinearMap.toContinuousLinearMap
      ![curveDeriv u p (V q p), b p (e p), 0] 2).comp (b p)
  have hν (q p z) : ν q p z = Ω p ![curveDeriv u p (V q p), b p (e p), b p z] :=
    congrArg (Ω p) (by funext k; fin_cases k <;> simp)
  have hνc (q p) (c : ℂ) (z) : ν q p (c • z) = c * ν q p z := by
    have h1 := hΩ.apply_update_smul p ![curveDeriv u p (V q p), b p (e p), b p z] 2 c
    rw [hν, hν, ← h1]
    refine congrArg (Ω p) (funext fun k => ?_)
    fin_cases k
    exacts [rfl, rfl, hac p _ _]
  have key (q) : ∀ᶠ p in 𝓝 q, ∀ z v, ν p p z • dbar (f p) p v = ν q p z • dbar (f q) p v := by
    filter_upwards [(hVq q).eventually_nhds, (hVq' q).eventually_nhds, (hΩf q).eventually_nhds]
      with p h1 h2 h3 z v
    obtain ⟨t, L, h4, h5, h6⟩ := exists_chartDeriv_eq_mul h1.self_of_nhds.1
      (mem_extChartAt_source (I := 𝓡∂ 2) p)
    have h7 : f p =ᶠ[𝓝 p] fun r => t r • f q r := by
      filter_upwards [h1, h2, h3, h4, hΩf p] with r h1 h2 h3 h4 h5
      refine sub_eq_zero.1 (hΩ.eq_zero h hu hker h2 (hae r) ?_ (hμe r) ?_ ?_)
      · have h8 (c : ℂ) (z : Fin n → ℂ) : a r (b r (c • z)) = c • a r (b r z) := by
          rw [hac, map_add, map_smul, map_smul, (hab r _).2.2, ← smul_eq_re_add_im]
        rw [map_sub, map_sub, h8, hfa, hfa]
      · rw [map_sub, ContinuousLinearMap.map_smul (μ r), hμf, hμf, smul_zero, sub_zero]
      · rw [← hν q r, map_sub, hνc, hν, hν, h3, h5, h4, sub_self]
    have h8 : dbar (f p) p v = t p • dbar (f q) p v := by
      rw [← dbar_smul_apply h5 h6 ((hf q).1.mdifferentiable (by simp) p), dbar, dbar, h7.mfderiv_eq]
    have h9 : ν q p z = t p * ν p p z := by
      rw [hν, hν, hΩ.apply_eq_mul hu (mem_extChartAt_source (I := 𝓡∂ 2) p), h4.self_of_nhds,
        h1.self_of_nhds.2, chartDeriv_unitVector h1.self_of_nhds.1, mul_one, (hVq p).self_of_nhds.2]
    rw [h8, h9, smul_smul, mul_comm]
  let A : S → E →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] E := fun p =>
    -(ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin 2)) (Fin n → ℂ) E (b p)).comp
      ((((μ p).restrictScalars ℝ).smulRight (dbar e p) + (ν p p).smulRight (dbar (f p) p) +
        B p).comp (a p))
  have hA (p x v) : A p x v = -b p (μ p (a p x) • dbar e p v + ν p p (a p x) • dbar (f p) p v +
      B p (a p x) v) := rfl
  have h0 : (0 : S → E →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] E) ∈
      bundlePotentials J u (fun p => -(I p).comp (I p)) := fun w _ => (formSpace hu _).zero_mem
  refine ⟨A, fun w hw => ?_, fun q => ⟨![fun p => b p (e p), fun p => b p (f q p)], fun k => ?_,
    ?_⟩⟩
  · have hz := h.contMDiff w hw
    let G : S → EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin n → ℂ) := fun p =>
      μ p (a p (w p)) • dbar e p + ν p p (a p (w p)) • dbar (f p) p
    have hG : G ∈ antilinearForms S n := by
      refine ⟨fun v₀ => ?_, fun p v => ?_⟩
      · have h1 : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ fun p => μ p (a p (w p)) :=
          ((isBoundedBilinearMap_apply (𝕜 := ℂ)).contDiff.restrict_scalars ℝ).contMDiff.comp
            (hμ.prodMk_space hz)
        have h2 : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ fun p => ν v₀.1 p (a p (w p)) := by
          refine (hΩ.contMDiff ![fun p => curveDeriv u p (V v₀.1 p), fun p => b p (e p),
            fun p => b p (a p (w p))] fun k => ?_).congr fun p => ?_
          · fin_cases k
            exacts [isSmoothAlong_curveDeriv hu.contMDiff (hV v₀.1), hb _ he.1, hb _ hz]
          · rw [hν]
            refine congrArg (Ω p) (funext fun k => ?_)
            fin_cases k <;> rfl
        have h3 {c : S → ℂ} {F : S → EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin n → ℂ)}
            (hc : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ c) (hF : F ∈ antilinearForms S n) :
            ContMDiff (𝓡∂ 2).tangent 𝓘(ℝ, Fin n → ℂ) ∞
              fun v : TangentBundle (𝓡∂ 2) S => c v.1 • F v.1 v.2 :=
          (contDiff_smul (𝕜 := ℝ) (𝕜' := ℂ)).contMDiff.comp
            ((hc.comp contMDiff_tangentProj).prodMk_space hF.1)
        refine (((h3 h1 (dbar_mem_antilinearForms he.1)).add
          (h3 h2 (dbar_mem_antilinearForms (hf v₀.1).1))) v₀).congr_of_eventuallyEq ?_
        filter_upwards [(contMDiff_tangentProj v₀).continuousAt.eventually (key v₀.1)] with v hv
        exact congrArg (μ v.1 (a v.1 (w v.1)) • dbar e v.1 v.2 + ·) (hv _ _)
      · simp only [G, add_apply, smul_apply,
          (dbar_mem_antilinearForms he.1).2, (dbar_mem_antilinearForms (hf p).1).2, smul_add]
        rw [smul_comm, smul_comm (ν p p _)]
    have h1 := sub_mem (h.toBundleForm hu (⟨_, dbar_mem_antilinearForms hz⟩ - ⟨G, hG⟩)).2
      (bundleOperator_mem hu hsub h0 (h.isSmoothAlong _ hz))
    refine (congrArg (· ∈ bundleForms J u fun p => -(I p).comp (I p)) (funext fun p =>
      ContinuousLinearMap.ext fun v => ?_)).mpr h1
    have h2 : b p (dbar (fun p => a p (w p)) p v - G p v) -
      bundleOperator J u (fun p => -(I p).comp (I p)) 0 (fun p => b p (a p (w p))) p v =
        -b p (G p v + B p (a p (w p)) v) := by
      rw [← hBD _ hz, ← map_sub, ← map_neg]
      congr 1
      abel
    exact h2.symm
  · fin_cases k
    exacts [(h.toSection hu ⟨e, he⟩).2, (h.toSection hu ⟨f q, hf q⟩).2]
  · filter_upwards [key q, hVq q, hΩf q] with p h1 h2 h3
    have h4 (z : S → Fin n → ℂ) (hz : ContMDiff (𝓡∂ 2) 𝓘(ℝ, Fin n → ℂ) ∞ z)
        (haz : ∀ p, a p (b p (z p)) = z p)
        (hC : ∀ v, μ p (z p) • dbar e p v + ν q p (z p) • dbar (f q) p v = dbar z p v) :
        bundleOperator J u (fun p => -(I p).comp (I p)) A (fun r => b r (z r)) p = 0 :=
      ContinuousLinearMap.ext fun v => by
        have h5 : bundleOperator J u (fun p => -(I p).comp (I p)) A (fun r => b r (z r)) p v =
            bundleOperator J u (fun p => -(I p).comp (I p)) 0 (fun r => b r (z r)) p v +
              A p (b p (z p)) v := by simp [bundleOperator]
        rw [h5, ← hBD z hz, hA, haz, h1, hC, add_neg_cancel]
        rfl
    have h6 (z : S → Fin n → ℂ) (hz : ContMDiff (𝓡∂ 2) 𝓘(ℝ, Fin n → ℂ) ∞ z)
        (haz : ∀ p, a p (b p (z p)) = z p)
        (hC : ∀ v, μ p (z p) • dbar e p v + ν q p (z p) • dbar (f q) p v = dbar z p v) :
        bundleOperator J u (fun p => -(I p).comp (I p)) A (fun r => b r (z r)) p = 0 ∧
          bundleOperator J u (fun p => -(I p).comp (I p)) A
            (fun r => structureAt J (u r) (b r (z r))) p = 0 := by
      refine ⟨h4 z hz haz hC, ?_⟩
      simp only [← (hba _ _).2]
      refine h4 (fun r => Complex.I • z r) ((contDiff_const_smul Complex.I).contMDiff.comp hz)
        (fun r => by rw [(hba r _).2, (hab r _).2.2, haz]) fun v => ?_
      rw [dbar_smul_apply (t := fun _ => Complex.I) (L := 0) (hasMFDerivAt_const _ _) (by simp)
        (hz.mdifferentiable (by simp) p), ← hC, hνc, ContinuousLinearMap.map_smul (μ p),
        smul_eq_mul, mul_smul, mul_smul, smul_add]
    refine ⟨fun k => ?_, h3⟩
    fin_cases k
    · refine h6 e he.1 hae fun v => ?_
      rw [hμe, hν, (Ω p).map_eq_zero_of_eq ![curveDeriv u p (V q p), b p (e p), b p (e p)] (i := 1)
        (j := 2) rfl (by decide), one_smul, zero_smul, add_zero]
    · refine h6 (f q) (hf q).1 (hfa q) fun v => ?_
      rw [hμf, hν, h3, h2.2, chartDeriv_unitVector h2.1, one_smul, zero_smul, zero_add]

end BareCurves
