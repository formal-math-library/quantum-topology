/-
The multiplications on an order along a family with two parameters.
-/
import Canon.InstantonFloer.Closed.Proofs.Cylinder.PointwisePath
import Canon.Lemmas.SeibergWitten.Compactness.FrameFamily

/-!
# Families of multiplications

For multipliers smooth in a parameter of finite dimension, the time and the point, the derivatives
in the time are so too, and where they are constant outside one interval of times the
multiplications on an order are close for close parameters, uniformly in the time.

* `FarTopology.InstantonClosed.Cylinder.contMDiff_timeDeriv_parameter`: the derivatives in time.
* `FarTopology.InstantonClosed.Cylinder.eventually_norm_mulLift_sub_le`: continuity in the
  parameter, uniform in the time.
* `FarTopology.InstantonClosed.Cylinder.exists_familyLift`: the lifts near a parameter.
-/

open Set Module Filter Topology UniformSpace InstantonFloer.Closed
open SpectralFlow (SolvableOperator)
open scoped Manifold ContDiff RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed.Cylinder

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The derivative in the time of a family smooth in a parameter, the time and the point is
smooth in them. -/
theorem contMDiff_timeDeriv_parameter {Z : ℝ → ℝ → M → V}
    (hZ : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 3)) 𝓘(ℝ, V) ∞
      fun p : (ℝ × ℝ) × M => Z p.1.1 p.1.2 p.2) :
    ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 3)) 𝓘(ℝ, V) ∞
      fun p : (ℝ × ℝ) × M => deriv (fun t => Z p.1.1 t p.2) p.1.2 := by
  set X : Fin 1 → (p : (ℝ × ℝ) × M) → TangentSpace (𝓘(ℝ, ℝ × ℝ).prod (𝓡 3)) p :=
    fun _ p => (((0 : ℝ), (1 : ℝ)), (0 : TangentSpace (𝓡 3) p.2)) with hX
  have hXs : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ × ℝ).prod (𝓡 3)).tangent ∞
      fun p => (⟨p, X 0 p⟩ : TangentBundle (𝓘(ℝ, ℝ × ℝ).prod (𝓡 3)) ((ℝ × ℝ) × M)) := by
    have h1 : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ)).tangent ∞
        fun q : ℝ × ℝ => (⟨q, ((0 : ℝ), (1 : ℝ))⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) :=
      contMDiff_vectorSpace_iff_contDiff.2 contDiff_const
    have h2 : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
        fun x : M => (⟨x, 0⟩ : TangentBundle (𝓡 3) M) :=
      Bundle.contMDiff_zeroSection ℝ (TangentSpace (𝓡 3) : M → Type _)
    exact contMDiff_equivTangentBundleProd_symm.comp
      ((h1.comp contMDiff_fst).prodMk (h2.comp contMDiff_snd))
  refine (Manifold.contMDiff_frameDeriv hXs hZ).congr fun p => ?_
  obtain ⟨⟨s, t⟩, x⟩ := p
  have hc : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ × ℝ).prod (𝓡 3))
      (fun τ : ℝ => ((s, τ), x)) t ((ContinuousLinearMap.inr ℝ ℝ ℝ).prod 0) :=
    (((hasFDerivAt_prodMk_right s t).hasMFDerivAt).prodMk (hasMFDerivAt_const x t))
  have h : HasFDerivAt (fun τ : ℝ => Z s τ x) (_ : ℝ →L[ℝ] V) t := hasMFDerivAt_iff_hasFDerivAt.1
    (((hZ (((s, t), x) : (ℝ × ℝ) × M)).mdifferentiableAt (by simp)).hasMFDerivAt.comp t hc)
  exact h.hasDerivAt.deriv

variable [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}

omit [T2Space M] in
/-- The jet norms of a family smooth in parameters of finite dimension are continuous in them. -/
theorem continuous_jetNorm_parameter {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W]
    {P : Type*} [NormedAddCommGroup P] [InnerProductSpace ℝ P]
    (k : ℕ) : ∀ {u : W → M → P},
    ContMDiff (𝓘(ℝ, W).prod (𝓡 3)) 𝓘(ℝ, P) ∞ (fun p : W × M => u p.1 p.2) →
    Continuous fun q => jetNorm e.toFun k (u q) := by
  induction k with
  | zero => exact fun hu => continuous_meanNorm e hu.continuous
  | succ k ih =>
    exact fun hu => (continuous_meanNorm e hu.continuous).add (continuous_finsetSum _ fun a _ =>
      ih (SeibergWitten.contMDiff_frameDeriv_family e.isFrame a hu))

variable [ConnectedSpace M] {A : Form M} {hA : IsConnection A}
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {Z : W → ℝ → M → imaginaryValues →L[ℝ] imaginaryValues}

/-- **Close parameters give close multiplications**, uniformly in the time. -/
theorem eventually_norm_mulLift_sub_le (hZ : ∀ s, IsSmoothFamily (Z s))
    (hZ' : ContMDiff (𝓘(ℝ, W × ℝ).prod (𝓡 3)) 𝓘(ℝ, imaginaryValues →L[ℝ] imaginaryValues) ∞
      fun p : (W × ℝ) × M => Z p.1.1 p.1.2 p.2) {R : ℝ}
    (hl : ∀ s t, t ≤ -R → Z s t = Z s (-R)) (hr : ∀ s t, R ≤ t → Z s t = Z s R) {n : ℕ}
    (hn : 2 ≤ n) (s₀ : W) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in 𝓝 s₀, ∀ t, ‖mulLift (e := e) hA (hZ s) n hn t -
      mulLift (e := e) hA (hZ s₀) n hn t‖ ≤ ε := by
  obtain ⟨C, -, hC⟩ := exists_norm_scaleMap_pointwise_le (e := e) hA hn
  have hbound : ∀ s t, ‖mulLift (e := e) hA (hZ s) n hn t - mulLift (e := e) hA (hZ s₀) n hn t‖ ≤
      C * ∑ k, jetNorm e.toFun n fun x =>
        (Z s t x - Z s₀ t x) (stdOrthonormalBasis ℝ imaginaryValues k) := fun s t => by
    have hsub := ((isJetBounded_mulField (e := e) (Z s t) (contMDiff_slice (hZ s) t)).sub
      (isJetBounded_mulField (Z s₀ t) (contMDiff_slice (hZ s₀) t))).isScaleBounded hA hn
    have he : mulLift (e := e) hA (hZ s) n hn t - mulLift (e := e) hA (hZ s₀) n hn t =
        SolvableOperator.scaleMap hsub :=
      SolvableOperator.ext_embed (hT := solvableOperator_extendedHessianEnd hA) (m := n) fun u => by
        rw [sub_apply, mulLift_embed, mulLift_embed, SolvableOperator.scaleMap_embed,
          LinearMap.sub_apply, map_sub]
    rw [he]
    exact hC _ _ hsub ((contMDiff_slice (hZ s) t).sub (contMDiff_slice (hZ s₀) t)) fun u x => by
      simp [mulField_apply]
  set f : W × ℝ → ℝ := fun q => C * ∑ k, jetNorm e.toFun n fun x =>
    (Z q.1 q.2 x - Z s₀ q.2 x) (stdOrthonormalBasis ℝ imaginaryValues k)
  have hf : Continuous f := by
    refine continuous_const.mul (continuous_finsetSum _ fun k _ =>
      continuous_jetNorm_parameter n ?_)
    have hpair : ContMDiff (𝓘(ℝ, W × ℝ).prod (𝓡 3)) (𝓘(ℝ, W × ℝ).prod (𝓡 3)) ∞
        fun p : (W × ℝ) × M => ((s₀, p.1.2), p.2) :=
      ContMDiff.prodMk (f := fun p : (W × ℝ) × M => ((s₀, p.1.2) : W × ℝ)) (g := Prod.snd)
        ((contDiff_const.prodMk contDiff_snd).comp_contMDiff contMDiff_fst) contMDiff_snd
    have hc := hZ'.comp hpair
    simp only [Function.comp_def] at hc
    exact (ContinuousLinearMap.apply ℝ imaginaryValues
      (stdOrthonormalBasis ℝ imaginaryValues k)).contMDiff.comp (hZ'.sub hc)
  have h0 : ∀ t, f (s₀, t) = 0 := fun t => by simp [f, jetNorm_zero]
  have hK : IsCompact (insert (-R) (insert R (Icc (-R) R)) : Set ℝ) :=
    (isCompact_Icc.insert R).insert (-R)
  have hloc := hK.eventually_forall_of_forall_eventually (x₀ := s₀)
    (P := fun s t => f (s, t) < ε) fun t _ =>
      (hf.tendsto (s₀, t)).eventually (eventually_lt_nhds (by rw [h0]; exact hε))
  have hsame : ∀ t, ∃ τ ∈ (insert (-R) (insert R (Icc (-R) R)) : Set ℝ),
      ∀ s, f (s, t) = f (s, τ) := fun t => by
    by_cases hlt : t ≤ -R
    · exact ⟨-R, mem_insert _ _, fun s => by simp only [f, hl s t hlt, hl s₀ t hlt]⟩
    by_cases hrt : R ≤ t
    · exact ⟨R, mem_insert_of_mem _ (mem_insert _ _),
        fun s => by simp only [f, hr s t hrt, hr s₀ t hrt]⟩
    exact ⟨t, mem_insert_of_mem _ (mem_insert_of_mem _
      ⟨(not_le.1 hlt).le, (not_le.1 hrt).le⟩), fun s => rfl⟩
  refine hloc.mono fun s hs t => ?_
  obtain ⟨τ, hτ, heq⟩ := hsame t
  exact (hbound s t).trans ((heq s).trans_le (hs τ hτ).le)

/-- **The lifts near a parameter**: continuous in the time, bounded with one bound and tending to
those at the parameter uniformly in the time. -/
theorem exists_familyLift (hA : IsConnection A) (hZ : ∀ s, IsSmoothFamily (Z s))
    (hZ' : ContMDiff (𝓘(ℝ, W × ℝ).prod (𝓡 3)) 𝓘(ℝ, imaginaryValues →L[ℝ] imaginaryValues) ∞
      fun p : (W × ℝ) × M => Z p.1.1 p.1.2 p.2) {R : ℝ}
    (hl : ∀ s t, t ≤ -R → Z s t = Z s (-R)) (hr : ∀ s t, R ≤ t → Z s t = Z s R) {n : ℕ}
    (hn : 2 ≤ n) (s₀ : W) :
    ∃ (L : W → ℝ → Completion (PairFields e) →L[ℝ] Completion (PairFields e)) (C : ℝ), 0 ≤ C ∧
      (∀ s, Continuous (L s)) ∧ (∀ᶠ s in 𝓝 s₀, ∀ t, ‖L s t‖ ≤ C) ∧
      (∀ ε > 0, ∀ᶠ s in 𝓝 s₀, ∀ t, ‖L s t - L s₀ t‖ ≤ ε) ∧
      ∀ s t u, L s t ((solvableOperator_extendedHessianEnd hA).embed n u) =
        (solvableOperator_extendedHessianEnd hA).embed n
          (mulField _ (contMDiff_slice (hZ s) t) u) := by
  have hb := fun s => isBddSmooth_zero_mulLift (e := e) (hA := hA) (hZ s) (hl s) (hr s) hn
  obtain ⟨C, hC⟩ := (hb s₀).exists_bound
  have hnear := fun ε (hε : (0 : ℝ) < ε) =>
    eventually_norm_mulLift_sub_le (e := e) (hA := hA) hZ hZ' hl hr hn s₀ hε
  exact ⟨fun s => mulLift hA (hZ s) n hn, C + 1,
    add_nonneg ((norm_nonneg _).trans (hC 0)) zero_le_one, fun s => (hb s).continuous,
    (hnear 1 one_pos).mono fun s hs t =>
      (norm_le_norm_add_norm_sub' _ _).trans (add_le_add (hC t) (hs t)),
    hnear, fun s t u => mulLift_embed _ _ hn t u⟩

end FarTopology.InstantonClosed.Cylinder

end
