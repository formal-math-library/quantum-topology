/-
Primitives of a symplectic form near the points of a compact set.
-/
import Canon.Lemmas.BareCurves.Primitive
import Canon.Lemmas.BareCurves.PrimitiveNear
import Canon.Lemmas.StatementNotions.CurveArea.AreaClass

/-!
# Primitives near the points of a compact set

Near each of its points an embedded symplectic manifold is a smooth retract of the ambient space, so
its form comes from a closed form there, and the relative Poincaré lemma gives a primitive that
vanishes on a closed Lagrangian submanifold.

## Main results

* `BareCurves.exists_hasPrimitiveNear`: primitives near a point.
* `BareCurves.exists_forall_forall_hasPrimitiveNear`: in a compact set, on balls of one size for all
  symplectic forms, and with one constant for each of them.
-/

open Filter Manifold Metric Set Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {w : X → V}

/-- Near each point an immersion has a smooth left inverse. -/
theorem exists_leftInverse_nhds {Y : Type} [TopologicalSpace Y] [ChartedSpace V Y]
    {w : X → Y} {x : X} (h : IsImmersionAt 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ w x) :
    ∃ (U : Set Y) (p : Y → X) (N : Set X), IsOpen U ∧ IsOpen N ∧ x ∈ N ∧ MapsTo w N U ∧
      ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, E) ∞ p U ∧ ∀ y ∈ N, p (w y) = y := by
  set φ := h.domChart
  set ψ := h.codChart
  set f : Y → E := fun z => (h.equiv.symm (ψ z)).1
  have hψ : ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ ψ ψ.source :=
    contMDiffOn_of_mem_maximalAtlas h.codChart_mem_maximalAtlas
  have hf : ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, E) ∞ f ψ.source :=
    (contDiff_fst.comp h.equiv.symm.contDiff).contMDiff.comp_contMDiffOn hψ
  have hw (y : X) (hy : y ∈ φ.source) : f (w y) = φ y := by
    have h1 : φ y ∈ (φ.extend 𝓘(ℝ, E)).target := by
      simpa [OpenPartialHomeomorph.extend] using φ.map_source hy
    have h2 : ψ (w (φ.symm (φ y))) = h.equiv (φ y, 0) := h.writtenInCharts h1
    rw [φ.left_inv hy] at h2
    simp only [f, h2, ContinuousLinearEquiv.symm_apply_apply]
  refine ⟨ψ.source ∩ f ⁻¹' φ.target, φ.symm ∘ f, φ.source, hf.continuousOn.isOpen_inter_preimage
    ψ.open_source φ.open_target, φ.open_source, h.mem_domChart_source, fun y hy => ⟨?_, ?_⟩,
    ?_, fun y hy => ?_⟩
  · exact h.source_subset_preimage_source hy
  · show f (w y) ∈ φ.target
    rw [hw y hy]
    exact φ.map_source hy
  · exact (contMDiffOn_symm_of_mem_maximalAtlas h.domChart_mem_maximalAtlas).comp
      (hf.mono inter_subset_left) fun z hz => hz.2
  · show φ.symm (f (w y)) = y
    rw [hw y hy, φ.left_inv hy]

variable [IsManifold 𝓘(ℝ, E) ∞ X]

/-- Near each point all symplectic forms come from closed forms on the space of an embedding. -/
theorem exists_extDeriv_eq_zero (hw : IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ w) (x : X) :
    ∃ r > 0, ∀ σ : SymplecticForm 𝓘(ℝ, E) X, ∃ τ : V → V [⋀^Fin 2]→L[ℝ] ℝ,
      ContDiffOn ℝ ∞ τ (ball (w x) r) ∧ (∀ z ∈ ball (w x) r, _root_.extDeriv τ z = 0) ∧
      ∀ y, w y ∈ ball (w x) r → ∀ v v', σ.toFun y ![v, v'] =
        τ (w y) ![mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) w y v, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) w y v'] := by
  obtain ⟨U, p, N, hU, hN, hxN, hwN, hp, hpw⟩ :=
    exists_leftInverse_nhds (hw.isImmersion.isImmersionAt x)
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 hU (w x) (hwN hxN)
  obtain ⟨s, hs, hsN⟩ := (Metric.nhds_basis_ball.comap w).mem_iff.1
    (hw.isEmbedding.isInducing.nhds_eq_comap x ▸ hN.mem_nhds hxN)
  have hrs : ball (w x) (min r s) ⊆ U := (ball_subset_ball (min_le_left r s)).trans hrU
  have hp' (z : V) (hz : z ∈ U) : ∀ᶠ z' in 𝓝 z, ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, E) ∞ p z' := by
    filter_upwards [hU.mem_nhds hz] with z' hz'
    exact hp.contMDiffAt (hU.mem_nhds hz')
  refine ⟨min r s, lt_min hr hs, fun σ => ?_⟩
  obtain ⟨hσ, hdσ⟩ := StatementNotions.CurveArea.isSmoothForm_and_extDeriv_eq_zero σ
  let τ : V → V [⋀^Fin 2]→L[ℝ] ℝ := pullback 𝓘(ℝ, V) 𝓘(ℝ, E) p σ.toFun
  refine ⟨τ, fun z hz => ?_, fun z hz => ?_, fun y hy v v' => ?_⟩
  · have h1 := contDiffWithinAt_formInChart_pullback (hp' z (hrs hz)) (hσ.contDiffWithinAt (p z))
    rw [formInChart_modelSpace, show extChartAt 𝓘(ℝ, V) z z = z by simp [chartAt_self_eq]] at h1
    exact h1.mono fun z' _ => ⟨z', rfl⟩
  · refine (congrFun (extDeriv_self τ) z).symm.trans ((extDeriv_pullback_apply (hp' z (hrs hz))
      (hσ.differentiableWithinAt (p z))).trans ?_)
    rw [hdσ]
    rfl
  · have hyN := hsN (ball_subset_ball (min_le_right r s) hy)
    have h1 (v : TangentSpace 𝓘(ℝ, E) y) : (show E from mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) p (w y)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) w y v)) = v := by
      have h2 : p ∘ w =ᶠ[𝓝 y] id := by
        filter_upwards [hN.mem_nhds hyN] with y' hy'
        exact hpw y' hy'
      have h3 := mfderiv_comp y ((hp.contMDiffAt (hU.mem_nhds (hwN hyN))).mdifferentiableAt
        (by simp)) (hw.contMDiff.mdifferentiableAt (by simp) (x := y))
      rw [h2.mfderiv_eq, mfderiv_id] at h3
      exact (DFunLike.congr_fun h3 v).symm
    have key : ∀ z : X, z = y → ∀ a b : E, a = v → b = v' →
        σ.toFun y ![v, v'] = σ.toFun z ![a, b] := by
      rintro z rfl a b rfl rfl
      rfl
    exact (key _ (hpw y hyN) _ _ (h1 v) (h1 v')).trans
      (congrArg (σ.toFun (p (w y))) (funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)))

variable [FiniteDimensional ℝ V] {L : Set X} {x : X}

/-- Primitives near a point from a parametrisation of the Lagrangian. -/
theorem exists_hasPrimitiveNear_of_parametrisation (hw : IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ w)
    {r : ℝ} (hr : 0 < r) {m : ℕ} {G : EuclideanSpace ℝ (Fin m) → V} {s : ℝ} (hs : 0 < s)
    (hG : ContDiffOn ℝ ∞ G (ball 0 s)) (hG0 : G 0 = w x)
    (hinj : Function.Injective (fderiv ℝ G 0))
    (hL : ∀ t > 0, ∀ᶠ y in 𝓝 x, y ∈ L → ∃ z ∈ ball 0 t, G z = w y) :
    ∃ r' > 0, ∀ (σ : SymplecticForm 𝓘(ℝ, E) X) (τ : V → V [⋀^Fin 2]→L[ℝ] ℝ),
      ContDiffOn ℝ ∞ τ (ball (w x) r) → (∀ z ∈ ball (w x) r, _root_.extDeriv τ z = 0) →
      (∀ y, w y ∈ ball (w x) r → ∀ v v', σ.toFun y ![v, v'] =
        τ (w y) ![mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) w y v, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) w y v']) →
      (∀ y ∈ ball 0 s, ∀ v v', τ (G y) ![fderiv ℝ G y v, fderiv ℝ G y v'] = 0) →
        ∃ C, HasPrimitiveNear σ L w C r' x := by
  -- the parametrisation on a ball of radius two
  have hs2 : 0 < s / 2 := half_pos hs
  set G' : EuclideanSpace ℝ (Fin m) → V := fun y => G ((s / 2) • y)
  have hmem : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin m)) 2, (s / 2) • y ∈ ball 0 s := fun y hy => by
    rw [mem_ball_zero_iff] at hy ⊢
    rw [norm_smul, Real.norm_of_nonneg hs2.le]
    nlinarith
  have hG' : ContDiffOn ℝ ∞ G' (ball 0 2) := hG.comp (contDiff_const_smul _).contDiffOn hmem
  have hd (y : EuclideanSpace ℝ (Fin m)) (v : EuclideanSpace ℝ (Fin m)) :
      fderiv ℝ G' y v = fderiv ℝ G ((s / 2) • y) ((s / 2) • v) := by
    rw [fderiv_comp_smul, smul_apply, map_smul]
  have hinj' : LinearMap.ker (fderiv ℝ G' 0 : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] V) = ⊥ := by
    refine LinearMap.ker_eq_bot.2 fun v v' h => ?_
    have h1 := (hd 0 v).symm.trans (h.trans (hd 0 v'))
    rw [smul_zero] at h1
    exact smul_right_injective _ hs2.ne' (hinj h1)
  obtain ⟨P, hP⟩ := (fderiv ℝ G' 0 : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] V)
    |>.exists_leftInverse_of_injective hinj'
  have hd1 : ContDiffOn ℝ ∞ (fderiv ℝ G') (ball 0 2) := hG'.fderiv_of_isOpen isOpen_ball (by simp)
  have h12 : closedBall (0 : EuclideanSpace ℝ (Fin m)) 1 ⊆ ball 0 2 :=
    closedBall_subset_ball (by norm_num)
  have hr2 : closedBall (w x) (r / 2) ⊆ ball (w x) r := closedBall_subset_ball (half_lt_self hr)
  have := FiniteDimensional.proper_real V
  obtain ⟨B₁, hB₁⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin m)) 1)
    |>.exists_bound_of_continuousOn (hd1.continuousOn.mono h12)
  obtain ⟨B₂, hB₂⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin m)) 1)
    |>.exists_bound_of_continuousOn
      ((hd1.fderiv_of_isOpen isOpen_ball (m := ∞) (by simp)).continuousOn.mono h12)
  obtain ⟨B, h1, h2, h3, h4⟩ : ∃ B, 1 ≤ B ∧ B₁ ≤ B ∧ B₂ ≤ B ∧ ‖P.toContinuousLinearMap‖ ≤ B :=
    ⟨max 1 (max B₁ (max B₂ ‖P.toContinuousLinearMap‖)), by simp⟩
  obtain ⟨r₁, hr₁, r', hr', C, hC⟩ := exists_primitive_eq_zero V m B (half_pos hr)
  have hG'0 : G' 0 = w x := by simp [G', hG0]
  have hcb : ball (G' 0) (r / 2) ⊆ closedBall (w x) (r / 2) := hG'0 ▸ ball_subset_closedBall
  obtain ⟨t, ht, htL⟩ := (Metric.nhds_basis_ball.comap w).mem_iff.1
    (hw.isEmbedding.isInducing.nhds_eq_comap x ▸ hL (s / 2 * r') (by positivity))
  refine ⟨min (min r (r₁ / 2)) t, by positivity, fun σ τ hτ hτ0 hσ hGτ => ?_⟩
  -- a small multiple of the form
  have hd2 : ContDiffOn ℝ ∞ (fderiv ℝ τ) (ball (w x) r) := hτ.fderiv_of_isOpen isOpen_ball (by simp)
  obtain ⟨B₃, hB₃⟩ := (isCompact_closedBall (w x) (r / 2)).exists_bound_of_continuousOn
    (hτ.continuousOn.mono hr2)
  obtain ⟨B₄, hB₄⟩ := (isCompact_closedBall (w x) (r / 2)).exists_bound_of_continuousOn
    (f := fderiv ℝ τ) (hd2.continuousOn.mono hr2)
  obtain ⟨c, hc, h5, h6⟩ : ∃ c > 0, B₃ ≤ c ∧ B₄ ≤ c :=
    ⟨max 1 (max B₃ B₄), by positivity, by simp, by simp⟩
  have hcB {a : ℝ} (ha : a ≤ c) : c⁻¹ * a ≤ B := ((inv_mul_le_one₀ hc).2 ha).trans h1
  obtain ⟨κ, hκ, hκτ, hκC, hκ0⟩ := hC (c⁻¹ • τ) G' P.toContinuousLinearMap
    ((hτ.mono (hcb.trans hr2)).const_smul c⁻¹) (fun z hz => ⟨by
      rw [_root_.extDeriv_smul, hτ0 z (hr2 (hcb hz)), smul_zero], by
      rw [Pi.smul_apply, norm_smul, norm_inv, Real.norm_of_nonneg hc.le]
      exact hcB ((hB₃ z (hcb hz)).trans h5), by
      rw [fderiv_const_smul ((hτ.contDiffAt (isOpen_ball.mem_nhds (hr2 (hcb hz)))).differentiableAt
        (by simp))]
      refine (ContinuousLinearMap.opNorm_smul_le c⁻¹ (fderiv ℝ τ z)).trans ?_
      rw [norm_inv, Real.norm_of_nonneg hc.le]
      exact hcB ((hB₄ z (hcb hz)).trans h6)⟩)
    (hG'.mono (ball_subset_closedBall.trans h12)) (fun y hy =>
      ⟨(hB₁ y (ball_subset_closedBall hy)).trans h2, (hB₂ y (ball_subset_closedBall hy)).trans h3⟩)
    (fun v => DFunLike.congr_fun hP v) h4 (fun y hy v v' => by
      rw [hd, hd]
      exact (congrArg (c⁻¹ * ·) (hGτ _ (hmem y (h12 (ball_subset_closedBall hy))) _ _)).trans
        (mul_zero _))
  rw [hG'0] at hκ hκτ hκC hκ0
  refine ⟨c * |C|, hasPrimitiveNear_of_scale hw.contMDiff
    (T := .id ℝ V) (z₀ := w x) (ρ := 1) (r' := r₁) ContinuousLinearMap.norm_id_le one_pos hr₁
    (by positivity) (hκ.const_smul c) (fun z hz z' hz' => ?_)
    (fun z hz => ?_) (fun y hy v v' => ?_) fun y hy hyr => ?_⟩
  · rw [← smul_sub, norm_smul, Real.norm_of_nonneg hc.le, mul_assoc]
    gcongr
    exact (hκC z hz z' hz').trans (by gcongr; exact le_abs_self C)
  · rw [inv_one, one_smul]
    exact ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) hz
  · rw [inv_one, one_smul]
    rw [← mem_ball_iff_norm] at hy
    have h7 : w y ∈ ball (w x) r₁ := ball_subset_ball ((min_le_left _ _).trans
      ((min_le_right _ _).trans (half_le_self hr₁.le))) hy
    have h8 := congrArg (c * ·) (hκτ _ h7 (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) w y v)
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) w y v'))
    have h9 : fderiv ℝ (fun z => c • κ z) (w y) = c • fderiv ℝ κ (w y) :=
      fderiv_fun_const_smul ((hκ.contDiffAt (isOpen_ball.mem_nhds h7)).differentiableAt (by simp)) c
    refine (hσ y (ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hy) v v').trans
      ((mul_inv_cancel_left₀ hc.ne' _).symm.trans (h8.trans ((mul_sub _ _ _).trans ?_)))
    exact congrArg₂ (· - ·) (congrArg (fun A : V →L[ℝ] V →L[ℝ] ℝ => A _ _) h9.symm)
      (congrArg (fun A : V →L[ℝ] V →L[ℝ] ℝ => A _ _) h9.symm)
  · rw [inv_one, one_smul]
    rw [← mem_ball_iff_norm] at hyr
    obtain ⟨z, hz, hzy⟩ := htL (ball_subset_ball (min_le_right _ _) hyr : w y ∈ ball (w x) t) hy
    have h7 : G' ((s / 2)⁻¹ • z) = w y := by simp only [G', smul_inv_smul₀ hs2.ne', hzy]
    show c • κ (w y) = 0
    rw [← h7, hκ0 _ ?_ ?_, smul_zero]
    · rw [mem_ball_zero_iff] at hz ⊢
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hs2.le, inv_mul_lt_iff₀ hs2]
      exact hz
    · rw [h7]
      exact ball_subset_ball ((min_le_left _ _).trans ((min_le_right _ _).trans
        (half_le_self hr₁.le))) hyr

variable [FiniteDimensional ℝ E] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {i : M → X}

/-- Near each point the symplectic forms have primitives that vanish on the Lagrangian. -/
theorem exists_hasPrimitiveNear (hw : IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ w)
    (hi : IsEmbeddedSubmanifold (𝓡 3) 𝓘(ℝ, E) i) (hc : IsClosed (range i)) (x : X) :
    ∃ r > 0, ∀ σ : SymplecticForm 𝓘(ℝ, E) X, σ.IsLagrangianEmbedding (𝓡 3) i →
      ∃ C, HasPrimitiveNear σ (range i) w C r x := by
  obtain ⟨r, hr, hσ⟩ := exists_extDeriv_eq_zero hw x
  by_cases hx : x ∈ range i
  · obtain ⟨p, rfl⟩ := hx
    set c := chartAt (EuclideanSpace ℝ (Fin 3)) p
    have hc' := mdifferentiable_chart (I := 𝓡 3) p
    have hF : ContDiffOn ℝ ∞ ((w ∘ i) ∘ c.symm) c.target := contMDiffOn_iff_contDiffOn.1
      ((hw.contMDiff.comp hi.contMDiff).comp_contMDiffOn contMDiffOn_chart_symm)
    obtain ⟨s, hs, hsF⟩ := Metric.isOpen_iff.1 (hF.continuousOn.isOpen_inter_preimage c.open_target
      (isOpen_ball (x := w (i p)) (ε := r))) (c p) ⟨mem_chart_target _ p, by
        simp [c, mem_ball_self hr]⟩
    have hs' (y : EuclideanSpace ℝ (Fin 3)) (hy : y ∈ ball 0 s) : c p + y ∈ ball (c p) s := by
      simpa using hy
    have hd (y : EuclideanSpace ℝ (Fin 3)) (hy : y ∈ ball 0 s) (v : EuclideanSpace ℝ (Fin 3)) :
        fderiv ℝ (fun y => w (i (c.symm (c p + y)))) y v =
          mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) w (i (c.symm (c p + y)))
            (mfderiv (𝓡 3) 𝓘(ℝ, E) i (c.symm (c p + y))
              (mfderiv (𝓡 3) (𝓡 3) c.symm (c p + y) v)) := by
      have h1 := hc'.symm.mdifferentiableAt (hsF (hs' y hy)).1
      have h2 := hi.contMDiff.mdifferentiableAt (by simp) (x := c.symm (c p + y))
      have h3 := hw.contMDiff.mdifferentiableAt (by simp) (x := i (c.symm (c p + y)))
      have h4 : fderiv ℝ (fun y => (w ∘ i ∘ c.symm) (c p + y)) y =
        mfderiv (𝓡 3) 𝓘(ℝ, V) (w ∘ i ∘ c.symm) (c p + y) :=
          (fderiv_comp_add_left _).trans mfderiv_eq_fderiv.symm
      rw [mfderiv_comp (c p + y) h3 (h2.comp (c p + y) h1), mfderiv_comp (c p + y) h2 h1] at h4
      exact DFunLike.congr_fun h4 v
    refine (exists_hasPrimitiveNear_of_parametrisation (L := range i) (x := i p) hw hr hs
      (G := fun y => w (i (c.symm (c p + y))))
      (hF.comp (contDiff_const.add contDiff_id).contDiffOn fun y hy => (hsF (hs' y hy)).1)
      (by simp [c]) (fun v v' h => ?_) fun t ht => ?_).imp fun _ h => ⟨h.1, fun σ hiσ => ?_⟩
    · rw [hd 0 (mem_ball_self hs), hd 0 (mem_ball_self hs)] at h
      exact hc'.symm.mfderiv_injective (hsF (hs' 0 (mem_ball_self hs))).1
        (hi.injective_mfderiv _ (hw.isImmersion.injective_mfderiv (by simp) _ h))
    · have h1 : ∀ᶠ q in 𝓝 p, q ∈ c.source ∧ c q ∈ ball (c p) t :=
        inter_mem (c.open_source.mem_nhds (mem_chart_source _ p))
          (c.continuousAt (mem_chart_source _ p) (ball_mem_nhds _ ht))
      rw [hi.isEmbedding.isInducing.nhds_eq_comap, eventually_comap] at h1
      filter_upwards [h1] with y h hy
      obtain ⟨q, rfl⟩ := hy
      obtain ⟨hq, hqt⟩ := h q rfl
      exact ⟨c q - c p, mem_ball_zero_iff.2 (mem_ball_iff_norm.1 hqt), by
        rw [add_sub_cancel, c.left_inv hq]⟩
    · obtain ⟨τ, hτ, hτ0, hτσ⟩ := hσ σ
      refine h.2 σ τ hτ hτ0 hτσ fun y hy v v' => ?_
      rw [hd y hy, hd y hy, ← hτσ _ (hsF (hs' y hy)).2]
      exact hiσ.2.2 _ _ _
  · refine (exists_hasPrimitiveNear_of_parametrisation (L := range i) (x := x) (m := 0) hw hr
      one_pos (G := fun _ => w x) contDiffOn_const rfl (Function.injective_of_subsingleton _)
      fun t _ => ?_).imp fun _ h => ⟨h.1, fun σ _ => ?_⟩
    · filter_upwards [hc.isOpen_compl.mem_nhds hx] with y hy hy'
      exact absurd hy' hy
    · obtain ⟨τ, hτ, hτ0, hτσ⟩ := hσ σ
      exact h.2 σ τ hτ hτ0 hτσ fun y _ v v' => (τ (w x)).map_coord_zero 0 (by simp)

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ E] in
/-- Primitives near a point are primitives near the points close to it. -/
theorem HasPrimitiveNear.of_near {σ : SymplecticForm 𝓘(ℝ, E) X} {C C' r r' : ℝ} {x x' : X}
    (h : HasPrimitiveNear σ L w C r x) (hC : C ≤ C') (hr : ‖w x' - w x‖ + r' ≤ r) :
    HasPrimitiveNear σ L w C' r' x' := by
  obtain ⟨κ, hκ, h1, h2, h3⟩ := h
  have hy (y : X) (hy : ‖w y - w x'‖ < r') : ‖w y - w x‖ < r :=
    (norm_sub_le_norm_sub_add_norm_sub _ (w x') _).trans_lt (by linarith)
  exact ⟨κ, hκ, fun y h => h1 y (hy y h), fun y y' h h' => (h2 y y' (hy y h) (hy y' h')).trans
    (by gcongr), fun y hL h => h3 y hL (hy y h)⟩

/-- **Primitives in a compact set**, on balls of one size for all symplectic forms, and with one
constant for each of them. -/
theorem exists_forall_forall_hasPrimitiveNear (hw : IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ w)
    (hi : IsEmbeddedSubmanifold (𝓡 3) 𝓘(ℝ, E) i) (hc : IsClosed (range i)) {K : Set X}
    (hK : IsCompact K) : ∃ r > 0, ∀ σ : SymplecticForm 𝓘(ℝ, E) X,
      σ.IsLagrangianEmbedding (𝓡 3) i → ∃ C, ∀ x ∈ K, HasPrimitiveNear σ (range i) w C r x := by
  refine hK.induction_on (p := fun S => ∃ r > 0, ∀ σ : SymplecticForm 𝓘(ℝ, E) X,
      σ.IsLagrangianEmbedding (𝓡 3) i → ∃ C, ∀ x ∈ S, HasPrimitiveNear σ (range i) w C r x)
    ⟨1, one_pos, fun _ _ => ⟨0, by simp⟩⟩
    (fun S T hST ⟨r, hr, h⟩ => ⟨r, hr, fun σ hσ => (h σ hσ).imp fun C h x hx => h x (hST hx)⟩)
    (fun S T ⟨r, hr, h⟩ ⟨r', hr', h'⟩ => ⟨min r r', lt_min hr hr', fun σ hσ => ?_⟩)
    fun x _ => ?_
  · obtain ⟨C, h⟩ := h σ hσ
    obtain ⟨C', h'⟩ := h' σ hσ
    refine ⟨max C C', ?_⟩
    rintro x (hx | hx)
    · exact (h x hx).of_near (le_max_left C C') (by simp)
    · exact (h' x hx).of_near (le_max_right C C') (by simp)
  · obtain ⟨r, hr, h⟩ := exists_hasPrimitiveNear hw hi hc x
    refine ⟨_, mem_nhdsWithin_of_mem_nhds (hw.contMDiff.continuous.continuousAt
      (ball_mem_nhds (w x) (half_pos hr))), r / 2, half_pos hr, fun σ hσ => (h σ hσ).imp
        fun C h y hy => h.of_near le_rfl ?_⟩
    linarith [mem_ball_iff_norm.1 hy]

/-- Primitives of one symplectic form in a compact set. -/
theorem exists_forall_hasPrimitiveNear {σ : SymplecticForm 𝓘(ℝ, E) X}
    (hw : IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ w) (hi : σ.IsLagrangianEmbedding (𝓡 3) i)
    (hc : IsClosed (range i)) {K : Set X} (hK : IsCompact K) :
    ∃ r > 0, ∃ C, ∀ x ∈ K, HasPrimitiveNear σ (range i) w C r x :=
  (exists_forall_forall_hasPrimitiveNear hw hi.1 hc hK).imp fun _ h => ⟨h.1, h.2 σ hi⟩

end BareCurves
