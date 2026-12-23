/-
The readings of operators along curves of parameters, paths of frames and paths with ends.
-/
import Canon.InstantonFloer.Closed.Proofs.Cylinder.MovingTermNear
import Canon.InstantonFloer.Closed.Proofs.Cylinder.MovingTermUnique
import Canon.InstantonFloer.Closed.Proofs.Gluing.MovingPathLifts
import Canon.InstantonFloer.Closed.Proofs.Gluing.MovingSwitchPath
import Canon.InstantonFloer.Closed.Proofs.Gluing.MovingSwitchUniform
import Canon.InstantonFloer.Closed.Proofs.Gluing.PathSplicedTheory
import Canon.InstantonFloer.Closed.Proofs.Gluing.RestSwitchModel
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.EndPathSpeed

/-!
# Readings along moving frames

Let paths of frames be smooth in a parameter, the time and the point and rest at the first frame
outside one interval, and let two gradients be fixed.  Along a curve of parameters and of paths
with ends the switch squares have models with one pair of limits, and their readings are
continuous in order zero and in each order from the second: the complex linear part moves with the
frames by a multiplication alone.

## Main results

* `FarTopology.InstantonClosed.exists_movingPathModels`: the models, continuous along the curve.
-/

open Set Module Filter Topology UniformSpace InstantonFloer.Closed
open SpectralFlow (SolvableOperator)
open scoped Manifold ContDiff Quaternion RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

open Cylinder

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}

/-- **A reading in some order gives one in order zero**, the extension less the weight. -/
theorem Cylinder.IsReadOperator.exists_zero {F : ℝ → OrientedFrame o} {n : ℕ} {d : ℝ}
    {D : PairPath M → PairPath M}
    {B : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
    (h : IsReadOperator e F n d D B) : ∃ B₀, IsReadOperator e F 0 d D B₀ := by
  obtain ⟨a, K, B₀, hrest, hK, hD, hslow, -⟩ := h
  exact ⟨B₀ - BoundedContinuousFunction.const ℝ (d • ContinuousLinearMap.id ℝ _), a, K, B₀, hrest,
    hK, hD, hslow, fun t x => by simp⟩

/-- A reading in order zero is the extension of the term less the weight. -/
theorem Cylinder.IsReadOperator.apply_coe_zero {F : ℝ → OrientedFrame o} {d : ℝ}
    {D : PairPath M → PairPath M} {K : ℝ → End ℝ (PairFields e)}
    {B : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
    (h : IsReadOperator e F 0 d D B) (hD : IsMovingOperator e F K D) (t : ℝ) (u : PairFields e) :
    B t (u : Completion (PairFields e)) =
      (K t u : Completion (PairFields e)) - d • (u : Completion (PairFields e)) := by
  obtain ⟨a, K', B₀, -, hK, hD', -, hrel⟩ := h
  simpa [hK.apply_coe, hD.term_ext hD'] using hrel t u

omit [T2Space M] in
/-- Deformed terms of one term at two frames differ by the parts of the frames. -/
theorem deformed_sub_frame (f g : OrientedFrame o) (K : End ℝ (PairFields e)) (σ : ℝ)
    (u : PairFields e) :
    (K + σ • deformIncrement e f K) u - (K + σ • deformIncrement e g K) u =
      σ • ((frameHessian e f - complexPart (pairIEnd e) (frameHessian e f)) u -
        (frameHessian e g - complexPart (pairIEnd e) (frameHessian e g)) u) := by
  simp only [deformIncrement, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply]
  module

/-- **A frame bound along a family** of paths of frames at rest outside an interval. -/
theorem exists_isFrameBound_family [ConnectedSpace M] {F : ℝ → ℝ → OrientedFrame o}
    (hF : ∀ a b, ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
      fun p : (ℝ × ℝ) × M => e.transition (F p.1.1 p.1.2) p.2 a b) {R : ℝ}
    (hl : ∀ s t, t ≤ -R → F s t = F s (-R)) (hu : ∀ s t, R ≤ t → F s t = F s R) {n : ℕ}
    (hn : 2 ≤ n) (s₀ : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ᶠ s in 𝓝 s₀, ∀ t, IsFrameBound e n C (F s t) := by
  have hr := contMDiff_rootDensity_family (e := e) (fun z : ℝ × ℝ => F z.1 z.2) hF
  have hi := hr.inv₀ fun p => (rootDensity_pos e (F p.1.1 p.1.2) p.2).ne'
  have hs := fun s => isSmoothFamily_rootDensity (e := e) (F s)
    (isSmoothFamily_transition_family F hF s)
  obtain ⟨L, C₁, hC₁, -, hb₁, -, hL⟩ := exists_familyLift (e := e) (isConnection_trivial (M := M))
    (Z := fun s t x => rootDensity e (F s t) x • ContinuousLinearMap.id ℝ imaginaryValues)
    (fun s => (hs s).smul contMDiff_const) (hr.smul contMDiff_const)
    (R := R) (fun s t ht => by simp only [hl s t ht]) (fun s t ht => by simp only [hu s t ht]) hn s₀
  obtain ⟨L', C₂, -, -, hb₂, -, hL'⟩ := exists_familyLift (e := e)
    (isConnection_trivial (M := M))
    (Z := fun s t x => (rootDensity e (F s t) x)⁻¹ • ContinuousLinearMap.id ℝ imaginaryValues)
    (fun s => ((hs s).inv₀ fun p => (rootDensity_pos e (F s p.1) p.2).ne').smul contMDiff_const)
    (hi.smul contMDiff_const)
    (R := R) (fun s t ht => by simp only [hl s t ht]) (fun s t ht => by simp only [hu s t ht]) hn s₀
  refine ⟨max C₁ C₂, hC₁.trans (le_max_left _ _), ?_⟩
  filter_upwards [hb₁, hb₂] with s h₁ h₂ t u v hv
  set T := (trivialScale e)
  have e₁ : L s t (T.embed n v) = T.embed n (frameFields e (F s t) u) :=
    (hL s t v).trans (congrArg _ (FrameFields.ext' (funext fun x => by simp [hv x])))
  have e₂ : L' s t (T.embed n (frameFields e (F s t) u)) = T.embed n v :=
    (hL' s t _).trans (congrArg _ (FrameFields.ext' (funext fun x => by
      simp [hv x, smul_smul, mul_inv_cancel₀ (rootDensity_pos e (F s t) x).ne'])))
  constructor
  · rw [← e₁]
    exact (L s t).le_of_opNorm_le ((h₁ t).trans (le_max_left _ _)) _
  · conv_lhs => rw [← e₂]
    exact (L' s t).le_of_opNorm_le ((h₂ t).trans (le_max_right _ _)) _

variable [ConnectedSpace M] {P : PerturbationFamily e} {π : P.Element} {P' : PerturbationFamily e'}
  {F : ℝ → ℝ → OrientedFrame o} {G : ℝ → Form M → Form M} {η : ℝ → P.Element} {η' : ℝ → P'.Element}
  {a : ℝ} (hF : ∀ i j, ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
    fun p : (ℝ × ℝ) × M => e.transition (F p.1.1 p.1.2) p.2 i j)
  (ha : 0 ≤ a) (hFe : ∀ s t, a ≤ |t| → F s t = e)
  (hη : ∀ j, IsBddSmooth j η) (hη' : ∀ j, IsBddSmooth j η')
  (hπ : ∀ t, a < |t| → η t = π) (hπ' : ∀ t, a < |t| → η' t = 0)
  (hG : ∀ t B, IsConnection B → G t B = P.gradient (η t) B + matForm (cofactorField e' e)
    (P'.gradient (η' t) (matForm (e.transition e') B)))
  {α β : Form M} {r : ℝ → ℝ} (hr : ContinuousOn r (Icc (0 : ℝ) 1)) {B : ℝ → ℝ → Form M}
  (hB : IsEndCurve e α β B) (hα : IsConnection α) (hβ : IsConnection β)

include hF hFe hη hη' hG hr hB hα hβ

/-- **Readings in an order are continuous along the curve.** -/
theorem continuous_orderReadings {n : ℕ} (hn : 2 ≤ n) {d σ₁ : ℝ} (hσ₁ : σ₁ ∈ Icc (0 : ℝ) 1)
    {X : Icc (0 : ℝ) 1 → ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
    (hX : ∀ z : Icc (0 : ℝ) 1, IsReadOperator e (F (r z)) n d
      (pathOperator (fun t => pathOperatorAt e (F (r z)) G t (B z t)) fun _ => σ₁) (X z)) :
    Continuous X := by
  have hFs : ∀ s i j, IsSmoothFamily fun t x => e.transition (F s t) x i j :=
    fun s i j => isSmoothFamily_transition_family F hF s i j
  obtain ⟨Bn, hBn, hBl⟩ := exists_pathCurveLifts P P' hF hFe (η := fun _ => η) (η' := fun _ => η')
    (fun _ => hη) (fun _ => hη') (fun _ ε hε => .of_forall fun _ _ => by simpa using hε.le)
    (fun _ ε hε => .of_forall fun _ _ => by simpa using hε.le) hr hB hα hβ hn
  obtain ⟨C, hC, hlip⟩ := exists_norm_deformed_lift_sub_le (e := e) hn
  obtain ⟨D, hD, hDG, hDend⟩ :=
    exists_mulField_eq_frameHessian_sub_complexPart (e := e) (fun q : ℝ × ℝ => F q.1 q.2) hF
  have hZ : ∀ s, IsSmoothFamily fun t => D (s, t) := fun s => by
    have h := hD.comp (ContMDiff.prodMk (f := fun p : ℝ × M => ((s, p.1) : ℝ × ℝ))
      (g := Prod.snd) ((contDiff_const.prodMk contDiff_id).comp_contMDiff contMDiff_fst)
      contMDiff_snd)
    simp only [Function.comp_def] at h
    exact h
  have he : ∀ s t, (t ≤ -a ∨ a ≤ t) → F s t = e := fun s t ht =>
    hFe s t (ht.elim (fun h => le_abs.2 (.inr (by linarith))) fun h => h.trans (le_abs_self t))
  refine continuous_iff_continuousAt.2 fun z₀ => ?_
  obtain ⟨LD, -, -, -, -, hnear, hLD⟩ := exists_familyLift (e := e)
    (isConnection_trivial (M := M)) (Z := fun s t => D (s, t)) hZ hD (R := a)
    (fun s t ht => hDend _ _ (by rw [he s t (.inl ht), he s _ (.inl le_rfl)]))
    (fun s t ht => hDend _ _ (by rw [he s t (.inr ht), he s _ (.inr le_rfl)])) hn (r z₀)
  have hop : ∀ z : Icc (0 : ℝ) 1, IsMovingOperator e (F (r z))
      (fun t => movingPathTerm P P' (F (r z)) (hFs (r z)) η η' t ((hB.1 z z.2).1 t))
      (pathOperator (fun t => pathOperatorAt e (F (r z)) G t (B z t)) fun _ => 0) := fun z => by
    rw [pathOperator_pathOperatorAt_zero]
    exact isMovingOperator_pathLinearization P P' (F (r z)) (hFs _) η η' hG (hB.1 z z.2).1
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [(((continuousOn_iff_continuous_domRestrict.1 hr).tendsto z₀).eventually
      (hnear (ε / 4) (by positivity))),
    ((tendsto_iff_norm_sub_tendsto_zero.1 (hBn.tendsto z₀)).eventually
      (ge_mem_nhds (show (0 : ℝ) < ε / (4 * (C + 1)) by positivity)))] with z h₁ h₂
  refine lt_of_le_of_lt ((BoundedContinuousFunction.dist_le (half_pos hε).le).2 fun t => ?_)
    (half_lt_self hε)
  rw [dist_eq_norm]
  set Y := X z₀ t + σ₁ • (LD (r z) t - LD (r z₀) t)
  have hY : ∀ u, Y ((trivialScale e).embed n u) = (trivialScale e).embed n
      ((movingPathTerm P P' (F (r z₀)) (hFs (r z₀)) η η' t ((hB.1 z₀ z₀.2).1 t) +
        σ₁ • deformIncrement e (F (r z) t) (movingPathTerm P P' (F (r z₀)) (hFs (r z₀)) η η' t
          ((hB.1 z₀ z₀.2).1 t))) u) - d • (trivialScale e).embed n u := fun u => by
    have h := deformed_sub_frame (F (r z) t) (F (r z₀) t)
      (movingPathTerm P P' (F (r z₀)) (hFs (r z₀)) η η' t ((hB.1 z₀ z₀.2).1 t)) σ₁ u
    simp only [← hDG (r z, t), ← hDG (r z₀, t)] at h
    simp only [Y, add_apply, smul_apply, sub_apply,
      Cylinder.IsReadOperator.apply_embed (hop z₀) (hX z₀), deformedMovingTerm, hLD, ← map_sub,
      ← map_smul, ← h]
    simp only [map_sub]
    abel
  have hle := hlip (F (r z) t) hσ₁
    (fun u => Cylinder.IsReadOperator.apply_embed (hop z) (hX z) t u) hY (hBl z t) (hBl z₀ t)
  have hX0 : ‖Y - X z₀ t‖ ≤ ε / 4 := by
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hσ₁.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hσ₁.2).trans (h₁ t)
  have hCε : C * (ε / (4 * (C + 1))) ≤ ε / 4 := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hb := ((Bn z - Bn z₀).norm_coe_le_norm t).trans h₂
  linarith [norm_sub_le_norm_sub_add_norm_sub (X z t) Y (X z₀ t),
    hle.trans ((mul_le_mul_of_nonneg_left hb hC).trans hCε)]

omit [ConnectedSpace M] in
/-- **Readings in order zero are continuous along the curve.** -/
theorem continuous_zeroReadings {d σ₁ : ℝ} (hσ₁ : σ₁ ∈ Icc (0 : ℝ) 1)
    {X : Icc (0 : ℝ) 1 → ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
    (hX : ∀ z : Icc (0 : ℝ) 1, IsReadOperator e (F (r z)) 0 d
      (pathOperator (fun t => pathOperatorAt e (F (r z)) G t (B z t)) fun _ => σ₁) (X z)) :
    Continuous X := by
  have hFs : ∀ s i j, IsSmoothFamily fun t x => e.transition (F s t) x i j :=
    fun s i j => isSmoothFamily_transition_family F hF s i j
  have he : ∀ s t, (t ≤ -a ∨ a ≤ t) → F s t = e := fun s t ht =>
    hFe s t (ht.elim (fun h => le_abs.2 (.inr (by linarith))) fun h => h.trans (le_abs_self t))
  have hl : ∀ s t, t ≤ -a → F s t = F s (-a) := fun s t ht => by
    rw [he s t (.inl ht), he s _ (.inl le_rfl)]
  have hu : ∀ s t, a ≤ t → F s t = F s a := fun s t ht => by
    rw [he s t (.inr ht), he s _ (.inr le_rfl)]
  obtain ⟨D, hD, hDG, hDend⟩ :=
    exists_mulField_eq_frameHessian_sub_complexPart (e := e) (fun q : ℝ × ℝ => F q.1 q.2) hF
  obtain ⟨N, hN⟩ : ∃ N, ∀ t, ‖η t‖ + ‖η' t‖ ≤ N := by
    obtain ⟨C₁, h₁⟩ := (hη 0).exists_bound
    obtain ⟨C₂, h₂⟩ := (hη' 0).exists_bound
    exact ⟨C₁ + C₂, fun t => add_le_add (h₁ t) (h₂ t)⟩
  have hop : ∀ z : Icc (0 : ℝ) 1, IsMovingOperator e (F (r z))
      (deformedMovingTerm e (F (r z)) (fun t =>
        movingPathTerm P P' (F (r z)) (hFs (r z)) η η' t ((hB.1 z z.2).1 t)) fun _ => σ₁)
      (pathOperator (fun t => pathOperatorAt e (F (r z)) G t (B z t)) fun _ => σ₁) := fun z => by
    refine IsMovingOperator.deformed ?_ _
    rw [pathOperator_pathOperatorAt_zero]
    exact isMovingOperator_pathLinearization P P' (F (r z)) (hFs _) η η' hG (hB.1 z z.2).1
  refine continuous_iff_continuousAt.2 fun z₀ => ?_
  obtain ⟨Ab, -, hAb⟩ := exists_bound_isEndPath (hB.1 z₀ z₀.2) hα hβ
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨ρ, hρ, hterm⟩ := eventually_norm_movingPathTerm_sub_le P P' F hF hl hu hN
    (hB.1 z₀ z₀.2).1 (fun t i x => (hAb t i x).1) (r z₀) (show (0 : ℝ) < ε / 4 by positivity)
  obtain ⟨δ, hδ, hcurve⟩ := hB.2
  have hsup : ∀ᶠ z : Icc (0 : ℝ) 1 in 𝓝 z₀, ∀ t i x, ‖B z t i x - B z₀ t i x‖ ≤ ρ :=
    ((continuous_subtype_val.continuousWithinAt.tendsto_nhdsWithin
      (x := z₀) (s := univ) (t := Icc (0 : ℝ) 1) fun z _ => z.2).mono_left
        (nhdsWithin_univ z₀).ge).eventually ((hcurve z₀ z₀.2 [] ρ hρ).mono fun τ hτ t i x =>
      (hτ t i x).trans (mul_le_of_le_one_right hρ.le
        (Real.exp_le_one_iff.2 (by nlinarith [abs_nonneg t]))))
  filter_upwards [(((continuousOn_iff_continuous_domRestrict.1 hr).tendsto z₀).eventually
      (hterm.and (eventually_norm_sub_le_of_rest_outside (Z := fun s t => D (s, t)) hD.continuous
        (fun s t ht => hDend _ _ (hl s t ht)) (fun s t ht => hDend _ _ (hu s t ht)) (r z₀)
        (show (0 : ℝ) < ε / 4 by positivity)))), hsup] with z hz h₂
  obtain ⟨hK, hDz⟩ := hz
  refine lt_of_le_of_lt ((BoundedContinuousFunction.dist_le (half_pos hε).le).2 fun t => ?_)
    (half_lt_self hε)
  rw [dist_eq_norm]
  refine norm_le_of_forall_coe (half_pos hε).le fun u => ?_
  rw [sub_apply, (hX z).apply_coe_zero (hop z), (hX z₀).apply_coe_zero (hop z₀),
    sub_sub_sub_cancel_right, ← Completion.coe_sub, Completion.norm_coe]
  simp only [deformedMovingTerm]
  set K := movingPathTerm P P' (F (r z)) (hFs (r z)) η η' t ((hB.1 z z.2).1 t)
  set K₀ := movingPathTerm P P' (F (r z₀)) (hFs (r z₀)) η η' t ((hB.1 z₀ z₀.2).1 t)
  have h1 := norm_deformed_sub_le (F (r z) t) (K := K) (K' := K₀) hσ₁
    (fun v => hK t ((hB.1 z z.2).1 t) (h₂ t) v) u
  have h2 := deformed_sub_frame (F (r z) t) (F (r z₀) t) K₀ σ₁ u
  simp only [← hDG (r z, t), ← hDG (r z₀, t)] at h2
  have h3 : ‖(K₀ + σ₁ • deformIncrement e (F (r z) t) K₀) u -
      (K₀ + σ₁ • deformIncrement e (F (r z₀) t) K₀) u‖ ≤ ε / 4 * ‖u‖ := by
    rw [h2, norm_smul, Real.norm_eq_abs, abs_of_nonneg hσ₁.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hσ₁.2).trans
      (norm_mulField_sub_le _ _ (by positivity) (fun x => hDz t x) u)
  refine (norm_sub_le_norm_sub_add_norm_sub _ ((K₀ + σ₁ • deformIncrement e (F (r z) t) K₀) u)
    _).trans ((add_le_add h1 h3).trans_eq (by ring))

include ha hπ hπ'

/-- **The models along moving frames.**  For every small weight the switch squares along a curve
have models with one pair of limits; their readings, and some in order zero, are continuous. -/
theorem exists_movingPathModels (hinjα : Function.Injective (hessianEnd P π hα))
    (hinjβ : Function.Injective (hessianEnd P π hβ)) {n : ℕ} (hn : 2 ≤ n) :
    ∀ᶠ d in 𝓝[>] (0 : ℝ), ∃
      (Xm Xp : Fin 2 → Completion (PairFields e) →L[ℝ] Completion (PairFields e))
      (Bm B₀ : Icc (0 : ℝ) 1 → Fin 2 →
        ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))),
      (∀ z : Icc (0 : ℝ) 1, IsSwitchModel e n d (fun t => pathOperatorAt e (F (r z)) G t (B z t))
        (endOperator P π α) (endOperator P π β) (F (r z)) (max a 1) (Bm z) Xm Xp ∧
        ∀ j : Fin 2, IsReadOperator e (F (r z)) 0 d (pathOperator
          (fun t => pathOperatorAt e (F (r z)) G t (B z t)) fun _ => ((j : ℕ) : ℝ)) (B₀ z j)) ∧
      ∀ j, Continuous (fun z => Bm z j) ∧ Continuous (fun z => B₀ z j) := by
  have hFs : ∀ s i j, IsSmoothFamily fun t x => e.transition (F s t) x i j :=
    fun s i j => isSmoothFamily_transition_family F hF s i j
  obtain ⟨g, hg, hmod⟩ := exists_isSwitchModel_of_rest P π hα hβ hinjα hinjβ
  filter_upwards [Ioc_mem_nhdsGT hg] with d hd
  have hz : ∀ z : Icc (0 : ℝ) 1, ∃ Bm Xm Xp, IsSwitchModel e n d
      (fun t => pathOperatorAt e (F (r z)) G t (B z t)) (endOperator P π α) (endOperator P π β)
      (F (r z)) (max a 1) Bm Xm Xp := fun z => by
    obtain ⟨K, K₀, -, -, -, h₀, hK, -, -⟩ := exists_movingTerm_pathOperatorAt (hFs (r z)) ha
      (hFe (r z)) hη hη' hπ hπ' hG (hB.1 z z.2) hα hβ
    exact hmod d hd n hn (B z) (hB.1 z z.2) (le_max_right a 1) (hFs (r z))
      (fun t ht => hFe _ t ((le_max_left a 1).trans ht))
      (fun t ht v hv => pathOperatorAt_eq_hessian_of_rest (hFe (r z)) hπ hπ' hG
        ((le_max_left a 1).trans_lt ht) ((hB.1 z z.2).1 t) hv) h₀ hK
  choose Bm Xm Xp hm using hz
  have hread : ∀ (z : Icc (0 : ℝ) 1) (j : Fin 2), IsReadOperator e (F (r z)) n d (pathOperator
      (fun t => pathOperatorAt e (F (r z)) G t (B z t)) fun _ => ((j : ℕ) : ℝ)) (Bm z j) :=
    fun z => Fin.forall_fin_two.2 ⟨by simpa using (hm z).linearised,
      by simpa using (hm z).complexLinear⟩
  choose B₀ hB₀ using fun z j => (hread z j).exists_zero
  have hmax : ∀ s t, max a 1 ≤ |t| → F s t = e := fun s t ht =>
    hFe s t ((le_max_left a 1).trans ht)
  have hend : ∀ z : Icc (0 : ℝ) 1, F (r z) (-max a 1) = e ∧ F (r z) (max a 1) = e := fun z =>
    ⟨hmax _ _ (by rw [abs_neg]; exact le_abs_self _), hmax _ _ (le_abs_self _)⟩
  obtain ⟨z₀⟩ : Nonempty (Icc (0 : ℝ) 1) := ⟨⟨0, left_mem_Icc.2 zero_le_one⟩⟩
  have hX : ∀ z, Xm z = Xm z₀ ∧ Xp z = Xp z₀ := fun z => by
    have h₁ := (hm z).early
    have h₂ := (hm z₀).early
    have h₃ := (hm z).late
    have h₄ := (hm z₀).late
    rw [(hend z).1] at h₁
    rw [(hend z₀).1] at h₂
    rw [(hend z).2] at h₃
    rw [(hend z₀).2] at h₄
    exact ⟨funext <| Fin.forall_fin_two.2 (eq_of_switchTerm_const (h₁.eq h₂)),
      funext <| Fin.forall_fin_two.2 (eq_of_switchTerm_const (h₃.eq h₄))⟩
  refine ⟨Xm z₀, Xp z₀, Bm, B₀, fun z => ⟨?_, hB₀ z⟩, fun j => ?_⟩
  · rw [← (hX z).1, ← (hX z).2]
    exact hm z
  have hj : ((j : ℕ) : ℝ) ∈ Icc (0 : ℝ) 1 :=
    ⟨Nat.cast_nonneg _, by exact_mod_cast Nat.lt_succ_iff.1 j.2⟩
  exact ⟨continuous_orderReadings hF hFe hη hη' hG hr hB hα hβ hn hj fun z => hread z j,
    continuous_zeroReadings hF hFe hη hη' hG hr hB hα hβ hj fun z => hB₀ z j⟩

end FarTopology.InstantonClosed

end
