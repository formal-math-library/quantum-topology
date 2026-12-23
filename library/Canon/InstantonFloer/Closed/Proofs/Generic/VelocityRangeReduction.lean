/-
Bump targets fill the target of the model map.
-/
import Canon.InstantonFloer.Closed.Proofs.Generic.VelocityFredholm
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.VanishingPaths

/-!
# Bump targets fill the target of the model map

At a reading of a trajectory the term of order zero of the row of paths has limits at both ends,
whose shifted equations are bijective in the order two where the ends have no kernel.  So the
range of that row and the paths which vanish at both ends give all bounded paths.  As the row of
the early end is bijective, a closed subspace of the target with the range of the derivative and
all products of a bump of the time with a smooth field is everything.

## Main results

* `FarTopology.InstantonClosed.exists_isEndOperator_of_bijective`: bijective constant terms.
* `FarTopology.InstantonClosed.VelocityModel.Reads.eq_top_of_targets`: the reduction.
-/

open Set Module Filter Topology UniformSpace InstantonFloer.Closed
open SpectralFlow (SolvableOperator)
open scoped Manifold ContDiff Quaternion RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

open Cylinder

section Abstract

variable {S H : Type*} [AddCommGroup S] [Module ℝ S] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [CompleteSpace H] {i A : S →ₗ[ℝ] H}
  {G : (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H)}

/-- A constant term with a bijective equation has a Green operator. -/
theorem exists_isEndOperator_of_bijective (hG : IsEndOperator i A 0 G) {B₁ : H →L[ℝ] H}
    (hb : Function.Bijective (equationMap G (BoundedContinuousFunction.const ℝ B₁))) :
    ∃ G₁, IsEndOperator i A B₁ G₁ := by
  set B := BoundedContinuousFunction.const ℝ B₁
  set Φ := ContinuousLinearEquiv.ofBijective (equationMap G B)
    (LinearMap.ker_eq_bot.2 hb.1) (LinearMap.range_eq_top.2 hb.2) with hΦ
  refine ⟨G ∘L (Φ.symm : (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H)), fun f => ?_, fun v hv => ?_, fun δ hδ => ?_⟩
  · have hg : Φ.symm f + mulOp B (G (Φ.symm f)) = f := Φ.apply_symm_apply f
    exact (isWeak_iff_eq_apply hG B).2
      (congrArg G (sub_eq_iff_eq_add.2 hg.symm) : G (f - mulOp B (G (Φ.symm f))) = G (Φ.symm f))
  · have h := (isWeak_iff_eq_apply hG B (f := 0)).1 hv
    rw [zero_sub] at h
    have h0 : -mulOp B v = 0 := hb.1 <| by
      show -mulOp B v + mulOp B (G (-mulOp B v)) = equationMap G B 0
      rw [h, neg_add_cancel, map_zero]
    rw [← h, h0, map_zero]
  · obtain ⟨W, L, G₀, hW, hmem, hclose, hlip⟩ :=
      hG.exists_low (δ / (‖(Φ.symm : (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H))‖ + 1)) (by positivity)
    refine ⟨W, max L 0 * ‖(Φ.symm : (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H))‖,
      G₀ ∘L (Φ.symm : (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H)), hW, fun f t => hmem _ t, ?_, fun f s t => ?_⟩
    · rw [← ContinuousLinearMap.sub_comp]
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
        ((mul_le_mul_of_nonneg_right hclose (norm_nonneg _)).trans ?_)
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hδ.le
    · refine (hlip _ s t).trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
      rw [mul_assoc]
      exact (mul_le_mul_of_nonneg_right (le_max_left L 0) (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_left ((Φ.symm : (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H)).le_opNorm f)
          (le_max_right L 0))

omit [CompleteSpace H] in
/-- An end operator makes the equation of its term bijective. -/
theorem bijective_equationMap_const (hG : IsEndOperator i A 0 G) {B₁ : H →L[ℝ] H}
    {G₁ : (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H)} (h₁ : IsEndOperator i A B₁ G₁) :
    Function.Bijective (equationMap G (BoundedContinuousFunction.const ℝ B₁)) := by
  set B := BoundedContinuousFunction.const ℝ B₁
  constructor
  · refine LinearMap.ker_eq_bot.1 (LinearMap.ker_eq_bot'.2 fun g hg => ?_)
    set v := kerEquiv hG B ⟨g, hg⟩ with hv
    have hv0 : v = 0 := Subtype.ext (h₁.eq_zero v v.2)
    exact congrArg Subtype.val ((LinearEquiv.map_eq_zero_iff _).1 (hv.symm.trans hv0))
  · refine LinearMap.range_eq_top.1 ?_
    rw [range_equationMap hG]
    exact eq_top_iff.2 fun f _ => ⟨G₁ f, h₁.isWeak f⟩

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
/-- Two operators applied to one vector, with a smallness at infinity, give a vanishing path. -/
theorem tendsto_zero_of_eventually_small {X : Type*} [NormedAddCommGroup X] {k : ℝ → X}
    (hk : ∀ η > 0, ∃ a, ∀ t, a ≤ |t| → ‖k t‖ ≤ η) :
    Tendsto k atTop (𝓝 0) ∧ Tendsto k atBot (𝓝 0) := by
  refine ⟨Metric.tendsto_nhds.2 fun η hη => ?_, Metric.tendsto_nhds.2 fun η hη => ?_⟩
  all_goals
    obtain ⟨a, ha⟩ := hk (η / 2) (half_pos hη)
  · filter_upwards [tendsto_abs_atTop_atTop.eventually_ge_atTop a] with t ht
    rw [dist_zero_right]
    exact (ha t ht).trans_lt (half_lt_self hη)
  · filter_upwards [tendsto_abs_atBot_atTop.eventually_ge_atTop a] with t ht
    rw [dist_zero_right]
    exact (ha t ht).trans_lt (half_lt_self hη)

/-- A subspace with the range of an operator whose second part is onto is everything if it has
the first factor. -/
theorem eq_top_of_triangular {Z Y' X' : Type*} [AddCommGroup Z] [Module ℝ Z] [AddCommGroup Y']
    [Module ℝ Y'] [AddCommGroup X'] [Module ℝ X'] [TopologicalSpace Z] [TopologicalSpace Y']
    [TopologicalSpace X'] {W : Submodule ℝ (Y' × X')} {D : Z →L[ℝ] Y' × X'}
    (hsurj : ∀ y, ∃ z, (D z).2 = y) (hrange : D.range ≤ W)
    (hfst : W.comap (LinearMap.inl ℝ Y' X') = ⊤) : W = ⊤ :=
  eq_top_iff.2 fun p _ => by
    obtain ⟨z, hz⟩ := hsurj p.2
    have h := W.add_mem (hrange ⟨z, rfl⟩) (show (p.1 - (D z).1, (0 : X')) ∈ W from
      hfst.ge (Submodule.mem_top (x := p.1 - (D z).1)))
    convert h using 1
    exact Prod.ext (by simp) (by simp [hz])

end Abstract

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  {P : PerturbationFamily e} {π : P.Element} {α β : Form M} {A : ℝ → Form M}
  {hα : IsConnection α}

/-- In every order a trajectory ends at its late end. -/
theorem tendsto_embed_sub_atTop (h : IsFlowLine P π α β A) (hα : IsConnection α)
    (hβ : IsConnection β) (n : ℕ) :
    Tendsto (fun s => (solvableOperator_extendedHessianEnd hα).embed n
        (formField e (A s - α) ((h.1 s).sub hα))) atTop
      (𝓝 ((solvableOperator_extendedHessianEnd hα).embed n
        (formField e (β - α) (hβ.sub hα)))) := by
  obtain ⟨δ, hδ, hp⟩ := exists_isDecayingPiece_flowLine h hα hβ hα (hα.sub hα) (hβ.sub hα)
  obtain ⟨C, hp, -⟩ := hp n
  refine tendsto_iff_norm_sub_tendsto_zero.2
    (squeeze_zero_norm' (a := fun s => C * Real.exp (-δ * s)) ?_ ?_)
  · filter_upwards [eventually_ge_atTop 0] with s hs
    rw [norm_norm]
    exact hp.norm_sub_le s hs
  · simpa using ((Real.tendsto_exp_atBot.comp
      ((tendsto_const_mul_atBot_of_neg (neg_lt_zero.2 hδ)).2 tendsto_id)).const_mul C)

namespace VelocityModel

variable {r : ℝ} {m : VelocityModel P hα r} {w : Completion (PairFields e) × VelocityPaths e}

/-- The term of the row of paths at a limit of a trajectory: its value and its equation, bijective
in the order two. -/
theorem exists_velocityLimit (m : VelocityModel P hα r) {c : Form M} (hc : IsConnection c)
    (hcn : IsNondegenerate P π c) (s : ℝ)
    (hinj : Function.Injective (shiftedHessianEnd P π hc (-(r * s)) (r * s))) :
    ∃ N : Completion (PairFields e) →L[ℝ] Completion (PairFields e),
      N = (m.σ • ContinuousLinearMap.id ℝ _ + (r * s) • reflectionMap hα) -
        ((fderiv ℝ m.field (π, (solvableOperator_extendedHessianEnd hα).embed 2
            (formField e (c - α) (hc.sub hα)))).comp (ContinuousLinearMap.inr ℝ P.Element _) +
          m.gauge ((solvableOperator_extendedHessianEnd hα).embed 2
            (formField e (c - α) (hc.sub hα)))) ∧
      Function.Bijective (equationMap m.green (BoundedContinuousFunction.const ℝ N)) := by
  refine ⟨_, rfl, ?_⟩
  set hT := solvableOperator_extendedHessianEnd (e := e) hα
  obtain ⟨Bc, hBc, G₁, hG₁⟩ := exists_isEndOperator_velocityEnd hα hc hcn hinj m.σ
  refine bijective_equationMap_of_inclusion hT (n := 2) m.isEndOperator
    (fun t x => inclusion_pow_apply_eq hT
      (K := fun u => (extendedHessianEnd hα u - shiftedHessianEnd P π hc (-(r * s)) (r * s) u) +
        m.σ • u)
      (fun u => ?_) (fun u => ?_) x) (bijective_equationMap_const m.isEndOperator hG₁)
  · show m.σ • hT.embed 2 u + (r * s) • (hT.embed 2 u - (2 : ℝ) • formMap hα (hT.embed 2 u)) -
        (fderiv ℝ m.field (π, hT.embed 2 (formField e (c - α) (hc.sub hα))) (0, hT.embed 2 u) +
          m.gauge (hT.embed 2 (formField e (c - α) (hc.sub hα))) (hT.embed 2 u)) = _
    rw [m.fderiv_field_form, formMap_embed,
      show hessianEnd P π (hα.add (hc.sub hα)) u = hessianEnd P π hc u from
        toPair_injective (by rw [toPair_hessianEnd, toPair_hessianEnd, add_sub_cancel])]
    simp only [← map_smul, ← map_sub, ← map_add]
    refine congrArg _ ?_
    simp only [shiftedHessianEnd, functionEnd, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.smul_apply, Module.End.one_apply, map_smul]
    module
  · show Bc u + m.σ • (u : Completion (PairFields e)) = _
    rw [hBc, ← Completion.coe_smul, ← Completion.coe_add]

/-- The term of the row of paths tends to its limit with the point. -/
theorem tendsto_velocityPart {N : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
    (m : VelocityModel P hα r) {y : ℝ → Completion (PairFields e)}
    (hN : ∀ t v, N t v = velocityShift hα r m.σ t v -
      (fderiv ℝ m.field (π, y t) (0, v) + m.gauge (y t) v))
    {l : Filter ℝ} {s : ℝ} {y₀ : Completion (PairFields e)} (hy : Tendsto y l (𝓝 y₀))
    (hs : Tendsto Real.tanh l (𝓝 s)) :
    Tendsto N l (𝓝 ((m.σ • ContinuousLinearMap.id ℝ _ + (r * s) • reflectionMap hα) -
        ((fderiv ℝ m.field (π, y₀)).comp (ContinuousLinearMap.inr ℝ P.Element _) +
          m.gauge y₀))) := by
  have hc : Continuous fun y : Completion (PairFields e) =>
      (fderiv ℝ m.field (π, y)).comp (ContinuousLinearMap.inr ℝ P.Element _) + m.gauge y :=
    (((m.contDiff_field.continuous_fderiv (by simp)).comp
      (continuous_const.prodMk continuous_id)).clm_comp continuous_const).add m.gauge.continuous
  refine (((hs.const_mul r).smul_const (reflectionMap hα)).const_add
    (m.σ • ContinuousLinearMap.id ℝ _)).sub ((hc.tendsto y₀).comp hy) |>.congr fun t => ?_
  exact ContinuousLinearMap.ext fun v => (hN t v).symm

/-- The range of the row of paths and the vanishing paths give every bounded path. -/
theorem Reads.range_sup_vanishingPaths (h : IsFlowLine P π α β A) (hβ : IsConnection β)
    (hαn : IsNondegenerate P π α) (hβn : IsNondegenerate P π β)
    (hm : Function.Injective (shiftedHessianEnd P π hα r (-r)))
    (hp : Function.Injective (shiftedHessianEnd P π hβ (-r) r)) (hw : m.Reads A h.1 w)
    {N : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
    (hN : ∀ t v, N t v = velocityShift hα r m.σ t v -
      (fderiv ℝ m.field (π, w.1 + m.primitive (m.green w.2) t) (0, v) +
        m.gauge (w.1 + m.primitive (m.green w.2) t) v)) :
    (equationMap m.green N).range ⊔ vanishingPaths (Completion (PairFields e)) = ⊤ := by
  obtain ⟨Np, hNp, hbp⟩ := m.exists_velocityLimit (π := π) hβ hβn 1 (by simpa using hp)
  obtain ⟨Nm, hNm, hbm⟩ := m.exists_velocityLimit (π := π) hα hαn (-1) (by simpa using hm)
  obtain ⟨Gp, hGp⟩ := exists_isEndOperator_of_bijective m.isEndOperator hbp
  obtain ⟨Gm, hGm⟩ := exists_isEndOperator_of_bijective m.isEndOperator hbm
  rw [range_equationMap m.isEndOperator]
  refine rightHandSides_sup_vanishingPaths hGp hGm ?_ ?_
  · rw [hNp]
    refine m.tendsto_velocityPart hN
      ((tendsto_embed_sub_atTop h hα hβ 2).congr fun t => (hw.point t).symm) ?_
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun t => norm_nonneg _)
      (fun t => abs_tanh_sub_one_le) ?_)
    simpa using ((Real.tendsto_exp_atBot.comp
      ((tendsto_const_mul_atBot_of_neg (by norm_num : (-2 : ℝ) < 0)).2 tendsto_id)).const_mul 2)
  · rw [hNm]
    refine m.tendsto_velocityPart hN
      ((tendsto_embed_sub_atBot h hα hβ hα 2).congr fun t => (hw.point t).symm) ?_
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (g := fun t => 2 * Real.exp (2 * t))
      (fun t => norm_nonneg _)
      (fun t => by rw [Real.norm_eq_abs, sub_neg_eq_add]; exact abs_tanh_add_one_le) ?_)
    simpa using ((Real.tendsto_exp_atBot.comp
      ((tendsto_const_mul_atBot_of_pos (by norm_num : (0 : ℝ) < 2)).2 tendsto_id)).const_mul 2)

/-- The bump targets give the vanishing paths. -/
theorem vanishingPaths_le_of_targets {W : Submodule ℝ (VelocityPaths e × Completion (PairFields e))}
    (hW : IsClosed (W : Set (VelocityPaths e × Completion (PairFields e))))
    (htargets : ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ → ∀ u : PairFields e,
      ∃ f : VelocityPaths e, (∀ t, f t = χ t • (solvableOperator_extendedHessianEnd hα).embed 2 u) ∧
        (f, (0 : Completion (PairFields e))) ∈ W) :
    vanishingPaths (Completion (PairFields e)) ≤
      W.comap (LinearMap.inl ℝ (VelocityPaths e) (Completion (PairFields e))) := by
  refine vanishingPaths_le_of_forall_smul_mem
    ((solvableOperator_extendedHessianEnd hα).denseRange_embed 2)
    (hW.preimage (continuous_id.prodMk continuous_const)) fun χ hχ hs v hv => ?_
  obtain ⟨u, rfl⟩ := hv
  obtain ⟨f, hf, hfW⟩ := htargets χ hχ hs u
  exact ⟨f, hfW, hf⟩

/-- With the vanishing paths a subspace with the range has the range of the row of paths. -/
theorem Reads.range_equationMap_le {hA : ∀ t, IsConnection (A t)} (hw : m.Reads A hA w)
    {N : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
    (hN : ∀ t v, N t v = velocityShift hα r m.σ t v -
      (fderiv ℝ m.field (π, w.1 + m.primitive (m.green w.2) t) (0, v) +
        m.gauge (w.1 + m.primitive (m.green w.2) t) v))
    {D₂ : Completion (PairFields e) →L[ℝ] Completion (PairFields e)}
    (hsnd : ∀ x z, (fderiv ℝ m.map (π, w) (0, (x, z))).2 = D₂ x)
    {W : Submodule ℝ (VelocityPaths e × Completion (PairFields e))}
    (hrange : ((fderiv ℝ m.map (π, w)).comp (ContinuousLinearMap.inr ℝ P.Element
      (Completion (PairFields e) × VelocityPaths e))).range ≤ W)
    (hvan : vanishingPaths (Completion (PairFields e)) ≤
      W.comap (LinearMap.inl ℝ (VelocityPaths e) (Completion (PairFields e)))) :
    (equationMap m.green N).range ≤
      W.comap (LinearMap.inl ℝ (VelocityPaths e) (Completion (PairFields e))) := by
  obtain ⟨x, z⟩ := w
  obtain ⟨k, hk, hk0⟩ := exists_fieldHessianPath m.contDiff_field m.bound_field m.gauge π
    (BoundedContinuousFunction.const ℝ x + m.primitive (m.green z)) (m.green z)
    hw.tendsto_atBot hw.tendsto_atTop
  rintro _ ⟨v, rfl⟩
  have h1 : ((fderiv ℝ m.map (π, (x, z)) (0, (0, v))).1, (0 : Completion (PairFields e))) ∈ W :=
    hrange ⟨(0, v), Prod.ext rfl ((hsnd 0 v).trans (map_zero D₂))⟩
  rw [fderiv_map_fst_zero m x z v hN fun t u => hk t u] at h1
  have h3 := W.sub_mem h1 (hvan (mulOp_mem_vanishingPaths (tendsto_zero_of_eventually_small hk0).1
    (tendsto_zero_of_eventually_small hk0).2 (m.primitive (m.green v))))
  show ((equationMap m.green N) v, (0 : Completion (PairFields e))) ∈ W
  convert h3 using 1
  exact Prod.ext (by simp) (by simp)

/-- **The reduction to bump targets.**  A closed subspace with the range of the derivative at a
reading and every product of a bump with a smooth field is everything. -/
theorem Reads.eq_top_of_targets (h : IsFlowLine P π α β A) (hβ : IsConnection β)
    (hαn : IsNondegenerate P π α) (hβn : IsNondegenerate P π β)
    (h₂ : Function.Injective (shiftedHessianEnd P π hα (2 * r) 0))
    (hm : Function.Injective (shiftedHessianEnd P π hα r (-r)))
    (hp : Function.Injective (shiftedHessianEnd P π hβ (-r) r)) (hw : m.Reads A h.1 w)
    {W : Submodule ℝ (VelocityPaths e × Completion (PairFields e))}
    (hW : IsClosed (W : Set (VelocityPaths e × Completion (PairFields e))))
    (hrange : ((fderiv ℝ m.map (π, w)).comp (ContinuousLinearMap.inr ℝ P.Element
      (Completion (PairFields e) × VelocityPaths e))).range ≤ W)
    (htargets : ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ → ∀ u : PairFields e,
      ∃ f : VelocityPaths e, (∀ t, f t = χ t • (solvableOperator_extendedHessianEnd hα).embed 2 u) ∧
        (f, (0 : Completion (PairFields e))) ∈ W) : W = ⊤ := by
  obtain ⟨D₂, hD₂, hsnd⟩ := hw.bijective_startPart h hβ hαn h₂
  obtain ⟨L, hL⟩ := exists_fieldDerivPath m.contDiff_field m.bound_field m.gauge π
    (BoundedContinuousFunction.const ℝ w.1 + m.primitive (m.green w.2))
  set N : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e)) :=
    velocityShift hα r m.σ - L
  have hN : ∀ t v, N t v = velocityShift hα r m.σ t v -
      (fderiv ℝ m.field (π, w.1 + m.primitive (m.green w.2) t) (0, v) +
        m.gauge (w.1 + m.primitive (m.green w.2) t) v) :=
    fun t v => congrArg (velocityShift hα r m.σ t v - ·) (hL t v)
  have hvan := vanishingPaths_le_of_targets hW htargets
  refine eq_top_of_triangular (fun y => ?_) hrange
    (eq_top_iff.2 ((hw.range_sup_vanishingPaths h hβ hαn hβn hm hp hN).ge.trans
      (sup_le (hw.range_equationMap_le hN hsnd hrange hvan) hvan)))
  obtain ⟨x, hx⟩ := hD₂.2 y
  exact ⟨(x, 0), (hsnd x 0).trans hx⟩

end VelocityModel

end FarTopology.InstantonClosed

end
