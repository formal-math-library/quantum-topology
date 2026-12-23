/-
An isolated solution over a product cobordism that moves from one connection to another.
-/
import Canon.Lemmas.InstantonFloer.ConstantSolutions
import Canon.Lemmas.FurtherProofs.SingularSigns.StaticSolutions

/-!
# Solutions that move

Let `M` be a non-degenerate flat connection of a link with an arc.  The path from `M` to a nearby
connection solves the anti-self-duality equations with the perturbation term that cancels the
self-dual part of its curvature.  Its linearised operator is near that of the constant path `M`, so
it is a bijection too.

## Main results

* `SingularInstanton.CobordismSignSanity.eventually_bijOn_path`: the linearised operators.
* `SingularInstanton.CobordismSignSanity.eventually_isIsolatedInstanton_path`: isolated solutions.
-/

open scoped Manifold ContDiff Quaternion BoundedContinuousFunction Topology
open Set Filter UniformSpace FurtherProofs.Orbifold OrbifoldSpace
open GaugeAnalysis.InstantonChain (posDef_of_isOrbifoldMetric smoothOn_of_isOrbifoldMetric)

noncomputable section

set_option maxSynthPendingDepth 3

namespace SingularInstanton.CobordismSignSanity

section Abstract

/-- The values of a continuous function along short paths from a point. -/
private theorem eventually_exists_boundedContinuous {X : Type*} [PseudoMetricSpace X] {g : ℝ → X}
    (hg : Continuous g) {f : ℝ → ℝ} (hf : Continuous f) (hf' : ∀ t, f t ∈ Icc (0 : ℝ) 1)
    {U : Set (ℝ →ᵇ X)} (hU : U ∈ 𝓝 (.const ℝ (g 0))) :
    ∀ᶠ s in 𝓝 (0 : ℝ), ∃ b ∈ U, ∀ t, b t = g (s * f t) := by
  obtain ⟨ε, hε, h⟩ := Metric.mem_nhds_iff.1 hU
  obtain ⟨δ, hδ, h'⟩ := Metric.continuousAt_iff.1 hg.continuousAt (ε / 2) (half_pos hε)
  filter_upwards [Metric.ball_mem_nhds 0 hδ] with s hs
  have h1 (t : ℝ) : dist (g (s * f t)) (g 0) ≤ ε / 2 := by
    refine (h' ?_).le
    rw [Real.dist_0_eq_abs, abs_mul, abs_of_nonneg (hf' t).1]
    exact (mul_le_of_le_one_right (abs_nonneg s) (hf' t).2).trans_lt (by simpa using hs)
  refine ⟨.mkOfBound ⟨_, hg.comp (continuous_const.mul hf)⟩ (ε / 2 + ε / 2) fun t t' =>
    (dist_triangle_right _ _ (g 0)).trans (add_le_add (h1 t) (h1 t')), h ?_, fun _ => rfl⟩
  exact ((BoundedContinuousFunction.dist_le (half_pos hε).le).2 h1).trans_lt (half_lt_self hε)

/-- A combination with the coefficients `1` and `0`. -/
private theorem eq_combination {X : Type*} [AddCommGroup X] [Module ℝ X] (x y z : X) :
    x = (1 - (0 : ℝ)) • x + (0 : ℝ) • y - (0 : ℝ) • z := by
  simp

/-- Operators with a slice term depend continuously on it. -/
private theorem continuous_add_comp {B C F G J : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup C] [NormedSpace ℝ C] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup J] [NormedSpace ℝ J]
    (d : J →L[ℝ] G) (s : B →L[ℝ] C →L[ℝ] C) (l : C →L[ℝ] G) (l' : F →L[ℝ] C) (j : J →L[ℝ] F) :
    Continuous fun b => d + (l ∘L s b ∘L l') ∘L j :=
  continuous_const.add
    ((continuous_const.clm_comp (s.continuous.clm_comp continuous_const)).clm_comp continuous_const)

end Abstract

section Slice

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [OrbifoldSpace I N] [I.Boundaryless] [MeasurableSpace N]
  [BorelSpace N] [T2Space N] [CompactSpace N] {T : MetricFrame I N 3} {F : QuaternionBundle T}
  {A a : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}

/-- Near connections have near terms. -/
private theorem exists_norm_limitTerm_sub_le (S : SliceTerm F) : ∃ C : ℝ, 0 < C ∧
    ∀ {A B} (hA : F.IsConnection A) (hB : F.IsConnection B) {r : ℝ}, 0 ≤ r →
      (∀ x, ‖A x - B x‖ ≤ r) → ‖S.limitTerm hA - S.limitTerm hB‖ ≤ C * r := by
  obtain ⟨C, hC, h⟩ := S.exists_norm_hessian_sub_le
  refine ⟨C, hC, fun {A B} hA hB r hr hAB => ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    fun x => ?_⟩
  refine Completion.induction_on x (isClosed_le (by fun_prop) (by fun_prop)) fun u => ?_
  rw [_root_.sub_apply, SliceTerm.limitTerm_coe, SliceTerm.limitTerm_coe, ← Completion.coe_sub,
    Completion.norm_coe, Completion.norm_coe, sub_sub_sub_cancel_right]
  exact h A B hA hB r hAB u

/-- The terms of the Hessians at the connections of a line. -/
private theorem continuous_limitTerm (S : SliceTerm F) (ha : F.IsConnection a)
    (hl : ∀ r : ℝ, F.IsConnection (A + r • a)) : Continuous fun r => S.limitTerm (hl r) := by
  obtain ⟨C, hC, h⟩ := exists_norm_limitTerm_sub_le S
  obtain ⟨K, hK⟩ : ∃ K, ∀ x, ‖a x‖ ≤ K :=
    (isCompact_range ha.1.continuous_norm).bddAbove.imp fun K hK x => hK ⟨x, rfl⟩
  refine continuous_iff_continuousAt.2 fun s => tendsto_iff_norm_sub_tendsto_zero.2
    (squeeze_zero (fun _ => norm_nonneg _) (fun r => h (hl r) (hl s) (r := |r - s| * |K|)
      (by positivity) fun x => ?_) (Continuous.tendsto' (by fun_prop) s 0 (by simp)))
  rw [Pi.add_apply, Pi.add_apply, add_sub_add_left_eq_sub, Pi.smul_apply, Pi.smul_apply, ← sub_smul,
    norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left ((hK x).trans (le_abs_self K)) (abs_nonneg _)

end Slice

section Line

variable {N : SliceDatum (𝓡 3)} {A a : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}

/-- Equal connections have equal terms. -/
private theorem limitTerm_congr {A' : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (hA : N.bundle.IsConnection A) (hA' : N.bundle.IsConnection A') (e : A = A') :
    N.term.limitTerm hA = N.term.limitTerm hA' := by
  subst e
  rfl

/-- Operators over the cylinder depend continuously on their terms. -/
private theorem continuous_line : Continuous N.line := by
  unfold SliceDatum.line MetricBundle.lineOperator MetricBundle.diracOperator
  exact continuous_add_comp _ _ _ _ _

/-- Near a non-degenerate connection the operators along short paths are invertible. -/
theorem eventually_isInvertible_line (ha : N.bundle.IsConnection a)
    (hl : ∀ r : ℝ, N.bundle.IsConnection (A + r • a))
    (h : (N.line (.const ℝ (N.term.limitTerm (hl 0)))).IsInvertible)
    {f : ℝ → ℝ} (hf : Continuous f) (hf' : ∀ t, f t ∈ Icc (0 : ℝ) 1) :
    ∀ᶠ s in 𝓝 (0 : ℝ), ∃ b : ℝ →ᵇ N.ZeroTerm, (N.line b).IsInvertible ∧
      ∀ t, b t = N.term.limitTerm (hl (s * f t)) :=
  eventually_exists_boundedContinuous (continuous_limitTerm N.term ha hl) hf hf'
    (U := {b | (N.line b).IsInvertible})
    (continuous_line.continuousAt.preimage_mem_nhds (ContinuousLinearEquiv.isOpen.mem_nhds h))

end Line

variable {n : ℕ} {Γ : ArcLink (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {G : Gram}
  {M u : Form}

/-- **Solutions that move.**  The linearised operator of the path `M + s f u`, for a non-degenerate
flat connection `M` and small `s`, is a bijection. -/
theorem eventually_bijOn_path (hG : IsOrbifoldMetric Γ G) (hM : IsSingularModel Γ M)
    (hM' : M ∈ configurationSpace Γ.complement G M)
    (hi : HasInjectiveHessian Γ.complement G M (fun _ => 0) M)
    (hu : IsOrbifoldSmooth Γ.complement G M (0, u)) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hf' : ∀ t, f t ∈ Icc (0 : ℝ) 1) : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ V : ℝ → Form,
      let S := cobordismSpaces (fun _ => Γ.complement) fun _ x => productGram (G x)
      let D := cobordismOperator (fun _ => Γ.complement) (fun _ x => productGram (G x))
        (fun t _ => V t) fun t => (0, M + (s * f t) • u)
      BijOn (S.extend D 0) (S.domain D 0) (S.values 0) := by
  obtain ⟨ζ, T, F, R, hζ, h⟩ := hG.exists_isSphere hM
  let _ : MeasurableSpace (ConeSphere ζ) := borel _
  have : BorelSpace (ConeSphere ζ) := ⟨rfl⟩
  let N : SliceDatum (𝓡 3) := { Slice := ConeSphere ζ, frame := T, bundle := F, term := 0 }
  obtain ⟨J⟩ := nonempty_tangentField Γ.link
  obtain ⟨v, -, hv, -⟩ := SliceDatum.exists_unitForm_readField (N := N)
    (j := .refl (ConeSphere ζ)) hζ (fun x => ⟨_, isLift_refl x⟩) h J
  have hT : IsTermOf Γ.complement R (fun x => x.1) G M (fun _ => 0) N.term :=
    h.isTermOf fun _ _ => rfl
  let A := toForm Γ.complement R (fun x : N.Slice => x.1) N.bundle (M - M)
  let a : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ] := fun x =>
    (toSection Γ.complement R (fun x : N.Slice => x.1) N.bundle (0, u) x).snd
  have hl (s : ℝ) : M + s • u ∈ configurationSpace Γ.complement G M ∧
      toForm Γ.complement R (fun x : N.Slice => x.1) N.bundle (M + s • u - M) = A + s • a :=
    h.line hM' hu s
  have hA : N.bundle.IsConnection A := h.isConnection_toForm hM'
  have hc (s : ℝ) : N.bundle.IsConnection (A + s • a) := (hl s).2 ▸ h.isConnection_toForm (hl s).1
  have ha : N.bundle.IsConnection a := by simpa using (hc 1).sub hA
  have h0 : (N.line (.const ℝ (N.term.limitTerm (hc 0)))).IsInvertible := by
    rw [limitTerm_congr (hc 0) hA (by simp)]
    exact SliceDatum.isInvertible_line_limitTerm hA ((h.hasInjectiveHessian_iff hT hM' hA).1 hi)
  have hpos : ∀ x ∈ Γ.complement, (G x).PosDef := fun _ => posDef_of_isOrbifoldMetric hG
  have he := EndFraming.isEquivalent_cobordismSpaces (V := Γ.complement) (g := G)
    (G := fun x => productGram (G x)) hpos fun _ _ => rfl
  filter_upwards [eventually_isInvertible_line ha hc h0 hf.continuous hf'] with s hs V
  obtain ⟨b, hs, hb⟩ := hs
  have hp : N.bundle.IsConnectionPath fun t => toForm Γ.complement R (fun x : N.Slice => x.1)
      N.bundle (M + (s * f t) • u - M) := by
    simp only [fun t => (hl (s * f t)).2]
    exact ⟨hA.path.isSmooth.add (ha.path.isSmooth.smul
      ((contDiff_const.mul hf).contMDiff.comp contMDiff_fst)), fun t => (hc (s * f t)).2⟩
  have hD {φ : PairPath} (hφ : φ ∈ (cylinderData Γ.complement G).testSections) :
      cobordismOperator (fun _ => Γ.complement) (fun _ x => productGram (G x)) (fun t _ => V t)
        (fun t => (0, M + (s * f t) • u)) φ =
      transitionOperator Γ.complement G (fun _ => 0) (unitField G J.toFun)
        (fun t => M + (s * f t) • u) (fun _ => 0) φ := by
    have h1 (B : Form) : variation Γ.complement (fun _ => 0) B = 0 :=
      variation_zero Γ.isClosed_singularSet.isOpen_compl Γ.complement_eq_inter B
    funext t
    have h2 := EndFraming.cobordismOperator_path (V := Γ.complement) (g := G)
      (h.isReading.isOpen.preimage continuous_snd) (fun x hx => hx.1) (fun x hx => (hpos x hx).1)
      (fun x hx => (hpos x hx).det_pos) (G := fun x => productGram (G x)) (fun _ _ => rfl)
      (f := fun _ => 0) (fun t => M + (s * f t) • u) φ (fun r x hx a => by simp [h1]) t
    rw [transitionOperator, zero_div, zero_smul, sub_zero, sub_zero, one_smul, ← h2]
    simp [cobordismOperator, h1, starTwo_zero]
  obtain ⟨A₁, hA₁⟩ := h.exists_squareSpace 0
  have hcl := IsSphere.isClosure_transitionOperator (N := N) h hT
    (h.isReading.smoothOn_unitField (fun x hx => mem_sphere_zero_iff_norm.2 hx.1) J) hv hA₁
    (B := fun t => M + (s * f t) • u) (fun t => (hl _).1) hp (s := fun _ => 0) continuous_const
    (b := b) fun t => (hb t).trans
      ((limitTerm_congr _ _ (hl _).2.symm).trans (eq_combination _ _ _))
  intro S D
  rw [he.extend_eq (fun u hu => hD hu) (fun _ _ _ => EndFraming.valueAt_cobordismOperator) 0,
    he.domain_eq (fun u hu => hD hu) (fun _ _ _ => EndFraming.valueAt_cobordismOperator) 0,
    he.values_eq 0]
  exact hcl.bijOn hs.bijective

/-- Multiples of `i` with compact support away from the link and the arc are smooth forms of the
orbifold. -/
theorem isOrbifoldSmooth_smul_imUnit (hG : IsOrbifoldMetric Γ G) (hM : IsSingularModel Γ M)
    {φ : ℍ[ℝ] → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφ' : tsupport φ ⊆ Γ.singularSetᶜ) :
    IsOrbifoldSmooth Γ.complement G M (0, fun _ x => φ x • imUnit 0) := by
  classical
  have hV := Γ.complement_eq_inter
  let χ : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  let ψ : ℝ → ℍ[ℝ] → ℍ[ℝ] := fun t x => if ‖x‖ = 1 then (χ t * φ x) • imUnit 0 else 0
  let K : Set (ℝ × ℍ[ℝ]) := Metric.closedBall 0 2 ×ˢ (tsupport φ ∩ Metric.sphere 0 1)
  have h1 : IsOrbifoldSmooth Γ.complement G M (fun _ => 0, fun _ => ψ 0) := by
    refine isOrbifoldSmooth_of_mem_testPairs Γ.isClosed_singularSet.isOpen_compl hV
      (smoothOn_of_isOrbifoldMetric hG) (fun x hx => (posDef_of_isOrbifoldMetric hG hx).det_pos)
      hM.1 (φ := fun t => (fun _ => 0, fun _ => ψ t)) ⟨?_, fun _ => ?_⟩ 0
    · exact ⟨contDiffOn_const (c := 0), fun _ _ => rfl, ∅, isCompact_empty, fun _ h => h.elim,
        fun _ _ _ => rfl⟩
    refine ⟨fun p hp => ?_, fun t x => ?_, K, (isCompact_closedBall _ _).prod
      ((isCompact_sphere _ _).inter_left (isClosed_tsupport φ)), fun p hp => ?_, fun t x hx => ?_⟩
    · have h1 : ContDiffAt ℝ ∞ (fun q : ℝ × ℍ[ℝ] => ‖q.2‖⁻¹ • q.2) p :=
        (contDiffAt_radial hp).snd
      have h2 : ContDiffAt ℝ ∞ (fun q : ℝ × ℍ[ℝ] => (χ q.1 * φ (‖q.2‖⁻¹ • q.2)) • imUnit 0) p :=
        ((χ.contDiff.contDiffAt.comp p contDiffAt_fst).mul
          (hφ.contDiffAt.comp p h1)).smul contDiffAt_const
      refine (h2.congr_of_eventuallyEq ?_).contDiffWithinAt
      filter_upwards [isOpen_snd_ne_zero.mem_nhds hp] with q hq
      change ψ q.1 (‖q.2‖⁻¹ • q.2) = _
      exact if_pos (norm_inv_norm_smul hq)
    · by_cases hx : ‖x‖ = 1 <;> simp [ψ, hx, re_imUnit]
    · exact hV.ge ⟨hφ' hp.2.1, hp.2.2⟩
    · by_cases hx1 : ‖x‖ = 1
      · by_cases hx2 : φ x = 0
        · simp [ψ, hx2]
        · have ht : t ∉ Metric.closedBall (0 : ℝ) 2 := fun ht =>
            hx ⟨ht, subset_tsupport φ hx2, mem_sphere_zero_iff_norm.2 hx1⟩
          have h1 : χ t = 0 := χ.zero_of_le_dist (not_le.1 ht).le
          simp [ψ, h1]
      · simp [ψ, hx1]
  have e (y : ℍ[ℝ]) (hy : ‖y‖ = 1) : φ y • imUnit 0 = ψ 0 y := by
    have h2 : χ 0 = 1 := χ.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one)
    simp [ψ, hy, h2]
  refine ⟨contDiffOn_const, fun a => (h1.2.1 a).congr fun x hx => e _ ?_,
    fun x _ => ⟨rfl, fun _ => by simp [re_imUnit]⟩, fun l => ?_⟩
  · exact mem_sphere_zero_iff_norm.1 (hV.le hx).2
  · obtain ⟨C, hC⟩ := h1.2.2.2 l
    refine ⟨C, fun x hx => le_of_eq_of_le ?_ (hC x hx)⟩
    obtain ⟨e1, e2⟩ := iterate_extendedHessian_congr_sphere G M l
      (u := (0, fun _ x => φ x • imUnit 0)) (u' := (fun _ => 0, fun _ => ψ 0))
      (fun y hy => ⟨rfl, fun _ => e y hy⟩) x (mem_sphere_zero_iff_norm.1 (hV.le hx).2)
    simp only [pairNorm, e1, e2]

/-- **An isolated solution that moves**, from a non-degenerate connection to a near one. -/
theorem eventually_isIsolatedInstanton_path (hG : IsOrbifoldMetric Γ G) (hM : IsSingularModel Γ M)
    (hM' : M ∈ configurationSpace Γ.complement G M)
    (hi : HasInjectiveHessian Γ.complement G M (fun _ => 0) M) {φ : ℍ[ℝ] → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hφ' : tsupport φ ⊆ Γ.singularSetᶜ) :
    ∀ᶠ s in 𝓝 (0 : ℝ), ∃ V : ℝ → Form, IsIsolatedInstanton (fun _ => Γ.complement)
      (fun _ x => productGram (G x)) (fun t _ => V t) (fun _ => (0, M)) M M M
      (M + s • fun _ x => φ x • imUnit 0)
      fun t => (0, M + (s * Real.smoothTransition (t - 1)) • fun _ x => φ x • imUnit 0) := by
  filter_upwards [eventually_bijOn_path hG hM hM' hi (isOrbifoldSmooth_smul_imUnit hG hM hφ hφ')
    (f := fun t => Real.smoothTransition (t - 1)) (Real.smoothTransition.contDiff.comp
      (contDiff_id.sub contDiff_const)) fun t => ⟨Real.smoothTransition.nonneg _,
        Real.smoothTransition.le_one _⟩] with s hs
  refine ⟨_, ⟨?_, fun t k x _ => add_neg_cancel _⟩, hs _⟩
  convert zero_mem_cobordismSections _ _ _ _
  ext <;> simp [reference, restrict, smul_smul, mul_comm]

end SingularInstanton.CobordismSignSanity
