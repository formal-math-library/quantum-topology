/-
Exceptional solutions along a regular contraction at fixed frames have one sign.
-/
import Canon.InstantonFloer.Closed.Proofs.Gluing.FixedFrameSwitch
import Canon.InstantonFloer.Closed.Proofs.Gluing.ParameterPointFraming
import Canon.InstantonFloer.Closed.Proofs.Gluing.SegmentLine

/-!
# The signs of exceptional solutions along a segment

Where the operator with the column of the parameter reaches every right hand side and has no
kernel with the parameter, the border of the parameter without further equation frames it.  So an
exceptional solution of a regular contraction at fixed frames has one sign.

## Main results

* `FarTopology.InstantonClosed.isPathFraming_parameterBorder_zero`: the framing.
* `FarTopology.InstantonClosed.isPathFraming_exceptional_segment`: the framing at a solution.
* `FarTopology.InstantonClosed.existsUnique_isExceptionalSign_segment`: the sign.
* `FarTopology.InstantonClosed.exists_exceptionalSigns_segment`: signs for all of them.
-/

open Set Module Filter Topology UniformSpace InstantonFloer.Closed
open SingularInstanton (Border)
open scoped Manifold ContDiff Quaternion RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

open Cylinder

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}
  {F : ℝ → OrientedFrame o}

section Column

variable (hF : ∀ i j, IsSmoothFamily fun t x => e.transition (F t) x i j) {a : ℝ}
  (hFl : ∀ t, t ≤ -a → F t = F (-a)) (hFr : ∀ t, a ≤ t → F t = F a)
  {K : ℝ → End ℝ (PairFields e)}
  {B : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
  {D : PairPath M → PairPath M} (hD : IsMovingOperator e F K D)
  (hK : IsZeroOrderPath isConnection_trivial K B)
  {Bp Bm : Completion (PairFields e) →L[ℝ] Completion (PairFields e)} {κ C μp μm : ℝ} (hκ : 0 < κ)
  (hKp : ∀ t, 0 ≤ t → ‖B t - Bp‖ ≤ C * Real.exp (-κ * t))
  (hKm : ∀ t, t ≤ 0 → ‖B t - Bm‖ ≤ C * Real.exp (κ * t))
  (hgp : IsEndGap toCompletion (Cylinder.movingHessian e F a) Bp μp)
  (hgm : IsEndGap toCompletion (Cylinder.movingHessian e F (-a)) Bm μm)
  {col : smoothPaths M} (hcol : (col : PairPath M) ∈ sections e)
  {cb : ℝ →ᵇ Completion (PairFields e)}
  (hcb : ∀ t, cb t = (pathPairFields e F col t : Completion (PairFields e)))
  (htop : pathRightHandSides toCompletion (Cylinder.movingHessian e F) B ⊔ ℝ ∙ cb = ⊤)

include hF hFl hFr hD hK hκ hKp hKm hgp hgm hcol hcb htop

/-- **The border of the parameter without equation frames** where there is no kernel with the
parameter. -/
theorem isPathFraming_parameterBorder_zero {L : ℝ → Pair M → Pair M}
    (hL : pathOperator L (fun _ => 0) = D)
    (hinj : ∀ τ : ℝ, ∀ u ∈ sections e, D u + τ • (col : PairPath M) = 0 → τ = 0 ∧ u = 0) :
    IsPathFraming e L
      (parameterBorder (n := 0) (col : PairPath M) (fun _ i => i.elim0) Fin.elim0) := by
  have hlin := hD.isLinearMap (orientationSubmodule_le_smoothPaths (e := e))
  have hcE : (col : PairPath M) ∈ orientationSubmodule e :=
    sectionsSubmodule_le_orientationSubmodule (by rwa [← SetLike.mem_coe, coe_sectionsSubmodule])
  refine ⟨even_two, ?_⟩
  rw [hL]
  show Border.IsFraming (⟨2, 1, ![0, (col : PairPath M)],
    fun _ => Fin.cons 0 fun i => i.elim0,
    Matrix.of (Fin.cons ![1, 0] fun i => ![0, Fin.elim0 i])⟩ :
      Border (PairPath M) (PairPath M)) D
      (orientationSubmodule e) (orientationSubmodule e) (evalForms M)
  refine ⟨Fin.forall_fin_two.2 ⟨(orientationSubmodule e).zero_mem, hcE⟩,
    fun i => ⟨(0, Classical.arbitrary M), 0, funext fun u => by
      obtain rfl : i = 0 := Subsingleton.elim _ _
      show (0 : ℝ) = _
      simp⟩,
    fun u _ w _ => funext fun i => ?_, fun r u _ => funext fun i => ?_, fun f hf y => ?_⟩
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    exact (add_zero (0 : ℝ)).symm
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    exact (mul_zero r).symm
  obtain ⟨τ, u, hu, hf₁⟩ := exists_add_column_eq hF hFl hFr hD hK hκ hKp hKm hgp hgm hcol hcb
    htop hf
  refine ⟨(u, ![y 0, τ]), ⟨hu, (extend_parameterBorder_apply D col (fun _ i => i.elim0) Fin.elim0
    _ _).trans (Prod.ext hf₁ (funext fun i => ?_))⟩, ?_⟩
  · obtain rfl : i = 0 := Fin.fin_one_eq_zero i
    rfl
  rintro ⟨w, p⟩ ⟨hw, hwe⟩
  have hwe' := (extend_parameterBorder_apply D col (fun _ i => i.elim0) Fin.elim0 w p).symm.trans
    hwe
  have hDw : D w + p 1 • (col : PairPath M) = f := congrArg Prod.fst hwe'
  have hp0 : p 0 = y 0 := congrFun (congrArg Prod.snd hwe') 0
  have hd : w - u ∈ orientationSubmodule e := Submodule.sub_mem _ hw hu
  have hd0 : D (w - u) + (p 1 - τ) • (col : PairPath M) = 0 := by
    rw [show D (w - u) = D w - D u from hlin.map_sub ⟨w, hw⟩ ⟨u, hu⟩, sub_smul,
      sub_add_sub_comm, hDw, hf₁, sub_self]
  obtain ⟨h1, h2⟩ := hinj _ _
    (mem_sections_of_add_column hF hFl hFr hD hK hκ hKm hgm hcol hd hd0) hd0
  exact Prod.ext (sub_eq_zero.1 h2) (funext (Fin.forall_fin_two.2 ⟨hp0, sub_eq_zero.1 h1⟩))

end Column

section Segment

variable {P : PerturbationFamily e} {π : P.Element} {P' : PerturbationFamily e'} {π' : P'.Element}
  {H : Homotopy P π P' π'} {K : Homotopy P' π' P π} {T : ℝ}
  (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M) (hπ : IsAdmissible P π) (hT : 1 ≤ T)
  (hF : IsSmoothFramePath e F) (hFe : ∀ t, T + 1 ≤ |t| → F t = e) {σ : ℝ × ℝ → P.Element}
  (hσ : ContDiff ℝ ∞ σ) (hσout : ∀ r t, T + 1 ≤ |t| → σ (r, t) = 0)
  (hreg : IsRegularContraction H K T (fun r t => (σ (r, t)).1) fun _ => F)
  (hrest : ∀ r ∈ Ioo (0 : ℝ) 1, r ∉ Ioo (1 / 4 : ℝ) (3 / 4) →
    ∀ t, deriv (fun s => σ (s, t)) r = 0)
  (d : OrientationData P π)

include hM hπ hT hF hFe hσ hσout hreg hrest

/-- **The border of the parameter without equation frames at an exceptional solution** of a
regular contraction at fixed frames. -/
theorem isPathFraming_exceptional_segment {b z : IrreducibleCriticalClass P π}
    {p : ℝ × (ℝ → Form M)}
    (hp : p ∈ exceptionalSolutions H K T (fun r t => (σ (r, t)).1) (fun _ => F) d b z) :
    IsPathFraming e
      (fun t => pathOperatorAt e F (contractionGradient H K T (fun r t => (σ (r, t)).1) p.1) t
        (p.2 t))
      (parameterBorder (n := 0) (parameterColumn e (fun _ => F)
        (contractionGradient H K T fun r t => (σ (r, t)).1) p.1 p.2) (fun _ i => i.elim0)
        Fin.elim0) := by
  obtain ⟨hp₁, g, hg, hA, hinj⟩ := hp
  have hα : d.rep b ∈ criticalSet P π ∧ IsIrreducible e (d.rep b) :=
    ⟨rep_mem_criticalSet d b, isIrreducible_rep d b⟩
  have hβ : gaugeTransform e g (d.rep z) ∈ criticalSet P π ∧
      IsIrreducible e (gaugeTransform e g (d.rep z)) :=
    ⟨gaugeTransform_mem_criticalSet P π hg (rep_mem_criticalSet d z),
      isIrreducible_gaugeTransform (isIrreducible_rep d z) hg⟩
  set c : ℝ → ℝ → ℕ → ℝ := fun r t => (σ (r, t)).1
  have hmid : p.1 ∈ Ioo (1 / 4 : ℝ) (3 / 4) := by
    by_contra hmid
    exact one_ne_zero (hinj 1 0 ((Set.ext_iff.1 coe_sectionsSubmodule _).1 (Submodule.zero_mem _))
      (by rw [parametrisedLinearization_eq_of_notMem hF.smooth hT hσ (fun _ _ _ => rfl) hσout hFe
        hA hα hβ hrest hp₁ hmid, pathLinearization_zero])).1
  have hpair := isRegularPair_contraction hF.smooth hσ (fun _ _ _ => rfl) hσout hFe hA hα hβ hreg
    hmid
  obtain ⟨Φ, Φ', hΦ, hΦ', hG, hfar, -⟩ :=
    exists_twoGradient_contraction (H := H) (K := K) hT hσ (c := c) (fun _ _ _ => rfl) hσout
  obtain ⟨hcol, -⟩ := parameterColumn_contraction_mem_sections (c := c) hF.smooth hT hσ
    (fun _ _ _ => rfl) hσout hFe hA hα.1.1 hβ.1.1
  have ha : (0 : ℝ) ≤ T + 2 := by linarith
  have hFe' : ∀ t, T + 2 ≤ |t| → F t = e := fun t ht => hFe t (by linarith)
  have hslice : ∀ {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] (Ψ : ℝ × ℝ → X) (x : X),
      ContDiff ℝ ∞ Ψ → (∀ t, T + 1 < |t| → Ψ (p.1, t) = x) →
        ∀ j, IsBddSmooth j fun t => Ψ (p.1, t) := fun {X} _ _ Ψ x hΨ hx j => by
    simpa using isBddSmooth_add_of_support x ((hΨ.comp (by fun_prop : ContDiff ℝ ∞ fun t : ℝ =>
      (p.1, t))).sub contDiff_const) (a := T + 2)
      (fun t ht => sub_eq_zero.2 (hx t (by linarith))) j
  obtain ⟨K₀, B, C, κ, hκ, hB, hKm, hKp, -, -, hD, K', B', hK', hadj⟩ :=
    exists_twoGradientTerm_operator (hG p.1) hF.smooth ha hFe'
      (hslice Φ π hΦ fun t ht => (hfar p.1 t ht).1)
      (hslice Φ' 0 hΦ' fun t ht => (hfar p.1 t ht).2)
      (fun t ht => (hfar p.1 t (by linarith)).1) (fun t ht => (hfar p.1 t (by linarith)).2)
      hA hα.1.1 hβ.1.1
  have hl : ∀ t, t ≤ -(T + 2) → F t = F (-(T + 2)) := fun t ht => by
    rw [hFe' t (le_abs.2 (Or.inr (le_neg.1 ht))),
      hFe' (-(T + 2)) (by rw [abs_neg]; exact le_abs_self _)]
  have hr : ∀ t, T + 2 ≤ t → F t = F (T + 2) := fun t ht => by
    rw [hFe' t (ht.trans (le_abs_self t)), hFe' _ (le_abs_self _)]
  have hgap : ∀ {γ : Form M} (hγ : IsConnection γ), γ ∈ criticalSet P π ∧ IsIrreducible e γ →
      ∀ t, T + 2 ≤ |t| → ∃ μ, IsEndGap toCompletion (Cylinder.movingHessian e F t)
        (endTerm P π hγ) μ := fun hγ h t ht => by
    obtain ⟨μ, -, hg⟩ := exists_isEndGap_hessian (P := P) (π := π) isConnection_trivial hγ
      (injective_hessianEnd_of_isNondegenerate hγ h.2 (hπ.2.1 _ h.1))
      (endTerm_coe (P := P) (π := π) hγ)
    exact ⟨μ, by rwa [movingHessian_eq_of_eq (hFe' t ht)]⟩
  obtain ⟨μm, hgm⟩ := hgap hα.1.1 hα (-(T + 2)) (by rw [abs_neg]; exact le_abs_self _)
  obtain ⟨μp, hgp⟩ := hgap hβ.1.1 hβ (T + 2) (le_abs_self _)
  have hsym : ∀ {γ : Form M} (hγ : IsConnection γ) u v,
      ⟪endTerm P π hγ u, v⟫ = ⟪u, endTerm P π hγ v⟫ := fun hγ u v => by
    rw [← ContinuousLinearMap.adjoint_inner_right, adjoint_endTerm hγ]
  obtain ⟨cb, hcb⟩ := exists_boundedPath_fields hF.smooth hl hr
    (u := ⟨_, ⟨⟨hcol.1, hcol.2.1⟩, hcol.2.2.1⟩⟩) hcol
  have htop := pathRightHandSides_sup_column_eq_top hF.smooth ha hl hr hκ hgp hgm hB hKp hKm
    (col := ⟨_, ⟨⟨hcol.1, hcol.2.1⟩, hcol.2.2.1⟩⟩) hcb hM (hasChainRule_twoGradient (hG p.1) F)
    (fun k hk t X hX => twoGradient_gaugeTransform (hG p.1) hk t hX) hA hD hK' hadj
    (hsym hβ.1.1) (hsym hα.1.1) fun u hu => by
      obtain ⟨τ, v, hv, h⟩ := hpair u hu
      exact ⟨τ, v, hv, fun t => by
        rw [← h t, parametrisedLinearization_eq_add_column]
        rfl⟩
  exact isPathFraming_parameterBorder_zero hF.smooth hl hr hD hB hκ hKp hKm hgp hgm
    (col := ⟨_, ⟨⟨hcol.1, hcol.2.1⟩, hcol.2.2.1⟩⟩) hcol hcb htop
    (pathOperator_pathOperatorAt_zero F (contractionGradient H K T c p.1) p.2) fun τ u hu h =>
      hinj τ u hu (by rw [parametrisedLinearization_eq_add_column]; exact h)

/-- **An exceptional solution of a regular contraction at fixed frames has one sign.** -/
theorem existsUnique_isExceptionalSign_segment {b z : IrreducibleCriticalClass P π}
    {p : ℝ × (ℝ → Form M)}
    (hp : p ∈ exceptionalSolutions H K T (fun r t => (σ (r, t)).1) (fun _ => F) d b z) :
    ∃! w, IsExceptionalSign H K T (fun r t => (σ (r, t)).1) (fun _ => F) d b z p w := by
  have hfr := isPathFraming_exceptional_segment hM hπ hT hF hFe hσ hσout hreg hrest d hp
  obtain ⟨hp₁, g, hg, hA, hinj⟩ := hp
  set c : ℝ → ℝ → ℕ → ℝ := fun r t => (σ (r, t)).1
  have hsw : ∀ k ∈ gaugeGroup M,
      IsPathSolution e F (contractionGradient H K T c p.1) (d.rep b)
        (gaugeTransform e k (d.rep z)) p.2 →
      IsSwitchable e (fun t => pathOperatorAt e F (contractionGradient H K T c p.1) t (p.2 t))
        (d.framing b) ((d.framing z).transport (gaugeConj k) (gaugeConj k⁻¹)) := fun k hk h => by
    refine (hasMovingSwitchTheory_contraction H K hT hF hFe hσ hσout
      fun A hA' _ => hπ.2.1 A hA').switchable p.1 _ _ p.2 _ _ ?_ ?_ ⟨h.1, h.2.1, h.2.2.2⟩
    · rw [← pointFraming_rep d b]
      exact isEndFraming_pointFraming d (mem_criticalSet_rep d b) (isIrreducible_rep d b)
    · rw [← pointFraming_rep_gauge d z hk]
      exact isEndFraming_pointFraming d
        (gaugeTransform_mem_criticalSet P π hk (mem_criticalSet_rep d z))
        (isIrreducible_gaugeTransform (isIrreducible_rep d z) hk)
  obtain ⟨w, -, hw⟩ := (hsw g hg hA).exists_isPathSign hfr
  refine ⟨w, ⟨⟨hp₁, g, hg, hA, hinj⟩, g, hg, hA, hw⟩, ?_⟩
  rintro w' ⟨-, g', hg', hA', hw'⟩
  rw [transport_gaugeConj_eq (isIrreducible_rep d z) hg' hg
    (eq_of_isExpSmall_sub (c := 0) hA'.2.2.2.2 (by simpa using hA.2.2.2.2))] at hw'
  exact (hsw g hg hA).isPathSign_unique hfr hw hw'

/-- **Signs for all exceptional solutions**, each the only one. -/
theorem exists_exceptionalSigns_segment :
    ∃ w : IrreducibleCriticalClass P π → IrreducibleCriticalClass P π → ℝ × (ℝ → Form M) → ℤ,
      ∀ b z, ∀ p ∈ exceptionalSolutions H K T (fun r t => (σ (r, t)).1) (fun _ => F) d b z,
        IsExceptionalSign H K T (fun r t => (σ (r, t)).1) (fun _ => F) d b z p (w b z p) ∧
          ∀ v, IsExceptionalSign H K T (fun r t => (σ (r, t)).1) (fun _ => F) d b z p v →
            v = w b z p := by
  classical
  refine ⟨fun b z p =>
    if h : p ∈ exceptionalSolutions H K T (fun r t => (σ (r, t)).1) (fun _ => F) d b z then
      (existsUnique_isExceptionalSign_segment hM hπ hT hF hFe hσ hσout hreg hrest d h).choose
    else 0, fun b z p hp => ?_⟩
  simp only [dif_pos hp]
  exact (existsUnique_isExceptionalSign_segment hM hπ hT hF hFe hσ hσout hreg hrest d
    hp).choose_spec

end Segment

end FarTopology.InstantonClosed

end
