/-
Borders of the parameter frame the operators of nearby data with sign one.
-/
import Canon.InstantonFloer.Closed.Proofs.Cylinder.MovingFramed
import Canon.InstantonFloer.Closed.Proofs.Cylinder.MovingPathLift
import Canon.InstantonFloer.Closed.Proofs.Gluing.MovingCurveTerms
import Canon.InstantonFloer.Closed.Proofs.Gluing.MovingSwitchPath
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.ParametrisedSign

/-!
# Borders of the parameter near a framing

A border of the parameter which frames the operator of a path of perturbations along a path of
connections frames those of the nearby data, whose late end may move, with a nearby vector of the
parameter, and relative to it with sign one: the data are read by one model of moving operators,
whose terms depend in one order on the perturbations and the connections alone.

## Main results

* `FarTopology.InstantonClosed.exists_radius_relSign_parameterBorder`: the radius.
-/

open Set Module Filter Topology UniformSpace InstantonFloer.Closed
open SingularInstanton (Border relSign relSign_self)
open SpectralFlow (SolvableOperator)
open scoped Manifold ContDiff RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

open Cylinder

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  {P : PerturbationFamily e} {π : P.Element}

/-- Near a point in an induced topology is near in the metric. -/
theorem exists_radius_of_eventually_induced {Z Y : Type*} [PseudoMetricSpace Y] {f : Z → Y}
    {z₀ : Z} {p : Z → Prop}
    (h : ∀ᶠ z in @nhds Z (TopologicalSpace.induced f inferInstance) z₀, p z) :
    ∃ δ > 0, ∀ z, dist (f z) (f z₀) < δ → p z := by
  rw [nhds_induced, eventually_comap, Metric.eventually_nhds_iff] at h
  obtain ⟨δ, hδ, h⟩ := h
  exact ⟨δ, hδ, fun z hz => h hz z rfl⟩

/-- **Moving vectors in a model.**  Borders with fixed functions whose vectors move continuously in
a model of the border at a point frame nearby, with sign one relative to it, and the solutions
for one right hand side without vector move continuously. -/
theorem eventually_isFraming_relSign_eq_one {V H X : Type*} [AddCommGroup V] [Module ℝ V]
    {E : Submodule ℝ V} [NormedAddCommGroup H] [NormedSpace ℝ H] {Φ : E →ₗ[ℝ] H}
    [TopologicalSpace X] {x₀ : X} {Q0 : Set (V → ℝ)} {D : X → V → V} {m n : ℕ}
    {ψ : X → Fin m → V} {Q : V → Fin n → ℝ} {N : Matrix (Fin n) (Fin m) ℝ} {W : Set X}
    (hW : W ∈ 𝓝 x₀) {R : X → H × (Fin n → ℝ) →L[ℝ] H × (Fin m → ℝ)} (hR : ContinuousOn R W)
    (hmodel : ∀ x ∈ W, IsBorderModel (D x) (⟨m, n, ψ x₀, Q, N⟩ : Border V V) Φ (R x))
    (hψ : ∀ x j, ψ x j ∈ E) (hψc : ∀ j, Continuous fun x => Φ ⟨ψ x j, hψ x j⟩)
    (hQ : ∀ i, (fun u => Q u i) ∈ Q0) (hQlin : ∀ q ∈ Q0, IsLinearMap ℝ fun u : E => q u)
    (hL : ∀ q ∈ Q0, ∃ L : H →L[ℝ] ℝ, ∀ u : E, q u = L (Φ u))
    (hD : ∀ x, IsLinearMap ℝ fun u : E => D x u) {y : Fin n → ℝ} {u₀ : V} (hu₀ : u₀ ∈ E)
    {p₀ : Fin m → ℝ} (hs₀ : Border.extend (D x₀) (ψ x₀) Q N (u₀, p₀) = ((0 : V), y)) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ x in 𝓝 x₀, Border.IsFraming (⟨m, n, ψ x, Q, N⟩ : Border V V) (D x) E E Q0 ∧
      relSign (D x) (E : Set V) E Q0 (⟨m, n, ψ x, Q, N⟩ : Border V V)
        (⟨m, n, ψ x₀, Q, N⟩ : Border V V) = 1 ∧
      ∀ u, ∀ hu : u ∈ E, ∀ p, Border.extend (D x) (ψ x) Q N (u, p) = ((0 : V), y) →
        dist p p₀ ≤ ε ∧ dist (Φ ⟨u, hu⟩) (Φ ⟨u₀, hu₀⟩) ≤ ε := by
  set g : Border V V := ⟨m, n, ψ x₀, Q, N⟩
  choose ℓ hℓ using fun i => hL _ (hQ i)
  obtain ⟨S, hS, hSW, hfr, hsolve⟩ := exists_mem_nhds_movingBorder (x₀ := x₀) (D := D) (M := N)
    (Q := fun _ => Q) hW hR hmodel hψ hψc (fun _ i => hQ i)
    (L := fun _ => ContinuousLinearMap.pi ℓ)
    ((ContinuousLinearMap.pi ℓ).continuous.comp continuous_snd) fun _ u => funext fun i => hℓ i u
  have hg : ∀ x ∈ W, g.IsFraming (D x) E E Q0 := fun x hx =>
    (hmodel x hx).isFraming (hψ x₀) hQ hQlin
  have hx₀ := mem_of_mem_nhds hS
  have hev := eventually_relSign_eq (g := g) (Q := fun _ => Q) (M := N) hx₀ (fun x _ => hD x)
    hfr (fun x hx => hg x (hSW hx)) fun c w hw y => by
      have hmem : ∀ x, ∑ j, c j • ψ x j + w ∈ E := fun x =>
        add_mem (sum_mem fun j _ => E.smul_mem _ (hψ x j)) hw
      have hf : Continuous fun x => Φ ⟨_, hmem x⟩ := by
        have he : ∀ x, (⟨_, hmem x⟩ : E) = ∑ j, c j • ⟨ψ x j, hψ x j⟩ + ⟨w, hw⟩ := fun x =>
          Subtype.ext (by simp)
        simp only [he, map_add, map_sum, map_smul]
        exact (continuous_finsetSum _ fun j _ => (hψc j).const_smul (c j)).add continuous_const
      have hv := (hR.mono hSW).clm_apply (hf.continuousOn.prodMk (continuousOn_const (c := y)))
      have hq : ∀ q ∈ Q0, ContinuousWithinAt (fun x => q (Border.solve (D x) (E : Set V) g.ψ g.Q
          g.M (∑ j, c j • ψ x j + w, y)).1) S x₀ := fun q hq => by
        obtain ⟨l, hl⟩ := hL q hq
        refine ((l.continuous.comp_continuousOn hv.fst).congr fun x hx => ?_) x₀ hx₀
        obtain ⟨u, hu, hu'⟩ := (hmodel x (hSW hx)).solve_eq (hg x (hSW hx)) ⟨_, hmem x⟩ y
        simp only [Function.comp_apply, ← hu', ← hl]
        exact congrArg q (congrArg Prod.fst hu)
      refine ⟨(hv.snd.congr fun x hx => ?_) x₀ hx₀, fun i => hq _ (hQ i), hq⟩
      obtain ⟨u, hu, -⟩ := (hmodel x (hSW hx)).solve_eq (hg x (hSW hx)) ⟨_, hmem x⟩ y
      exact congrArg Prod.snd hu
  rw [nhdsWithin_eq_nhds.2 hS] at hev
  obtain ⟨v, q, hv, hq, hvq⟩ := hsolve (fun _ => 0) y (by simpa using continuousOn_const)
  have hval : ∀ x ∈ S, ∀ u, ∀ hu : u ∈ E, ∀ p,
      Border.extend (D x) (ψ x) Q N (u, p) = ((0 : V), y) → q x = p ∧ v x = Φ ⟨u, hu⟩ :=
    fun x hx u hu p h => by
      obtain ⟨u', hu', hs'⟩ := hvq x hx
      have h' := hs'.symm.trans (Border.solve_eq ((hfr x hx).2.2.2.2 _ E.zero_mem y) ⟨hu, h⟩)
      rw [Prod.mk.injEq] at h'
      exact ⟨h'.2, hu'.symm.trans (congrArg Φ (Subtype.ext h'.1))⟩
  obtain ⟨hp₀, hv₀⟩ := hval x₀ hx₀ u₀ hu₀ p₀ hs₀
  filter_upwards [hS, hev, Metric.tendsto_nhds.1 (hv.continuousAt hS) ε hε,
    Metric.tendsto_nhds.1 (hq.continuousAt hS) ε hε] with x hx h hvx hqx
  refine ⟨hfr x hx, h.trans
    (relSign_self (hg x₀ (mem_of_mem_nhds hW)) E.zero_mem E.zero_mem (hD x₀).map_zero),
    fun u hu p hp => ?_⟩
  obtain ⟨rfl, hvu⟩ := hval x hx u hu p hp
  rw [← hp₀, ← hv₀, ← hvu]
  exact ⟨hqx.le, hvx.le⟩

/-- A non-degenerate irreducible critical point has a gap around zero for the moving Hessian at a
time at which the frames are the first one. -/
theorem exists_isEndGap_endTerm_moving {F : ℝ → OrientedFrame o} {t : ℝ} (ht : F t = e)
    {c : Form M} (hc : c ∈ criticalSet P π) (hi : IsIrreducible e c)
    (hn : IsNondegenerate P π c) :
    ∃ μ, IsEndGap toCompletion (movingHessian e F t) (endTerm P π hc.1) μ := by
  obtain ⟨μ, -, hgap⟩ := exists_isEndGap_hessian isConnection_trivial hc.1
    (injective_hessianEnd_of_isNondegenerate hc.1 hi hn) (endTerm_coe (P := P) (π := π) hc.1)
  refine ⟨μ, ?_⟩
  have h := isEndGap_movingHessian e e isConnection_trivial ht hgap
  rwa [movedTerm_self (endTerm_coe hc.1)] at h

variable {e' : OrientedFrame o} {P' : PerturbationFamily e'}

variable (P π P') in
/-- The data of an operator along a path from `α` with a vector of the parameter which is `col₀`
outside `[-a, a]`. -/
structure ParameterDatum (a : ℝ) (α : Form M) (col₀ : PairPath M) where
  /-- The perturbations. -/
  element : ℝ → P.Element
  /-- The perturbations of the second family. -/
  element' : ℝ → P'.Element
  /-- The gradients. -/
  gradient : ℝ → Form M → Form M
  /-- The late end. -/
  endpoint : Form M
  /-- The connections. -/
  path : ℝ → Form M
  /-- The vector of the parameter. -/
  column : PairPath M
  smooth : ∀ j, IsBddSmooth j element
  rest : ∀ t, a < |t| → element t = π
  smooth' : ∀ j, IsBddSmooth j element'
  rest' : ∀ t, a < |t| → element' t = 0
  gradient_eq : ∀ t B, IsConnection B → gradient t B = P.gradient (element t) B +
    matForm (cofactorField e' e) (P'.gradient (element' t) (matForm (e.transition e') B))
  critical : endpoint ∈ criticalSet P π
  irreducible : IsIrreducible e endpoint
  isEndPath : IsEndPath e α endpoint path
  column_mem : column ∈ orientationSubmodule e
  column_eq : ∀ t, a < |t| → column t = col₀ t

-- the terms on the completion unfold slowly
set_option maxHeartbeats 800000 in
/-- **Borders of the parameter frame nearby with sign one**, and their solutions without vector
move continuously at each time. -/
theorem exists_radius_relSign_parameterBorder {F : ℝ → OrientedFrame o}
    (hF : ∀ a b, IsSmoothFamily fun t x => e.transition (F t) x a b) {a : ℝ} (ha : 0 ≤ a)
    (hFe : ∀ t, a ≤ |t| → F t = e)
    (hnd : ∀ A ∈ criticalSet P π, IsIrreducible e A → IsNondegenerate P π A) {α : Form M}
    (hα : α ∈ criticalSet P π) (hαi : IsIrreducible e α) {η₀ : ℝ → P.Element}
    (hη₀ : ∀ j, IsBddSmooth j η₀) (hπ₀ : ∀ t, a < |t| → η₀ t = π) {G₀ : ℝ → Form M → Form M}
    {η₀' : ℝ → P'.Element} (hη₀' : ∀ j, IsBddSmooth j η₀')
    (hπ₀' : ∀ t, a < |t| → η₀' t = 0)
    (hG₀ : ∀ t B, IsConnection B → G₀ t B = P.gradient (η₀ t) B +
      matForm (cofactorField e' e) (P'.gradient (η₀' t) (matForm (e.transition e') B)))
    {q₀ : Form M}
    (hq₀ : q₀ ∈ criticalSet P π) (hq₀i : IsIrreducible e q₀) {A₀ : ℝ → Form M}
    (hA₀ : IsEndPath e α q₀ A₀) {col₀ : PairPath M} (hcol₀ : col₀ ∈ orientationSubmodule e)
    {n : ℕ} {Q : PairPath M → Fin n → ℝ} {m : Fin n → ℝ}
    (hb₀ : IsPathFraming e (fun t => pathOperatorAt e F G₀ t (A₀ t)) (parameterBorder col₀ Q m)) :
    ∃ k, 2 ≤ k ∧ ∀ (y : Fin (n + 1) → ℝ) (u₀ : PairPath M) (hu₀ : u₀ ∈ orientationSubmodule e)
      (p₀ : Fin 2 → ℝ), Border.extend (pathOperator (fun t => pathOperatorAt e F G₀ t (A₀ t))
        fun _ => 0) (parameterBorder col₀ Q m).ψ (parameterBorder col₀ Q m).Q
        (parameterBorder col₀ Q m).M (u₀, p₀) = (0, y) → ∀ (t₀ : ℝ) (ε₀ : ℝ), 0 < ε₀ →
      ∃ ε > 0, ∀ (η : ℝ → P.Element) (η' : ℝ → P'.Element) (G : ℝ → Form M → Form M),
      (∀ j, IsBddSmooth j η) → (∀ t, a < |t| → η t = π) →
      (∀ j, IsBddSmooth j η') → (∀ t, a < |t| → η' t = 0) →
      (∀ t B, IsConnection B → G t B = P.gradient (η t) B +
        matForm (cofactorField e' e) (P'.gradient (η' t) (matForm (e.transition e') B))) →
      (∀ t, ‖η t - η₀ t‖ ≤ ε) → (∀ t, ‖η' t - η₀' t‖ ≤ ε) →
      ∀ (q : Form M) (A : ℝ → Form M), q ∈ criticalSet P π →
      IsIrreducible e q → ∀ hA : IsEndPath e α q A,
      (∀ t, ‖(trivialScale e).embed k (formField e (A t) (hA.1 t)) -
        (trivialScale e).embed k (formField e (A₀ t) (hA₀.1 t))‖ ≤ ε) →
      ∀ (col : PairPath M) (hcol : col ∈ orientationSubmodule e),
      (∀ t, a < |t| → col t = col₀ t) →
      (∀ t, ‖(trivialScale e).embed k
          (pathPairFields e F ⟨col, orientationSubmodule_le_smoothPaths hcol⟩ t) -
        (trivialScale e).embed k
          (pathPairFields e F ⟨col₀, orientationSubmodule_le_smoothPaths hcol₀⟩ t)‖ ≤ ε) →
      IsPathFraming e (fun t => pathOperatorAt e F G t (A t)) (parameterBorder col Q m) ∧
        relSign (pathOperator (fun t => pathOperatorAt e F G t (A t)) fun _ => 0)
          (orientationSubmodule e : Set (PairPath M)) (orientationSubmodule e) (evalForms M)
          (parameterBorder col Q m) (parameterBorder col₀ Q m) = 1 ∧
        ∀ u, ∀ hu : u ∈ orientationSubmodule e, ∀ p,
          Border.extend (pathOperator (fun t => pathOperatorAt e F G t (A t)) fun _ => 0)
              (parameterBorder col Q m).ψ (parameterBorder col Q m).Q (parameterBorder col Q m).M
              (u, p) = (0, y) →
            dist p p₀ ≤ ε₀ ∧ ‖(trivialScale e).embed k
                (pathPairFields e F ⟨u, orientationSubmodule_le_smoothPaths hu⟩ t₀) -
              (trivialScale e).embed k
                (pathPairFields e F ⟨u₀, orientationSubmodule_le_smoothPaths hu₀⟩ t₀)‖ ≤ ε₀ := by
  have hFl : ∀ t, t ≤ -a → F t = F (-a) := fun t ht => by
    rw [hFe t (le_abs.2 (Or.inr (le_neg.1 ht))), hFe (-a) (by rw [abs_neg]; exact le_abs_self a)]
  have hFr : ∀ t, a ≤ t → F t = F a := fun t ht => by
    rw [hFe t (ht.trans (le_abs_self t)), hFe a (le_abs_self a)]
  obtain ⟨μ, hgα⟩ := exists_isEndGap_endTerm_moving (F := F) (t := -a)
    (hFe (-a) (by rw [abs_neg]; exact le_abs_self a)) hα hαi (hnd α hα hαi)
  have hγ : 0 < μ / 2 := half_pos hgα.pos
  set γ := μ / 2 with hγdef
  have hm : IsEndGap toCompletion (movingHessian e F (-a))
      (endTerm P π hα.1 - γ • ContinuousLinearMap.id ℝ (Completion (PairFields e))) γ :=
    hgα.beside hγ (by linarith)
  let Z := ParameterDatum P π P' a α col₀
  obtain ⟨k, hk, heval⟩ := exists_evalForms_embed (e := e) (isConnection_trivial (M := M))
  obtain ⟨Γ, Φ, hΓ, -, hlip⟩ := exists_movingPathTermLift P P' hF hFl hFr hk
  -- the terms and their lifts
  choose B C κ hκ hB hBm hBp hBtm hBtp using fun z : Z =>
    exists_movingPath_of_ends P P' F hF z.element z.element' ha hFe z.smooth z.smooth' z.rest
      z.rest' hα.1 z.critical.1 z.isEndPath.1
      z.isEndPath.2.1 z.isEndPath.2.2.1 z.isEndPath.2.2.2
  choose Bs hBs hBsl using fun z : Z => (hB z).exists_lifts
  choose CB hCB using fun z : Z => (hBs z k hk 0).exists_bound
  let Bn : Z → ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e)) := fun z =>
    BoundedContinuousFunction.ofNormedAddCommGroup (Bs z k) (hBs z k hk 0).continuous (CB z)
      (hCB z)
  have hBnv : ∀ z t, Bn z t = Γ t (z.element t, z.element' t)
      ((trivialScale e).embed k (formField e (z.path t) (z.isEndPath.1 t))) := fun z t =>
    SolvableOperator.ext_embed (hT := trivialScale e) (m := k) fun u => by
      rw [hΓ]
      refine (trivialScale e).injective_inclusion_pow k ?_
      simp only [Bn, BoundedContinuousFunction.coe_ofNormedAddCommGroup]
      rw [hBsl z k hk, inclusion_pow_embed_self, inclusion_pow_embed_self, (hB z).apply_coe]
  let colv : Z → (LinearMap.range (movingReading hF hFl hFr hγ k)).topologicalClosure :=
    fun z => closureModel (movingReading hF hFl hFr hγ k) ⟨z.column, z.column_mem⟩
  let topZ : TopologicalSpace Z := TopologicalSpace.induced (fun z => (Bn z, colv z)) inferInstance
  have hpair : @Continuous _ _ topZ _ fun z => (Bn z, colv z) := continuous_induced_dom
  obtain ⟨Cd, hCd⟩ := (isBddSmooth_deriv_weightExponent γ 0 0).exists_bound
  obtain ⟨B', Bw, hB'c, hBw, hB'⟩ := exists_lifts_sub_rate (B := B) (Bn := Bn) hpair.fst
    (fun z t x => hBsl z k hk t x)
    (isBddSmooth_deriv_weightExponent γ 0 0).continuous fun t => hCd t
  choose ev L₀ hev using fun q : evalForms M => heval q.1 q.2
  choose Λ hΛc hΛ using fun q : evalForms M =>
    exists_evalForm_movingReading hF hFl hFr hγ hk (hev q)
  have hQ : ∀ q ∈ evalForms M, ∃ ℓ : (ℝ →ᵇ Completion (PairFields e)) →L[ℝ] ℝ,
      ∀ u : orientationSubmodule e, q u = ℓ (movingReading hF hFl hFr hγ k u) := fun q hq =>
    ⟨Λ ⟨q, hq⟩ 0, fun u => by rw [← hΛ ⟨q, hq⟩ 0 u, shift_zero]⟩
  let D : Z → PairPath M → PairPath M := fun z =>
    pathOperator (fun t => pathOperatorAt e F z.gradient t (z.path t)) fun _ => 0
  have hD : ∀ z, IsMovingOperator e F
      (fun t => movingPathTerm P P' F hF z.element z.element' t (z.isEndPath.1 t)) (D z) :=
    fun z => by
      simp only [D, pathOperator_pathOperatorAt_zero]
      exact isMovingOperator_pathLinearization P P' F hF z.element z.element' z.gradient_eq
        z.isEndPath.1
  let z₀ : Z := ⟨η₀, η₀', G₀, q₀, A₀, col₀, hη₀, hπ₀, hη₀', hπ₀', hG₀, hq₀, hq₀i, hA₀,
    hcol₀, fun _ _ => rfl⟩
  obtain ⟨V, hV, R, hRc, hR⟩ := exists_borderModel_nhds_movingReading hF hFl hFr hm ha hγ hD hB
    (fun z => by
      obtain ⟨ν, hν⟩ := exists_isEndGap_endTerm_moving (F := F) (t := a)
        (hFe a (le_abs_self a)) z.critical z.irreducible (hnd _ z.critical z.irreducible)
      exact ⟨_, ν, hν, κ z, hκ z, C z, hBp z, hBm z⟩)
    hB'c hBw hB' hQ (z₀ := z₀) (g := parameterBorder col₀ Q m) hb₀.2
  have hψ : ∀ (z : Z) j, ![0, z.column] j ∈ orientationSubmodule e := fun z =>
    Fin.forall_fin_two.2 ⟨(orientationSubmodule e).zero_mem, z.column_mem⟩
  have hψc : ∀ j, Continuous fun z : Z =>
      closureModel (movingReading hF hFl hFr hγ k) ⟨![0, z.column] j, hψ z j⟩ :=
    Fin.forall_fin_two.2 ⟨continuous_const (y := closureModel (movingReading hF hFl hFr hγ k) 0),
      hpair.snd⟩
  have hlin : ∀ z, IsLinearMap ℝ fun u : orientationSubmodule e => D z u := fun z =>
    (hD z).isLinearMap orientationSubmodule_le_smoothPaths
  have hQ' : ∀ q ∈ evalForms M,
      ∃ l : (LinearMap.range (movingReading hF hFl hFr hγ k)).topologicalClosure →L[ℝ] ℝ,
        ∀ u : orientationSubmodule e, q u = l (closureModel (movingReading hF hFl hFr hγ k) u) :=
    fun q hq => (hQ q hq).elim fun l hl =>
      ⟨l ∘L (LinearMap.range (movingReading hF hFl hFr hγ k)).topologicalClosure.subtypeL,
        fun u => hl u⟩
  refine ⟨k, hk, fun y u₀ hu₀ p₀ hs₀ t₀ ε₀ hε₀ => ?_⟩
  have hε₁ : 0 < min ε₀ (ε₀ * Real.exp (weightExponent γ 0 t₀)) :=
    lt_min hε₀ (mul_pos hε₀ (Real.exp_pos _))
  have hnear := eventually_isFraming_relSign_eq_one (x₀ := z₀) (ψ := fun z : Z => ![0, z.column])
    (Q := (parameterBorder col₀ Q m).Q) (N := (parameterBorder col₀ Q m).M) hV hRc hR hψ hψc
    hb₀.2.2.1 (fun q hq => isLinearMap_evalForms _ hq) hQ' hlin hu₀ hs₀ hε₁
  -- the radius
  obtain ⟨δ, hδ, hball⟩ := exists_radius_of_eventually_induced hnear
  obtain ⟨E₀, -, -, -, -, hE₀⟩ := exists_bound_connectionEmbed isConnection_trivial hA₀ hα.1
    hq₀.1 k
  simp only [connectionEmbed_trivial] at hE₀
  obtain ⟨P₀, hP₀⟩ := (hη₀ 0).exists_bound
  obtain ⟨P₁, hP₁⟩ := (hη₀' 0).exists_bound
  obtain ⟨L, hL, hLb⟩ := hlip (max (max P₀ P₁) E₀ + 1)
  obtain ⟨W, hW⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((contDiff_weightExponent γ 0).continuous.rexp.continuousOn (s := Icc (-a) a))
  have hW0 : 0 ≤ W := (norm_nonneg _).trans (hW 0 ⟨neg_nonpos.2 ha, ha⟩)
  obtain ⟨ε, hε, hε1, hεd⟩ : ∃ ε > 0, ε ≤ 1 ∧ (2 * L + W + 1) * ε ≤ δ / 2 := by
    refine ⟨min 1 (δ / (2 * (2 * L + W + 1))), lt_min one_pos (div_pos hδ (by positivity)),
      min_le_left _ _, (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans_eq ?_⟩
    field_simp
  refine ⟨ε, hε,
    fun η η' G hη hπ hη' hπ' hG hηn hηn' q A hq hqi hA hAn col hcol hcole hcoln => ?_⟩
  let z : Z := ⟨η, η', G, q, A, col, hη, hπ, hη', hπ', hG, hq, hqi, hA, hcol, hcole⟩
  have hd1 : dist (Bn z) (Bn z₀) ≤ (2 * L + W + 1) * ε := by
    refine (BoundedContinuousFunction.dist_le (by positivity)).2 fun t => ?_
    rw [dist_eq_norm, hBnv, hBnv]
    have hb : ∀ {x y : Completion (PairFields e)}, ‖x - y‖ ≤ ε → ‖y‖ ≤ E₀ →
        ‖x‖ ≤ max (max P₀ P₁) E₀ + 1 := fun h1 h2 => (norm_le_norm_sub_add _ _).trans
      (by linarith [le_max_right (max P₀ P₁) E₀])
    have hq₀ : ‖(η₀ t, η₀' t)‖ ≤ max (max P₀ P₁) E₀ := (norm_prod_le_iff.2
      ⟨(hP₀ t).trans (le_max_left _ _), (hP₁ t).trans (le_max_right _ _)⟩).trans (le_max_left _ _)
    have hqn : ‖(η t, η' t) - (η₀ t, η₀' t)‖ ≤ ε :=
      norm_prod_le_iff.2 ⟨hηn t, hηn' t⟩
    refine (hLb t _ _ _ _ ((norm_le_norm_sub_add (η t, η' t) (η₀ t, η₀' t)).trans (by linarith))
      (hq₀.trans (by linarith)) (hb (hAn t) (hE₀ t))
      ((hE₀ t).trans (by linarith [le_max_right (max P₀ P₁) E₀]))).1.trans ?_
    refine (mul_le_mul_of_nonneg_left (add_le_add hqn (hAn t)) hL).trans ?_
    nlinarith
  have hd2 : dist (colv z) (colv z₀) ≤ (2 * L + W + 1) * ε := by
    rw [Subtype.dist_eq]
    refine (BoundedContinuousFunction.dist_le (by positivity)).2 fun t => ?_
    rw [dist_eq_norm]
    show ‖movingReading hF hFl hFr hγ k ⟨col, hcol⟩ t -
      movingReading hF hFl hFr hγ k ⟨col₀, hcol₀⟩ t‖ ≤ _
    rw [movingReading_apply, movingReading_apply, ← smul_sub, norm_smul]
    rcases le_or_gt |t| a with ht | ht
    · exact (mul_le_mul (hW t (abs_le.1 ht)) (hcoln t) (norm_nonneg _) hW0).trans
        (by nlinarith)
    · have he : pathPairFields e F ⟨col, orientationSubmodule_le_smoothPaths hcol⟩ t =
          pathPairFields e F ⟨col₀, orientationSubmodule_le_smoothPaths hcol₀⟩ t :=
        FrameFields.ext' (funext fun x => by
          simp only [pathPairFields_apply]
          rw [show smoothField e ⟨col, orientationSubmodule_le_smoothPaths hcol⟩ t =
            smoothField e ⟨col₀, orientationSubmodule_le_smoothPaths hcol₀⟩ t from
              toPair_injective (by simp only [toPair_smoothField]; exact hcole t ht)])
      rw [he, sub_self, norm_zero, mul_zero]
      positivity
  have h := hball z (by
    rw [Prod.dist_eq]
    exact lt_of_le_of_lt ((max_le hd1 hd2).trans hεd) (half_lt_self hδ))
  refine ⟨⟨hb₀.1, h.1⟩, h.2.1, fun u hu p hp => ?_⟩
  obtain ⟨hpd, hud⟩ := h.2.2 u hu p hp
  refine ⟨hpd.trans (min_le_left _ _), ?_⟩
  have h' := ((BoundedContinuousFunction.dist_coe_le_dist t₀).trans hud).trans (min_le_right _ _)
  rw [dist_eq_norm, coe_closureModel, coe_closureModel, movingReading_apply, movingReading_apply,
    ← smul_sub, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm ε₀] at h'
  exact le_of_mul_le_mul_left h' (Real.exp_pos _)

end FarTopology.InstantonClosed

end
