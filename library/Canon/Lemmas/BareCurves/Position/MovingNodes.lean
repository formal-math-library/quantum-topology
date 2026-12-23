/-
For almost all values of Lipschitz functions the curves have one node at most, which comes apart.
-/
import Canon.Lemmas.BareCurves.ParametricTransversality
import Canon.Lemmas.BareCurves.Position.Compact
import Canon.Lemmas.BareCurves.Position.CompactNodes
import Canon.Lemmas.BareCurves.Position.LipschitzEquations
import Canon.Lemmas.BareCurves.Position.NodeEquations
import Canon.Lemmas.Manifold.ImmersionCriterion

/-!
# Nodes that come apart

Let a family of curves without defects have one parameter more than a Lipschitz function `y` has
components.  For almost all `c` the curves with `y z = c` have one node at most.  At such a curve
the function has a derivative along the curves with a node.  When the curve moves along the kernel
of this derivative, the node comes apart.

## Main results

* `BareCurves.IsMapFamily.eventually_of_mem_nodePairs`: near a curve with one node all nodes are
  near this one.
* `BareCurves.IsMapFamily.hasFDerivWithinAt_of_isLittleO`: derivatives along the curves with a node.
* `BareCurves.IsMapFamily.ae_exists_hasFDerivWithinAt`: nodes come apart for almost all `c`.
-/

open Asymptotics Filter Function Manifold MeasureTheory Module Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

private theorem injective_triple {α : Type*} {a b c : α} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) : Injective ![a, b, c] := fun j k h => by
  fin_cases j <;> fin_cases k <;> simp_all

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] {X M : Type}
  {i : M → X} {u : S → X}

private theorem swap_mem_nodePairs {Q : S × S} (h : Q ∈ nodePairs i u) :
    Q.swap ∈ nodePairs i u := by
  obtain ⟨p, q⟩ := Q
  rcases h with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3⟩
  · exact .inl ⟨h2, h1, h3.symm, h4.symm⟩
  · obtain rfl : q = p := h2
    exact .inr ⟨h1, rfl, h3⟩

/-- The pair of the only node is unique up to its order. -/
private theorem eq_or_eq_swap {p q : S} (h : (p, q) ∈ nodePairs i u) {Q : S × S}
    (hQ : Q ∈ nodePairs i u) (hn : nodes i u = {p, q}) : Q = (p, q) ∨ Q = (q, p) := by
  obtain ⟨a, b⟩ := Q
  have ha : a ∈ ({p, q} : Set S) := hn.le (pair_subset_nodes hQ (mem_insert _ _))
  have hb : b ∈ ({p, q} : Set S) := hn.le (pair_subset_nodes hQ (mem_insert_of_mem _ rfl))
  have hab (hab : a = b) : p = q := by
    rcases hQ with ⟨-, -, h1, -⟩ | ⟨h1, -, -⟩
    · exact (h1 hab).elim
    rcases h with ⟨h2, h3, -, -⟩ | ⟨-, h2, -⟩
    · have h4 := ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint a).1 h1
      rcases ha with rfl | rfl
      exacts [(h4 h2).elim, (h4 h3).elim]
    · exact h2.symm
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact .inl (congrArg _ (hab rfl))
  · exact .inl rfl
  · exact .inr rfl
  · exact .inr (congrArg _ (hab rfl).symm)

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {E : Type} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {w : V → S → X} {U : Set V} {z : V}

/-- The equations at two nodes are independent. -/
private theorem exists_apply_eq_and_eq_zero (hz : z ∈ U) {Q R : S × S}
    (hR : R ∈ nodePairs i (w z)) (hQR : Disjoint ({Q.1, Q.2} : Set S) {R.1, R.2}) {A B : Type}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    {κ : S × S → A} {G : V × A → EuclideanSpace ℝ (Fin 3)}
    (hG : IsNodeEquation (E := E) i U w z Q κ G) {κ' : S × S → B}
    {G' : V × B → EuclideanSpace ℝ (Fin 3)} (hG' : IsNodeEquation (E := E) i U w z R κ' G')
    (e : EuclideanSpace ℝ (Fin 3)) : ∃ v a b,
      fderiv ℝ G (z, κ Q) (v, a) = e ∧ fderiv ℝ G' (z, κ' R) (v, b) = 0 := by
  obtain ⟨v, a, h1, h2⟩ := hG.exists_eq _ (pair_subset_nodes hR) (toFinite _)
    (disjoint_left.1 hQR (mem_insert _ _)) (disjoint_left.1 hQR (mem_insert_of_mem _ rfl)) e
  obtain ⟨k, hk, h3⟩ := h2 R.1 (mem_insert _ _)
  obtain ⟨l, hl, h4⟩ := h2 R.2 (mem_insert_of_mem _ rfl)
  obtain ⟨b, h5⟩ := (hG'.eq_zero.self_of_nhds hz hR).2 v
    ⟨k, hk, l, hl, fun _ => h3.trans h4.symm, fun h => by
      rcases hR with ⟨-, -, h5, -⟩ | ⟨-, -, m, hm⟩
      · exact (h5 h).elim
      · exact ⟨m, hm, 0, (map_zero _).trans h3.symm⟩⟩
  exact ⟨v, a, b, h1, h5⟩

variable [IsManifold 𝓘(ℝ, E) ∞ X]

/-- If a curve does not keep its node when it moves, then the node comes apart. -/
private theorem isMovingNode_of_not_keepsNode [IsManifold (𝓡 3) ∞ M]
    (hi : IsSmoothEmbedding (𝓡 3) 𝓘(ℝ, E) ∞ i) (hk : ∀ k, defects (E := E) i (w z) k = ∅)
    {Q : S × S} (hQ : Q ∈ nodePairs i (w z)) (hn : nodes i (w z) = {Q.1, Q.2}) {v : V}
    (hv : ¬ KeepsNode E i w z v Q) : IsMovingNode i (w z) (familyVelocity E w z v) := by
  obtain ⟨p, q⟩ := Q
  rcases hQ with ⟨hp, hq, hpq, hpq'⟩ | ⟨hp, hqp, m, hm⟩
  · refine .inl ⟨p, hp, q, hq, hpq, hpq', hn, Fintype.linearIndependent_iff.2 fun g hg => ?_⟩
    have h1 : LinearIndependent ℝ ![edgeDeriv E (w z) p, edgeDeriv E (w z) q] :=
      by_contra fun h => (hk 2).le ⟨p, hp, q, hq, rfl, hpq, hpq', h⟩
    replace hg : g 0 • edgeDeriv E (w z) p + (g 1 • edgeDeriv E (w z) q +
        g 2 • (familyVelocity E w z v p - familyVelocity E w z v q)) = 0 := by
      simpa [Fin.sum_univ_succ] using hg
    have h2 : g 2 = 0 := by_contra fun h2 => hv
      ⟨((g 2)⁻¹ * g 0) • EuclideanSpace.single 1 (1 : ℝ), fun _ => by simp,
        (-(g 2)⁻¹ * g 1) • EuclideanSpace.single 1 (1 : ℝ), fun _ => by simp, fun _ => by
          replace hg := congrArg ((g 2)⁻¹ • ·) hg
          simp only [smul_add, smul_smul, inv_mul_cancel₀ h2, smul_zero, one_smul] at hg
          rw [map_smul, map_smul, ← sub_eq_zero, ← hg]
          change _ + _ • edgeDeriv E (w z) p - (_ + _ • edgeDeriv E (w z) q) = _
          module, fun h => (hpq h).elim⟩
    rw [h2, zero_smul, add_zero] at hg
    obtain ⟨h3, h4⟩ := LinearIndependent.pair_iff.1 h1 _ _ hg
    intro j
    fin_cases j
    exacts [h3, h4, h2]
  · obtain rfl : q = p := hqp
    refine .inr ⟨q, hp, hn.trans (pair_eq_singleton q), fun m hm =>
      Fintype.linearIndependent_iff.2 fun g hg => ?_⟩
    let b : EuclideanSpace ℝ (Fin 2) := g 0 • EuclideanSpace.single 0 1 +
      g 1 • EuclideanSpace.single 1 1
    let a : EuclideanSpace ℝ (Fin 3) := g 2 • EuclideanSpace.single 0 1 +
      (g 3 • EuclideanSpace.single 1 1 + g 4 • EuclideanSpace.single 2 1)
    replace hg : curveDeriv (E := E) (w z) q b + (threefoldDeriv i m a +
        g 5 • familyVelocity E w z v q) = 0 := by
      simp only [b, a, map_add, map_smul]
      simpa [Fin.sum_univ_succ, edgeDeriv, add_assoc] using hg
    have h2 : g 5 = 0 := by_contra fun h2 => by
      replace hg := congrArg ((g 5)⁻¹ • ·) hg
      simp only [smul_add, smul_smul, inv_mul_cancel₀ h2, smul_zero, one_smul] at hg
      refine hv ⟨(g 5)⁻¹ • b, fun h => (((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint q).1 hp
        h).elim, 0, zero_mem _, fun h => (h rfl).elim, fun _ => ⟨m, hm, -(g 5)⁻¹ • a, ?_⟩⟩
      rw [map_smul, map_smul, ← sub_eq_zero, ← neg_eq_zero, ← hg]
      module
    rw [h2, zero_smul, add_zero] at hg
    have hb : b = 0 := by_contra fun hb => (hk 4).le ⟨q, hp, q, hp, (pair_eq_singleton q).symm, rfl,
      fun _ => ⟨m, hm, b, hb, -a, (map_neg _ _).trans (neg_eq_of_add_eq_zero_left hg)⟩⟩
    rw [hb, map_zero, zero_add] at hg
    have ha : a = 0 := hi.isImmersion.injective_mfderiv (by simp) m (hg.trans (map_zero _).symm)
    have h3 := congrArg (fun b : EuclideanSpace ℝ (Fin 2) => (b 0, b 1)) hb
    have h4 := congrArg (fun a : EuclideanSpace ℝ (Fin 3) => (a 0, a 1, a 2)) ha
    simp [b] at h3
    simp [a] at h4
    intro j
    fin_cases j
    exacts [h3.1, h3.2, h4.1, h4.2.1, h4.2.2, h2]

variable [BorderedRiemannSurface S] {J : V → EndoField E X} [FiniteDimensional ℝ V]

section Generic

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [MeasurableSpace P] [BorelSpace P] (μ : Measure P) [μ.IsAddHaarMeasure] {y : V → P}
  [SecondCountableTopology S] (h : IsMapFamily J i U w) (hy : LocallyLipschitzOn U y)
  (hd : finrank ℝ V = finrank ℝ P + 1)
  (hj : ∀ z ∈ U, HasVelocities (E := E) i w z (nodes i (w z)))

include h hy hd hj

/-- For almost all `c` the function `y` has a derivative at the solutions with a node, along the
curves with a node near it, and they do not keep the node when they move along its kernel. -/
private theorem ae_forall_exists_isLittleO : ∀ᵐ c ∂μ, ∀ z ∈ U, y z = c → ∀ Q ∈ nodePairs i (w z),
    ∃ A : V →L[ℝ] P, Surjective A ∧ (∀ v ≠ 0, A v = 0 → ¬ KeepsNode E i w z v Q) ∧
      (fun x : V × S × S => y x.1 - y z - A (x.1 - z))
        =o[𝓝[{x | x.1 ∈ U ∧ x.2 ∈ nodePairs i (w x.1)}] (z, Q)] fun x => x.1 - z := by
  let T : Set (V × S × S) := {x | x.1 ∈ U ∧ x.2 ∈ nodePairs i (w x.1)}
  have h1 := ae_forall_of_nhdsWithin (μ := μ) (T := T) (p := fun c x => y x.1 = c →
    ∃ A : V →L[ℝ] P, Surjective A ∧ (∀ v ≠ 0, A v = 0 → ¬ KeepsNode E i w x.1 v x.2) ∧
      (fun x' : V × S × S => y x'.1 - y x.1 - A (x'.1 - x.1)) =o[𝓝[T] x] fun x' => x'.1 - x.1)
        fun x₀ hx₀ => ?_
  · filter_upwards [h1] with c hc z hz hzc Q hQ
    exact hc (z, Q) ⟨hz, hQ⟩ hzc
  obtain ⟨A, _, _, _, κ, G, hG⟩ := h.exists_isNodeEquation hx₀.1 (hj _ hx₀.1) hx₀.2
  obtain ⟨W, hW, hWμ⟩ := ae_exists_isLittleO μ h.isOpen hy (ContinuousLinearMap.fst ℝ V A)
    (x₀ := (x₀.1, κ x₀.2)) hx₀.1 hG.contDiffAt hG.surjective (by
      rw [finrank_prod, hG.finrank_eq, finrank_euclideanSpace_fin]
      omega)
  have hκ {x : V × S × S} (hx : ContinuousAt κ x.2) :
      ContinuousAt (fun x : V × S × S => (x.1, κ x.2)) x :=
    continuousAt_fst.prodMk (hx.comp continuousAt_snd)
  refine ⟨_, (eventually_nhdsWithin_of_eventually_nhds (((hκ
    hG.continuousAt.self_of_nhds).eventually hW).and ((continuousAt_snd.eventually
      hG.continuousAt).and (eventually_eventually_nhds.2 hG.eq_zero)))).and self_mem_nhdsWithin,
    hWμ.mono ?_⟩
  rintro c hc x ⟨⟨hxW, hxκ, hx⟩, hxU, hxn⟩ hxc
  have h0 := hx.self_of_nhds hxU hxn
  obtain ⟨B, hB, hB', hB''⟩ := hc _ hxW h0.1 hxc
  refine ⟨B, hB, fun v hv hBv hvn => ?_, hB''.comp_tendsto
    (k := fun x : V × S × S => (x.1, κ x.2)) ?_⟩
  · obtain ⟨a, ha⟩ := h0.2 v hvn
    exact hv (hB' (v, a) ha hBv)
  · exact tendsto_nhdsWithin_iff.2 ⟨(hκ hxκ).tendsto.mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_iff.2 (hx.mono fun x' h1 h2 => (h1 h2.1 h2.2).1)⟩

/-- For almost all `c` the solutions do not have two nodes. -/
private theorem ae_forall_not_disjoint : ∀ᵐ c ∂μ, ∀ z ∈ U, y z = c →
    ∀ Q ∈ nodePairs i (w z), ∀ R ∈ nodePairs i (w z),
      ¬ Disjoint ({Q.1, Q.2} : Set S) {R.1, R.2} := by
  let T : Set (V × (S × S) × S × S) := {x | x.1 ∈ U ∧ (x.2.1 ∈ nodePairs i (w x.1) ∧
    x.2.2 ∈ nodePairs i (w x.1)) ∧ Disjoint ({x.2.1.1, x.2.1.2} : Set S) {x.2.2.1, x.2.2.2}}
  have h1 := ae_forall_apply_ne μ hy (T := T) (fun x hx => hx.1) fun ⟨z, Q, R⟩ hx => by
    obtain ⟨hz, ⟨hQ, hR⟩, hQR⟩ := hx
    change z ∈ U at hz
    obtain ⟨A, _, _, _, κ, G, hG⟩ := h.exists_isNodeEquation hz (hj _ hz) hQ
    obtain ⟨B, _, _, _, κ', G', hG'⟩ := h.exists_isNodeEquation hz (hj _ hz) hR
    let H (x : V × A × B) := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3) ×
      EuclideanSpace ℝ (Fin 3)) (G (x.1, x.2.1), G' (x.1, x.2.2))
    have hH : ∀ᶠ x in 𝓝 (z, κ Q, κ' R), ContDiffAt ℝ ∞ H x ∧ ∀ v a b, fderiv ℝ H x (v, a, b) =
        (fderiv ℝ G (x.1, x.2.1) (v, a), fderiv ℝ G' (x.1, x.2.2) (v, b)) := by
      have h1 : Continuous fun x : V × A × B => (x.1, x.2.1) := by fun_prop
      have h2 : Continuous fun x : V × A × B => (x.1, x.2.2) := by fun_prop
      filter_upwards [h1.continuousAt.eventually hG.contDiffAt,
        h2.continuousAt.eventually hG'.contDiffAt] with x h3 h4
      exact contDiffAt_apply_pair h3 h4 _
    have hκ : ContinuousAt (fun x : (S × S) × S × S => (κ x.1, κ' x.2)) (Q, R) :=
      (hG.continuousAt.self_of_nhds.comp continuousAt_fst).prodMk
        (hG'.continuousAt.self_of_nhds.comp continuousAt_snd)
    have hs : Surjective (fderiv ℝ H (z, κ Q, κ' R)) := fun ⟨e, e'⟩ => by
      obtain ⟨v, a, b, h1, h2⟩ := exists_apply_eq_and_eq_zero hz hR hQR hG hG' e
      obtain ⟨v', b', a', h3, h4⟩ := exists_apply_eq_and_eq_zero hz hQ hQR.symm hG' hG e'
      refine ⟨(v, a, b) + (v', a', b'), ?_⟩
      rw [map_add, hH.self_of_nhds.2, hH.self_of_nhds.2, h1, h2, h3, h4, Prod.mk_add_mk, add_zero,
        zero_add]
    have hT : ∀ᶠ x in 𝓝[T] (z, Q, R), H (x.1, κ x.2.1, κ' x.2.2) = 0 := by
      have h1 : Continuous fun x : V × (S × S) × S × S => (x.1, x.2.1) := by fun_prop
      have h2 : Continuous fun x : V × (S × S) × S × S => (x.1, x.2.2) := by fun_prop
      filter_upwards [eventually_nhdsWithin_of_eventually_nhds
        (h1.continuousAt.eventually hG.eq_zero), eventually_nhdsWithin_of_eventually_nhds
          (h2.continuousAt.eventually hG'.eq_zero), self_mem_nhdsWithin] with x h3 h4 h5
      exact Prod.ext (h3 h5.1 h5.2.1.1).1 (h4 h5.1 h5.2.1.2).1
    obtain ⟨e, K, L, he, -, -⟩ := exists_equations (x₀ := (z, Q, R)) hκ
      (hH.mono fun x hx => hx.1) hs hT
    have h1 := K.toLinearEquiv.finrank_eq
    have h2 := L.toLinearEquiv.finrank_eq
    rw [finrank_prod, hG.finrank_eq, hG'.finrank_eq, finrank_fin_fun] at h1
    rw [finrank_prod, finrank_euclideanSpace_fin, finrank_fin_fun] at h2
    exact ⟨e, he, by omega⟩
  filter_upwards [h1] with c hc z hz hzc Q hQ R hR hQR
  exact hc (z, Q, R) ⟨hz, ⟨hQ, hR⟩, hQR⟩ hzc

end Generic

variable [FiniteDimensional ℝ E] [T2Space X] [CompactSpace S] (h : IsMapFamily J i U w)

include h

/-- If a solution is isolated among those with a node near its own, then the solutions near it have
no nodes. -/
private theorem eventually_nodes_eq_empty (hz : z ∈ U)
    (hk : ∀ k, defects (E := E) i (w z) k = ∅) {D : V → Prop}
    (hD : ∀ Q ∈ nodePairs i (w z), ∀ᶠ x in 𝓝 (z, Q),
      x.1 ∈ U → x.2 ∈ nodePairs i (w x.1) → D x.1 → x.1 = z) :
    ∀ᶠ z' in 𝓝[≠] z, D z' → nodes i (w z') = ∅ := by
  obtain ⟨m, B, T, hT, hTB, hT'⟩ := exists_isCompact_nodes (h.const hz) hk
  have h1 (l l' : Fin m) : ∀ᶠ z' in 𝓝[≠] z, ∀ P ∈ T, P ∈ T → z' ∈ U → D z' →
      (P l, P l') ∉ nodePairs i (w z') := by
    refine eventually_forall_of_isCompact hT (D := fun z' P => P ∈ T → z' ∈ U → D z' →
      (P l, P l') ∉ nodePairs i (w z')) fun P hP => ?_
    have h1 (l) : Tendsto (fun q : V × (Fin m → S) => q.2 l) (𝓝[≠] z ×ˢ 𝓝 P) (𝓝 (P l)) :=
      ((continuous_apply l).tendsto P).comp tendsto_snd
    have h2 : Tendsto Prod.fst (𝓝[≠] z ×ˢ 𝓝 P) (𝓝 z) :=
      tendsto_fst.mono_right nhdsWithin_le_nhds
    have h3 (l) : Tendsto (fun q : V × (Fin m → S) => w q.1 (q.2 l)) (𝓝[≠] z ×ˢ 𝓝 P)
        (𝓝 (w z (P l))) := (h.contMDiffOn.contMDiffAt ((h.isOpen.prod isOpen_univ).mem_nhds
      (x := (z, P l)) ⟨hz, trivial⟩)).continuousAt.tendsto.comp (h2.prodMk_nhds (h1 l))
    by_cases hQ : (P l, P l') ∈ nodePairs i (w z)
    · filter_upwards [(h2.prodMk_nhds ((h1 l).prodMk_nhds (h1 l'))).eventually (hD _ hQ),
        tendsto_fst.eventually self_mem_nhdsWithin] with q h4 h5 _ hU hD' hn
      exact h5 (h4 hU hn hD')
    have hS (p : S) := (𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint p
    rcases eq_or_ne l' l with rfl | hl
    · by_cases hr : w z (P l') ∈ range i
      · refine .of_forall fun q hq _ _ hn => ?_
        rcases hn with ⟨-, -, h, -⟩ | ⟨h, -, -⟩
        · exact h rfl
        · exact hQ (.inr ⟨(hS _).2 fun h' => (hS _).1 h (((hTB _ hq).2 l').2
            (((hTB P hP).2 l').1 h')), rfl, hr⟩)
      · refine ((h3 l').eventually (h.isClosed_range.isOpen_compl.mem_nhds hr)).mono
          fun q hq _ _ _ hn => ?_
        rcases hn with ⟨-, -, h, -⟩ | ⟨-, -, h⟩
        exacts [h rfl, hq h]
    · by_cases hr : w z (P l) = w z (P l')
      · refine .of_forall fun q hq _ _ hn => ?_
        rcases hn with ⟨h4, h5, -, -⟩ | ⟨-, h4, -⟩
        · exact hQ (.inl ⟨((hTB P hP).2 l).2 (((hTB _ hq).2 l).1 h4),
            ((hTB P hP).2 l').2 (((hTB _ hq).2 l').1 h5), fun h => hl ((hTB P hP).1 h).symm, hr⟩)
        · exact hl ((hTB _ hq).1 h4)
      · refine (((h3 l).prodMk_nhds (h3 l')).eventually
          (isClosed_diagonal.isOpen_compl.mem_nhds hr)).mono fun q hq hqT _ _ hn => ?_
        rcases hn with ⟨-, -, -, h⟩ | ⟨-, h, -⟩
        exacts [hq h, hl ((hTB _ hqT).1 h)]
  filter_upwards [mem_nhdsWithin_of_mem_nhds (hT' V J U w h z hz rfl),
    mem_nhdsWithin_of_mem_nhds (h.isOpen.mem_nhds hz), mem_nhdsWithin_of_mem_nhds
      (h.eventually_defects_eq_empty (k := 6) hz fun j _ => hk j), eventually_all.2 fun l =>
        eventually_all.2 (h1 l)] with z' ⟨P, hP, hn⟩ hz' hk' h2 hD
  refine eq_empty_of_forall_notMem fun p hp => ?_
  obtain ⟨q, hq⟩ := exists_mem_nodePairs (fun k => (lt_or_ge k 6).elim (hk' k) fun hk => by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rfl) hp
  obtain ⟨l, rfl⟩ := hn hp
  obtain ⟨l', rfl⟩ := hn (pair_subset_nodes hq (mem_insert_of_mem _ rfl))
  exact h2 l l' P hP hP hz' hD hq

/-- What holds for the curves with a node near the only node of one of them holds for all curves
with a node near this one. -/
theorem IsMapFamily.eventually_of_mem_nodePairs (hz : z ∈ U)
    (hk : ∀ k, defects (E := E) i (w z) k = ∅) {p q : S} (hq : (p, q) ∈ nodePairs i (w z))
    (hn : nodes i (w z) = {p, q}) {D : V → Prop}
    (hD : ∀ᶠ x in 𝓝 (z, p, q), x.1 ∈ U → x.2 ∈ nodePairs i (w x.1) → D x.1) :
    ∀ᶠ z' in 𝓝 z, (nodes i (w z')).Nonempty → D z' := by
  have h1 := eventually_nodes_eq_empty h hz hk (D := fun z' => ¬ D z') fun Q hQ => by
    obtain rfl | rfl := eq_or_eq_swap hq hQ hn
    · exact hD.mono fun x h2 h3 h4 h5 => (h5 (h2 h3 h4)).elim
    · have h2 : Continuous fun x : V × S × S => (x.1, x.2.swap) := by fun_prop
      exact ((h2.tendsto (z, q, p)).eventually hD).mono fun x h3 h4 h5 h6 =>
        (h6 (h3 h4 (swap_mem_nodePairs h5))).elim
  refine (eventually_nhdsWithin_iff.1 h1).mono fun z' h2 h3 => by_contra fun h4 => ?_
  rcases eq_or_ne z' z with rfl | h5
  exacts [h4 (hD.self_of_nhds hz hq), h3.ne_empty (h2 h5 h4)]

/-- **Derivatives along the curves with a node** from those along the pairs of points near the only
node of one of them. -/
theorem IsMapFamily.hasFDerivWithinAt_of_isLittleO {P : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] (hz : z ∈ U) (hk : ∀ k, defects (E := E) i (w z) k = ∅) {p q : S}
    (hq : (p, q) ∈ nodePairs i (w z)) (hn : nodes i (w z) = {p, q}) {y : V → P} {A : V →L[ℝ] P}
    (hA : (fun x : V × S × S => y x.1 - y z - A (x.1 - z))
      =o[𝓝[{x | x.1 ∈ U ∧ x.2 ∈ nodePairs i (w x.1)}] (z, p, q)] fun x => x.1 - z) :
    HasFDerivWithinAt y A {z | (nodes i (w z)).Nonempty} z :=
  hasFDerivWithinAt_iff_isLittleO.2 (isLittleO_iff.2 fun _ hε => eventually_nhdsWithin_iff.2
    (h.eventually_of_mem_nodePairs hz hk hq hn ((eventually_nhdsWithin_iff.1
      (isLittleO_iff.1 hA hε)).mono fun _ h1 h2 h3 => h1 ⟨h2, h3⟩)))

/-- **Curves with one node that comes apart.** If a family of curves without defects has one
parameter more than the function `y` has components, then for almost all `c` the curves with a node
and `y z = c` have one node, `y` has a derivative there along the curves with a node, and the node
comes apart when the curve moves along its kernel. -/
theorem IsMapFamily.ae_exists_hasFDerivWithinAt [IsManifold (𝓡 3) ∞ M] {P : Type}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] [MeasurableSpace P]
    [BorelSpace P] (μ : Measure P) [μ.IsAddHaarMeasure] {y : V → P} (hy : LocallyLipschitzOn U y)
    (hd : finrank ℝ V = finrank ℝ P + 1) (hk : ∀ z ∈ U, ∀ k, defects (E := E) i (w z) k = ∅)
    (hj : ∀ z ∈ U, HasVelocities (E := E) i w z (nodes i (w z))) :
    ∀ᵐ c ∂μ, ∀ z ∈ U, y z = c → (nodes i (w z)).Nonempty →
      ∃ A : V →L[ℝ] P, Surjective A ∧ HasFDerivWithinAt y A {z | (nodes i (w z)).Nonempty} z ∧
        ∀ v ≠ 0, A v = 0 → IsMovingNode i (w z) (familyVelocity E w z v) := by
  have : SecondCountableTopology (EuclideanHalfSpace 2) :=
    TopologicalSpace.Subtype.secondCountableTopology _
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 2) S
  filter_upwards [ae_forall_exists_isLittleO μ h hy hd hj, ae_forall_not_disjoint μ h hy hd hj] with
    c hc hc' z hz hzc ⟨p, hp⟩
  obtain ⟨q, hq⟩ := exists_mem_nodePairs (hk z hz) hp
  have hn : nodes i (w z) = {p, q} := by
    refine subset_antisymm (fun r hr => by_contra fun hr' => ?_) (pair_subset_nodes hq)
    obtain ⟨s, hs⟩ := exists_mem_nodePairs (hk z hz) hr
    obtain ⟨t, ht, rfl | ht'⟩ := not_disjoint_iff.1 (hc' z hz hzc _ hq _ hs)
    · exact hr' ht
    obtain rfl : t = s := ht'
    rcases hs with ⟨h1, h2, h3, h4⟩ | ⟨-, h1, -⟩
    swap
    · obtain rfl : t = r := h1
      exact hr' ht
    rcases hq with ⟨h5, h6, h7, h8⟩ | ⟨h5, h6, -⟩
    · have h9 : w z p = w z r := by
        rcases ht with rfl | rfl
        exacts [h4.symm, h8.trans h4.symm]
      refine (hk z hz 5).le ⟨![r, p, q], injective_triple (fun h => hr' (.inl h))
        (fun h => hr' (.inr h)) h7, ?_, rfl, fun j => ?_⟩
      · rintro _ ⟨j, rfl⟩
        fin_cases j
        exacts [h1, h5, h6]
      · fin_cases j
        exacts [rfl, h9, h8.symm.trans h9]
    · obtain rfl : q = p := h6
      obtain rfl : t = q := (pair_eq_singleton q).le ht
      exact ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint t).1 h5 h2
  obtain ⟨A, hA, hA', hA''⟩ := hc z hz hzc _ hq
  exact ⟨A, hA, h.hasFDerivWithinAt_of_isLittleO hz (hk z hz) hq hn hA'', fun v hv hAv =>
    isMovingNode_of_not_keepsNode h.isSmoothEmbedding (hk z hz) hq hn (hA' v hv hAv)⟩

end BareCurves
