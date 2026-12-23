/-
Equations for the nodes of the curves of a family.
-/
import Canon.Lemmas.BareCurves.Position.Equations
import Canon.Lemmas.BareCurves.Position.Near
import Canon.Lemmas.BareCurves.Position.Slice
import Canon.Lemmas.BareCurves.Position.Velocities
import Canon.Lemmas.BareCurves.RegularMaps

/-!
# Equations for nodes

The nodes of the curves of a family, near a given node, are the zeros of three equations for the
parameter and two more numbers.  So almost all systems of equations for the parameter, with at least
as many equations as there are parameters, have no solution with a node.

## Main definitions

* `BareCurves.nodePairs`: the nodes of a curve as pairs of points.
* `BareCurves.KeepsNode`: velocities of the parameter that do not take a node apart.
* `BareCurves.IsNodeEquation`: the three equations.

## Main results

* `BareCurves.IsMapFamily.exists_isNodeEquation`: the equations exist.
* `BareCurves.IsMapFamily.ae_nodes_eq_empty`: almost all systems have no solution with a node.
* `BareCurves.IsMapFamily.frequently_nodes_eq_empty`: curves without nodes are dense.
-/

open Filter Function Manifold Manifold.BoundaryChartChange MeasureTheory Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

/-- The derivative of two maps with one common variable. -/
theorem contDiffAt_apply_pair {V A B E F L : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {f : V × A → E} {g : V × B → F} {x : V × A × B}
    (hf : ContDiffAt ℝ ∞ f (x.1, x.2.1)) (hg : ContDiffAt ℝ ∞ g (x.1, x.2.2)) (T : E × F →L[ℝ] L) :
    ContDiffAt ℝ ∞ (fun x : V × A × B => T (f (x.1, x.2.1), g (x.1, x.2.2))) x ∧ ∀ v a b,
      fderiv ℝ (fun x : V × A × B => T (f (x.1, x.2.1), g (x.1, x.2.2))) x (v, a, b) =
        T (fderiv ℝ f (x.1, x.2.1) (v, a), fderiv ℝ g (x.1, x.2.2) (v, b)) := by
  let P : V × A × B →L[ℝ] V × A := (ContinuousLinearMap.fst ℝ V (A × B)).prod
    ((ContinuousLinearMap.fst ℝ A B).comp (ContinuousLinearMap.snd ℝ V (A × B)))
  let Q : V × A × B →L[ℝ] V × B := (ContinuousLinearMap.fst ℝ V (A × B)).prod
    ((ContinuousLinearMap.snd ℝ A B).comp (ContinuousLinearMap.snd ℝ V (A × B)))
  refine ⟨T.contDiff.contDiffAt.comp x ((hf.comp x P.contDiff.contDiffAt).prodMk
    (hg.comp x Q.contDiff.contDiffAt)), fun v a b => ?_⟩
  exact congrArg (fun T : V × A × B →L[ℝ] L => T (v, a, b)) (T.hasFDerivAt.comp x
    (((hf.differentiableAt (by simp)).hasFDerivAt.comp x P.hasFDerivAt).prodMk
      ((hg.differentiableAt (by simp)).hasFDerivAt.comp x Q.hasFDerivAt))).fderiv

section Pairs

variable {S X M : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] {i : M → X}
  {u : S → X}

/-- The nodes of the curve `u` as pairs of points: double points on the boundary, and inner points
on the threefold, taken twice. -/
def nodePairs (i : M → X) (u : S → X) : Set (S × S) :=
  {P | (P.1 ∈ (𝓡∂ 2).boundary S ∧ P.2 ∈ (𝓡∂ 2).boundary S ∧ P.1 ≠ P.2 ∧ u P.1 = u P.2) ∨
    P.1 ∈ (𝓡∂ 2).interior S ∧ P.2 = P.1 ∧ u P.1 ∈ range i}

/-- The points of a pair are nodes. -/
theorem pair_subset_nodes {P : S × S} (hP : P ∈ nodePairs i u) :
    {P.1, P.2} ⊆ nodes i u := by
  rcases hP with ⟨-, -, h1, h2⟩ | ⟨h1, h2, h3⟩
  · rintro _ (rfl | rfl)
    exacts [.inl ⟨_, h1.symm, h2.symm⟩, .inl ⟨_, h1, h2⟩]
  · rintro _ (rfl | rfl)
    exacts [.inr ⟨h1, h3⟩, h2 ▸ .inr ⟨h1, h3⟩]

end Pairs

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {E : Type} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {X : Type} [TopologicalSpace X] [ChartedSpace E X] {S : Type}
  [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {i : M → X} {w : V → S → X} {U : Set V} {z₀ : V}

variable (E) in
/-- When the parameter moves by `v`, the curve `w z` keeps its node `P`. -/
def KeepsNode (i : M → X) (w : V → S → X) (z v : V) (P : S × S) : Prop :=
  ∃ k ∈ directions P.1, ∃ l ∈ directions P.2,
    let e := familyVelocity E w z v P.1 + curveDeriv (E := E) (w z) P.1 k
    (P.1 ≠ P.2 → e = familyVelocity E w z v P.2 + curveDeriv (E := E) (w z) P.2 l) ∧
      (P.1 = P.2 → ∃ m, i m = w z P.1 ∧ e ∈ range (threefoldDeriv i m))

/-- **Equations for the nodes** of the curves `w z` near the node `P₀` of `w z₀`.  They have two
unknowns more than the parameter, and they may be solved for velocities that vanish at other
nodes. -/
structure IsNodeEquation (i : M → X) (U : Set V) (w : V → S → X) (z₀ : V) (P₀ : S × S) {A : Type}
    [NormedAddCommGroup A] [NormedSpace ℝ A] (κ : S × S → A)
    (G : V × A → EuclideanSpace ℝ (Fin 3)) : Prop where
  finrank_eq : Module.finrank ℝ A = 2
  continuousAt : ∀ᶠ P in 𝓝 P₀, ContinuousAt κ P
  contDiffAt : ∀ᶠ x in 𝓝 (z₀, κ P₀), ContDiffAt ℝ ∞ G x
  eq_zero : ∀ᶠ x in 𝓝 (z₀, P₀), x.1 ∈ U → x.2 ∈ nodePairs i (w x.1) → G (x.1, κ x.2) = 0 ∧
    ∀ v, KeepsNode E i w x.1 v x.2 → ∃ a, fderiv ℝ G (x.1, κ x.2) (v, a) = 0
  exists_eq : ∀ F ⊆ nodes i (w z₀), F.Finite → P₀.1 ∉ F → P₀.2 ∉ F → ∀ b, ∃ v a,
    fderiv ℝ G (z₀, κ P₀) (v, a) = b ∧ ∀ p ∈ F, ∃ k ∈ directions p,
      familyVelocity E w z₀ v p + curveDeriv (E := E) (w z₀) p k = 0

theorem IsNodeEquation.surjective {P₀ : S × S} {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {κ : S × S → A} {G : V × A → EuclideanSpace ℝ (Fin 3)}
    (h : IsNodeEquation (E := E) i U w z₀ P₀ κ G) :
    Surjective (fderiv ℝ G (z₀, κ P₀)) := fun b => by
  obtain ⟨v, a, h, -⟩ := h.exists_eq ∅ (empty_subset _) finite_empty (notMem_empty _)
    (notMem_empty _) b
  exact ⟨(v, a), h⟩

/-- Each node of a curve without defects belongs to a pair. -/
theorem exists_mem_nodePairs {u : S → X} (hk : ∀ k, defects (E := E) i u k = ∅) {p : S}
    (hp : p ∈ nodes i u) : ∃ q, (p, q) ∈ nodePairs i u := by
  have hS (p : S) : p ∈ (𝓡∂ 2).boundary S ∨ p ∈ (𝓡∂ 2).interior S :=
    ((𝓡∂ 2).interior_union_boundary_eq_univ.ge (mem_univ p)).symm
  obtain ⟨q, hqp, hq⟩ | hp := hp
  · obtain hp | hp := hS p <;> obtain hq' | hq' := hS q
    · exact ⟨q, .inl ⟨hp, hq', hqp.symm, hq.symm⟩⟩
    · exact ((hk 3).le ⟨q, hq', p, hp, rfl, hq⟩).elim
    · exact ((hk 3).le ⟨p, hp, q, hq', rfl, hq.symm⟩).elim
    · exact ((hk 4).le ⟨p, hp, q, hq', rfl, hq.symm, fun h => (hqp h.symm).elim⟩).elim
  · exact ⟨p, .inr ⟨hp.1, rfl, hp.2⟩⟩

variable [IsManifold (𝓡∂ 2) ∞ S]

/-- The maps of a family near the point `p` and their velocities, in charts. -/
private theorem eventually_exists_fderiv {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {c : X → B} {p : S} (hU : IsOpen U) (hz : z₀ ∈ U)
    (hw : ContMDiffOn (𝓘(ℝ, V).prod (𝓡∂ 2)) 𝓘(ℝ, E) ∞ (fun q : V × S => w q.1 q.2) (U ×ˢ univ))
    (hc : ∀ᶠ x in 𝓝 (w z₀ p), ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, B) ∞ c x) :
    ∀ᶠ x in 𝓝 (z₀, p), (p ∈ (𝓡∂ 2).boundary S → x.2 ∈ (𝓡∂ 2).boundary S) →
      familyInChart c w p (x.1, pointCoord p x.2) = c (w x.1 x.2) ∧
        ∀ v, ∀ k ∈ directions x.2, ∃ a,
          fderiv ℝ (familyInChart c w p) (x.1, pointCoord p x.2) (v, a) = coordinatesDeriv c
            (w x.1 x.2) (familyVelocity E w x.1 v x.2 + curveDeriv (E := E) (w x.1) x.2 k) := by
  have h1 : ContinuousAt (fun x : V × S => (x.1, pointCoord p x.2)) (z₀, p) :=
    continuousAt_fst.prodMk (ContinuousAt.comp (g := pointCoord p) (f := Prod.snd)
      (continuousAt_pointCoord p) continuousAt_snd)
  filter_upwards [h1.eventually (eventually_familyInChart hU hz hw hc),
    continuousAt_snd.eventually (extChartAt_source_mem_nhds (I := 𝓡∂ 2) p)] with x h2 h3 h4
  have h5 := pointOf_pointCoord h3 h4
  refine ⟨congrArg (fun q => c (w x.1 q)) h5, fun v k hk => ?_⟩
  have h6 : tangentCoordChange (𝓡∂ 2) x.2 p x.2 k ∈ directions p := fun hp =>
    tangentCoordChange_apply_zero_eq_zero (mem_chart_source _ x.2)
      (extChartAt_source (I := 𝓡∂ 2) p ▸ h3) (h4 hp) (hk (h4 hp))
  refine ⟨⟨_, h6⟩, ?_⟩
  rw [h2.2]
  simp only [h5]
  rw [tangentCoordChange_comp ⟨⟨mem_extChartAt_source x.2, h3⟩, mem_extChartAt_source x.2⟩,
    tangentCoordChange_self (mem_extChartAt_source x.2)]

variable [T2Space S] [IsManifold 𝓘(ℝ, E) ∞ X] {J : V → EndoField E X} (h : IsMapFamily J i U w)

include h

/-- Maps that move freely move a point with a given velocity, and finitely many others not at
all. -/
private theorem exists_velocity (hz : z₀ ∈ U) {N : Set S}
    (hj : HasVelocities (E := E) i w z₀ N) {c : OpenPartialHomeomorph X E}
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ X) {p : S} (hp : p ∈ N) (hpc : w z₀ p ∈ c.source)
    {T : Submodule ℝ E} (hT : ∀ᶠ q in 𝓝 p, q ∈ (𝓡∂ 2).boundary S →
      ∀ e ∈ T, ∃ m, i m = w z₀ q ∧ ∃ a, chartField c e (w z₀ q) = threefoldDeriv i m a) {e : E}
    (he : e ∈ T) {F : Set S} (hF : F ⊆ N) (hF' : F.Finite) (hpF : p ∉ F) :
    ∃ v, (∃ k ∈ directions p, coordinatesDeriv c (w z₀ p)
        (familyVelocity E w z₀ v p + curveDeriv (E := E) (w z₀) p k) = e) ∧
      ∀ q ∈ F, ∃ k ∈ directions q,
        familyVelocity E w z₀ v q + curveDeriv (E := E) (w z₀) q k = 0 := by
  obtain ⟨ξ, hξ, hξb, hξ0, hξp, -⟩ := exists_field_jet (h.contMDiff hz) (h.mapsTo z₀ hz) hc hpc hT
    he (zero_mem T) (k := EuclideanSpace.single 1 1) (by simp)
      (hF'.isClosed.isOpen_compl.mem_nhds hpF)
  obtain ⟨v, η, -, hη, hv⟩ := hj ξ 0 hξ fun q hq => ⟨rfl, hξb q hq⟩
  refine ⟨v, ⟨η p, hη p, ?_⟩, fun q hq => ⟨η q, hη q, ?_⟩⟩
  · exact (congrArg _ (hv p hp).1).trans hξp
  · exact (hv q (hF hq)).1.trans (hξ0 q fun h => h hq).self_of_nhds

/-- **Near a node** there are three equations for the nodes. -/
theorem IsMapFamily.exists_isNodeEquation (hz : z₀ ∈ U)
    (hj : HasVelocities (E := E) i w z₀ (nodes i (w z₀))) {P₀ : S × S}
    (hP : P₀ ∈ nodePairs i (w z₀)) :
    ∃ (A : Type) (_ : NormedAddCommGroup A) (_ : NormedSpace ℝ A) (_ : FiniteDimensional ℝ A)
      (κ : S × S → A) (G : V × A → EuclideanSpace ℝ (Fin 3)),
        IsNodeEquation (E := E) i U w z₀ P₀ κ G := by
  obtain ⟨p, q⟩ := P₀
  have hκ (r : S) : ∀ᶠ s in 𝓝 r, ContinuousAt (pointCoord r) s := by
    filter_upwards [extChartAt_source_mem_nhds (I := 𝓡∂ 2) r] with s hs
    exact (directions r).orthogonalProjectionOnto.continuous.continuousAt.comp
      ((continuousOn_extChartAt r).continuousAt ((isOpen_extChartAt_source r).mem_nhds hs))
  have hn := pair_subset_nodes hP
  rcases hP with ⟨hp, hq, hpq, hpq'⟩ | ⟨hp, hqp, m, hm⟩
  · -- a double point on the boundary
    change p ∈ _ at hp
    change q ∈ _ at hq
    change p ≠ q at hpq
    change w z₀ p = w z₀ q at hpq'
    obtain ⟨m, hm⟩ := h.mapsTo z₀ hz hp
    obtain ⟨c, L, hmc, hc⟩ := exists_isSliceChart h.finrank_eq h.isSmoothEmbedding m
    rw [hm] at hmc
    have hcs {r} (hr : w z₀ r = w z₀ p) :
        ∀ᶠ x in 𝓝 (w z₀ r), ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ c x :=
      (c.open_source.eventually_mem (hr ▸ hmc)).mono fun x =>
        contMDiffAt_of_mem_maximalAtlas hc.mem_maximalAtlas
    let π : E × E →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))).comp
        L.toContinuousLinearMap).comp (.fst ℝ E E - .snd ℝ E E)
    have hπ (e : E) : π (e, e) = 0 := by simp [π]
    let G (x : V × directions p × directions q) : EuclideanSpace ℝ (Fin 3) :=
      π (familyInChart c w p (x.1, x.2.1), familyInChart c w q (x.1, x.2.2))
    have hG : ∀ᶠ x in 𝓝 (z₀, pointCoord p p, pointCoord q q), ContDiffAt ℝ ∞ G x ∧ ∀ v k l,
        fderiv ℝ G x (v, k, l) = π (fderiv ℝ (familyInChart c w p) (x.1, x.2.1) (v, k),
          fderiv ℝ (familyInChart c w q) (x.1, x.2.2) (v, l)) := by
      have h1 : Continuous fun x : V × directions p × directions q => (x.1, x.2.1) := by fun_prop
      have h2 : Continuous fun x : V × directions p × directions q => (x.1, x.2.2) := by fun_prop
      filter_upwards [h1.continuousAt.eventually (eventually_familyInChart h.isOpen hz h.contMDiffOn
        (hcs rfl)), h2.continuousAt.eventually (eventually_familyInChart h.isOpen hz h.contMDiffOn
          (hcs hpq'.symm))] with x h3 h4
      exact contDiffAt_apply_pair h3.1 h4.1 π
    have hp1 := eventually_exists_fderiv h.isOpen hz h.contMDiffOn (hcs rfl)
    have hq1 := eventually_exists_fderiv h.isOpen hz h.contMDiffOn (hcs hpq'.symm)
    refine ⟨_, _, _, inferInstance, fun P => (pointCoord p P.1, pointCoord q P.2), G,
      ?_, ?_, hG.mono fun x hx => hx.1, ?_, fun F hF hF' hpF hqF b => ?_⟩
    · rw [Module.finrank_prod, finrank_directions_of_mem hp, finrank_directions_of_mem hq]
    · filter_upwards [continuousAt_fst.eventually (hκ p), continuousAt_snd.eventually (hκ q)] with
        P h1 h2
      exact (h1.comp continuousAt_fst).prodMk (h2.comp continuousAt_snd)
    · have h1 : ContinuousAt (fun x : V × S × S => (x.1, pointCoord p x.2.1, pointCoord q x.2.2))
          (z₀, p, q) := continuousAt_fst.prodMk
        (((continuousAt_pointCoord p).comp (f := fun x : V × S × S => x.2.1) (x := (z₀, p, q))
          (by fun_prop)).prodMk ((continuousAt_pointCoord q).comp (f := fun x : V × S × S => x.2.2)
            (x := (z₀, p, q)) (by fun_prop)))
      have h2 : Continuous fun x : V × S × S => (x.1, x.2.1) := by fun_prop
      have h3 : Continuous fun x : V × S × S => (x.1, x.2.2) := by fun_prop
      have h4 : ∀ᶠ x : V × S × S in 𝓝 (z₀, p, q), x.2.2 ≠ x.2.1 :=
        (isOpen_ne_fun (by fun_prop) (by fun_prop)).mem_nhds hpq.symm
      filter_upwards [h1.eventually hG, h2.continuousAt.eventually hp1,
        h3.continuousAt.eventually hq1, h4] with x hG h2 h3 h4 hxU hx
      rcases hx with ⟨h5, h6, h7, h8⟩ | ⟨-, h5, -⟩
      swap
      · exact (h4 h5).elim
      obtain ⟨h9, h10⟩ := h2 fun _ => h5
      obtain ⟨h11, h12⟩ := h3 fun _ => h6
      refine ⟨?_, fun v ⟨k, hk, l, hl, h13, _⟩ => ?_⟩
      · rw [show G _ = π _ from rfl, h9, h11, h8, hπ]
      · obtain ⟨a, ha⟩ := h10 v k hk
        obtain ⟨b, hb⟩ := h12 v l hl
        refine ⟨(a, b), ?_⟩
        rw [hG.2, ha, hb, ← h13 h7, h8, hπ]
    · let T : Submodule ℝ E := LinearMap.ker
        ((LinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))).comp
          (L : E →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)))
      have hT : ∀ᶠ r in 𝓝 p, r ∈ (𝓡∂ 2).boundary S → ∀ e ∈ T, ∃ m, i m = w z₀ r ∧
          ∃ a, chartField c e (w z₀ r) = threefoldDeriv i m a := by
        filter_upwards [(h.contMDiff hz).continuous.continuousAt.eventually
          (c.open_source.eventually_mem hmc)] with r hr hrS e he
        obtain ⟨m, hm⟩ := h.mapsTo z₀ hz hrS
        rw [← hm] at hr ⊢
        exact ⟨m, rfl, hc.exists_eq m hr e he⟩
      obtain ⟨v, ⟨k, hk, hv⟩, hv'⟩ := exists_velocity h hz hj hc.mem_maximalAtlas
        (hn (mem_insert p _)) hmc hT (e := L.symm (b, 0)) (by simp [T])
          (insert_subset (hn (mem_insert_of_mem p rfl)) hF) (hF'.insert q) (by simp [hpq, hpF])
      obtain ⟨l, hl, hvl⟩ := hv' q (mem_insert q F)
      obtain ⟨a, ha⟩ := (hp1.self_of_nhds id).2 v k hk
      obtain ⟨a', ha'⟩ := (hq1.self_of_nhds id).2 v l hl
      refine ⟨v, (a, a'), ?_, fun r hr => hv' r (mem_insert_of_mem q hr)⟩
      rw [hG.self_of_nhds.2, ha, ha', hvl, hv, map_zero]
      simp [π]
  · -- an inner point on the threefold
    obtain rfl : q = p := hqp
    change i m = w z₀ q at hm
    have hqS : ∀ᶠ r in 𝓝 q, r ∉ (𝓡∂ 2).boundary S :=
      (ModelWithCorners.isClosed_boundary (n := ∞) (by simp)).isOpen_compl.mem_nhds
        (((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint q).1 hp)
    obtain ⟨c, L, hmc, hc⟩ := exists_isSliceChart h.finrank_eq h.isSmoothEmbedding m
    rw [hm] at hmc
    have hcs : ∀ᶠ x in 𝓝 (w z₀ q), ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ c x :=
      (c.open_source.eventually_mem hmc).mono fun x =>
        contMDiffAt_of_mem_maximalAtlas hc.mem_maximalAtlas
    let π : E →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))).comp
        L.toContinuousLinearMap
    let G (x : V × directions q) : EuclideanSpace ℝ (Fin 3) := π (familyInChart c w q x)
    have hG : ∀ᶠ x in 𝓝 (z₀, pointCoord q q), ContDiffAt ℝ ∞ G x ∧ ∀ v,
        fderiv ℝ G x v = π (fderiv ℝ (familyInChart c w q) x v) := by
      filter_upwards [eventually_familyInChart h.isOpen hz h.contMDiffOn hcs] with x h1
      exact ⟨π.contDiff.contDiffAt.comp x h1.1, fun v =>
        congrArg (fun T : V × directions q →L[ℝ] _ => T v)
          (π.hasFDerivAt.comp x (h1.1.differentiableAt (by simp)).hasFDerivAt).fderiv⟩
    have hq1 := eventually_exists_fderiv h.isOpen hz h.contMDiffOn hcs
    refine ⟨_, _, _, inferInstance, fun P => pointCoord q P.1, G,
      ?_, ?_, hG.mono fun x hx => hx.1, ?_, fun F hF hF' hqF _ b => ?_⟩
    · have h1 : directions q = ⊤ := Submodule.eq_top_iff'.2 fun v h => (hqS.self_of_nhds h).elim
      rw [h1, finrank_top, finrank_euclideanSpace_fin]
    · filter_upwards [continuousAt_fst.eventually (hκ q)] with P h1
      exact h1.comp continuousAt_fst
    · have h1 : ContinuousAt (fun x : V × S × S => (x.1, pointCoord q x.2.1)) (z₀, q, q) :=
        continuousAt_fst.prodMk ((continuousAt_pointCoord q).comp (f := fun x : V × S × S => x.2.1)
          (x := (z₀, q, q)) (by fun_prop))
      have h2 : Continuous fun x : V × S × S => (x.1, x.2.1) := by fun_prop
      have h3 : ∀ᶠ x in 𝓝 (z₀, q), w x.1 x.2 ∈ c.source :=
        (h.contMDiffOn.contMDiffAt ((h.isOpen.prod isOpen_univ).mem_nhds
          ⟨hz, trivial⟩)).continuousAt.eventually (c.open_source.eventually_mem hmc)
      filter_upwards [h1.eventually hG, h2.continuousAt.eventually (hq1.and (h3.and
        (continuousAt_snd.eventually hqS)))] with x hG ⟨h2, h3, h4⟩ hxU hx
      rcases hx with ⟨h5, -⟩ | ⟨-, h5, m, hm⟩
      · exact (h4 h5).elim
      obtain ⟨h9, h10⟩ := h2 fun h => (hqS.self_of_nhds h).elim
      refine ⟨?_, fun v ⟨k, hk, _, _, _, h13⟩ => ?_⟩
      · rw [show G _ = π _ from rfl, h9, ← hm]
        exact hc.snd_eq_zero m (hm ▸ h3)
      · obtain ⟨m, hm, b, hb⟩ := h13 h5.symm
        obtain ⟨a, ha⟩ := h10 v k hk
        refine ⟨a, ?_⟩
        rw [hG.2, ha, ← hb, ← hm]
        exact hc.snd_threefoldDeriv m (hm ▸ h3) b
    · obtain ⟨v, ⟨k, hk, hv⟩, hv'⟩ := exists_velocity h hz hj hc.mem_maximalAtlas
        (hn (mem_insert q _)) hmc (T := ⊤) (hqS.mono fun r hr hr' => (hr hr').elim)
          (e := L.symm (0, b)) trivial hF hF' hqF
      obtain ⟨a, ha⟩ := (hq1.self_of_nhds id).2 v k hk
      refine ⟨v, a, ?_, hv'⟩
      rw [hG.self_of_nhds.2, ha, hv]
      simp [π]

section Clean

variable {P : Type} [FiniteDimensional ℝ V] [NormedAddCommGroup P] [NormedSpace ℝ P]
  [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P] (μ : Measure P) [μ.IsAddHaarMeasure]
  {y : V → P} [CompactSpace S]

/-- **Curves without nodes.** If a family of curves without defects has at most as many parameters
as there are equations `y z = c`, then for almost all `c` the solutions have no nodes. -/
theorem IsMapFamily.ae_nodes_eq_empty (hy : LocallyLipschitzOn U y)
    (hd : Module.finrank ℝ V ≤ Module.finrank ℝ P)
    (hk : ∀ z ∈ U, ∀ k, defects (E := E) i (w z) k = ∅)
    (hj : ∀ z ∈ U, HasVelocities (E := E) i w z (nodes i (w z))) :
    ∀ᵐ c ∂μ, ∀ z ∈ U, y z = c → nodes i (w z) = ∅ := by
  have : SecondCountableTopology (EuclideanHalfSpace 2) :=
    TopologicalSpace.Subtype.secondCountableTopology _
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 2) S
  let T : Set (V × S × S) := {x | x.1 ∈ U ∧ x.2 ∈ nodePairs i (w x.1)}
  have h1 := ae_forall_apply_ne μ hy (T := T) (fun x hx => hx.1) fun x hx => by
    obtain ⟨A, _, _, _, κ, G, hG⟩ := h.exists_isNodeEquation hx.1 (hj _ hx.1) hx.2
    obtain ⟨e, K, L, he, -, -⟩ := exists_equations (x₀ := x) (T := T) hG.continuousAt.self_of_nhds
      hG.contDiffAt hG.surjective (eventually_nhdsWithin_iff.2 (hG.eq_zero.mono fun x hx hx' =>
        (hx hx'.1 hx'.2).1))
    have h1 := K.toLinearEquiv.finrank_eq
    have h2 := L.toLinearEquiv.finrank_eq
    rw [hG.finrank_eq, Module.finrank_fin_fun] at h1
    rw [finrank_euclideanSpace_fin, Module.finrank_fin_fun] at h2
    exact ⟨e, he, by omega⟩
  filter_upwards [h1] with c hc z hz hzc
  refine eq_empty_of_forall_notMem fun p hp => ?_
  obtain ⟨q, hq⟩ := exists_mem_nodePairs (hk z hz) hp
  exact hc (z, p, q) ⟨hz, hq⟩ hzc

/-- **Curves without nodes are dense** among the curves without defects. -/
theorem IsMapFamily.frequently_nodes_eq_empty
    (hk : ∀ z ∈ U, ∀ k, defects (E := E) i (w z) k = ∅)
    (hj : ∀ z ∈ U, HasVelocities (E := E) i w z (nodes i (w z))) (hz : z₀ ∈ U) :
    ∃ᶠ z in 𝓝 z₀, nodes i (w z) = ∅ := by
  borelize V
  exact ((mem_closure_iff_frequently.1 (Measure.dense_of_ae (h.ae_nodes_eq_empty Measure.addHaar
    LipschitzWith.id.locallyLipschitz.locallyLipschitzOn le_rfl hk hj) z₀)).and_eventually
      (h.isOpen.mem_nhds hz)).mono fun z hz => hz.1 z hz.2 rfl

end Clean

end BareCurves
