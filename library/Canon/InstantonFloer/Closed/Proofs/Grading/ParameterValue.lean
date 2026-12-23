/-
The kernel with a parameter of a solution of moving coefficients, by its value.
-/
import Canon.InstantonFloer.Closed.Proofs.Cylinder.MovingAnnihilator
import Canon.InstantonFloer.Closed.Proofs.Grading.PathValue
import Canon.InstantonFloer.Closed.Proofs.Trajectory.FrameInterior
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.ParameterKernel

/-!
# The kernel with a parameter and the value

Let a solution of moving frames and coefficients between irreducible critical points have a
decaying column, multiplied by one more unknown, with which the 1-form row of its linearised
operator is onto.  A functional on bounded right hand sides that kills those of bounded solutions
and the column is the pairing with a decaying section orthogonal to the range, so it is zero.  So
the value is at least minus one, the kernel with the parameter is zero exactly at value minus one
and one line exactly at value zero.

## Main results

* `FarTopology.InstantonClosed.parameterLine_iff_pathIndex`: the kernel by the index.
* `FarTopology.InstantonClosed.pathRightHandSides_damped_sup_column_eq_top`: onto with the
  column, also with a damping.
* `FarTopology.InstantonClosed.parameterKernel_twoGradient_value`: the kernel by the value.
-/

open Set Module Filter Topology MeasureTheory UniformSpace InstantonFloer.Closed
open scoped Manifold ContDiff Quaternion RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

open Cylinder

/-- The kernel with a parameter, read injectively beside a space of finite dimension with the same
values, is zero exactly at dimension zero and one line exactly at dimension one. -/
theorem parameterLine_iff_finrank {U V Z : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup V]
    [Module ℝ V] [AddCommGroup Z] [Module ℝ Z] (N : Submodule ℝ V) [FiniteDimensional ℝ N]
    (R : V →ₗ[ℝ] ℝ × Z) (hR : ∀ q ∈ N, R q = 0 → q = 0) {ι : U →ₗ[ℝ] Z}
    (hι : Function.Injective ι) {Q : ℝ → U → Prop}
    (hto : ∀ q ∈ N, ∃ τ u, Q τ u ∧ (τ, ι u) = R q)
    (hfrom : ∀ τ u, Q τ u → ∃ q ∈ N, R q = (τ, ι u)) :
    ((∀ τ u, Q τ u → τ = 0 ∧ u = 0) ↔ finrank ℝ N = 0) ∧
      ((∃ τ₀ v₀, (τ₀ ≠ 0 ∨ v₀ ≠ 0) ∧ Q τ₀ v₀ ∧
        ∀ τ u, Q τ u → ∃ s : ℝ, τ = s * τ₀ ∧ u = s • v₀) ↔ finrank ℝ N = 1) := by
  refine ⟨?_, ?_⟩
  · rw [Submodule.finrank_eq_zero, Submodule.eq_bot_iff]
    refine ⟨fun h q hq => ?_, fun h τ u hu => ?_⟩
    · obtain ⟨τ, u, hu, hq'⟩ := hto q hq
      obtain ⟨rfl, rfl⟩ := h τ u hu
      exact hR q hq (hq'.symm.trans (by simp))
    · obtain ⟨q, hq, hq'⟩ := hfrom τ u hu
      rw [h q hq, map_zero, eq_comm, Prod.mk_eq_zero] at hq'
      exact ⟨hq'.1, hι (hq'.2.trans (map_zero ι).symm)⟩
  · rw [finrank_eq_one_iff']
    constructor
    · rintro ⟨τ₀, v₀, hne, hQ, hline⟩
      obtain ⟨q, hq, hq'⟩ := hfrom τ₀ v₀ hQ
      refine ⟨⟨q, hq⟩, fun h0 => ?_, fun ⟨p, hp⟩ => ?_⟩
      · rw [show q = 0 from congrArg Subtype.val h0, map_zero, eq_comm, Prod.mk_eq_zero] at hq'
        exact hne.elim (fun h => h hq'.1) fun h => h (hι (hq'.2.trans (map_zero ι).symm))
      · obtain ⟨τ, u, hu, hp'⟩ := hto p hp
        obtain ⟨s, rfl, rfl⟩ := hline τ u hu
        refine ⟨s, Subtype.ext (sub_eq_zero.1 (hR _ (N.sub_mem (N.smul_mem s hq) hp) ?_))⟩
        simp [hq', ← hp']
    · rintro ⟨⟨q, hq⟩, hne, hline⟩
      obtain ⟨τ₀, v₀, hQ, hq'⟩ := hto q hq
      refine ⟨τ₀, v₀, ?_, hQ, fun τ u hu => ?_⟩
      · by_contra! h0
        obtain ⟨rfl, rfl⟩ := h0
        exact hne (Subtype.ext (hR q hq (hq'.symm.trans (by simp))))
      · obtain ⟨p, hp, hp'⟩ := hfrom τ u hu
        obtain ⟨s, hs⟩ := hline ⟨p, hp⟩
        rw [← show s • q = p from congrArg Subtype.val hs, map_smul, ← hq', Prod.smul_mk,
          ← map_smul, Prod.mk.injEq] at hp'
        exact ⟨s, hp'.1.symm, hι hp'.2.symm⟩

/-- **The kernel of a moving equation with a parameter by its index.**  Where the right hand
sides and the column span everything and the kernel is read injectively, it is zero exactly at
index minus one and one line exactly at index zero. -/
theorem parameterLine_iff_pathIndex {U S H : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup S]
    [Module ℝ S] [NormedAddCommGroup H] [InnerProductSpace ℝ H] {i : S →ₗ[ℝ] H}
    {A : ℝ → S →ₗ[ℝ] H} {B : ℝ → H →L[ℝ] H} [FiniteDimensional ℝ (Cylinder.pathSolutions i A B)]
    [FiniteDimensional ℝ ((ℝ →ᵇ H) ⧸ Cylinder.pathRightHandSides i A B)] {cb : ℝ →ᵇ H}
    (htop : Cylinder.pathRightHandSides i A B ⊔ ℝ ∙ cb = ⊤) {ι : U →ₗ[ℝ] ℝ → H}
    (hι : Function.Injective ι) {Q : ℝ → U → Prop}
    (hto : ∀ (x : ℝ →ᵇ H) (τ : ℝ), Cylinder.IsWeakPath i A B (⇑(-(τ • cb))) x →
      ∃ u, Q τ u ∧ ι u = x)
    (hfrom : ∀ τ u, Q τ u →
      ∃ x : ℝ →ᵇ H, Cylinder.IsWeakPath i A B (⇑(-(τ • cb))) x ∧ ι u = x) :
    -1 ≤ Cylinder.pathIndex i A B ∧
      ((∀ τ u, Q τ u → τ = 0 ∧ u = 0) ↔ Cylinder.pathIndex i A B = -1) ∧
      ((∃ τ₀ v₀, (τ₀ ≠ 0 ∨ v₀ ≠ 0) ∧ Q τ₀ v₀ ∧
        ∀ τ u, Q τ u → ∃ s : ℝ, τ = s * τ₀ ∧ u = s • v₀) ↔ Cylinder.pathIndex i A B = 0) := by
  set D := (Cylinder.graphMap i A B).toLinearMap
  have : FiniteDimensional ℝ D.ker := Cylinder.graphKerEquiv.symm.finiteDimensional
  have : FiniteDimensional ℝ ((ℝ →ᵇ H) ⧸ D.range) :=
    Module.Finite.equiv (Submodule.quotEquivOfEq _ _ Cylinder.range_graphMap).symm
  have hsurj : Function.Surjective (D.coprod (LinearMap.toSpanSingleton ℝ _ cb)) := by
    rw [← LinearMap.range_eq_top, LinearMap.range_coprod, LinearMap.range_toSpanSingleton,
      show D.range = Cylinder.pathRightHandSides i A B from Cylinder.range_graphMap, htop]
  obtain ⟨hker, hdim⟩ := Cylinder.finrank_ker_coprod_eq D cb hsurj
  rw [← Cylinder.pathIndex_eq_index_graphMap] at hdim
  set N := (D.coprod (LinearMap.toSpanSingleton ℝ _ cb)).ker
  have hN : ∀ q, q ∈ N → q.1.1.1 = -(q.2 • cb) := fun q hq =>
    eq_neg_of_add_eq_zero_left (by simpa [D, Cylinder.graphMap] using LinearMap.mem_ker.1 hq)
  let cf : (ℝ →ᵇ H) →ₗ[ℝ] ℝ → H :=
    { toFun := fun f => ⇑f, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  obtain ⟨h₀, h₁⟩ := parameterLine_iff_finrank N
    ((LinearMap.snd ℝ (Cylinder.weakGraph i A B) ℝ).prod
      (cf ∘ₗ LinearMap.snd ℝ _ _ ∘ₗ (Cylinder.weakGraph i A B).subtype ∘ₗ LinearMap.fst ℝ _ ℝ))
    (fun q hq h => by
      obtain ⟨h2, hx⟩ := Prod.mk_eq_zero.1 h
      refine Prod.ext (Subtype.ext (Prod.ext ?_ (DFunLike.coe_injective hx))) h2
      rw [hN q hq, show q.2 = 0 from h2, zero_smul, neg_zero]
      rfl) hι
    (fun q hq => by
      obtain ⟨u, hu, hux⟩ := hto q.1.1.2 q.2 (hN q hq ▸ q.1.2)
      exact ⟨q.2, u, hu, Prod.ext rfl hux⟩)
    (fun τ u hu => by
      obtain ⟨x, hx, hux⟩ := hfrom τ u hu
      exact ⟨(⟨(-(τ • cb), x), hx⟩, τ), LinearMap.mem_ker.2 (by simp [D, Cylinder.graphMap]),
        Prod.ext rfl hux.symm⟩)
  refine ⟨by omega, h₀.trans ?_, h₁.trans ?_⟩ <;> omega

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [ConnectedSpace M] [MeasurableSpace M]
  [BorelSpace M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  {P : PerturbationFamily e} {π : P.Element} {F : ℝ → OrientedFrame o}
  (hF : ∀ i j, IsSmoothFamily fun t x => e.transition (F t) x i j) {a : ℝ} (ha : 0 ≤ a)
  (hFe : ∀ t, a ≤ |t| → F t = e)

include hF ha

variable (hFl : ∀ t, t ≤ -a → F t = F (-a)) (hFr : ∀ t, a ≤ t → F t = F a)
  {Bp Bm : Completion (PairFields e) →L[ℝ] Completion (PairFields e)} {κ C μp μm : ℝ} (hκ : 0 < κ)
  (hp : IsEndGap toCompletion (movingHessian e F a) Bp μp)
  (hm : IsEndGap toCompletion (movingHessian e F (-a)) Bm μm) {K : ℝ → End ℝ (PairFields e)}
  {B : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
  (hK : IsZeroOrderPath isConnection_trivial K B)
  (hKp : ∀ t, 0 ≤ t → ‖B t - Bp‖ ≤ C * Real.exp (-κ * t))
  (hKm : ∀ t, t ≤ 0 → ‖B t - Bm‖ ≤ C * Real.exp (κ * t))
  {D : PairPath M → PairPath M} (hD : IsMovingOperator e F K D)

include hFl hFr

omit ha in
/-- The fields of a decaying section as a bounded path. -/
theorem exists_boundedPath_fields {u : smoothPaths M} (hu : (u : PairPath M) ∈ sections e) :
    ∃ x : ℝ →ᵇ Completion (PairFields e),
      ∀ t, x t = (pathPairFields e F u t : Completion (PairFields e)) := by
  obtain ⟨δ, hδ, hb⟩ := mem_sections_iff.1 hu
  obtain ⟨hc, C', hC'⟩ := coe_pathPairFields_mem_weightedBounded hF hFl hFr
    (isBddPairPath_exp_smul_of_le (a := -δ) (b := δ) (a' := 0) (b' := 0)
      (neg_nonpos.2 hδ.le) hδ.le hb)
  exact ⟨.ofNormedAddCommGroup _ hc C' fun t => by simpa [weightExponent] using hC' t,
    fun _ => rfl⟩

include hK hD in
/-- The value on a decaying section solves the equation on bounded paths. -/
theorem exists_boundedPath_value {u : smoothPaths M} (hu : (u : PairPath M) ∈ sections e) :
    ∃ (w : smoothPaths M) (x y : ℝ →ᵇ Completion (PairFields e)),
      (w : PairPath M) ∈ sections e ∧ D u = w ∧
      (∀ t, x t = (pathPairFields e F u t : Completion (PairFields e))) ∧
      (∀ t, y t = (pathPairFields e F w t : Completion (PairFields e))) ∧
      IsWeakPath toCompletion (movingHessian e F) B y x := by
  obtain ⟨As, hAs, hAj, -⟩ := exists_orderPaths (e := e) F hF (frame_eq_clamp_of_rest ha hFl hFr)
  obtain ⟨δ, hδ, hb⟩ := mem_sections_iff.1 hu
  obtain ⟨w, hw, hwb, hweak⟩ := hD.exists_value hF hFl hFr hAs hAj hK hb
  have hws : (w : PairPath M) ∈ sections e := mem_sections_iff.2 ⟨δ, hδ, hwb⟩
  obtain ⟨x, hx⟩ := exists_boundedPath_fields hF hFl hFr hu
  obtain ⟨y, hy⟩ := exists_boundedPath_fields hF hFl hFr hws
  exact ⟨w, x, y, hws, hw, hx, hy, by rwa [funext hx, funext hy]⟩

variable {col : smoothPaths M} {cb : ℝ →ᵇ Completion (PairFields e)}
  (hcb : ∀ t, cb t = (pathPairFields e F col t : Completion (PairFields e)))

include hK hD hκ hp hm hKp hKm hcb in
/-- **Bounded solutions for a multiple of the column are decaying sections** in the kernel with
the parameter. -/
theorem exists_section_of_isWeakPath_column (hcol : (col : PairPath M) ∈ sections e)
    {x : ℝ →ᵇ Completion (PairFields e)} {τ : ℝ}
    (hx : IsWeakPath toCompletion (movingHessian e F) B (⇑(-(τ • cb))) x) :
    ∃ u : smoothPaths M, ((u : PairPath M) ∈ sections e ∧
      ∀ t, D u t + τ • (col : PairPath M) t = 0) ∧
      ∀ t, (pathPairFields e F u t : Completion (PairFields e)) = x t := by
  obtain ⟨As, hAs, hAj, -⟩ := exists_orderPaths (e := e) F hF (frame_eq_clamp_of_rest ha hFl hFr)
  have hw : IsWeakPath toCompletion (movingHessian e F) B
      (fun t => (pathPairFields e F (-(τ • col)) t : Completion (PairFields e))) x := by
    convert hx using 1
    funext t
    simp [hcb, Completion.coe_neg, Completion.coe_smul]
  obtain ⟨u, hu, hDu, hux⟩ := hD.exists_sections_eq hF hFl hFr hAs hAj
    (exists_eigenScale_movingHessian F) hK hκ hKp hKm hp hm (g := -(τ • col))
    ((Set.ext_iff.1 coe_sectionsSubmodule _).1 (Submodule.neg_mem _ (Submodule.smul_mem _ τ
      ((Set.ext_iff.1 coe_sectionsSubmodule _).2 hcol)))) x hw
  exact ⟨u, ⟨hu, fun t => by simp [hDu]⟩, hux⟩

include hK hD hcb in
/-- **Sections in the kernel with the parameter** solve for a multiple of the column. -/
theorem exists_isWeakPath_of_section {τ : ℝ} {u : smoothPaths M}
    (hu : (u : PairPath M) ∈ sections e) (h : ∀ t, D u t + τ • (col : PairPath M) t = 0) :
    ∃ x : ℝ →ᵇ Completion (PairFields e),
      IsWeakPath toCompletion (movingHessian e F) B (⇑(-(τ • cb))) x ∧
      ∀ t, (pathPairFields e F u t : Completion (PairFields e)) = x t := by
  obtain ⟨z, x, y, -, hDu, hx, hy, hweak⟩ := exists_boundedPath_value hF ha hFl hFr hK hD hu
  refine ⟨x, ?_, fun t => (hx t).symm⟩
  have hz : z = -(τ • col) := eq_neg_of_add_eq_zero_left (Subtype.ext (funext fun t => by
    have h' := h t
    rw [hDu] at h'
    simpa using h'))
  convert hweak using 1
  funext t
  simp [hy, hz, hcb, Completion.coe_neg, Completion.coe_smul]

include hF ha hκ hp hm hK hKp hKm hcb in
/-- **Onto with the column**: where the 1-form row of the linearised operator of a solution is
onto with the column, so are the right hand sides of bounded solutions of the operator damped at
a rate. -/
theorem pathRightHandSides_damped_sup_column_eq_top
    (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M)
    {G : ℝ → Form M → Form M} (hGd : HasChainRule e F G)
    (hGc : ∀ g ∈ gaugeGroup M, ∀ t X, IsConnection X →
      G t (gaugeTransform e g X) = fun i x => star (g x) * G t X i x * g x)
    {α β : Form M} {A : ℝ → Form M} (hA : IsPathSolution e F G α β A) {d d' : ℝ → ℝ}
    (hd : ∀ t, HasDerivAt d (d' t) t) (hd'c : Continuous d')
    (hrate : ∀ t x, d' t ≤ d t * (pathVelocity e F t x).trace) (hdb : ∃ Q, ∀ t, |d t| ≤ Q)
    (hD : IsMovingOperator e F K fun u t => pathLinearization e F G A u t - (d t • (u t).1, 0))
    {K' : ℝ → End ℝ (PairFields e)}
    {B' : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
    (hK' : IsZeroOrderPath isConnection_trivial K' B')
    (hadj : ∀ t p q, ⟪B' t p, q⟫ = ⟪p, B (-t) q⟫) (hBp : ∀ p q, ⟪Bp p, q⟫ = ⟪p, Bp q⟫)
    (hBm : ∀ p q, ⟪Bm p, q⟫ = ⟪p, Bm q⟫)
    (honto : ∀ w ∈ sections e, ∃ τ : ℝ, ∃ u ∈ sections e, ∀ t,
      (pathLinearization e F G A u t + τ • (col : PairPath M) t).2 = (w t).2) :
    pathRightHandSides toCompletion (movingHessian e F) B ⊔ ℝ ∙ cb = ⊤ := by
  by_contra hne
  obtain ⟨Λ, hΛ0, hΛ⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
  obtain ⟨v, w, hv, hw, hwv, hΛw⟩ := exists_reversed_section_of_annihilates hF ha hFl hFr hκ hp
    hm hK hKp hKm hM hK' hadj hBp hBm (le_sup_left.trans hΛ)
  set W : PairPath M := fun t => toPair (pathPairFields e F w t) with hW
  have hWs : W ∈ sections e := toPair_pathPairFields_mem_sections hF hFl hFr hw
  have hW1 := path_fst_eq_zero_of_damped_orthogonal hF hGd hGc ha hFl hFr hA hd hd'c hrate hdb
    hWs fun u hu => hD.integral_pairInner_eq_zero hF ha hFl hFr hK hadj hv hw hwv hu
  obtain ⟨τ, u, hu, hrow⟩ := honto W hWs
  obtain ⟨z, x, y, -, hDu, -, hy, hweak⟩ := exists_boundedPath_value hF ha hFl hFr hK hD
    (u := ⟨u, ⟨⟨hu.1, hu.2.1⟩, hu.2.2.1⟩⟩) hu
  have hmem : y + τ • cb ∈ LinearMap.ker Λ := hΛ (Submodule.add_mem _
    (Submodule.mem_sup_left (mem_pathRightHandSides.2 ⟨x, hweak⟩))
    (Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self cb))))
  have hzero : ∫ t, ∫ q, pairInner (((z + τ • col : smoothPaths M) : PairPath M) t) (W t) q
      ∂Manifold.frameVolume e.toFun = 0 := by
    refine Eq.trans (integral_congr_ae (ae_of_all _ fun t => ?_))
      ((hΛw _).symm.trans (LinearMap.mem_ker.1 hmem))
    show _ = ⟪y t + τ • cb t, (smoothField e w t : Completion (PairFields e))⟫
    rw [hy, hcb, ← Completion.coe_smul, ← Completion.coe_add, Completion.inner_coe,
      FrameFields.inner_def,
      show pathPairFields e F z t + τ • pathPairFields e F col t =
        pathPairFields e F (z + τ • col) t by simp]
    refine integral_congr_ae (ae_of_all _ fun q => ?_)
    show pairInner _ _ q = ⟪pathPairFields e F (z + τ • col) t q, smoothField e w t q⟫
    rw [pathPairFields_apply, real_inner_smul_left, ← real_inner_smul_right,
      ← pathPairFields_apply, Submodule.coe_inner, ← pairVec_toPair, ← pairVec_toPair,
      toPair_smoothField, inner_pairVec, hW]
    rfl
  have hW0 : W = 0 := eq_zero_of_row hW1 hWs.2.1 hWs.2.2.2
    (v := ((z + τ • col : smoothPaths M) : PairPath M))
    (fun t => by rw [← hrow t]; simp [← hDu]) hzero
  have hw0 : w = 0 := injective_pathPairFields (e := e) (F := F) (funext fun t =>
    toPair_injective (by simpa [hW] using congrFun hW0 t))
  exact hΛ0 (LinearMap.ext fun g => by simp [hΛw, hw0, Completion.coe_zero])

include hF ha hκ hp hm hK hKp hKm hcb in
/-- The case without damping. -/
theorem pathRightHandSides_sup_column_eq_top (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M)
    {G : ℝ → Form M → Form M} (hGd : HasChainRule e F G)
    (hGc : ∀ g ∈ gaugeGroup M, ∀ t X, IsConnection X →
      G t (gaugeTransform e g X) = fun i x => star (g x) * G t X i x * g x)
    {α β : Form M} {A : ℝ → Form M} (hA : IsPathSolution e F G α β A)
    (hD : IsMovingOperator e F K (pathLinearization e F G A))
    {K' : ℝ → End ℝ (PairFields e)}
    {B' : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
    (hK' : IsZeroOrderPath isConnection_trivial K' B')
    (hadj : ∀ t p q, ⟪B' t p, q⟫ = ⟪p, B (-t) q⟫) (hBp : ∀ p q, ⟪Bp p, q⟫ = ⟪p, Bp q⟫)
    (hBm : ∀ p q, ⟪Bm p, q⟫ = ⟪p, Bm q⟫)
    (honto : ∀ w ∈ sections e, ∃ τ : ℝ, ∃ u ∈ sections e, ∀ t,
      (pathLinearization e F G A u t + τ • (col : PairPath M) t).2 = (w t).2) :
    pathRightHandSides toCompletion (movingHessian e F) B ⊔ ℝ ∙ cb = ⊤ :=
  pathRightHandSides_damped_sup_column_eq_top hF ha hFl hFr hκ hp hm hK hKp hKm hcb hM hGd hGc hA
    (d := 0) (fun t => hasDerivAt_const t 0) continuous_const (fun _ _ => by simp)
    ⟨0, fun _ => by simp⟩ (by simpa [Prod.mk_zero_zero] using hD) hK' hadj hBp hBm honto

omit hFl hFr

include hFe

variable {e' : OrientedFrame o} {P' : PerturbationFamily e'} {η : ℝ → P.Element}
  {η' : ℝ → P'.Element} {G : ℝ → Form M → Form M}
  (hG : ∀ t B, IsConnection B → G t B = P.gradient (η t) B + matForm (cofactorField e' e)
    (P'.gradient (η' t) (matForm (e.transition e') B)))
  (hη : ∀ j, IsBddSmooth j η) (hη' : ∀ j, IsBddSmooth j η')
  (hηπ : ∀ t, a < |t| → η t = π) (hη0 : ∀ t, a < |t| → η' t = 0) {δ : ℝ}
  (hδ : IsShift P π δ) {α β : Form M}
  (hα : α ∈ criticalSet P π ∧ IsIrreducible e α) (hβ : β ∈ criticalSet P π ∧ IsIrreducible e β)
  {A : ℝ → Form M} (hA : IsPathSolution e F G α β A)
  (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M) (hπ : IsSmall P π) {f : Form M → ℝ}
  (hadd : ∀ A A' C (n : ℤ), IsPath A A' C →
    SpectralFlow.IsSpectralFlow (fun t => shiftedHessian P π δ (C t)) 0 1 n →
      (n : ℝ) + 8 * (perturbedChernSimons P π A - perturbedChernSimons P π A') = f A' - f A)

include hG hη hη' hηπ hη0 hδ hα hβ hA hM hπ hadd

/-- **The kernel with the parameter and the value**: where the 1-form row with the column is onto,
the value is at least minus one, the kernel with the parameter is zero exactly at value minus one
and one line exactly at value zero. -/
theorem parameterKernel_twoGradient_value {col : PairPath M} (hcol : col ∈ sections e)
    (honto : ∀ w ∈ sections e, ∃ τ : ℝ, ∃ u ∈ sections e, ∀ t,
      (pathLinearization e F G A u t + τ • col t).2 = (w t).2) :
    -1 ≤ pathValue P π f α β ∧
      ((∀ τ : ℝ, ∀ u ∈ sections e, (∀ t, pathLinearization e F G A u t + τ • col t = 0) →
            τ = 0 ∧ u = 0) ↔ pathValue P π f α β = -1) ∧
      ((∃ (τ₀ : ℝ) (v₀ : PairPath M), v₀ ∈ sections e ∧ (τ₀ ≠ 0 ∨ v₀ ≠ 0) ∧
          (∀ t, pathLinearization e F G A v₀ t + τ₀ • col t = 0) ∧
          ∀ τ, ∀ u ∈ sections e, (∀ t, pathLinearization e F G A u t + τ • col t = 0) →
              ∃ s : ℝ, τ = s * τ₀ ∧ u = s • v₀) ↔ pathValue P π f α β = 0) := by
  obtain ⟨K, B, C, κ, hκ, hB, hKm, hKp, hm, hp, hD, K', B', hK', hadj⟩ :=
    exists_twoGradientTerm_operator hG hF ha hFe hη hη' hηπ hη0 hA hα.1.1 hβ.1.1
  have hl : ∀ t, t ≤ -a → F t = F (-a) := fun t ht => by
    rw [hFe t (by rw [abs_of_nonpos (by linarith)]; linarith),
      hFe (-a) (by rw [abs_neg, abs_of_nonneg ha])]
  have hr : ∀ t, a ≤ t → F t = F a := fun t ht => by
    rw [hFe t (ht.trans (le_abs_self t)), hFe a (le_abs_self a)]
  have hgap : ∀ {c : Form M} (hc : IsConnection c), c ∈ criticalSet P π ∧ IsIrreducible e c →
      ∀ t, a ≤ |t| → ∃ μ, IsEndGap toCompletion (movingHessian e F t) (endTerm P π hc) μ :=
    fun hc h t ht => by
    obtain ⟨μ, -, hg⟩ := exists_isEndGap_hessian (P := P) (π := π) isConnection_trivial hc
      (by simpa using injective_hessianEnd_sub P π hc hδ h (c := 0) (left_mem_Icc.2 hδ.1.le))
      (endTerm_coe (P := P) (π := π) hc)
    exact ⟨μ, by rwa [movingHessian_eq_of_eq (hFe t ht)]⟩
  obtain ⟨μm, hgm⟩ := hgap hα.1.1 hα (-a) (by rw [abs_neg, abs_of_nonneg ha])
  obtain ⟨μp, hgp⟩ := hgap hβ.1.1 hβ a (le_abs_self a)
  have hsym : ∀ {c : Form M} (hc : IsConnection c) p q,
      ⟪endTerm P π hc p, q⟫ = ⟪p, endTerm P π hc q⟫ := fun hc p q => by
    rw [← ContinuousLinearMap.adjoint_inner_right, adjoint_endTerm hc]
  obtain ⟨cb, hcb⟩ := exists_boundedPath_fields hF hl hr
    (u := ⟨col, ⟨⟨hcol.1, hcol.2.1⟩, hcol.2.2.1⟩⟩) hcol
  have htop := pathRightHandSides_sup_column_eq_top hF ha hl hr hκ hgp hgm hB hKp hKm
    (col := ⟨col, ⟨⟨hcol.1, hcol.2.1⟩, hcol.2.2.1⟩⟩) hcb hM (hasChainRule_twoGradient hG F)
    (fun g hg t X hX => twoGradient_gaugeTransform hG hg t hX) hA hD hK' hadj (hsym hβ.1.1)
    (hsym hα.1.1) honto
  have := finiteDimensional_pathCokernel_of_rest hF ha hFe hδ hα hβ hm hp
  have := finiteDimensional_pathSolutions_of_rest hF ha hFe hδ hα hβ hm hp
  obtain ⟨hge, h₀, h₁⟩ := parameterLine_iff_pathIndex htop
    (ι := (toCompletion.compLeft ℝ) ∘ₗ pathPairFields e F)
    (fun u v h => injective_pathPairFields (funext fun t =>
      Completion.coe_injective _ (congrFun h t)))
    (Q := fun τ (u : smoothPaths M) => (u : PairPath M) ∈ sections e ∧
      ∀ t, pathLinearization e F G A u t + τ • col t = 0)
    (fun x τ hx => (exists_section_of_isWeakPath_column hF ha hl hr hκ hgp hgm hB hKp hKm hD hcb
      hcol hx).imp fun u h => ⟨h.1, funext h.2⟩)
    fun τ u h => (exists_isWeakPath_of_section hF ha hl hr hB hD hcb h.1 h.2).imp
      fun x hx => ⟨hx.1, funext hx.2⟩
  rw [← cast_pathIndex_eq_pathValue hF ha hFe hδ hα hβ hM hπ hadd hm hp, Int.cast_eq_zero, ← h₁,
    show ((pathIndex toCompletion (movingHessian e F) B : ℤ) : ℝ) = -1 ↔
      pathIndex toCompletion (movingHessian e F) B = -1 by norm_cast, ← h₀]
  refine ⟨by exact_mod_cast hge, ⟨fun h τ u hu => (h τ u hu.1 hu.2).imp_right Subtype.ext,
    fun h τ u hu hz => (h τ ⟨u, ⟨⟨hu.1, hu.2.1⟩, hu.2.2.1⟩⟩ ⟨hu, hz⟩).imp_right
      (congrArg Subtype.val)⟩, ?_⟩
  exact ⟨fun ⟨τ₀, v₀, hv, hne, hz, hl⟩ => ⟨τ₀, ⟨v₀, ⟨⟨hv.1, hv.2.1⟩, hv.2.2.1⟩⟩,
      hne.imp_right fun h h0 => h (congrArg Subtype.val h0), ⟨hv, hz⟩, fun τ u hu =>
        (hl τ u hu.1 hu.2).imp fun s hs => hs.imp_right Subtype.ext⟩,
    fun ⟨τ₀, v₀, hne, hQ, hl⟩ => ⟨τ₀, v₀, hQ.1, hne.imp_right fun h h0 => h (Subtype.ext h0),
      hQ.2, fun τ u hu hz => (hl τ ⟨u, ⟨⟨hu.1, hu.2.1⟩, hu.2.2.1⟩⟩ ⟨hu, hz⟩).imp fun s hs =>
        hs.imp_right (congrArg Subtype.val)⟩⟩

omit hG hη hη' hηπ hη0 hA in
/-- The case of one moving perturbation. -/
theorem parameterKernel_pathValue {ρ : ℝ → P.Element} (hρ : ContDiff ℝ ∞ ρ)
    (hρ0 : ∀ t, a ≤ |t| → ρ t = 0)
    (hA : IsPathSolution e F (fun t => P.gradient (π + ρ t)) α β A) {col : PairPath M}
    (hcol : col ∈ sections e)
    (honto : ∀ w ∈ sections e, ∃ τ : ℝ, ∃ u ∈ sections e, ∀ t,
      (pathLinearization e F (fun t => P.gradient (π + ρ t)) A u t + τ • col t).2 = (w t).2) :
    -1 ≤ pathValue P π f α β ∧
      ((∀ τ : ℝ, ∀ u ∈ sections e, (∀ t,
          pathLinearization e F (fun t => P.gradient (π + ρ t)) A u t + τ • col t = 0) →
            τ = 0 ∧ u = 0) ↔ pathValue P π f α β = -1) ∧
      ((∃ (τ₀ : ℝ) (v₀ : PairPath M), v₀ ∈ sections e ∧ (τ₀ ≠ 0 ∨ v₀ ≠ 0) ∧
          (∀ t, pathLinearization e F (fun t => P.gradient (π + ρ t)) A v₀ t + τ₀ • col t = 0) ∧
          ∀ τ, ∀ u ∈ sections e, (∀ t,
            pathLinearization e F (fun t => P.gradient (π + ρ t)) A u t + τ • col t = 0) →
              ∃ s : ℝ, τ = s * τ₀ ∧ u = s • v₀) ↔ pathValue P π f α β = 0) :=
  parameterKernel_twoGradient_value hF ha hFe (η := fun t => π + ρ t)
    (η' := fun _ => (0 : P.Element)) (fun t B _ => gradient_eq_twoGradient (π + ρ t) B)
    (isBddSmooth_add_of_support π hρ hρ0) (fun j => isBddSmooth_const 0 j)
    (fun t ht => by rw [hρ0 t ht.le, add_zero]) (fun _ _ => rfl) hδ hα hβ hA hM hπ hadd hcol honto

end FarTopology.InstantonClosed

end
