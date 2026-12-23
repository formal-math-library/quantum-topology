/-
Every class of right hand sides of a moving equation in an order is met by a section.
-/
import Canon.InstantonFloer.Closed.Proofs.Cylinder.MovingReading
import Canon.InstantonFloer.Closed.Proofs.Gluing.FrameOrderInverse
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.FramingFromIndex
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.MovingRangeDense

/-!
# Readings meet every class of right hand sides

The products of bumps in the time with fields are readings of sections, so every class of right
hand sides of a moving equation in order zero is met by a section, and, as bounded solutions gain
orders, every class in an order too.  So the bordered equation of a framing is solved by one
operator on all bounded paths in the order, and the index of the operator on sections is that of
the equation.

## Main results

* `FarTopology.InstantonClosed.Cylinder.sup_pathRightHandSides_movingReading`: the classes.
* `FarTopology.InstantonClosed.Cylinder.IsMovingOperator.exists_borderedSolution`: the operator.
* `FarTopology.InstantonClosed.Cylinder.IsMovingOperator.index_orientation`: the index.
-/

open Set Module Filter Topology UniformSpace InstantonFloer.Closed
open SingularInstanton (Border)
open scoped Manifold ContDiff RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed.Cylinder

/-- A smooth path of compact support is bounded smooth. -/
theorem isBddSmooth_of_compactSupport {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] (j : ℕ) :
    ∀ {f : ℝ → X}, ContDiff ℝ ∞ f → HasCompactSupport f → IsBddSmooth j f := by
  induction j with
  | zero => exact fun hf hs => ⟨hf.continuous, hf.continuous.bounded_above_of_compact_support hs⟩
  | succ j ih =>
    exact fun hf hs => ⟨hf.continuous.bounded_above_of_compact_support hs, _,
      fun t => ((hf.differentiable (by simp)) t).hasDerivAt,
      ih (contDiff_infty_iff_deriv.1 hf).2 hs.deriv⟩

/-- The right hand sides of a Fredholm equation are closed of finite codimension. -/
theorem isClosed_pathRightHandSides_of_isFredholm {S H : Type*} [AddCommGroup S] [Module ℝ S]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {i : S →ₗ[ℝ] H}
    {A : ℝ → S →ₗ[ℝ] H} {B : ℝ →ᵇ (H →L[ℝ] H)}
    (h : ContinuousLinearMap.IsFredholm (graphMap i A B)) :
    IsClosed (pathRightHandSides i A B : Set (ℝ →ᵇ H)) ∧
      FiniteDimensional ℝ ((ℝ →ᵇ H) ⧸ pathRightHandSides i A B) := by
  have := h.finite_coker
  exact ⟨range_graphMap (i := i) (A := A) (B := B) ▸ h.isClosed_range,
    Module.Finite.equiv (Submodule.quotEquivOfEq _ _ range_graphMap)⟩

/-- If the images under `L` of a space and of the values of a map fill everything and `L` reads
the map and the space, then these fill everything before `L`. -/
theorem sup_eq_top_of_comap_le {U E E' : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup E]
    [Module ℝ E] [AddCommGroup E'] [Module ℝ E'] {L : E →ₗ[ℝ] E'} {Φ : U →ₗ[ℝ] E}
    {Φ' : U →ₗ[ℝ] E'} {R : Submodule ℝ E} {R' : Submodule ℝ E'} (hΦ : ∀ u, L (Φ u) = Φ' u)
    (hR : R'.comap L ≤ R) (h : LinearMap.range Φ' ⊔ R' = ⊤) : LinearMap.range Φ ⊔ R = ⊤ := by
  refine eq_top_iff.2 fun g _ => ?_
  obtain ⟨_, ⟨u, rfl⟩, r, hr, hur⟩ := Submodule.mem_sup.1 (h ▸ Submodule.mem_top (x := L g))
  refine Submodule.mem_sup.2 ⟨_, ⟨u, rfl⟩, g - Φ u, hR ?_, add_sub_cancel _ _⟩
  rwa [Submodule.mem_comap, map_sub, hΦ, ← hur, add_sub_cancel_left]

/-- The bordered equation of a framing of a map `D` read by a model `Φ` is solved by one operator
on all bounded paths if the values of `Φ` meet every class of right hand sides. -/
theorem exists_borderedSolution_of_sup {S H U : Type*} [AddCommGroup S] [Module ℝ S]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [AddCommGroup U] [Module ℝ U]
    {i : S →ₗ[ℝ] H} {A : ℝ → S →ₗ[ℝ] H} {B : ℝ →ᵇ (H →L[ℝ] H)} {U₀ : Submodule ℝ U}
    {Q₀ : Set (U → ℝ)} {D : U → U} {Φ : U₀ →ₗ[ℝ] ℝ →ᵇ H}
    (hiff : ∀ u f : U₀, D u = f ↔ IsWeakPath i A B (Φ f) (Φ u))
    (hsolve : ∀ (f : U₀) (w : ℝ →ᵇ H), IsWeakPath i A B (Φ f) w → ∃ u, Φ u = w)
    (hA : ∀ φ, Continuous fun t => A t φ)
    (hfin : FiniteDimensional ℝ ((ℝ →ᵇ H) ⧸ pathRightHandSides i A B))
    (hsup : LinearMap.range Φ ⊔ pathRightHandSides i A B = ⊤)
    {g : Border U U} (hg : g.IsFraming D U₀ U₀ Q₀) {Q : (ℝ →ᵇ H) →L[ℝ] (Fin g.n → ℝ)}
    (hQ : ∀ u : U₀, g.Q u = Q (Φ u)) {Ψ : (Fin g.m → ℝ) →L[ℝ] ℝ →ᵇ H}
    (hΨ : ∀ p, Ψ p = Φ (∑ j, p j • (⟨g.ψ j, hg.1 j⟩ : U₀))) :
    ∃ G : (ℝ →ᵇ H) × (Fin g.n → ℝ) →L[ℝ] (ℝ →ᵇ H) × (Fin g.m → ℝ),
      ∀ (f v : ℝ →ᵇ H) p y, IsWeakPath i A B ⇑(f - Ψ p) v →
        Q v + LinearMap.toContinuousLinearMap g.M.mulVecLin p = y → (v, p) = G (f, y) := by
  obtain ⟨hψ, -, -, -, hsol⟩ := id hg
  set N := LinearMap.toContinuousLinearMap g.M.mulVecLin
  have hbord : ∀ (f u : U₀) p y, Border.extend D g.ψ g.Q g.M ((u : U), p) = ((f : U), y) ↔
      IsWeakPath i A B ⇑(Φ f - Ψ p) (Φ u) ∧ Q (Φ u) + N p = y := fun f u p y => by
    rw [hΨ, ← map_sub, ← hiff, ← hQ, Border.extend, Prod.mk.injEq, Submodule.coe_sub,
      Submodule.coe_sum, eq_sub_iff_add_eq]
    rfl
  have hzero : IsWeakPath i A B ⇑(0 : ℝ →ᵇ H) ⇑(0 : ℝ →ᵇ H) :=
    fun φ t => by simpa using hasDerivAt_const t (0 : ℝ)
  obtain ⟨R, hR⟩ := exists_solutionOperator (Ψ := Ψ) (Q := Q) (M := N)
    (T₀ := (⊤ : Submodule ℝ (ℝ →ᵇ H))) hA hfin
    (fun x p hx hy => by
      have hn : -Ψ p = Φ (-∑ j, p j • (⟨g.ψ j, hψ j⟩ : U₀)) := by rw [map_neg, hΨ]
      rw [hn] at hx
      obtain ⟨u, rfl⟩ := hsolve _ _ hx
      have h0 := (hbord 0 u p 0).2 ⟨by rwa [map_zero, zero_sub, hn], hy⟩
      have h1 := (hbord 0 0 0 0).2 ⟨by simpa using hzero, by simp⟩
      obtain ⟨he, hp'⟩ := Prod.ext_iff.1 ((hsol _ (SetLike.coe_mem 0) 0).unique
        ⟨u.2, h0⟩ ⟨SetLike.coe_mem 0, h1⟩)
      exact ⟨by rw [show u = 0 from Subtype.ext he, map_zero], hp'⟩)
    (fun f _ y => by
      obtain ⟨_, ⟨h, rfl⟩, r, hr, rfl⟩ :=
        Submodule.mem_sup.1 (hsup ▸ Submodule.mem_top (x := f))
      obtain ⟨v, hv⟩ := mem_pathRightHandSides.1 hr
      obtain ⟨⟨u, p⟩, ⟨hu, hx⟩, -⟩ := hsol h h.2 (y - Q v)
      obtain ⟨hw, hy⟩ := (hbord h ⟨u, hu⟩ p _).1 hx
      refine ⟨Φ ⟨u, hu⟩ + v, Submodule.mem_top, p, ?_, ?_⟩
      · rw [add_sub_right_comm]
        simpa only [BoundedContinuousFunction.coe_add] using hw.add hv
      · rw [map_add, add_right_comm, hy, sub_add_cancel])
  have hT : ∀ x, x ∈ (⊤ : Submodule ℝ (ℝ →ᵇ H)).topologicalClosure := fun x =>
    Submodule.le_topologicalClosure _ Submodule.mem_top
  refine ⟨((⊤ : Submodule ℝ (ℝ →ᵇ H)).topologicalClosure.subtypeL.prodMap
      (ContinuousLinearMap.id ℝ _)) ∘L R ∘L
    ((ContinuousLinearMap.id ℝ _).codRestrict _ hT).prodMap (ContinuousLinearMap.id ℝ _),
    fun f v p y hv hy => ?_⟩
  exact congrArg (fun x : (⊤ : Submodule ℝ (ℝ →ᵇ H)).topologicalClosure × (Fin g.m → ℝ) =>
    ((x.1 : ℝ →ᵇ H), x.2)) ((hR (⟨f, hT f⟩, y) (⟨v, hT v⟩, p)).1 ⟨hv, hy⟩)

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  {F : ℝ → OrientedFrame o} (hF : ∀ a b, IsSmoothFamily fun t x => e.transition (F t) x a b)
  {a : ℝ} (hFl : ∀ t, t ≤ -a → F t = F (-a)) (hFr : ∀ t, a ≤ t → F t = F a) {γ : ℝ} (hγ : 0 < γ)

/-- **Bumps are readings**: a bump in the time times a field is the reading of a section in order
zero. -/
theorem exists_movingReading_eq_bump {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hsupp : HasCompactSupport χ)
    (v : PairFields e) : ∃ u : orientationSubmodule e, ∀ t,
      movingReading hF hFl hFr hγ 0 u t = χ t • (v : Completion (PairFields e)) := by
  set hT := solvableOperator_extendedHessianEnd (e := e) (isConnection_trivial (M := M))
  have hexists : ∀ c d : ℝ, ∃ u : smoothPaths M, (∀ t, pathPairFields e F u t =
      (Real.exp (-weightExponent γ 0 t) * χ t) • v) ∧
      IsBddPairPath e fun t => Real.exp (weightExponent c d t) • (u : PairPath M) t := fun c d => by
    have hp : IsBddFieldPath hT fun t => Real.exp (weightExponent c d t) •
        (Real.exp (-weightExponent γ 0 t) * χ t) • v := fun n j => by
      simp only [map_smul, smul_smul]
      exact (isBddSmooth_of_compactSupport j ((contDiff_weightExponent c d).exp.mul
        ((contDiff_weightExponent γ 0).neg.exp.mul hχ)) hsupp.mul_left.mul_left).bilinear
        (isBddSmooth_const (hT.embed n v) j) (ContinuousLinearMap.lsmul ℝ ℝ)
    obtain ⟨u, hu, hb⟩ := exists_pathPairFields_eq hF hFl hFr hp
    exact ⟨u, congrFun hu, hb⟩
  obtain ⟨u, hu, -⟩ := hexists γ 0
  have hmem : (u : PairPath M) ∈ orientationSubmodule e := by
    rw [← SetLike.mem_coe, coe_orientationSubmodule, mem_orientationSections_iff]
    refine ⟨1, one_pos, fun η _ => ?_⟩
    obtain ⟨u', hu', hb⟩ := hexists η 1
    rwa [show u = u' from injective_pathPairFields (funext fun t => (hu t).trans (hu' t).symm)]
  refine ⟨⟨u, hmem⟩, fun t => ?_⟩
  rw [movingReading_apply]
  simp only [hu, map_smul, smul_smul, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
    one_mul, SpectralFlow.SolvableOperator.embed_zero]

variable {B B' : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))} {n : ℕ}
  (hB' : ∀ t x, ((solvableOperator_extendedHessianEnd (e := e)
      isConnection_trivial).inclusion ^ n) (B' t x) =
    (B t - deriv (weightExponent γ 0) t • ContinuousLinearMap.id ℝ (Completion (PairFields e)))
      (((solvableOperator_extendedHessianEnd (e := e) isConnection_trivial).inclusion ^ n) x))
  {Bp Bm : Completion (PairFields e) →L[ℝ] Completion (PairFields e)} {μ κ C : ℝ} (hκ : 0 < κ)
  (hKp : ∀ t, 0 ≤ t → ‖B t - Bp‖ ≤ C * Real.exp (-κ * t))
  (hKm : ∀ t, t ≤ 0 → ‖B t - Bm‖ ≤ C * Real.exp (κ * t))
  (hp : IsEndGap toCompletion (movingHessian e F a) Bp μ)
  (hm : IsEndGap toCompletion (movingHessian e F (-a))
    (Bm - γ • ContinuousLinearMap.id ℝ (Completion (PairFields e))) γ)
  {Bw : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
  (hBw : ∀ t, Bw t =
    B t - deriv (weightExponent γ 0) t • ContinuousLinearMap.id ℝ (Completion (PairFields e)))

/-- The inclusions carry the reading to that in order zero. -/
theorem mulOp_inclusion_movingReading (n : ℕ) (f : orientationSubmodule e) :
    mulOp (BoundedContinuousFunction.const ℝ ((solvableOperator_extendedHessianEnd (e := e)
      isConnection_trivial).inclusion ^ n)) (movingReading hF hFl hFr hγ n f) =
      movingReading hF hFl hFr hγ 0 f :=
  BoundedContinuousFunction.ext fun t => by
    simp only [mulOp_apply, BoundedContinuousFunction.const_apply]
    rw [inclusion_pow_movingReading, movingReading_apply,
      SpectralFlow.SolvableOperator.embed_zero]

include hκ hKp hKm hBw in
omit [T2Space M] [ConnectedSpace M] in
/-- The limits of the weighted term. -/
theorem tendsto_weightedTerm : Tendsto Bw atTop (𝓝 Bp) ∧
    Tendsto Bw atBot (𝓝 (Bm - γ • ContinuousLinearMap.id ℝ (Completion (PairFields e)))) := by
  rw [show ⇑Bw = _ from funext hBw]
  have hlate := (tendsto_atTop_of_norm_sub_le hκ hKp).sub
    ((tendsto_deriv_weightExponent_atTop γ 0).smul_const
      (ContinuousLinearMap.id ℝ (Completion (PairFields e))))
  rw [zero_smul, sub_zero] at hlate
  exact ⟨hlate, (tendsto_atBot_of_norm_sub_le hκ hKm).sub
      ((tendsto_deriv_weightExponent_atBot γ 0).smul_const
        (ContinuousLinearMap.id ℝ (Completion (PairFields e))))⟩

include hκ hKp hKm hp hm hBw in
/-- In order zero the readings meet every class of right hand sides of the weighted equation. -/
theorem sup_pathRightHandSides_movingReading_zero (ha : 0 ≤ a) :
    LinearMap.range (movingReading hF hFl hFr hγ 0) ⊔
      pathRightHandSides toCompletion (movingHessian e F) Bw = ⊤ := by
  obtain ⟨Gp, hGp⟩ := hp.exists_end 0 (by simpa using hp.pos)
  obtain ⟨Gm, hGm⟩ := hm.exists_end 0 (by simpa using hγ)
  rw [zero_smul, add_zero] at hGp hGm
  obtain ⟨hlp, hlm⟩ := tendsto_weightedTerm hκ hKp hKm hBw
  have hFred := isFredholm_graphMap_comp (inner_movingHessian F)
    (eventually_norm_movingHessian_sub_le F hF) (exists_eigenBasis_movingHessian F) hGp hGm
    hlp hlm (θ := fun t => max (-a) (min a t)) (a := a) (by fun_prop)
    (fun t ht => max_eq_left ((min_le_right _ _).trans ht))
    fun t ht => by rw [min_eq_left ht]; exact max_eq_right (by linarith)
  obtain ⟨hcl, hfin⟩ := isClosed_pathRightHandSides_of_isFredholm hFred
  have hclamp : (fun t => movingHessian e F (max (-a) (min a t))) = movingHessian e F :=
    funext fun t => by
      rcases le_total a t with h | h
      · rw [min_eq_left h, max_eq_right (by linarith), movingHessian, movingHessian, hFr t h]
      rcases le_total t (-a) with h' | h'
      · rw [max_eq_left ((min_le_right _ _).trans h'), movingHessian, movingHessian, hFl t h']
      · rw [min_eq_right h, max_eq_right h']
  rw [hclamp] at hcl hfin
  exact sup_pathRightHandSides_eq_top hGp hGm
    (fun t (ht : a ≤ t) => show movingHessian e F t = movingHessian e F a by
      rw [movingHessian, movingHessian, hFr t ht])
    (fun t (ht : t ≤ -a) => show movingHessian e F t = movingHessian e F (-a) by
      rw [movingHessian, movingHessian, hFl t ht])
    hlp hlm hcl (Completion.denseRange_coe (α := PairFields e))
    (LinearMap.range (movingReading hF hFl hFr hγ 0)) (by
      rintro χ hχ hsupp _ ⟨v, rfl⟩
      obtain ⟨u, hu⟩ := exists_movingReading_eq_bump hF hFl hFr hγ hχ hsupp v
      exact ⟨_, ⟨u, rfl⟩, hu⟩)

include hB' hκ hKp hKm hp hm hBw in
/-- **Readings meet every class** of right hand sides of the weighted equation in an order. -/
theorem sup_pathRightHandSides_movingReading (ha : 0 ≤ a) :
    LinearMap.range (movingReading hF hFl hFr hγ n) ⊔
      pathRightHandSides toCompletion (movingOrderHessian e F n) B' = ⊤ := by
  have hB'' : ∀ t x, ((solvableOperator_extendedHessianEnd (e := e)
      isConnection_trivial).inclusion ^ n) (B' t x) = Bw t (((solvableOperator_extendedHessianEnd
        (e := e) isConnection_trivial).inclusion ^ n) x) := fun t x => by rw [hB', hBw]
  have hsup := sup_pathRightHandSides_movingReading_zero hF hFl hFr hγ hκ hKp hKm hp hm hBw ha
  refine sup_eq_top_of_comap_le
    (L := (mulOp (BoundedContinuousFunction.const ℝ ((solvableOperator_extendedHessianEnd (e := e)
      isConnection_trivial).inclusion ^ n))).toLinearMap)
    (R' := pathRightHandSides toCompletion (movingHessian e F) Bw)
    (mulOp_inclusion_movingReading hF hFl hFr hγ n) (fun w hw => ?_) hsup
  obtain ⟨v, hv⟩ := mem_pathRightHandSides.1 (Submodule.mem_comap.1 hw)
  obtain ⟨v', hv'⟩ := exists_lift_of_constant_ends F hF ha
    (fun t => by
      rcases le_total t (-a) with h | h
      · rw [max_eq_left ((min_le_right _ _).trans h), hFl t h]
      rcases le_total a t with h' | h'
      · rw [min_eq_left h', max_eq_right (by linarith), hFr t h']
      · rw [min_eq_right h', max_eq_right h])
    hB'' (f' := w) hv
  refine mem_pathRightHandSides.2 ⟨v', (isWeakPath_orderOperator_iff _ hB'').2 ?_⟩
  rw [show (fun t => toCompletion ∘ₗ (-(frameHessian e (F t)))) = movingHessian e F from
    funext fun t => by rw [movingHessian, LinearMap.comp_neg]]
  simp only [hv']
  exact hv

variable {K : ℝ → End ℝ (PairFields e)} {D : PairPath M → PairPath M}
  (hD : IsMovingOperator e F K D) (hK : IsZeroOrderPath isConnection_trivial K B)

include hB' hκ hKp hKm hp hm hBw hD hK in
/-- **The bordered equation of a framing** is solved in the order by one operator on all bounded
paths, whose values are the only solutions. -/
theorem IsMovingOperator.exists_borderedSolution (ha : 0 ≤ a)
    {g : Border (PairPath M) (PairPath M)}
    (hg : g.IsFraming D (orientationSubmodule e) (orientationSubmodule e) (evalForms M))
    {Q : (ℝ →ᵇ Completion (PairFields e)) →L[ℝ] (Fin g.n → ℝ)}
    (hQ : ∀ u : orientationSubmodule e, g.Q u = Q (movingReading hF hFl hFr hγ n u))
    {Ψ : (Fin g.m → ℝ) →L[ℝ] ℝ →ᵇ Completion (PairFields e)}
    (hΨ : ∀ p, Ψ p = movingReading hF hFl hFr hγ n
      (∑ j, p j • (⟨g.ψ j, hg.1 j⟩ : orientationSubmodule e))) :
    ∃ G : (ℝ →ᵇ Completion (PairFields e)) × (Fin g.n → ℝ) →L[ℝ]
        (ℝ →ᵇ Completion (PairFields e)) × (Fin g.m → ℝ),
      ∀ (f v : ℝ →ᵇ Completion (PairFields e)) p y,
        IsWeakPath toCompletion (movingOrderHessian e F n) B' ⇑(f - Ψ p) v →
        Q v + LinearMap.toContinuousLinearMap g.M.mulVecLin p = y → (v, p) = G (f, y) := by
  refine exists_borderedSolution_of_sup
    (hD.movingReading_eq_iff hF hFl hFr hγ hB' hK hκ hKp hKm hp hm) (fun f w h => ?_)
    (continuous_movingOrderHessian e F hF n)
    (finiteDimensional_pathRightHandSides_order hF hFl hFr hγ hB' hκ hKp hKm hp hm ha hBw)
    (sup_pathRightHandSides_movingReading hF hFl hFr hγ hB' hκ hKp hKm hp hm hBw ha) hg hQ hΨ
  exact (hD.exists_movingReading_eq hF hFl hFr hγ hB' hK hκ hKp hKm hp hm f w h).imp fun _ h => h.2

include hF hFl hFr hγ hκ hKp hKm hp hm hBw hD hK in
/-- **The index on sections** is that of the weighted equation. -/
theorem IsMovingOperator.index_orientation (ha : 0 ≤ a)
    (hlin : IsLinearMap ℝ fun u : orientationSubmodule e => D u)
    (hmaps : ∀ u ∈ orientationSubmodule e, D u ∈ orientationSubmodule e) :
    (restrictMap hlin hmaps).index = pathIndex toCompletion (movingHessian e F) Bw := by
  have hB₀ : ∀ t x, ((solvableOperator_extendedHessianEnd (e := e)
      isConnection_trivial).inclusion ^ 0) (Bw t x) =
    (B t - deriv (weightExponent γ 0) t • ContinuousLinearMap.id ℝ (Completion (PairFields e)))
      (((solvableOperator_extendedHessianEnd (e := e) isConnection_trivial).inclusion ^ 0) x) :=
    fun t x => by simp only [pow_zero, one_apply_eq_self, hBw]
  have hiff := hD.movingReading_eq_iff hF hFl hFr hγ hB₀ hK hκ hKp hKm hp hm
  have hsol := hD.exists_movingReading_eq hF hFl hFr hγ hB₀ hK hκ hKp hKm hp hm
  have hsup := sup_pathRightHandSides_movingReading hF hFl hFr hγ hB₀ hκ hKp hKm hp hm hBw ha
  simp only [movingOrderHessian_zero] at hiff hsol hsup
  exact index_eq_pathIndex (restrictMap hlin hmaps) (injective_movingReading hF hFl hFr hγ 0)
    (fun u => (hiff u _).1 rfl)
    (fun f x h => let ⟨u, hu, hx⟩ := hsol f x h; ⟨u, hx, Subtype.ext hu⟩) hsup

end FarTopology.InstantonClosed.Cylinder

end
