/-
The moving model decides regularity and its targets fill it modulo the free rows.
-/
import Canon.InstantonFloer.Closed.Proofs.Generic.MovingVelocityReduction
import Canon.InstantonFloer.Closed.Proofs.Generic.MovingVelocityRegular
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Generic.QuotientModel

/-!
# The moving model modulo free rows

The rows of paths without forms are free.  If the derivative of the model in some parameters and
in the unknown gives everything modulo the free rows, the linearised equation in the forms with
the directions of these parameters is onto the decaying sections.  Conversely the derivative gives
everything modulo the free rows where its range in the unknown has finite codimension and no
closed proper subspace has that range, the parameters and the free rows.

## Main definitions

* `FarTopology.InstantonClosed.freeRows e`: the rows of paths without forms.

## Main results

* `FarTopology.InstantonClosed.MovingVelocityModel.forall_solvable_of_sub_mem_freeRows`: onto.
* `FarTopology.InstantonClosed.forall_sub_mem_of_closed_fill`: the fill.
* `FarTopology.InstantonClosed.MovingVelocityModel.hasRegularityModel_of_moving`: the model.
-/

open Set Module Filter Topology MeasureTheory UniformSpace InstantonFloer.Closed
open SpectralFlow (SolvableOperator)
open scoped Manifold ContDiff Quaternion RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

open Cylinder

/-- **The fill**: where the range in the unknown is closed of finite codimension, the derivative
in the parameters of `Q` and in the unknown gives everything modulo the free values `Φ`, if every
closed subspace with the range, the parameters and the free values is everything. -/
theorem forall_sub_mem_of_closed_fill {X Z L : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup L] [NormedSpace ℝ L]
    [CompleteSpace L] {D : X × Z →L[ℝ] L}
    (hcl : IsClosed ((D.comp (ContinuousLinearMap.inr ℝ X Z)).range : Set L))
    [FiniteDimensional ℝ (L ⧸ (D.comp (ContinuousLinearMap.inr ℝ X Z)).range)]
    {Q : Submodule ℝ X} {Φ : Submodule ℝ L}
    (hfill : ∀ W : Submodule ℝ L, IsClosed (W : Set L) →
      (∀ dq ∈ Q, ∀ d, D (dq, d) ∈ W) → Φ ≤ W → W = ⊤) (l : L) :
    ∃ dq ∈ Q, ∃ d, l - D (dq, d) ∈ Φ := by
  set T := D.comp (ContinuousLinearMap.inr ℝ X Z)
  set A := D.comp (ContinuousLinearMap.inl ℝ X Z)
  set W := (T.range ⊔ Q.map (A : X →ₗ[ℝ] L)) ⊔ Φ
  have hD : ∀ dq d, D (dq, d) = T d + A dq := fun dq d => by simp [T, A, ← map_add]
  have hW : W = ⊤ := hfill W
    (Submodule.isClosed_mono_of_finiteDimensional_quotient hcl (le_sup_left.trans le_sup_left))
    (fun dq hdq d => by
      rw [hD]
      exact Submodule.mem_sup_left (Submodule.add_mem_sup ⟨d, rfl⟩ ⟨dq, hdq, rfl⟩))
    le_sup_right
  obtain ⟨x, hx, f, hf, hl⟩ := Submodule.mem_sup.1 (hW.symm ▸ Submodule.mem_top : l ∈ W)
  obtain ⟨_, ⟨d, rfl⟩, _, ⟨dq, hdq, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hx
  refine ⟨dq, hdq, d, ?_⟩
  rw [hD, ← hl]
  simpa using hf

/-- The values of a derivative modulo a subspace, read as a supremum. -/
theorem sup_eq_top_of_sub_mem {X Z L : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup L] [NormedSpace ℝ L]
    {D : X × Z →L[ℝ] L} {Q : Submodule ℝ X} {Φ : Submodule ℝ L}
    (h : ∀ l, ∃ dq ∈ Q, ∃ d, l - D (dq, d) ∈ Φ) :
    ((D.comp (ContinuousLinearMap.inr ℝ X Z)).range ⊔
      Q.map (D.comp (ContinuousLinearMap.inl ℝ X Z) : X →ₗ[ℝ] L)) ⊔ Φ = ⊤ := by
  refine Submodule.eq_top_iff'.2 fun l => ?_
  obtain ⟨dq, hdq, d, hl⟩ := h l
  refine Submodule.mem_sup.2 ⟨_, Submodule.add_mem_sup ⟨d, rfl⟩ ⟨dq, hdq, rfl⟩, _, hl, ?_⟩
  simp [← map_add]

/-- A supremum with the range in the unknown alone, read as values modulo the subspace. -/
theorem sub_mem_of_sup_eq_top {X Z L : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup L] [NormedSpace ℝ L]
    {D : X × Z →L[ℝ] L} {Φ : Submodule ℝ L}
    (h : (D.comp (ContinuousLinearMap.inr ℝ X Z)).range ⊔ Φ = ⊤) (l : L) :
    ∃ dq ∈ (⊥ : Submodule ℝ X), ∃ d, l - D (dq, d) ∈ Φ := by
  obtain ⟨_, ⟨d, rfl⟩, f, hf, rfl⟩ :=
    Submodule.mem_sup.1 (h.symm ▸ Submodule.mem_top : l ∈ _ ⊔ Φ)
  exact ⟨0, Submodule.zero_mem _, d, by simpa using hf⟩

/-- **A model from fills**: a smooth equation, Fredholm in the unknown, filled with the directions
and the free values, filled without directions if regular, and which sees the nearby solutions and
their regularity. -/
theorem hasRegularityModel_of_fill {X S Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {Z L : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z] [NormedAddCommGroup L]
    [NormedSpace ℝ L] [CompleteSpace L] [TopologicalSpace Y] {piece : X → Set S}
    {Reg : X → S → Prop} {cls : S → Y} {dirs : Set X} {p : X} {u : S} (Φ : Submodule ℝ L)
    {f : X × Z → L} {w : Z} (hf : ContDiff ℝ ∞ f) (h0 : f (p, w) = 0)
    [FiniteDimensional ℝ ((fderiv ℝ f (p, w)).comp (ContinuousLinearMap.inr ℝ X Z)).ker]
    (hcl : IsClosed (((fderiv ℝ f (p, w)).comp (ContinuousLinearMap.inr ℝ X Z)).range : Set L))
    [FiniteDimensional ℝ (L ⧸ ((fderiv ℝ f (p, w)).comp (ContinuousLinearMap.inr ℝ X Z)).range)]
    (hfill : ∀ W : Submodule ℝ L, IsClosed (W : Set L) →
      (∀ dq ∈ Submodule.span ℝ dirs, ∀ d, fderiv ℝ f (p, w) (dq, d) ∈ W) → Φ ≤ W → W = ⊤)
    (hfillReg : Reg p u → ∀ W : Submodule ℝ L, IsClosed (W : Set L) →
      (∀ dq ∈ (⊥ : Submodule ℝ X), ∀ d, fderiv ℝ f (p, w) (dq, d) ∈ W) → Φ ≤ W → W = ⊤)
    (hsec : ∀ O ∈ 𝓝 (p, w), ∃ N ∈ 𝓝 (cls u), ∀ᶠ q in 𝓝 p, ∀ v ∈ piece q, cls v ∈ N →
      ∃ w', (q, w') ∈ O ∧ f (q, w') = 0 ∧
        ((∀ l, ∃ dq ∈ (⊥ : Submodule ℝ X), ∃ d, l - fderiv ℝ f (q, w') (dq, d) ∈ Φ) → Reg q v)) :
    HasRegularityModel piece Reg cls dirs p u := by
  refine hasRegularityModel_of_free Φ isOpen_univ (mem_univ _) hf.contDiffOn h0 hcl ?_
    (fun hu => ?_) fun O hO => ?_
  · exact sup_eq_top_of_sub_mem (forall_sub_mem_of_closed_fill hcl hfill)
  · have := sup_eq_top_of_sub_mem (forall_sub_mem_of_closed_fill hcl (hfillReg hu))
    rwa [Submodule.map_bot, sup_bot_eq] at this
  · refine (hsec O hO).imp fun N hN => ⟨hN.1, hN.2.mono fun q hq v hv hvN => ?_⟩
    obtain ⟨w', hwO, hw0, himp⟩ := hq v hv hvN
    exact ⟨w', hwO, hw0, fun h => himp (sub_mem_of_sup_eq_top h)⟩

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}

variable (e) in
/-- The rows of paths without forms, with no row of the early end: regularity does not see
them. -/
def freeRows : Submodule ℝ (FieldPaths e × Completion (PairFields e)) where
  carrier := {l | (∀ t, orderForms e (le_refl 2) (l.1 t) = 0) ∧ l.2 = 0}
  add_mem' h h' := ⟨fun t => by simp [h.1 t, h'.1 t], by simp [h.2, h'.2]⟩
  zero_mem' := ⟨fun t => by simp, rfl⟩
  smul_mem' c l h := ⟨fun t => by simp [h.1 t], by simp [h.2]⟩

variable [ConnectedSpace M] {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {F : ℝ → OrientedFrame o} {hF : ∀ a b, IsSmoothFamily fun t x => e.transition (F t) x a b}
  {G : X → ℝ → Form M → Form M} {hG : ∀ q t b, IsConnection b → IsConnection (G q t b)}
  {α : Form M} {hα : IsConnection α} {r R : ℝ}

namespace MovingVelocityModel

omit [ConnectedSpace M] in
/-- What is a value modulo the free rows has its forms, and no forms in the row of the early
end. -/
theorem orderForms_of_sub_mem_freeRows {f : FieldPaths e}
    {v : FieldPaths e × Completion (PairFields e)}
    (h : (f, (0 : Completion (PairFields e))) - v ∈ freeRows e) :
    (∀ t, orderForms e (le_refl 2) (v.1 t) = orderForms e (le_refl 2) (f t)) ∧
      orderForms e (le_refl 2) v.2 = 0 := by
  refine ⟨fun t => (sub_eq_zero.1 ?_).symm, ?_⟩
  · rw [← map_sub]
    exact h.1 t
  · rw [show v.2 = 0 by simpa using h.2, map_zero]

omit [ConnectedSpace M] in
/-- **The model**: at a zero where the derivative in the unknown is Fredholm, is filled with the
directions and the free rows, and is filled without directions if regular, and which sees the
nearby solutions and their regularity, the map is a regularity model. -/
theorem hasRegularityModel_of_moving {S Y : Type*} [TopologicalSpace Y] {piece : X → Set S}
    {Reg : X → S → Prop} {cls : S → Y} {dirs : Set X} {p : X} {u : S}
    (m : MovingVelocityModel e F hF G hG hα r R)
    {w : Completion (PairFields e) × velocityPairs e F m.primitive} (h0 : m.map (p, w) = 0)
    [FiniteDimensional ℝ ((fderiv ℝ m.map (p, w)).comp (ContinuousLinearMap.inr ℝ X
      (Completion (PairFields e) × velocityPairs e F m.primitive))).ker]
    (hcl : IsClosed (((fderiv ℝ m.map (p, w)).comp (ContinuousLinearMap.inr ℝ X
      (Completion (PairFields e) × velocityPairs e F m.primitive))).range :
        Set (FieldPaths e × Completion (PairFields e))))
    [FiniteDimensional ℝ ((FieldPaths e × Completion (PairFields e)) ⧸
      ((fderiv ℝ m.map (p, w)).comp (ContinuousLinearMap.inr ℝ X
        (Completion (PairFields e) × velocityPairs e F m.primitive))).range)]
    (hfill : ∀ W : Submodule ℝ (FieldPaths e × Completion (PairFields e)),
      IsClosed (W : Set (FieldPaths e × Completion (PairFields e))) →
        (∀ dq ∈ Submodule.span ℝ dirs, ∀ d, fderiv ℝ m.map (p, w) (dq, d) ∈ W) →
        freeRows e ≤ W → W = ⊤)
    (hfillReg : Reg p u → ∀ W : Submodule ℝ (FieldPaths e × Completion (PairFields e)),
      IsClosed (W : Set (FieldPaths e × Completion (PairFields e))) →
        (∀ dq ∈ (⊥ : Submodule ℝ X), ∀ d, fderiv ℝ m.map (p, w) (dq, d) ∈ W) →
        freeRows e ≤ W → W = ⊤)
    (hsec : ∀ O ∈ 𝓝 (p, w), ∃ N ∈ 𝓝 (cls u), ∀ᶠ q in 𝓝 p, ∀ v ∈ piece q, cls v ∈ N →
      ∃ w', (q, w') ∈ O ∧ m.map (q, w') = 0 ∧
        ((∀ l, ∃ dq ∈ (⊥ : Submodule ℝ X), ∃ d,
          l - fderiv ℝ m.map (q, w') (dq, d) ∈ freeRows e) → Reg q v)) :
    HasRegularityModel piece Reg cls dirs p u := by
  have : CompleteSpace (velocityPairs e F m.primitive) := completeSpace_velocityPairs hF _
  exact hasRegularityModel_of_fill (freeRows e) m.contDiff_map h0 hcl hfill hfillReg hsec

variable {m : MovingVelocityModel e F hF G hG hα r R} {q : X} {C : ℝ → Form M}
  {hC : ∀ t, IsConnection (C t)} {w : Completion (PairFields e) × velocityPairs e F m.primitive}
  (hw : m.Reads C hC w) (hR : 0 ≤ R) (hl : ∀ t, t ≤ -R → F t = F (-R))
  (hr : ∀ t, R ≤ t → F t = F R) {K : ℝ → End ℝ (PairFields e)}
  {B : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
  (hK : IsZeroOrderPath isConnection_trivial K B)
  (hlin : ∀ t v, orderForms e (le_refl 2) (fderiv ℝ m.field
      (t, (q, (trivialScale e).embed 2 (formField e (C t) (hC t))))
      (0, ((0 : X), (trivialScale e).embed 2 v))) =
    (trivialScale e).embed 2 (-formPart (K t v)))
  {Q : Submodule ℝ X} {σ : X →ₗ[ℝ] smoothPaths M}
  (hσ : ∀ dq ∈ Q, (σ dq : PairPath M) ∈ sections e)
  (hdir : ∀ dq ∈ Q, ∀ t, orderForms e (le_refl 2) (fderiv ℝ m.field
      (t, (q, (trivialScale e).embed 2 (formField e (C t) (hC t)))) (0, (dq, 0))) =
    (trivialScale e).embed 2 (-formPart (pathPairFields e F (σ dq) t)))
  (hFm : F (-R) = e) (hr0 : 0 < r) {κ Cκ μp μm : ℝ}
  {Bp Bm : Completion (PairFields e) →L[ℝ] Completion (PairFields e)} (hκ : 0 < κ)
  (hp : IsEndGap toCompletion (Cylinder.movingHessian e F R) Bp μp)
  (hm : IsEndGap toCompletion (Cylinder.movingHessian e F (-R)) Bm μm)
  (hKp : ∀ t, 0 ≤ t → ‖B t - Bp‖ ≤ Cκ * Real.exp (-κ * t))
  (hKm : ∀ t, t ≤ 0 → ‖B t - Bm‖ ≤ Cκ * Real.exp (κ * t))
  (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M) {α' β' : Form M} {A : ℝ → Form M}
  (hGd : HasChainRule e F (G q))
  (hGc : ∀ g ∈ gaugeGroup M, ∀ t B, IsConnection B →
    G q t (gaugeTransform e g B) = fun a x => star (g x) * G q t B a x * g x)
  (hA : IsPathSolution e F (G q) α' β' A) {d d' : ℝ → ℝ} (hd : ∀ t, HasDerivAt d (d' t) t)
  (hd'c : Continuous d') (hrate : ∀ t x, d' t ≤ d t * (pathVelocity e F t x).trace)
  (hdb : ∃ Q, ∀ t, |d t| ≤ Q)
  (hD : IsMovingOperator e F K fun u t => pathLinearization e F (G q) A u t - (d t • (u t).1, 0))
  {K' : ℝ → End ℝ (PairFields e)}
  {B' : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
  (hK' : IsZeroOrderPath isConnection_trivial K' B')
  (hadj : ∀ t p q, ⟪B' t p, q⟫ = ⟪p, B (-t) q⟫) (hBp : ∀ p q, ⟪Bp p, q⟫ = ⟪p, Bp q⟫)
  (hBm : ∀ p q, ⟪Bm p, q⟫ = ⟪p, Bm q⟫)

include hw hR hl hr hK hlin hσ hdir hκ hp hm hKp hKm hM hGd hGc hA hd hd'c hrate hdb hD hK' hadj
  hBp hBm hFm hr0 in
/-- **Onto from the model**: where the derivative in the parameters of `Q` and in the unknown
gives everything modulo the free rows, the linearised equation with these directions is onto. -/
theorem forall_solvable_of_sub_mem_freeRows
    (h : ∀ l, ∃ dq ∈ Q, ∃ d, l - fderiv ℝ m.map (q, w) (dq, d) ∈ freeRows e) :
    ∀ c ∈ sections e, ∃ dq ∈ Q, ∃ u ∈ sections e,
      ∀ t, (pathLinearization e F (G q) A u t).2 + ((σ dq : PairPath M) t).2 = (c t).2 := by
  have hrange := fun f : FieldPaths e => (h (f, 0)).imp fun dq hd => And.intro hd.1
    (hd.2.imp fun d hd => orderForms_of_sub_mem_freeRows hd)
  intro c hc
  obtain ⟨s, ⟨dq, hdq, rfl⟩, u, hu, h⟩ := (sup_fieldDirections_eq_top_iff hF hR hl hr hκ hp hm
    hK hKp hKm hM hGd hGc hA hd hd'c hrate hdb hD hK' hadj hBp hBm
    (by rintro _ ⟨dq, hdq, rfl⟩; exact hσ dq hdq)).1
    (sup_fieldDirections_eq_top_of_range hw hR hl hr hK hlin hσ hdir hFm hr0 hrange hκ hp hm hKp
      hKm hM hGd hGc hA hd hd'c hrate hdb hD hK' hadj hBp hBm) c hc
  exact ⟨dq, hdq, u, hu, h⟩

end MovingVelocityModel

end FarTopology.InstantonClosed

end
