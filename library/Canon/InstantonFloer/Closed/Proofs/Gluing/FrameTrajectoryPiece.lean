/-
Trajectories of another frame as pieces for gluing on the orders of a first frame.
-/
import Canon.InstantonFloer.Closed.Proofs.Cylinder.FrameOrders
import Canon.InstantonFloer.Closed.Proofs.Cylinder.MovingOrder
import Canon.InstantonFloer.Closed.Proofs.Gluing.TrajectoryPieceInverse

/-!
# Trajectories of a frame as pieces on the orders of another

Where interpolating data are constant their trajectories are those of a frame `f`, while the glued
equation lives on the orders of the scale of the first frame `e` at the trivial connection.  The
isometry of the fields of the two frames is an isomorphism of every order which carries the weak
equation of `f` to that of the Hessian of `f` read on the fields of `e`.  So a trajectory of `f`
gives pieces and a linearised equation on the orders of `e`.

## Main results

* `FarTopology.InstantonClosed.isWeakPath_orderCongr`: the equation through the isometry.
* `FarTopology.InstantonClosed.exists_isDecayingPiece_frameTrajectory`: the pieces.
* `FarTopology.InstantonClosed.exists_frameTrajectoryPiece`: the linearised equation.
-/

open Set UniformSpace InstantonFloer.Closed
open SpectralFlow (SolvableOperator)
open FarTopology.InstantonClosed.Cylinder
open scoped Manifold ContDiff RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

section Congr

variable {S S' : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [NormedAddCommGroup S']
  [InnerProductSpace ℝ S'] {T : Module.End ℝ S} {T' : Module.End ℝ S'} (hS : SolvableOperator T)
  (hT : SolvableOperator T') (W : S ≃ₗᵢ[ℝ] S') {n : ℕ}
  {U : Completion S ≃L[ℝ] Completion S'}

/-- The pairing with a smooth vector is that of the images in order zero. -/
theorem inner_toCompletion_shiftEquiv_pow {R : Type*} [NormedAddCommGroup R]
    [InnerProductSpace ℝ R] {Q : Module.End ℝ R} (hQ : SolvableOperator Q) (n : ℕ)
    (y : Completion R) (φ : R) :
    ⟪y, toCompletion φ⟫ =
      ⟪(hQ.inclusion ^ n) y, toCompletion ((hQ.shiftEquiv ^ n) φ)⟫ := by
  rw [inner_inclusion_pow hQ, toCompletion_apply, toCompletion_apply]
  exact congrArg (fun z => ⟪y, z⟫) (inclusion_pow_embed_self hQ n φ).symm

/-- **The equation through an isometry of the orders.**  An isometry of the smooth vectors which
is an isomorphism of the orders carries the weak equation of an operator in an order to that of
the conjugated operator. -/
theorem isWeakPath_orderCongr
    (hU : ∀ x, (hT.inclusion ^ n) (U x) = completionCongr W ((hS.inclusion ^ n) x))
    {D : ℝ → Module.End ℝ S} {D' : ℝ → Module.End ℝ S'} (hD : ∀ t φ, D' t (W φ) = W (D t φ))
    {B : ℝ → Completion S →L[ℝ] Completion S} {B' : ℝ → Completion S' →L[ℝ] Completion S'}
    (hB : ∀ t x, B' t (U x) = U (B t x)) (g v : ℝ → Completion S) :
    IsWeakPath toCompletion (fun t => orderOperator hT n (D' t)) B' (fun t => U (g t))
        (fun t => U (v t)) ↔
      IsWeakPath toCompletion (fun t => orderOperator hS n (D t)) B g v := by
  set J : S' → S := fun ψ => (hS.shiftEquiv ^ n).symm (W.symm ((hT.shiftEquiv ^ n) ψ)) with hJ
  have hpair : ∀ x ψ, ⟪U x, toCompletion ψ⟫ = ⟪x, toCompletion (J ψ)⟫ := fun x ψ => by
    rw [inner_toCompletion_shiftEquiv_pow hT n, hU, inner_toCompletion_shiftEquiv_pow hS n x]
    simp only [hJ, LinearEquiv.apply_symm_apply, toCompletion_apply]
    conv_lhs => rw [← W.apply_symm_apply ((hT.shiftEquiv ^ n) ψ), ← completionCongr_coe]
    exact (completionCongr W).inner_map_map _ _
  have hop : ∀ t x ψ, ⟪U x, orderOperator hT n (D' t) ψ⟫ =
      ⟪x, orderOperator hS n (D t) (J ψ)⟫ := fun t x ψ => by
    rw [orderOperator_apply, orderOperator_apply, ← toCompletion_apply, ← toCompletion_apply,
      hpair]
    simp only [hJ, LinearEquiv.apply_symm_apply]
    conv_lhs => rw [← W.apply_symm_apply ((hT.shiftEquiv ^ n) ψ), hD, W.symm_apply_apply]
  constructor
  · intro h φ t
    have hφ : J ((hT.shiftEquiv ^ n).symm (W ((hS.shiftEquiv ^ n) φ))) = φ := by simp [hJ]
    have h' := h ((hT.shiftEquiv ^ n).symm (W ((hS.shiftEquiv ^ n) φ))) t
    simpa only [hpair, hop, hB, hφ] using h'
  · intro h ψ t
    simpa only [hpair, hop, hB] using h (J ψ) t

end Congr

section Transfer

variable {V₀ V₁ H H' : Type*} [AddCommGroup V₀] [Module ℝ V₀] [AddCommGroup V₁] [Module ℝ V₁]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup H'] [InnerProductSpace ℝ H']
  (U : H ≃L[ℝ] H')

/-- A bounded path of operators moved by an isomorphism. -/
theorem exists_conjugateTerm (B : ℝ →ᵇ (H →L[ℝ] H)) :
    ∃ B' : ℝ →ᵇ (H' →L[ℝ] H'), ∀ t x, B' t (U x) = U (B t x) := by
  refine ⟨((ContinuousLinearMap.compL ℝ H' H H' U.toContinuousLinearMap).comp
    ((ContinuousLinearMap.compL ℝ H' H H).flip
      U.symm.toContinuousLinearMap)).compLeftContinuousBounded ℝ B, fun t x => ?_⟩
  change U (B t (U.symm (U x))) = _
  rw [U.symm_apply_apply]

variable {i A : V₀ →ₗ[ℝ] H} {i' A' : V₁ →ₗ[ℝ] H'} {B : ℝ → H →L[ℝ] H} {B' : ℝ → H' →L[ℝ] H'}

/-- Solvability and a line of homogeneous solutions moved by an isomorphism of the equations. -/
theorem exists_onto_kernel_congr
    (hiff : ∀ g v : ℝ → H,
      IsWeak i' A' B' (fun t => U (g t)) (fun t => U (v t)) ↔ IsWeak i A B g v)
    (honto : ∀ g : ℝ →ᵇ H, ∃ v : ℝ →ᵇ H, IsWeak i A B g v) {k : ℝ →ᵇ H} (hk0 : k ≠ 0)
    (hk : IsWeak i A B 0 k) (hker : ∀ v : ℝ →ᵇ H, IsWeak i A B 0 v → ∃ c : ℝ, v = c • k) :
    (∀ g : ℝ →ᵇ H', ∃ v : ℝ →ᵇ H', IsWeak i' A' B' g v) ∧
      ∃ k' : ℝ →ᵇ H', k' ≠ 0 ∧ (∀ t, k' t = U (k t)) ∧ IsWeak i' A' B' 0 k' ∧
        ∀ v : ℝ →ᵇ H', IsWeak i' A' B' 0 v → ∃ c : ℝ, v = c • k' := by
  set V := U.toContinuousLinearMap.compLeftContinuousBounded ℝ with hV
  set V' := U.symm.toContinuousLinearMap.compLeftContinuousBounded ℝ with hV'
  have hz : (fun t => U ((0 : ℝ → H) t)) = 0 := funext fun t => map_zero U
  have hback : ∀ g : ℝ →ᵇ H', (fun t => U (V' g t)) = ⇑g := fun g =>
    funext fun t => U.apply_symm_apply (g t)
  refine ⟨fun g => ?_, V k, fun h0 => hk0 ?_, fun t => rfl, ?_, fun v hv => ?_⟩
  · obtain ⟨v, hv⟩ := honto (V' g)
    have hv' := (hiff (V' g) v).2 hv
    rw [hback] at hv'
    exact ⟨V v, hv'⟩
  · exact BoundedContinuousFunction.ext fun t => U.injective (by
      simpa [hV] using DFunLike.congr_fun h0 t)
  · have hk' := (hiff 0 k).2 hk
    rwa [hz] at hk'
  · obtain ⟨c, hc⟩ := hker (V' v) ((hiff _ _).1 (by rwa [hz, hback]))
    refine ⟨c, BoundedContinuousFunction.ext fun t => U.symm.injective ?_⟩
    simpa [hV, hV'] using DFunLike.congr_fun hc t

end Transfer

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  {o : Manifold.Orientation (𝓡 3) M} {e f : OrientedFrame o} {P : PerturbationFamily f}
  {π : P.Element} {α γ : Form M} {A : ℝ → Form M}

/-- The Hessian of a frame in an order of its own scale. -/
theorem orderOperator_extendedHessianEnd (f : OrientedFrame o) (n : ℕ) :
    orderOperator (trivialScale f) n (-extendedHessianEnd isConnection_trivial) =
      -(toCompletion ∘ₗ extendedHessianEnd (e := f) isConnection_trivial) := by
  rw [orderOperator_of_commute, LinearMap.comp_neg]
  intro φ
  simp only [SolvableOperator.shiftEquiv_apply, LinearMap.neg_apply, map_sub, map_neg, map_smul,
    smul_neg]
  abel

/-- The linear equation of a frame through the isometry of an order. -/
theorem isWeak_frameCongr {n : ℕ}
    {U : Completion (PairFields f) ≃L[ℝ] Completion (PairFields e)}
    (hU : ∀ x, ((trivialScale e).inclusion ^ n) (U x) =
      completionCongr (frameFields e f) (((trivialScale f).inclusion ^ n) x))
    {B : ℝ → Completion (PairFields f) →L[ℝ] Completion (PairFields f)}
    {B' : ℝ → Completion (PairFields e) →L[ℝ] Completion (PairFields e)}
    (hB : ∀ t x, B' t (U x) = U (B t x)) (g v : ℝ → Completion (PairFields f)) :
    IsWeak toCompletion (orderOperator (trivialScale e) n (-frameHessian e f)) B' (fun t => U (g t))
        (fun t => U (v t)) ↔
      IsWeak toCompletion (-(toCompletion ∘ₗ extendedHessianEnd (e := f) isConnection_trivial))
        B g v := by
  rw [← orderOperator_extendedHessianEnd f n]
  exact isWeakPath_orderCongr (trivialScale f) (trivialScale e) (frameFields e f) hU
    (D := fun _ => -extendedHessianEnd (e := f) isConnection_trivial)
    (D' := fun _ => -frameHessian e f) (fun t φ => by simp [frameHessian_apply]) hB g v

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
/-- The fields of a form less zero are those of the form. -/
theorem formField_sub_zero {b : Form M} (hb : IsConnection b) (h : IsConnection (b - 0)) :
    formField f (b - 0) h = formField f b hb := by
  simp only [sub_zero]

/-- **A trajectory of a frame as a piece at either end on the orders of another frame**, with one
rate and its velocity. -/
theorem exists_isDecayingPiece_frameTrajectory (h : IsFlowLine P π α γ A) (hα : IsConnection α)
    (hγ : IsConnection γ) :
    ∃ δ > 0, ∀ n, ∃ C,
      IsDecayingPiece (fun s =>
          (trivialScale e).embed n (frameFields e f (formField f (A s) (h.1 s))))
        (fun s => (trivialScale e).embed n (frameFields e f
          (formField f (vectorField P π (A s)) (isConnection_vectorField P π (h.1 s)))))
        ((trivialScale e).embed n (frameFields e f (formField f γ hγ))) C δ ∧
      IsDecayingPiece
        (fun s => (trivialScale e).embed n (frameFields e f (formField f (A (-s)) (h.1 (-s)))))
        (fun s => -(trivialScale e).embed n (frameFields e f
          (formField f (vectorField P π (A (-s))) (isConnection_vectorField P π (h.1 (-s))))))
        ((trivialScale e).embed n (frameFields e f (formField f α hα))) C δ := by
  obtain ⟨δ, hδ, hC⟩ := exists_isDecayingPiece_flowLine h hα hγ isConnection_trivial
    (by simpa using hα) (by simpa using hγ)
  refine ⟨δ, hδ, fun n => ?_⟩
  obtain ⟨C, hp, hm⟩ := hC n
  obtain ⟨U, hU, -⟩ := exists_orderCongr e f n
  refine ⟨‖(U : Completion (PairFields f) →L[ℝ] Completion (PairFields e))‖ * C, ?_, ?_⟩
  · simpa only [← hU, formField_sub_zero (h.1 _), formField_sub_zero hγ,
      ContinuousLinearEquiv.coe_coe] using
        hp.map (U : Completion (PairFields f) →L[ℝ] Completion (PairFields e))
  · simpa only [← hU, ← map_neg, formField_sub_zero (h.1 _), formField_sub_zero hα,
      ContinuousLinearEquiv.coe_coe] using
        hm.map (U : Completion (PairFields f) →L[ℝ] Completion (PairFields e))

variable [ConnectedSpace M]

omit [ConnectedSpace M] in
/-- The term of a trajectory moved by the isometry is that of the maps on the orders of the first
frame. -/
theorem conjugateTerm_eq {n : ℕ}
    {Φ : Completion (PairFields e) → Completion (PairFields e)}
    {Λ : Completion (PairFields e) →L[ℝ]
      Completion (PairFields e) →L[ℝ] Completion (PairFields e)}
    {Φ' : Completion (PairFields f) → Completion (PairFields f)}
    {Λ' : Completion (PairFields f) →L[ℝ]
      Completion (PairFields f) →L[ℝ] Completion (PairFields f)}
    {a : Form M} (ha : IsConnection a) {ha' : IsConnection (a - 0)}
    (hd : ∀ (b : Form M) (hb : IsConnection b) (v : PairFields f),
      fderiv ℝ Φ ((trivialScale e).embed n (frameFields e f (formField f b hb)))
          ((trivialScale e).embed n (frameFields e f v)) +
        Λ ((trivialScale e).embed n (frameFields e f (formField f b hb)))
          ((trivialScale e).embed n (frameFields e f v)) =
      (trivialScale e).embed n (frameFields e f
        (hessianEnd P π hb v - extendedHessianEnd isConnection_trivial v)))
    (hd' : ∀ (b : Form M) (hb : IsConnection b) (v : PairFields f),
      fderiv ℝ Φ' ((trivialScale f).embed n (formField f b hb)) ((trivialScale f).embed n v) +
        Λ' ((trivialScale f).embed n (formField f b hb)) ((trivialScale f).embed n v) =
      (trivialScale f).embed n
        (hessianEnd P π (isConnection_trivial.add hb) v -
          extendedHessianEnd isConnection_trivial v))
    {U : Completion (PairFields f) ≃L[ℝ] Completion (PairFields e)}
    (hU : ∀ u, U ((trivialScale f).embed n u) = (trivialScale e).embed n (frameFields e f u))
    {B : Completion (PairFields f) →L[ℝ] Completion (PairFields f)}
    {B₁ : Completion (PairFields e) →L[ℝ] Completion (PairFields e)}
    (hB : B = -(fderiv ℝ Φ' ((trivialScale f).embed n (formField f (a - 0) ha')) +
      Λ' ((trivialScale f).embed n (formField f (a - 0) ha'))))
    (hB₁ : ∀ x, B₁ (U x) = U (B x)) :
    B₁ = -(fderiv ℝ Φ ((trivialScale e).embed n (frameFields e f (formField f a ha))) +
      Λ ((trivialScale e).embed n (frameFields e f (formField f a ha)))) := by
  refine SolvableOperator.ext_embed (hT := (trivialScale e)) (m := n) fun u => ?_
  obtain ⟨w, rfl⟩ := (frameFields e f).surjective u
  rw [← hU w, hB₁, hB]
  simp only [neg_apply, add_apply]
  rw [hd']
  simp only [map_neg, hU, hd]
  refine congrArg (fun z => -((trivialScale e).embed n (frameFields e f z))) ?_
  rw [hessianEnd_congr (P := P) (π := π) _ ha ((zero_add _).trans (sub_zero _))]

/-- **A trajectory of index one of a frame as a piece on the orders of another.**  If maps `Φ`,
`Λ` give at the forms the Hessian of the trajectory less the extended Hessian, read by the isometry,
their term along the trajectory is a bounded path for which every bounded right hand side has a
bounded solution, and the homogeneous solutions are the multiples of the velocity, not zero. -/
theorem exists_frameTrajectoryPiece (h : IsFlowLine P π α γ A) (hα : IsConnection α)
    (hγ : IsConnection γ) (hreg : IsRegular P π A) (hidx : HasIndexOne P π A)
    (hinjα : Function.Injective (hessianEnd P π hα))
    (hinjγ : Function.Injective (hessianEnd P π hγ)) {n : ℕ} (hn : 2 ≤ n)
    {Φ : Completion (PairFields e) → Completion (PairFields e)}
    {Λ : Completion (PairFields e) →L[ℝ]
      Completion (PairFields e) →L[ℝ] Completion (PairFields e)}
    (hd : ∀ (b : Form M) (hb : IsConnection b) (v : PairFields f),
      fderiv ℝ Φ ((trivialScale e).embed n (frameFields e f (formField f b hb)))
          ((trivialScale e).embed n (frameFields e f v)) +
        Λ ((trivialScale e).embed n (frameFields e f (formField f b hb)))
          ((trivialScale e).embed n (frameFields e f v)) =
      (trivialScale e).embed n (frameFields e f
        (hessianEnd P π hb v - extendedHessianEnd isConnection_trivial v))) :
    ∃ B₁ : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e)),
      (∀ s, B₁ s = -(fderiv ℝ Φ
            ((trivialScale e).embed n (frameFields e f (formField f (A s) (h.1 s)))) +
          Λ ((trivialScale e).embed n (frameFields e f (formField f (A s) (h.1 s)))))) ∧
      (∀ g : ℝ →ᵇ Completion (PairFields e), ∃ v : ℝ →ᵇ Completion (PairFields e),
        IsWeak toCompletion (orderOperator (trivialScale e) n (-frameHessian e f)) B₁ g v) ∧
      ∃ k : ℝ →ᵇ Completion (PairFields e), k ≠ 0 ∧
        (∀ s, k s = (trivialScale e).embed n (frameFields e f
          (formField f (vectorField P π (A s)) (isConnection_vectorField P π (h.1 s))))) ∧
        IsWeak toCompletion (orderOperator (trivialScale e) n (-frameHessian e f)) B₁ 0 k ∧
        ∀ v : ℝ →ᵇ Completion (PairFields e),
          IsWeak toCompletion (orderOperator (trivialScale e) n (-frameHessian e f)) B₁ 0 v →
            ∃ c : ℝ, v = c • k := by
  obtain ⟨Φ', Λ', hΦ', hΦb', -, -, hd'⟩ :=
    exists_fieldMap P π (isConnection_trivial (M := M)) hn
  obtain ⟨B, hB, honto, k, hk0, hk, hkw, hker⟩ := exists_trajectoryPieceInverse h hα hγ
    isConnection_trivial hreg hidx hinjα hinjγ hΦ' hΦb' hd'
  obtain ⟨U, hU, hUi⟩ := exists_orderCongr e f n
  obtain ⟨B₁, hB₁⟩ := exists_conjugateTerm U B
  obtain ⟨honto', k', hk0', hk', hkw', hker'⟩ :=
    exists_onto_kernel_congr U (isWeak_frameCongr hUi hB₁) honto hk0 hkw hker
  exact ⟨B₁, fun s => conjugateTerm_eq (h.1 s) hd hd' hU (hB s) (hB₁ s), honto', k', hk0',
    fun s => by rw [hk', hk, hU], hkw', hker'⟩

end FarTopology.InstantonClosed

end
