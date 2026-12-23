/-
The relative first Pontryagin class of a bounding four-manifold from two complex coframes.
-/
import Canon.Lemmas.Bordism.P1.AdaptedData
import Canon.Lemmas.Bordism.P1.CoframePair
import Canon.Lemmas.Bordism.P1.Framing
import Canon.Lemmas.ComparisonTheorems.FramingNumber.BlockTransition
import Canon.Lemmas.ComparisonTheorems.FramingNumber.CollapsedForms

/-!
# The relative first Pontryagin class from two complex coframes

Let `W` be a compact oriented four-manifold bounded by `M`, with two smooth families `T` and `T'` of
complex coframes that have their last two forms in common.  Let `T` consist of independent forms on
a set `U` that contains the boundary, `T'` on a set `U'`, and let `U` and `U'` cover `W`.  If `T` is
constant in the frame of the outward normal and a framing along `M`, minus the relative first
Pontryagin class of `W`, the class `c₂(TW ⊗ ℂ)` relative to this frame, comes from a class relative
to `U`, which is given on `U'` by the coefficients of the second form of `T` at the first two forms
of `T'`.

## Main results

* `ComparisonTheorems.FramingNumber.exists_relative_chernClass_coframes`.
-/

open AlgebraicTopology BordismB Bundle KTheory Manifold Module Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace ComparisonTheorems.FramingNumber

attribute [local instance] ringHomIsometric_algebraMap finiteDimensional_complexified

/-- The forms of a smooth coframe are continuous. -/
theorem isContinuousForm_coframe {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] {n : ℕ} {T : M → E →L[ℝ] (Fin n → ℂ)} (hT : ∀ x, IsSmoothCoframeAt I T x)
    {Y : Type} [TopologicalSpace Y] {g : Y → M} (hg : Continuous g) (i : Fin n) :
    IsContinuousForm E (E := (TangentSpace I : M → Type)) g
      fun y => (ContinuousLinearMap.proj i).comp (T (g y)) := by
  intro v hv
  refine continuous_iff_continuousAt.2 fun y₀ => ?_
  have h1 := ((FiberBundle.continuousAt_totalSpace E _).1 (hv.continuousAt (x := y₀))).2
  have h2 := ContinuousAt.comp (f := g) (hT (g y₀)).continuousAt hg.continuousAt
  refine ((continuous_apply i).continuousAt.comp (h2.clm_apply h1)).congr ?_
  filter_upwards [hg.continuousAt.preimage_mem_nhds (extChartAt_source_mem_nhds (I := I) (g y₀))]
    with y hy
  obtain ⟨B, hB, hB'⟩ := exists_coordChange_equiv (I := I) hy
  change T (g y) (tangentCoordChange I (g y₀) (g y) (g y)
    (tangentCoordChange I (g y) (g y₀) (g y) (v y))) i = T (g y) (v y) i
  rw [← hB, ← hB']
  exact congrFun (congrArg (T (g y)) (B.apply_symm_apply (v y))) i

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {W : Bounding (𝓡 3) M o} {τ : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}

/-- One coframe is the change of frame applied to the other. -/
theorem frameChange_apply_coframe {N : Type} {T T' : N → BoundingModel →L[ℝ] (Fin 4 → ℂ)} {x : N}
    (h0 : (Matrix.of fun i j => T x (boundingBasis j) i).det ≠ 0) (v : BoundingModel) :
    frameChange T T' x (T x v) = T' x v := by
  have h : ∀ S : BoundingModel →L[ℝ] (Fin 4 → ℂ),
      coframeEnd S (fun j => (boundingBasis.repr v j : ℂ)) = S v := fun S => by
    ext i
    rw [coframeEnd_apply, matrixEnd_apply, Matrix.mulVec, dotProduct]
    conv_rhs => rw [← boundingBasis.sum_repr v, map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, Pi.smul_apply, Matrix.of_apply, Complex.real_smul, mul_comm]
  rw [← h (T x), ← h (T' x)]
  exact DFunLike.congr_fun ((mul_assoc _ _ _).trans ((congrArg (coframeEnd (T' x) * ·)
    (Ring.inverse_mul_cancel _ (inverse_matrixEnd h0).1)).trans (mul_one _))) _

/-- The second form of one coframe in terms of the other, if they have the last two forms in
common. -/
theorem apply_one_eq_secondRow {N : Type} {T T' : N → BoundingModel →L[ℝ] (Fin 4 → ℂ)} {x : N}
    (h0 : (Matrix.of fun i j => T' x (boundingBasis j) i).det ≠ 0) (h2 : ∀ v, T' x v 2 = T x v 2)
    (h3 : ∀ v, T' x v 3 = T x v 3) (v : BoundingModel) :
    T x v 1 = secondRow T T' x 0 * T' x v 0 + secondRow T T' x 1 * T' x v 1 +
      (frameChange T' T x (Pi.single 2 1) 1 * T x v 2 +
        frameChange T' T x (Pi.single 3 1) 1 * T x v 3) := by
  have h := congrFun (frameChange_apply_coframe (T := T') (T' := T) h0 v) 1
  rw [← (matrixEnd_frameChange h0).1, matrixEnd_apply, Matrix.mulVec, dotProduct,
    Fin.sum_univ_four] at h
  rw [← h2, ← h3, ← add_assoc]
  exact h.symm

/-- Where both coframes consist of independent forms, the coefficients of the second form do not
both vanish. -/
theorem secondRow_ne_zero {N : Type} {T T' : N → BoundingModel →L[ℝ] (Fin 4 → ℂ)} {x : N}
    (h0 : (Matrix.of fun i j => T x (boundingBasis j) i).det ≠ 0)
    (h0' : (Matrix.of fun i j => T' x (boundingBasis j) i).det ≠ 0)
    (h2 : ∀ v, T' x v 2 = T x v 2) (h3 : ∀ v, T' x v 3 = T x v 3) : secondRow T T' x ≠ 0 := by
  intro h
  let c : Fin 4 → ℂ := ![0, 1, -frameChange T' T x (Pi.single 2 1) 1,
    -frameChange T' T x (Pi.single 3 1) 1]
  refine one_ne_zero (Fintype.linearIndependent_iff.1
    (linearIndependent_of_coframeDet_ne_zero boundingBasis h0) c
      (ContinuousLinearMap.ext fun v : BoundingModel => ?_) 1)
  have h1 := apply_one_eq_secondRow h0' h2 h3 v
  rw [h] at h1
  simp [c, Fin.sum_univ_four, h1]

/-- The coordinates of the frame of the outward normal and a framing in the trivialisation that it
defines. -/
theorem collarValue_boundaryFrame (hτ : IsFraming o τ) (p : M) (i : Fin 4) :
    collarValue W (P1Lift.ofFraming hτ) (halfLineMk 0, p) (boundaryFrame W τ p i) =
      Pi.single i 1 := by
  refine (TangentData.IsAdapted.collarValue_mfderiv _ _).trans ?_
  rw [collarP1_apply]
  ext j
  cases i using Fin.cases with
  | zero =>
    cases j using Fin.cases with
    | zero => simp [collarFrame]
    | succ j =>
      rw [Fin.cons_succ, P1Lift.ofFraming_toFun]
      exact (congrArg (fun v : EuclideanSpace ℝ (Fin 3) => (v j : ℂ)) (map_zero (τ p).symm)).trans
        (by simp)
  | succ i =>
    cases j using Fin.cases with
    | zero => simp [collarFrame]
    | succ j =>
      rw [Fin.cons_succ, P1Lift.ofFraming_toFun]
      simp [collarFrame, Pi.single_apply, apply_ite Complex.ofReal]

/-- A linear map of the tangent spaces that is constant in the frame along the boundary has equal
values at vectors with the same image in the collapsed bundle. -/
theorem CollapsedTangentBundle.apply_eq_of_fiberEquiv_eq (X : CollapsedTangentBundle W τ)
    {P : Type*} [AddCommGroup P] [Module ℝ P]
    {T : ∀ x : W.carrier, TangentSpace boundingCorners x →ₗ[ℝ] P} {c : Fin 4 → P}
    (hT : ∀ p i, T (W.collar (halfLineMk 0, p)) (boundaryFrame W τ p i) = c i)
    {x y : W.carrier} {v : TangentSpace boundingCorners x} {w : TangentSpace boundingCorners y}
    (h : TotalSpace.mk' (EuclideanSpace ℝ (Fin 4)) (collapse W x) (X.fiberEquiv x v) =
      TotalSpace.mk' (EuclideanSpace ℝ (Fin 4)) (collapse W y) (X.fiberEquiv y w)) :
    T x v = T y w := by
  have hxy : collapse W x = collapse W y := congrArg TotalSpace.proj h
  rcases collapseIncl_eq_iff.1 hxy with rfl | ⟨hx, hy⟩
  · exact congrArg (T x) ((X.fiberEquiv x).injective (TotalSpace.mk_inj.1 h))
  · obtain ⟨p, rfl⟩ := exists_collar_zero hx
    obtain ⟨q, rfl⟩ := exists_collar_zero hy
    obtain ⟨u, rfl⟩ := (collarFrameEquiv W τ _).surjective v
    have h1 : X.fiberAt hxy (collarFrameEquiv W τ _ u) = X.fiberEquiv _ w :=
      TotalSpace.mk_inj.1 ((X.mk_fiberAt hxy _).trans h)
    rw [X.fiberAt_collarFrameEquiv hxy rfl] at h1
    have h2 : ∀ p : M, T _ (collarFrameEquiv W τ (W.collar (halfLineMk 0, p)) u) =
        ∑ i, u i • c i := fun p => by
      rw [collarFrameEquiv_zero, map_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [map_smul, hT]
    rw [← (X.fiberEquiv _).injective h1, h2, h2]

/-- **The relative class `c₂(TW ⊗ ℂ)` from two complex coframes.** -/
theorem exists_relative_chernClass_coframes (X : CollapsedTangentBundle W τ)
    {e₀ : relativeCohomology ℤ (CollapsedSpace W) ℤ {collapsePoint _} 4}
    (he₀ : IsChernClass (Complexified (EuclideanSpace ℝ (Fin 4))) (fun y => Complexified (X.E y)) 2
      (relativeCohomology.forget ℤ (CollapsedSpace W) ℤ {collapsePoint _} 4 e₀))
    {T T' : W.carrier → BoundingModel →L[ℝ] (Fin 4 → ℂ)} {U U' : Set W.carrier}
    (hT : ∀ x, IsSmoothCoframeAt boundingCorners T x)
    (hT' : ∀ x, IsSmoothCoframeAt boundingCorners T' x)
    (h2 : ∀ x v, T' x v 2 = T x v 2) (h3 : ∀ x v, T' x v 3 = T x v 3)
    (hU : ∀ x ∈ U, (Matrix.of fun i j => T x (boundingBasis j) i).det ≠ 0)
    (hU' : ∀ x ∈ U', (Matrix.of fun i j => T' x (boundingBasis j) i).det ≠ 0)
    (hUU' : U ∪ U' = univ) (hM : boundingCorners.boundary W.carrier ⊆ U)
    {c : Fin 4 → Fin 4 → ℂ}
    (hτ : ∀ p i, T (W.collar (halfLineMk 0, p)) (boundaryFrame W τ p i) = c i) :
    ∃ e : relativeCohomology ℤ W.carrier ℤ U 4,
      relativeCohomology.map ℤ ℤ 4 (ContinuousMap.id W.carrier) hM e =
        relativeCohomology.map ℤ ℤ 4 (collapse W) (fun _ hx => collapseIncl_of_mem hx) e₀ ∧
      ∀ {S : Set U'} (hS : MapsTo Subtype.val S U) (f : C(U', Fin 2 → ℂ))
        (_ : ∀ x : U', f x = secondRow T T' x) (hf : MapsTo f S {0}ᶜ),
        relativeCohomology.map ℤ ℤ 4 (⟨Subtype.val, continuous_subtype_val⟩ : C(U', W.carrier))
            hS e = relativeCohomology.map ℤ ℤ 4 f hf (relativeCohomology.complexGenerator 2) := by
  let φ : Fin 3 → ∀ x : W.carrier, TangentSpace boundingCorners x →L[ℝ] ℂ := fun i x =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℂ) (![2, 3, 1] i)).comp (T x)
  have hli : ∀ x ∈ U, LinearIndependent ℂ ![φ 0 x, φ 1 x, φ 2 x] := fun x hx =>
    linearIndependent_of_apply_eq ((linearIndependent_of_coframeDet_ne_zero boundingBasis
      (hU x hx)).comp ![2, 3, 1] (by decide)) id fun i v => by fin_cases i <;> rfl
  have hli' : ∀ x ∈ U', LinearIndependent ℂ ![φ 0 x, φ 1 x,
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℂ) 0).comp (T' x),
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℂ) 1).comp (T' x)] := fun x hx =>
    linearIndependent_of_apply_eq ((linearIndependent_of_coframeDet_ne_zero boundingBasis
      (hU' x hx)).comp ![2, 3, 0, 1] (by decide)) id fun i v => by
        fin_cases i
        exacts [(h2 x v).symm, (h3 x v).symm, rfl, rfl]
  have hφ : ∀ v v' : TangentBundle boundingCorners W.carrier,
      TotalSpace.mk' (EuclideanSpace ℝ (Fin 4)) (collapse W v.proj) (X.fiberEquiv v.proj v.2) =
        TotalSpace.mk' (EuclideanSpace ℝ (Fin 4)) (collapse W v'.proj) (X.fiberEquiv v'.proj v'.2) →
      ∀ i, φ i v.proj v.2 = φ i v'.proj v'.2 := fun v v' hv i =>
    congrFun (X.apply_eq_of_fiberEquiv_eq (P := Fin 4 → ℂ)
      (T := fun x => (T x : BoundingModel →ₗ[ℝ] (Fin 4 → ℂ))) hτ hv) (![2, 3, 1] i)
  have hli₂ : ∀ x, LinearIndependent ℂ ![φ 0 x, φ 1 x] := fun x =>
    (hUU' ▸ mem_univ x : x ∈ U ∪ U').elim
      (fun hx => linearIndependent_of_apply_eq ((hli x hx).comp (Fin.castLE (by decide))
        (Fin.castLE_injective _)) id fun i v => by fin_cases i <;> rfl)
      fun hx => linearIndependent_of_apply_eq ((hli' x hx).comp (Fin.castLE (by decide))
        (Fin.castLE_injective _)) id fun i v => by fin_cases i <;> rfl
  obtain ⟨e, he, h⟩ := exists_relative_chernClass_collapse X.fiberEquiv X.continuous_fiberEquiv
    (φ := φ) (fun i => isContinuousForm_coframe hT continuous_id _) hφ (isClosed_boundary W)
    finrank_euclideanSpace_fin he₀ hli₂ hM hli
  let ι : C(U', W.carrier) := ⟨Subtype.val, continuous_subtype_val⟩
  let θ : Fin 2 → ∀ y : U', TangentSpace boundingCorners (ι y) →L[ℝ] ℂ := fun i y =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℂ) (![0, 1] i)).comp (T' y)
  have hθ : ∀ i, IsContinuousForm BoundingModel ι (θ i) := fun i =>
    isContinuousForm_coframe hT' continuous_subtype_val _
  refine ⟨e, he, fun {S} hS f hf' hf => h ι hS θ hθ (fun y => hli' y y.2) f hf
    (fun y => frameChange T' T y (Pi.single 2 1) 1) (fun y => frameChange T' T y (Pi.single 3 1) 1)
    fun y => ?_⟩
  exact ContinuousLinearMap.ext fun v : BoundingModel => (apply_one_eq_secondRow (hU' y y.2) (h2 y)
    (h3 y) v).trans (by rw [← hf']; rfl)

end ComparisonTheorems.FramingNumber
