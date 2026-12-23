/-
The symmetrised curvature of a connection represents the class `Θ`.
-/
import Canon.Lemmas.RozanskyWitten.Symmetry

/-!
# The symmetrised curvature

The curvature of a connection on the tangent bundle of a holomorphic symplectic manifold, with its
vector index lowered, need not be symmetric, but its class `Θ` is.  So the mean of the curvature
over the permutations of its three indices represents `Θ` as well, for every connection of type
`(1, 0)`, and the class of a trivalent graph is that of the form made of it.

## Main results

* `Checks.SymmetrisedCurvature.isThetaRepresentative_sum`: combinations of representatives of `Θ`
  with coefficients of sum one are representatives.
* `Checks.SymmetrisedCurvature.isSymmetricSlot_symmetrise`: the mean over the permutations of the
  indices is symmetric.
* `Checks.SymmetrisedCurvature.isThetaRepresentative_symmetrise`: the mean of a representative is
  one.
* `Checks.SymmetrisedCurvature.isClassOf_weightForm_symmetrise`: the weight system in terms of the
  symmetrised curvature.
-/

open Manifold
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Checks.SymmetrisedCurvature

open RozanskyWitten

variable {m : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Coord m) X]
  [IsManifold 𝓘(ℂ, Coord m) ω X]
  {σ : (x : X) → TangentSpace 𝓘(ℂ, Coord m) x [⋀^Fin 2]→L[ℂ] ℂ}
  {ι : Type*} [Fintype ι] {w : ι → ℂ} {Γ : ι → X → Coord m →L[ℂ] Coord m →L[ℂ] Coord m}

/-- The Christoffel symbols of a combination of connections with coefficients of sum one. -/
theorem christoffelInChart_sum (hw : ∑ i, w i = 1) (a : X) (z : Coord m) :
    christoffelInChart (fun x => ∑ i, w i • Γ i x) a z =
      ∑ i, w i • christoffelInChart (Γ i) a z := by
  ext u v
  simp only [sum_apply, smul_apply, christoffelInChart_apply]
  simp only [map_add, map_sum, map_smul, smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, hw,
    one_smul]

/-- A combination of connections with coefficients of sum one is a connection. -/
theorem isConnectionOneZero_sum (hw : ∑ i, w i = 1) (hΓ : ∀ i, IsConnectionOneZero (Γ i)) :
    IsConnectionOneZero fun x => ∑ i, w i • Γ i x := fun a =>
  (ContDiffOn.sum fun i _ => (hΓ i a).const_smul (w i)).congr
    fun z _ => christoffelInChart_sum hw a z

/-- The operator `∂̄` of a combination of functions is the combination of their `∂̄`. -/
theorem dbarAt_sum {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup V]
    [NormedSpace ℂ V] {F : ι → E → V} {z : E} (hF : ∀ i, DifferentiableAt ℝ (F i) z) (u : E) :
    dbarAt (fun y => ∑ i, w i • F i y) z u = ∑ i, w i • dbarAt (F i) z u := by
  let L : (ι → V) →L[ℂ] V := ∑ i, w i • ContinuousLinearMap.proj i
  have hFL : ∀ y, ∑ i, w i • F i y = L fun i => F i y := fun y => by simp [L]
  have hd : DifferentiableAt ℝ (fun y i => F i y) z := differentiableAt_pi.2 hF
  simp only [hFL]
  rw [dbarAt_clm L hd]
  simp only [L, sum_apply, smul_apply, ContinuousLinearMap.proj_apply]
  exact Finset.sum_congr rfl fun i _ => congrArg _
    (dbarAt_clm (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι => V) i) hd u).symm

variable (σ) in
/-- The lowered curvature at a point may be computed in the chart at this point. -/
theorem thetaForm_apply (Γ : X → Coord m →L[ℂ] Coord m →L[ℂ] Coord m) (x : X)
    (v : Fin 1 → Coord m) : thetaForm σ Γ x v =
      thetaInChart σ Γ x (extChartAt 𝓘(ℂ, Coord m) x x) (v 0) := by
  rw [thetaForm_eq]
  rfl

/-- The value of a form at a point on vectors, as a linear function of the form. -/
def evalForm (x : X) (v : Fin 1 → Coord m) :
    ((x : X) → TangentSpace 𝓘(ℝ, Coord m) x [⋀^Fin 1]→L[ℝ] CovariantTensor (Coord m) 3) →ₗ[ℂ]
      CovariantTensor (Coord m) 3 where
  toFun Φ := Φ x v
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The lowered curvature of a combination of connections with coefficients of sum one is the
combination of their lowered curvatures. -/
theorem thetaForm_sum (hw : ∑ i, w i = 1) (hΓ : ∀ i, IsConnectionOneZero (Γ i)) :
    thetaForm σ (fun x => ∑ i, w i • Γ i x) = ∑ i, w i • thetaForm σ (Γ i) := by
  funext x
  refine ContinuousAlternatingMap.ext (M := Coord m) fun v => ?_
  have h := dbarAt_sum (w := w) (fun i => (contDiffAt_christoffel (hΓ i)
    (mem_extChartAt_target (I := 𝓘(ℂ, Coord m)) x)).differentiableAt (by simp)) (v 0)
  have hx : christoffelInChart (fun x => ∑ i, w i • Γ i x) x = fun z =>
      ∑ i, w i • christoffelInChart (Γ i) x z := funext (christoffelInChart_sum hw x)
  have hR : evalForm x v (∑ i, w i • thetaForm σ (Γ i)) =
      ∑ i, w i • thetaInChart σ (Γ i) x (extChartAt 𝓘(ℂ, Coord m) x x) (v 0) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul]
    exact congrArg (w i • ·) (thetaForm_apply σ (Γ i) x v)
  refine Eq.trans ?_ hR.symm
  refine (thetaForm_apply σ _ x v).trans ?_
  have hL : lowerIndexHom (twoFormInChart x σ (extChartAt 𝓘(ℂ, Coord m) x x))
      (dbarAt (christoffelInChart (fun x => ∑ i, w i • Γ i x) x)
        (extChartAt 𝓘(ℂ, Coord m) x x) (v 0)) =
      ∑ i, w i • lowerIndexHom (twoFormInChart x σ (extChartAt 𝓘(ℂ, Coord m) x x))
        (dbarAt (christoffelInChart (Γ i) x) (extChartAt 𝓘(ℂ, Coord m) x x) (v 0)) := by
    rw [hx, h, map_sum]
    simp only [map_smul]
  exact hL

/-- The representatives of `Θ` are closed under combinations with coefficients of sum one. -/
theorem isThetaRepresentative_sum (hσ : IsNondegenerateHolomorphicTwoForm σ) (hw : ∑ i, w i = 1)
    {Φ : ι → (x : X) → TangentSpace 𝓘(ℝ, Coord m) x [⋀^Fin 1]→L[ℝ] CovariantTensor (Coord m) 3}
    (hΦ : ∀ i, IsThetaRepresentative σ (Φ i)) : IsThetaRepresentative σ (∑ i, w i • Φ i) := by
  choose Γ hΓ hΦ using fun i => (isThetaRepresentative_iff hσ).1 (hΦ i)
  refine (isThetaRepresentative_iff hσ).2 ⟨_, isConnectionOneZero_sum hw hΓ, ?_⟩
  rw [thetaForm_sum hw hΓ]
  simp only [hΦ]

/-- The mean over the six permutations of the three slots of the tensors of a form. -/
def symmetrise
    (Φ : (x : X) → TangentSpace 𝓘(ℝ, Coord m) x [⋀^Fin 1]→L[ℝ] CovariantTensor (Coord m) 3) :
    (x : X) → TangentSpace 𝓘(ℝ, Coord m) x [⋀^Fin 1]→L[ℝ] CovariantTensor (Coord m) 3 :=
  ∑ p : Equiv.Perm (Fin 3), (6 : ℂ)⁻¹ • fun x =>
    ((permTensor p).restrictScalars ℝ).compContinuousAlternatingMap (Φ x)

variable {Φ : (x : X) → TangentSpace 𝓘(ℝ, Coord m) x [⋀^Fin 1]→L[ℝ] CovariantTensor (Coord m) 3}

omit [IsManifold 𝓘(ℂ, Coord m) ω X] in
/-- The values of a symmetrised form are means over the orders of the three arguments. -/
theorem symmetrise_apply (x : X) (v : Fin 1 → Coord m) (a : Fin 3 → Coord m) :
    symmetrise Φ x v a = (6 : ℂ)⁻¹ * ∑ p : Equiv.Perm (Fin 3), Φ x v (a ∘ p) := by
  have h : evalForm x v (symmetrise Φ) =
      ∑ p : Equiv.Perm (Fin 3), (6 : ℂ)⁻¹ • permTensor p (evalForm x v Φ) := by
    rw [symmetrise, map_sum]
    exact Finset.sum_congr rfl fun p _ => map_smul _ _ _
  refine (DFunLike.congr_fun h a).trans ?_
  rw [sum_apply, Finset.mul_sum]
  rfl

omit [IsManifold 𝓘(ℂ, Coord m) ω X] in
/-- The mean is symmetric in the three slots. -/
theorem isSymmetricSlot_symmetrise : IsSymmetricSlot (slotOfForm (symmetrise Φ)) := by
  intro x u q a
  refine (symmetrise_apply x (fun _ => u) (a ∘ q)).trans ?_
  refine Eq.trans ?_ (symmetrise_apply x (fun _ => u) a).symm
  exact congrArg _ (Fintype.sum_equiv (Equiv.mulLeft q) _ _ fun p => rfl)

/-- The mean over the permutations of the slots of a representative of `Θ` is a representative. -/
theorem isThetaRepresentative_symmetrise (hσ : IsNondegenerateHolomorphicTwoForm σ)
    (hΦ : IsThetaRepresentative σ Φ) : IsThetaRepresentative σ (symmetrise Φ) :=
  isThetaRepresentative_sum hσ (by simp [Fintype.card_perm, Nat.factorial]) fun p => hΦ.perm hσ p

/-- The value of the weight system on a graph is the class of the form of the graph for the
symmetrised curvature of any connection of type `(1, 0)`. -/
theorem isClassOf_weightForm_symmetrise (hσ : IsNondegenerateHolomorphicTwoForm σ)
    {W : Jacobi.Space ℂ Empty →ₗ[ℂ] DirectSum ℕ fun k => DolbeaultCohomology (Coord m) X (2 * k)}
    (hW : IsWeightSystem σ W) {Γ : X → Coord m →L[ℂ] Coord m →L[ℂ] Coord m}
    (hΓ : IsConnectionOneZero Γ) {k : ℕ} (D : Jacobi.Diagram (Fin (2 * k)) Empty) (c : Choices D) :
    DolbeaultCohomology.IsClassOf (weightForm σ (symmetrise (thetaForm σ Γ)) D c)
      (W (Jacobi.Space.of ℂ (2 * k) D) k) := by
  obtain ⟨a, ha, hWa⟩ := hW k D _ c
    (isThetaRepresentative_symmetrise hσ (isThetaRepresentative_thetaForm hσ hΓ))
  rw [hWa, DirectSum.lof_eq_of, DirectSum.of_eq_same]
  exact ha

end Checks.SymmetrisedCurvature

end
