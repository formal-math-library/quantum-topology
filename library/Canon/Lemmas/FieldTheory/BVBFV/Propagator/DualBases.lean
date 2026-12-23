/-
The derivative of a propagator in any dual bases of the residual fields.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Propagator.CrossPeriods

/-!
# The dual bases in the derivative of a propagator

The derivative of a propagator is a sum over dual bases of `H(M, ∂₁M)` and `H(M, ∂₂M)`.  The sum
is the same for all dual bases.

## Main results

* `Module.Basis.sum_apply_eq_of_dual`: a bilinear map has the same sum over all dual bases.
* `BVBFV.PolarisedManifold.crossForm_eq_of_dual`: the kernel of the residual fields does not depend
  on the dual bases.
* `BVBFV.IsPropagator.extDeriv_eq_sum`: the derivative of a propagator in given dual bases.
-/

open Module
open scoped Manifold ContDiff
open Manifold Manifold.LocalCohomology

set_option maxSynthPendingDepth 3

/-- The sum of the values of a bilinear map on the pairs of two bases dual for a pairing is the
same for all such bases. -/
theorem Module.Basis.sum_apply_eq_of_dual {R ι κ V W U : Type*} [CommRing R] [Fintype ι]
    [DecidableEq ι] [Fintype κ] [DecidableEq κ] [AddCommGroup V] [Module R V] [AddCommGroup W]
    [Module R W] [AddCommGroup U] [Module R U] (Φ : W →ₗ[R] V →ₗ[R] R) (B : V →ₗ[R] W →ₗ[R] U)
    {e : Basis ι R V} {f : Basis ι R W} {e' : Basis κ R V} {f' : Basis κ R W}
    (h : ∀ i j, Φ (f i) (e j) = if i = j then 1 else 0)
    (h' : ∀ i j, Φ (f' i) (e' j) = if i = j then 1 else 0) :
    ∑ i, B (e i) (f i) = ∑ k, B (e' k) (f' k) := by
  have he (i) : e i = ∑ k, Φ (f' k) (e i) • e' k := by
    have hk (k) : e'.coord k = Φ (f' k) := e'.ext fun l => by
      simp [h', Finsupp.single_apply, eq_comm]
    simp_rw [← hk, Basis.coord_apply, Basis.sum_repr]
  have hf (k) : f' k = ∑ i, Φ (f' k) (e i) • f i := by
    have hi (i) : Φ (f' k) (e i) = f.repr (f' k) i :=
      LinearMap.congr_fun (f.ext fun l => by simp [h, Finsupp.single_apply] :
        Φ.flip (e i) = f.coord i) (f' k)
    simp_rw [hi, Basis.sum_repr]
  calc ∑ i, B (e i) (f i) = ∑ i, ∑ k, Φ (f' k) (e i) • B (e' k) (f i) :=
        Finset.sum_congr rfl fun i _ => by
          conv_lhs => rw [he i]
          simp
    _ = ∑ k, ∑ i, Φ (f' k) (e i) • B (e' k) (f i) := Finset.sum_comm
    _ = ∑ k, B (e' k) (f' k) := Finset.sum_congr rfl fun k _ => by
          conv_rhs => rw [hf k]
          simp

noncomputable section

namespace BVBFV

variable {n : ℕ} {P : PolarisedManifold n}
  {repA : ∀ p, P.cohomologyA p →ₗ[ℝ] P.closedA p} {repB : ∀ p, P.cohomologyB p →ₗ[ℝ] P.closedB p}
  {r r' : Fin (n + 2) → ℕ} {eA : ∀ p : Fin (n + 2), Basis (Fin (r p)) ℝ (P.cohomologyA p)}
  {eB : ∀ p : Fin (n + 2), Basis (Fin (r p)) ℝ (P.cohomologyB (n + 1 - p))}
  {eA' : ∀ p : Fin (n + 2), Basis (Fin (r' p)) ℝ (P.cohomologyA p)}
  {eB' : ∀ p : Fin (n + 2), Basis (Fin (r' p)) ℝ (P.cohomologyB (n + 1 - p))}

/-- The kernel of the residual fields does not depend on the dual bases. -/
theorem PolarisedManifold.crossForm_eq_of_dual (hA : ∀ p x, P.classA p (repA p x) = x)
    (hB : ∀ p x, P.classB p (repB p x) = x)
    (hd : ∀ p i j, P.wedgeIntegral (repB _ (eB p i)).1.1 (repA _ (eA p j)).1.1 =
      if i = j then 1 else 0)
    (hd' : ∀ p i j, P.wedgeIntegral (repB _ (eB' p i)).1.1 (repA _ (eA' p j)).1.1 =
      if i = j then 1 else 0) :
    crossForm (fun p i => repA _ (eA p i)) (fun p i => repB _ (eB p i)) =
      crossForm (fun p i => repA _ (eA' p i)) fun p i => repB _ (eB' p i) := by
  refine Finset.sum_congr rfl fun p _ => congrArg _ ?_
  obtain ⟨Φ, hΦ⟩ := P.exists_cohomologyPairing (p : ℕ) (n + 1 - p)
  have hdeg : (p : ℕ) + (n + 1 - p) = n + 1 := by omega
  funext x
  refine ContinuousAlternatingMap.ext fun w => ?_
  simp only [Finset.sum_apply, ContinuousAlternatingMap.sum_apply]
  refine Basis.sum_apply_eq_of_dual Φ (LinearMap.mk₂ ℝ
    (fun a b => castForm hdeg (externalWedge (repA p a).1.1 (repB _ b).1.1) x w)
    (fun a a' b => ?_) (fun c a b => ?_) (fun a b b' => ?_) fun c a b => ?_)
    (fun i j => ?_) fun i j => ?_
  · simp only [castForm_apply, map_add]
    exact DFunLike.congr_fun (congrFun (externalWedge_add_left _ _ _) x) _
  · simp only [castForm_apply, map_smul]
    exact DFunLike.congr_fun (congrFun (externalWedge_smul_left _ _ _) x) _
  · simp only [castForm_apply, map_add]
    exact DFunLike.congr_fun (congrFun (externalWedge_add_right _ _ _) x) _
  · simp only [castForm_apply, map_smul]
    exact DFunLike.congr_fun (congrFun (externalWedge_smul_right _ _ _) x) _
  · rw [← hd p i j, ← hΦ, hA, hB]
  · rw [← hd' p i j, ← hΦ, hA, hB]

/-- The derivative of a propagator is the sum of its definition for any dual bases. -/
theorem IsPropagator.extDeriv_eq_sum {η : P.PairForm n} (h : IsPropagator P repA repB η)
    (hA : ∀ p x, P.classA p (repA p x) = x) (hB : ∀ p x, P.classB p (repB p x) = x)
    (hd : ∀ p i j, P.wedgeIntegral (repB _ (eB p i)).1.1 (repA _ (eA p j)).1.1 =
      if i = j then 1 else 0) {x : P.M × P.M} (hx : x.1 ≠ x.2)
    (w : Fin (n + 1) → TangentSpace ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) x) :
    extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) η x w =
      ∑ p : Fin (n + 2), (-1) ^ (n + (n + 1) * (p : ℕ)) * ∑ i,
        crossValue ((repA _ (eA p i)).1.1 x.1) ((repB _ (eB p i)).1.1 x.2) w := by
  obtain ⟨r', eA', eB', hd', hη⟩ := h.exists_bases
  rw [hη x hx, PolarisedManifold.crossForm_eq_of_dual hA hB hd' hd, crossForm_apply]

end BVBFV
