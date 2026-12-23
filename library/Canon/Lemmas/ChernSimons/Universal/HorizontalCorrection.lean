/-
The correction of an invariant primitive to a basic form.
-/
import Canon.Geometry.Manifold.ChernSimons.Connection
import Canon.Lemmas.ChernSimons.Universal.ChernWeilSmooth
import Canon.Lemmas.ChernSimons.Universal.GroupAverage
import Canon.Lemmas.Manifold.DifferentialForm.FunctionWedge

/-!
# The horizontal correction

On the total space of a bundle with a connection `Θ` let `ν_X` be an equivariant linear family
of one-forms that is antisymmetric on fundamental vectors.  The two-form
`ρ (u, v) = ν_{Θu} v - ν_{Θv} u - ν_{Θu} ((Θv)^♯)` is invariant and has `ι_X ρ = ν_X`.  An
invariant form `β` with `ι_X β = d ν_X` thus becomes invariant and horizontal on adding `dρ`.

## Main results

* `ChernSimons.Universal.exists_horizontalCorrection`: the form `ρ`.
* `ChernSimons.Universal.exists_basic_add_extDeriv`: the corrected form.
-/

open MulOpposite Set Filter Manifold
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace ChernSimons.Universal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {G : Type} [TopologicalSpace G]
  [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {EM : Type} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type} [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ EM HM} {M : Type} [TopologicalSpace M] [ChartedSpace HM M]
  [IsManifold IM ∞ M]
  {EP : Type} [NormedAddCommGroup EP] [NormedSpace ℝ EP] {HP : Type} [TopologicalSpace HP]
  {IP : ModelWithCorners ℝ EP HP} [IP.Boundaryless] {P : PrincipalBundle.{0} G M}
  [ChartedSpace HP P.E] [IsManifold IP ∞ P.E] {hP : P.IsSmooth IM I IP}
  {Θ : ∀ p : P.E, TangentSpace IP p →L[ℝ] GroupLieAlgebra I G}
  (hΘ : P.IsConnection I IP hP Θ)
  (ν : GroupLieAlgebra I G →ₗ[ℝ] ((p : P.E) → TangentSpace IP p [⋀^Fin 1]→L[ℝ] ℝ))
  (hν : ∀ X, IsSmoothForm IP (ν X))
  (heq : ∀ (g : G) (X : GroupLieAlgebra I G),
    pullback IP IP (fun p : P.E => op g • p) (ν X) = ν (LieGroup.adjoint I G g X))
  (hskew : ∀ (X Y : GroupLieAlgebra I G) (p : P.E),
    interiorProduct I IP Y (ν X) p Fin.elim0 + interiorProduct I IP X (ν Y) p Fin.elim0 = 0)

include hΘ hν heq hskew

/-- **The horizontal correction**: an invariant two-form whose contractions are the given
family. -/
theorem exists_horizontalCorrection :
    ∃ ρ : (p : P.E) → TangentSpace IP p [⋀^Fin 2]→L[ℝ] ℝ, IsSmoothForm IP ρ ∧
      IsInvariantForm G IP ρ ∧ ∀ X, interiorProduct I IP X ρ = ν X := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hact : ContMDiff (IP.prod I) IP ∞ fun x : P.E × G => op x.2 • x.1 := hP.contMDiff_smul
  -- coordinates of the connection
  let b := Module.finBasis ℝ E
  let b' : Fin (Module.finrank ℝ E) → GroupLieAlgebra I G := fun i => b i
  let c : Fin (Module.finrank ℝ E) → E →L[ℝ] ℝ := fun i =>
    LinearMap.toContinuousLinearMap (b.coord i)
  let θ : Fin (Module.finrank ℝ E) → (p : P.E) → TangentSpace IP p [⋀^Fin 1]→L[ℝ] ℝ := fun i p =>
    (c i).compContinuousAlternatingMap (LieGroup.oneForm Θ p)
  have hθ : ∀ i, IsSmoothForm IP (θ i) := fun i x =>
    ((ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ EP E ℝ (Fin 1)
      (c i)).contDiff.comp_contDiffOn (LieGroup.isSmoothForm_oneForm hΘ.contMDiff x)).congr
      fun z _ => by ext v; rfl
  -- values of the family on a vector and on fundamental vectors
  let N : P.E → GroupLieAlgebra I G → EP → ℝ := fun p Z v => ν Z p ![v]
  let F : P.E → GroupLieAlgebra I G → GroupLieAlgebra I G → ℝ := fun p Z W =>
    N p Z (orbitVector I IP p W)
  have hNadd : ∀ p Z Z' v, N p (Z + Z') v = N p Z v + N p Z' v := fun p Z Z' v => by
    simp only [N, map_add]
    rfl
  have hNsmul : ∀ p (r : ℝ) Z v, N p (r • Z) v = r * N p Z v := fun p r Z v => by
    simp only [N, map_smul]
    rfl
  let NL : P.E → EP → E →ₗ[ℝ] ℝ := fun p v =>
    { toFun := fun e => N p e v
      map_add' := fun e e' => hNadd p e e' v
      map_smul' := fun r e => hNsmul p r e v }
  have hFadd : ∀ p Z W W', F p Z (W + W') = F p Z W + F p Z W' := fun p Z W W' => by
    simp only [F, N, map_add]
    exact (show EP [⋀^Fin 1]→L[ℝ] ℝ from ν Z p).map_vecCons_add ![] _ _
  have hFsmul : ∀ p (r : ℝ) Z W, F p Z (r • W) = r * F p Z W := fun p r Z W => by
    simp only [F, N, map_smul]
    exact (show EP [⋀^Fin 1]→L[ℝ] ℝ from ν Z p).map_vecCons_smul ![] r _
  let FL : P.E → GroupLieAlgebra I G → E →ₗ[ℝ] ℝ := fun p Z =>
    { toFun := fun e => F p Z e
      map_add' := fun e e' => hFadd p Z e e'
      map_smul' := fun r e => hFsmul p r Z e }
  have hFskew : ∀ p Z W, F p Z W = -F p W Z := fun p Z W => by
    have h := hskew Z W p
    rw [interiorProduct_apply, interiorProduct_apply] at h
    have e : ∀ (X : GroupLieAlgebra I G) (u : EP),
        ν X p (Matrix.vecCons u Fin.elim0) = N p X u := fun X u =>
      congrArg (ν X p) (funext fun i => by fin_cases i; rfl)
    rw [e, e] at h
    exact eq_neg_of_add_eq_zero_left h
  -- the form
  let f : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → P.E → ℝ := fun i j p =>
    interiorProduct I IP (b' j) (ν (b' i)) p Fin.elim0
  have hf : ∀ i j, ContMDiff IP 𝓘(ℝ, ℝ) ∞ (f i j) := fun i j => by
    refine (isSmoothForm_constOfIsEmpty_iff _).1 ?_
    convert isSmoothForm_interiorProduct hact (hν (b' i)) (b' j) using 1
    funext p
    ext v
    exact congrArg (interiorProduct I IP (b' j) (ν (b' i)) p) (Subsingleton.elim Fin.elim0 v)
  let ρ : (p : P.E) → TangentSpace IP p [⋀^Fin 2]→L[ℝ] ℝ :=
    ∑ i, (wedgeOne IP (ContinuousLinearMap.mul ℝ ℝ) (θ i) (ν (b' i)) -
      (2 : ℝ)⁻¹ • ∑ j, fun p => f i j p • wedgeOne IP (ContinuousLinearMap.mul ℝ ℝ) (θ i) (θ j) p)
  have hρ : IsSmoothForm IP ρ :=
    Submodule.sum_mem (smoothForms IP P.E 2) fun i _ =>
      Submodule.sub_mem _ ((hθ i).wedgeOne _ (hν (b' i))) (Submodule.smul_mem _ _
        (Submodule.sum_mem _ fun j _ => IsSmoothForm.fun_smul (hf i j) ((hθ i).wedgeOne _ (hθ j))))
  have hval : ∀ (p : P.E) (u v : EP), ρ p ![u, v] =
      N p (Θ p u) v - N p (Θ p v) u - F p (Θ p u) (Θ p v) := by
    intro p u v
    have hN : ∀ (a : E) (w : EP), ∑ i, c i a * N p (b' i) w = N p a w := fun a w => by
      have h := congrArg (NL p w) (b.sum_repr a)
      rw [map_sum] at h
      simp only [map_smul, smul_eq_mul] at h
      exact h
    have hF : ∀ a d : E, ∑ i, ∑ j, c i a * c j d * F p (b' i) (b' j) = F p a d := fun a d => by
      have h2 : ∀ Z, ∑ j, c j d * F p Z (b' j) = F p Z d := fun Z => by
        have h := congrArg (FL p Z) (b.sum_repr d)
        rw [map_sum] at h
        simp only [map_smul, smul_eq_mul] at h
        exact h
      simp only [mul_assoc, ← Finset.mul_sum, h2]
      exact hN a (orbitVector I IP p d)
    have hterm : ∀ i, (wedgeOne IP (ContinuousLinearMap.mul ℝ ℝ) (θ i) (ν (b' i)) -
        (2 : ℝ)⁻¹ • ∑ j, fun p =>
          f i j p • wedgeOne IP (ContinuousLinearMap.mul ℝ ℝ) (θ i) (θ j) p) p ![u, v] =
        (c i (Θ p u) * N p (b' i) v - c i (Θ p v) * N p (b' i) u) -
          (2 : ℝ)⁻¹ * ∑ j, (c i (Θ p u) * c j (Θ p v) * F p (b' i) (b' j) -
            c i (Θ p v) * c j (Θ p u) * F p (b' i) (b' j)) := fun i => by
      show wedgeOne IP _ (θ i) (ν (b' i)) p ![u, v] - (2 : ℝ)⁻¹ * (∑ j, fun p =>
        f i j p • wedgeOne IP (ContinuousLinearMap.mul ℝ ℝ) (θ i) (θ j) p :
          (p : P.E) → TangentSpace IP p [⋀^Fin 2]→L[ℝ] ℝ) p ![u, v] = _
      rw [sum_form_apply]
      refine congrArg₂ (fun x y : ℝ => x - (2 : ℝ)⁻¹ * y) (wedgeOne_apply_one _ _ _ p u v)
        (Finset.sum_congr rfl fun j _ => ?_)
      refine (congrArg (f i j p * ·) (wedgeOne_apply_one _ (θ i) (θ j) p u v)).trans ?_
      have e : f i j p = F p (b' i) (b' j) :=
        congrArg (ν (b' i) p) (funext fun l => by fin_cases l; rfl)
      rw [e]
      show F p (b' i) (b' j) * (c i (Θ p u) * c j (Θ p v) - c i (Θ p v) * c j (Θ p u)) = _
      ring
    refine (sum_form_apply Finset.univ _ p _).trans ?_
    rw [Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum]
    simp only [Finset.sum_sub_distrib]
    refine (congrArg₂ (fun x y : ℝ => x - (2 : ℝ)⁻¹ * y) (congrArg₂ (fun x y : ℝ => x - y)
      (hN (Θ p u) v) (hN (Θ p v) u)) (congrArg₂ (fun x y : ℝ => x - y) (hF (Θ p u) (Θ p v))
        (hF (Θ p v) (Θ p u)))).trans ?_
    have := hFskew p (Θ p v) (Θ p u)
    linarith
  have htwo : ∀ (p : P.E) (w : Fin 2 → EP), w = ![w 0, w 1] := fun p w =>
    funext fun i => by fin_cases i <;> rfl
  refine ⟨ρ, hρ, fun g => ?_, fun X => ?_⟩
  · funext p
    refine ContinuousAlternatingMap.ext fun (w : Fin 2 → EP) => ?_
    let R : EP →L[ℝ] EP := mfderiv IP IP (fun q : P.E => op g • q) p
    have hN : ∀ (Z : GroupLieAlgebra I G) (x : EP),
        N (op g • p) (LieGroup.adjoint I G g⁻¹ Z) (R x) = N p Z x := fun Z x => by
      have h := congrArg (fun α => α p ![x]) (heq g (LieGroup.adjoint I G g⁻¹ Z))
      have h2 := adjoint_inv_adjoint_apply (I := I) g⁻¹ Z
      rw [inv_inv] at h2
      rw [h2] at h
      refine Eq.trans ?_ h
      exact congrArg (ν _ (op g • p)) (funext fun i => by fin_cases i; rfl)
    show ρ (op g • p) (fun i => R (w i)) = ρ p w
    rw [htwo p w]
    refine (congrArg (ρ (op g • p)) (show (fun i => R (![w 0, w 1] i)) = ![R (w 0), R (w 1)] from
      funext fun i => by fin_cases i <;> rfl)).trans ?_
    refine (hval _ _ _).trans (Eq.trans ?_ (hval p (w 0) (w 1)).symm)
    have he : ∀ x : EP, Θ (op g • p) (R x) = LieGroup.adjoint I G g⁻¹ (Θ p x) :=
      fun x => hΘ.equivariant g p x
    refine congrArg₂ (fun x y : ℝ => x - y) (congrArg₂ (fun x y : ℝ => x - y)
      ((congrArg (fun Z => N (op g • p) Z (R (w 1))) (he (w 0))).trans (hN _ _))
      ((congrArg (fun Z => N (op g • p) Z (R (w 0))) (he (w 1))).trans (hN _ _))) ?_
    refine (congrArg₂ (F (op g • p)) (he (w 0)) (he (w 1))).trans ?_
    exact (congrArg (N (op g • p) _)
      (mfderiv_translate_orbitVector hact g p (Θ p (w 1))).symm).trans (hN _ _)
  · funext p
    refine ContinuousAlternatingMap.ext fun (w : Fin 1 → EP) => ?_
    refine (interiorProduct_apply X ρ p w).trans ?_
    refine (congrArg (ρ p) (show Matrix.vecCons (orbitVector I IP p X) w =
      ![orbitVector I IP p X, w 0] from funext fun i => by fin_cases i <;> rfl)).trans ?_
    refine (hval _ _ _).trans ?_
    have hX : Θ p (orbitVector I IP p X) = X := hΘ.vertical p X
    refine (congrArg (fun Z => N p Z (w 0) - N p (Θ p (w 0)) (orbitVector I IP p X) -
      F p Z (Θ p (w 0))) hX).trans ?_
    have h := hFskew p (Θ p (w 0)) X
    have e : N p X (w 0) = ν X p w := congrArg (ν X p) (funext fun i => by fin_cases i; rfl)
    show N p X (w 0) - F p (Θ p (w 0)) X - F p X (Θ p (w 0)) = _
    linarith

/-- **The basic correction**: an invariant form `β` with `ι_X β = d ν_X` differs by an exact
form from an invariant form that vanishes on fundamental vectors. -/
theorem exists_basic_add_extDeriv {β : (p : P.E) → TangentSpace IP p [⋀^Fin 3]→L[ℝ] ℝ}
    (hβinv : IsInvariantForm G IP β) (hνβ : ∀ X, extDeriv IP (ν X) = interiorProduct I IP X β) :
    ∃ ρ : (p : P.E) → TangentSpace IP p [⋀^Fin 2]→L[ℝ] ℝ, IsSmoothForm IP ρ ∧
      IsInvariantForm G IP (β + extDeriv IP ρ) ∧
      ∀ X : GroupLieAlgebra I G, interiorProduct I IP X (β + extDeriv IP ρ) = 0 := by
  have hact : ContMDiff (IP.prod I) IP ∞ fun x : P.E × G => op x.2 • x.1 := hP.contMDiff_smul
  obtain ⟨ρ, hρ, hρinv, hιρ⟩ := exists_horizontalCorrection hΘ ν hν heq hskew
  refine ⟨ρ, hρ, fun g => ?_, fun X => ?_⟩
  · rw [pullback_add, hβinv g, (IsInvariantForm.extDeriv hact hρinv hρ) g]
  · have h := extDeriv_interiorProduct hact hρ hρinv X
    rw [hιρ, hνβ] at h
    funext p
    ext v
    have h2 := congrArg (fun α => α p v) h
    show β p (Matrix.vecCons _ v) + extDeriv IP ρ p (Matrix.vecCons _ v) = 0
    exact eq_neg_iff_add_eq_zero.1 h2

end ChernSimons.Universal
