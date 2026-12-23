/-
The Chern–Simons three-form of a connection on the total space of its bundle.
-/
import Canon.Lemmas.ChernSimons.Universal.ChernWeilSmooth
import Canon.Lemmas.ChernSimons.Universal.PrimitiveForm
import Canon.Lemmas.Gauge.CurvatureEquivariant
import Canon.Lemmas.Manifold.DifferentialForm.CompLinear

/-!
# The primitive of a connection

The three-form `κ` of a connection is invariant under the group, and on a fundamental vector `X`
it restricts to the differential of the one-form `⟨X, θ⟩`.

## Main results

* `ChernSimons.Universal.pullback_primitiveForm_smul`: invariance.
* `ChernSimons.Universal.primitiveForm_vertical`: `ι_X κ = d ⟨X, θ⟩`.
-/

open Bundle MulOpposite Set
open scoped Manifold ContDiff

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
  {IP : ModelWithCorners ℝ EP HP} {P : PrincipalBundle.{0} G M} [ChartedSpace HP P.E]
  [IsManifold IP ∞ P.E] {hP : P.IsSmooth IM I IP}
  {Θ : ∀ p : P.E, TangentSpace IP p →L[ℝ] GroupLieAlgebra I G}

/-- The form `dθ + ⅓ [θ ∧ θ]` on two vectors. -/
theorem primitiveCurvature_apply
    (Θ : ∀ p : P.E, TangentSpace IP p →L[ℝ] GroupLieAlgebra I G) (p : P.E) (v w : EP) :
    primitiveCurvature IP Θ p ![v, w] = Manifold.extDeriv IP (LieGroup.oneForm Θ) p ![v, w] +
      (3 : ℝ)⁻¹ • (LieGroup.lieBracketCLM I G (Θ p v) (Θ p w) -
        LieGroup.lieBracketCLM I G (Θ p w) (Θ p v)) :=
  congrArg (fun e : E => Manifold.extDeriv IP (LieGroup.oneForm Θ) p ![v, w] + (3 : ℝ)⁻¹ • e)
    (Manifold.wedgeOne_apply_one (LieGroup.lieBracketCLM I G) (LieGroup.oneForm Θ)
      (LieGroup.oneForm Θ) p v w)

/-- A linear map of the Lie algebra that preserves the bracket and the invariant form preserves
the primitive. -/
theorem primitiveForm_comp (pol : LieGroup.InvariantQuadraticForm I G) (L : E →L[ℝ] E)
    (hLB : ∀ a b, LieGroup.lieBracketCLM I G (L a) (L b) = L (LieGroup.lieBracketCLM I G a b))
    (hLP : ∀ a b, pol.trCLM (L a) (L b) = pol.trCLM a b)
    (hΘ : Manifold.IsSmoothForm IP (LieGroup.oneForm Θ)) :
    primitiveForm IP pol (fun p => (L ∘L (Θ p : EP →L[ℝ] E) : EP →L[ℝ] E)) =
      primitiveForm IP pol Θ := by
  let ΘL : ∀ p : P.E, TangentSpace IP p →L[ℝ] GroupLieAlgebra I G :=
    fun p => (L ∘L (Θ p : EP →L[ℝ] E) : EP →L[ℝ] E)
  have h1 : (LieGroup.oneForm ΘL : (p : P.E) → TangentSpace IP p [⋀^Fin 1]→L[ℝ] E) =
      fun p => L.compContinuousAlternatingMap (LieGroup.oneForm Θ p) := rfl
  have h2 : ∀ (p : P.E) (v w : EP), primitiveCurvature IP ΘL p ![v, w] =
      L (primitiveCurvature IP Θ p ![v, w]) := fun p v w => by
    have hd : Manifold.extDeriv IP (LieGroup.oneForm ΘL) p ![v, w] =
        L (Manifold.extDeriv IP (LieGroup.oneForm Θ) p ![v, w]) := by
      rw [h1, Manifold.extDeriv_comp_continuousLinearMap L hΘ p]
      rfl
    refine (primitiveCurvature_apply ΘL p v w).trans
      ((congrArg₂ (fun d e : E => d + (3 : ℝ)⁻¹ • e) hd
        (congrArg₂ (· - ·) (hLB _ _) (hLB _ _))).trans ?_)
    refine Eq.trans ?_ (congrArg L (primitiveCurvature_apply Θ p v w)).symm
    rw [map_add, map_smul, map_sub]
    rfl
  funext p
  refine ContinuousAlternatingMap.ext fun (v : Fin 3 → EP) => ?_
  obtain ⟨a, b, c, rfl⟩ : ∃ a b c, v = ![a, b, c] :=
    ⟨v 0, v 1, v 2, funext fun i => by fin_cases i <;> rfl⟩
  refine (Manifold.wedgeOne_apply_two _ _ _ p a b c).trans
    (Eq.trans ?_ (Manifold.wedgeOne_apply_two _ _ _ p a b c).symm)
  change pol.trCLM (L (Θ p a)) (primitiveCurvature IP ΘL p ![b, c]) -
    pol.trCLM (L (Θ p b)) (primitiveCurvature IP ΘL p ![a, c]) +
    pol.trCLM (L (Θ p c)) (primitiveCurvature IP ΘL p ![a, b]) = _
  refine congrArg₂ (· + ·) (congrArg₂ (· - ·) ?_ ?_) ?_ <;>
    exact (congrArg (pol.trCLM _) (h2 _ _ _)).trans (hLP _ _)

/-- The primitive is natural in smooth maps. -/
theorem primitiveForm_comp_mfderiv (pol : LieGroup.InvariantQuadraticForm I G) {f : P.E → P.E}
    (hf : ContMDiff IP IP ∞ f) (hΘ : Manifold.IsSmoothForm IP (LieGroup.oneForm Θ)) :
    primitiveForm IP pol (fun p => Θ (f p) ∘L mfderiv IP IP f p) =
      Manifold.pullback IP IP f (primitiveForm IP pol Θ) := by
  rw [primitiveForm, primitiveForm, Manifold.pullback_wedgeOne]
  congr 1
  rw [primitiveCurvature, primitiveCurvature, Manifold.pullback_add, Manifold.pullback_smul,
    Manifold.pullback_wedgeOne, ← LieGroup.oneForm_comp_mfderiv, ← Manifold.extDeriv_pullback hΘ hf,
    ← LieGroup.oneForm_comp_mfderiv]

/-- **Invariance**: the primitive of a connection does not change under the group. -/
theorem pullback_primitiveForm_smul (hΘ : P.IsConnection I IP hP Θ)
    (pol : LieGroup.InvariantQuadraticForm I G) (g : G) :
    Manifold.pullback IP IP (fun q : P.E => op g • q) (primitiveForm IP pol Θ) =
      primitiveForm IP pol Θ := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hs := LieGroup.isSmoothForm_oneForm hΘ.contMDiff
  have hR : ContMDiff IP IP ∞ fun q : P.E => op g • q :=
    hP.contMDiff_smul.comp (contMDiff_id.prodMk contMDiff_const)
  rw [← primitiveForm_comp_mfderiv pol hR hs]
  refine Eq.trans ?_ (primitiveForm_comp pol (LieGroup.adjoint I G g⁻¹ : E →L[ℝ] E) (fun a b => ?_)
    (fun a b => ?_) hs)
  · congr 1
    funext q
    exact ContinuousLinearMap.ext fun u => hΘ.equivariant g q u
  · exact (LieGroup.adjoint_lie I g⁻¹ a b).symm
  · refine Eq.trans (congrArg pol.1 (funext fun i => ?_)) (pol.2.2 g⁻¹ ![a, b])
    fin_cases i <;> rfl

/-- The form `⟨X, θ⟩`. -/
def pairingForm (pol : LieGroup.InvariantQuadraticForm I G) (X : E)
    (Θ : ∀ p : P.E, TangentSpace IP p →L[ℝ] GroupLieAlgebra I G) :
    (p : P.E) → TangentSpace IP p [⋀^Fin 1]→L[ℝ] ℝ :=
  fun p => (pol.trCLM X).compContinuousAlternatingMap (LieGroup.oneForm Θ p)

/-- The form `⟨X, θ⟩` of a smooth one-form is smooth. -/
theorem isSmoothForm_pairingForm (pol : LieGroup.InvariantQuadraticForm I G) (X : E)
    (hΘ : Manifold.IsSmoothForm IP (LieGroup.oneForm Θ)) :
    Manifold.IsSmoothForm IP (pairingForm pol X Θ) := fun x =>
  ((ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ EP E ℝ (Fin 1)
    (pol.trCLM X)).contDiff.comp_contDiffOn (hΘ x)).congr fun z _ => by ext v; rfl

/-- **On a fundamental vector** the primitive of a connection is `d ⟨X, θ⟩`. -/
theorem primitiveForm_vertical (hΘ : P.IsConnection I IP hP Θ)
    (pol : LieGroup.InvariantQuadraticForm I G) (p : P.E) (X : GroupLieAlgebra I G) (v w : EP) :
    primitiveForm IP pol Θ p ![(mfderiv I IP (fun a : G => op a • p) 1 X : EP), v, w] =
      Manifold.extDeriv IP (pairingForm pol X Θ) p ![v, w] := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hs := LieGroup.isSmoothForm_oneForm hΘ.contMDiff
  set B := LieGroup.lieBracketCLM I G
  set xv : EP := mfderiv I IP (fun a : G => op a • p) 1 X
  have hx : @id E (Θ p xv) = @id E X := hΘ.vertical p X
  have hd : ∀ u : EP, Manifold.extDeriv IP (LieGroup.oneForm Θ) p ![xv, u] = -B X (Θ p u) := by
    intro u
    have h := curvatureForm_eq_extDeriv Θ p xv u
    have h0 : @id E (LieGroup.curvatureForm I IP Θ p xv u) = 0 := hΘ.curvatureForm_vertical p X u
    rw [h0] at h
    rw [eq_neg_iff_add_eq_zero]
    refine Eq.trans ?_ h.symm
    exact congrArg (fun e : E => _ + B e (Θ p u)) hx.symm
  have hc : ∀ u : EP, primitiveCurvature IP Θ p ![xv, u] = -((3 : ℝ)⁻¹ • B X (Θ p u)) := by
    intro u
    have key : ∀ x y t : E, t = x → -B x y + (3 : ℝ)⁻¹ • (B t y - B y t) =
        -((3 : ℝ)⁻¹ • B x y) := by
      rintro x y t rfl
      rw [lieBracketCLM_skew t y]
      module
    exact (primitiveCurvature_apply Θ p xv u).trans
      ((congrArg (fun d : E => d + _) (hd u)).trans (key _ _ _ hx))
  have halg : ∀ x a b d : E, pol.trCLM x (d + (3 : ℝ)⁻¹ • (B a b - B b a)) -
      pol.trCLM a (-((3 : ℝ)⁻¹ • B x b)) + pol.trCLM b (-((3 : ℝ)⁻¹ • B x a)) =
      pol.trCLM x d := by
    intro x a b d
    rw [lieBracketCLM_skew a b]
    simp only [map_add, map_sub, map_neg, map_smul, smul_eq_mul]
    have e1 : pol.trCLM a (B x b) = -pol.trCLM x (B a b) := by
      rw [trCLM_lie, lieBracketCLM_skew x a, map_neg, neg_apply, ← trCLM_lie]
    have e2 : pol.trCLM b (B x a) = pol.trCLM x (B a b) := by
      rw [trCLM_comm, ← trCLM_lie]
    linear_combination (3 : ℝ)⁻¹ * e1 - (3 : ℝ)⁻¹ * e2
  refine (Manifold.wedgeOne_apply_two _ _ _ p xv v w).trans ?_
  refine (congrArg₂ (· + ·) (congrArg₂ (· - ·) (congrArg₂ (fun t c : E => pol.trCLM t c) hx
    (primitiveCurvature_apply Θ p v w)) (congrArg (pol.trCLM _) (hc w)))
      (congrArg (pol.trCLM _) (hc v))).trans ((halg _ _ _ _).trans ?_)
  unfold pairingForm
  rw [Manifold.extDeriv_comp_continuousLinearMap _ hs p]
  rfl

end ChernSimons.Universal
