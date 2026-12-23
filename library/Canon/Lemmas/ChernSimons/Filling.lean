/-
The Chern–Simons class of a filling over which the bundle has a section.
-/
import Canon.Lemmas.ChernSimons.CurvatureSquare
import Canon.Lemmas.FurtherTheory.ChernSimons.ExplicitForm
import Canon.Lemmas.Manifold.DeRhamHomotopy
import Canon.Lemmas.Manifold.Integral.BoundaryStokes

/-!
# Fillings with a section

Over a compact four-manifold with boundary the square of the curvature of a connection on a bundle
with a section is the exterior derivative of the Chern–Simons form pulled back by the section.  By
Stokes' theorem its integral is that of the Chern–Simons form over the boundary.  Hence the
Chern–Simons class of a connection on a three-manifold, computed on a filling over which a section
extends, is the integral of the Chern–Simons form of the connection.

## Main results

* `PrincipalBundle.integral_curvatureSquareForm_eq`: Stokes' theorem for the square of the
  curvature.
* `PrincipalBundle.chernSimonsViaBounding_eq_of_section`: the class of a filling with a section.
-/

open Manifold
open scoped Manifold ContDiff Real

set_option maxSynthPendingDepth 3

noncomputable section

namespace PrincipalBundle

open ChernSimons.CurvatureSquare

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {G : Type} [TopologicalSpace G]
  [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {κ : LinearMap.BilinForm ℝ (GroupLieAlgebra I G)}

section Form

variable {H₄ : Type} [TopologicalSpace H₄] {J : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 4)) H₄}
  {X : Type} [TopologicalSpace X] [ChartedSpace H₄ X] [IsManifold J ∞ X]
  {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {Q : PrincipalBundle.{0} G X} [ChartedSpace H' Q.E]
  [IsManifold I' ∞ Q.E] {hQ : Q.IsSmooth J I I'}

/-- The square of the curvature on the base is pulled back by a section. -/
theorem curvatureSquareForm_eq_pullback (hs : κ.IsSymm)
    (hκ : ∀ (g : G) (a b : GroupLieAlgebra I G),
      κ (LieGroup.adjoint I G g a) (LieGroup.adjoint I G g b) = κ a b)
    (Θ : Q.connections I I' hQ) {t : X → Q.E} (ht : ContMDiff J I' ∞ t)
    (hproj : ∀ x, Q.proj (t x) = x) :
    Q.curvatureSquareForm I J I' κ Θ = pullback J I' t
      (LieGroup.invariantForms.chernWeilForm I I' (p := 2) (invariantForm κ hs hκ) Θ.1) := by
  refine funext fun x => ContinuousAlternatingMap.ext fun v => ?_
  have hd : ∀ i, mfderiv I' J Q.proj (t x) (mfderiv J I' t x (v i)) = v i := fun i => by
    refine (mfderiv_comp_apply x (hQ.contMDiff_proj.mdifferentiableAt (by simp))
      (ht.mdifferentiableAt (by simp)) (v i)).symm.trans ?_
    rw [show Q.proj ∘ t = id from funext hproj, mfderiv_id]
    rfl
  have key : ∀ y, y = x → Q.curvatureSquareForm I J I' κ Θ y v =
      Q.curvatureSquareForm I J I' κ Θ x v := by
    rintro y rfl
    rfl
  refine (key _ (hproj x)).symm.trans (Eq.trans ?_
    (((curvatureSquareForm_apply hs hκ Θ (t x) fun i => mfderiv J I' t x (v i)).trans
      (curvatureSquare_eq hs hκ Θ (t x) _)).trans (pullback_apply _ _ _ _).symm))
  exact congrArg (Q.curvatureSquareForm I J I' κ Θ (Q.proj (t x))) (funext fun i => (hd i).symm)

/-- The square of the curvature on the base is the derivative of the Chern–Simons form pulled back
by a section. -/
theorem curvatureSquareForm_eq_extDeriv (hs : κ.IsSymm)
    (hκ : ∀ (g : G) (a b : GroupLieAlgebra I G),
      κ (LieGroup.adjoint I G g a) (LieGroup.adjoint I G g b) = κ a b)
    (Θ : Q.connections I I' hQ) {t : X → Q.E} (ht : ContMDiff J I' ∞ t)
    (hproj : ∀ x, Q.proj (t x) = x) :
    Q.curvatureSquareForm I J I' κ Θ = Manifold.extDeriv J
      (pullback J I' t (Q.chernSimonsForm I I' (k := 1) (invariantForm κ hs hκ) Θ)) := by
  rw [pullback_chernSimonsForm_eq_primitiveForm _ Θ ht,
    ChernSimons.Universal.extDeriv_primitiveForm _ (IsConnection.isSmoothForm_comp_mfderiv Θ.2 ht),
    curvatureSquareForm_eq_pullback hs hκ Θ ht hproj]
  exact (LieGroup.chernWeilForm_comp_mfderiv ht (p := 2) (invariantForm κ hs hκ)
    fun p => LieGroup.differentiableWithinAt_formInChart Θ.2.contMDiff p).symm

end Form

section Filling

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] {oM : Manifold.Orientation (𝓡 3) M}
  {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {P : PrincipalBundle.{0} G M} [ChartedSpace H' P.E]
  [IsManifold I' ∞ P.E] {hP : P.IsSmooth (𝓡 3) I I'} {A : P.connections I I' hP}

/-- **Stokes' theorem for a filling with a section**: the integral of the square of the curvature
is that of the Chern–Simons form over the boundary. -/
theorem integral_curvatureSquareForm_eq (hs : κ.IsSymm)
    (hκ : ∀ (g : G) (a b : GroupLieAlgebra I G),
      κ (LieGroup.adjoint I G g a) (LieGroup.adjoint I G g b) = κ a b)
    (B : BoundingExtension.{0, 0} I oM A) {t : B.X → B.bundle.E}
    (ht : ContMDiff (𝓡∂ 4) ((𝓡∂ 4).prod I) ∞ t) (hproj : ∀ x, B.bundle.proj (t x) = x)
    {s : M → P.E} (hsm : ContMDiff (𝓡 3) I' ∞ s) (hst : ∀ m, B.lift (s m) = t (B.incl m)) :
    Manifold.integral (𝓡∂ 4) B.orientation
        (B.bundle.curvatureSquareForm I (𝓡∂ 4) ((𝓡∂ 4).prod I) κ B.connection) =
      Manifold.integral (𝓡 3) oM
        (pullback (𝓡 3) I' s (P.chernSimonsForm I I' (k := 1) (invariantForm κ hs hκ) A)) := by
  rw [curvatureSquareForm_eq_extDeriv hs hκ B.connection ht hproj]
  let _ : ChartedSpace (EuclideanHalfSpace (3 + 1)) B.X := B.chartedSpace
  have _ : IsManifold (𝓡∂ (3 + 1)) ∞ B.X := B.isManifold
  refine (Orientation.IsBoundary.integral_extDeriv_eq (k := 3) B.isBoundary B.contMDiff_incl
    (isSmoothForm_pullback_chernSimonsForm _ B.connection ht)).trans
      (congrArg (Manifold.integral (𝓡 3) oM) ?_)
  have hlift : ContMDiff (𝓡 3) ((𝓡∂ 4).prod I) ∞ (B.lift ∘ s) := B.contMDiff_lift.comp hsm
  refine (pullback_comp (ht.mdifferentiable (by simp))
    (B.contMDiff_incl.mdifferentiable (by simp)) _).symm.trans ?_
  rw [show t ∘ B.incl = B.lift ∘ s from funext fun m => (hst m).symm,
    pullback_chernSimonsForm_eq_primitiveForm _ B.connection hlift,
    pullback_chernSimonsForm_eq_primitiveForm _ A hsm]
  congr 1
  funext m
  refine ContinuousLinearMap.ext fun v => ?_
  refine Eq.trans ?_ (B.connection_lift (s m) (mfderiv (𝓡 3) I' s m v))
  exact congrArg (B.connection.1 (B.lift (s m))) (mfderiv_comp_apply m
    (B.contMDiff_lift.mdifferentiableAt (by simp)) (hsm.mdifferentiableAt (by simp)) v)

/-- **The Chern–Simons class of a filling with a section** is the integral of the Chern–Simons form
of the connection. -/
theorem chernSimonsViaBounding_eq_of_section [CompactSpace G] (hκ : IsNormalisedForm.{0} I κ)
    (k : ℤ) (B : BoundingExtension.{0, 0} I oM A) {t : B.X → B.bundle.E}
    (ht : ContMDiff (𝓡∂ 4) ((𝓡∂ 4).prod I) ∞ t) (hproj : ∀ x, B.bundle.proj (t x) = x)
    {s : M → P.E} (hsm : ContMDiff (𝓡 3) I' ∞ s) (hst : ∀ m, B.lift (s m) = t (B.incl m)) :
    chernSimonsViaBounding κ hκ k B =
      ((k * (Manifold.integral (𝓡 3) oM (pullback (𝓡 3) I' s (P.chernSimonsForm I I' (k := 1)
        (invariantForm κ hκ.isSymm hκ.adjoint_invariant) A)) / (8 * π ^ 2)) : ℝ) :
          AddCircle (1 : ℝ)) := by
  rw [chernSimonsViaBounding, characteristicNumber, integral_curvatureSquareForm_eq hκ.isSymm
    hκ.adjoint_invariant B ht hproj hsm hst]

end Filling

end PrincipalBundle
