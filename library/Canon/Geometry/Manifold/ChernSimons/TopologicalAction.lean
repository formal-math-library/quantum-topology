import Canon.Geometry.Manifold.ChernSimons.Functional
import Canon.Geometry.Manifold.ChernSimons.Form
import Canon.AlgebraicTopology.Cohomology.Transgression
import Canon.AlgebraicTopology.SingularHomology.Chains

/-!
# Descending the Chern–Weil form to the base

The Chern–Weil four-form of a connection lives on the total space of a principal bundle. This file
names the corresponding four-form on the base, which serves as an auxiliary ingredient for the
Chern–Simons action.

* `PrincipalBundle.chernWeilForm`: the Chern–Weil four-form of a connection, as a form on the base.
-/

open MulOpposite Set
open CategoryTheory Simplicial
open scoped Manifold ContDiff Real

noncomputable section

universe u

namespace PrincipalBundle

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {EX HX : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX] [TopologicalSpace HX]
  (IX : ModelWithCorners ℝ EX HX)
  {X : Type*} [TopologicalSpace X] [ChartedSpace HX X] [IsManifold IX ∞ X]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  (I' : ModelWithCorners ℝ E' H')
  (P : PrincipalBundle.{u} G X) [ChartedSpace H' P.E] [IsManifold I' ∞ P.E]
  {smoothP : P.IsSmooth IX I I'}

/-- The value at `b` of the Chern–Weil four-form on the base: an alternating form, selected by
choice, which pulls back along the projection to the Chern–Weil form of the connection `A` at
every point of the fibre over `b`. -/
def chernWeilForm
    [FiniteDimensional ℝ E]
    (B : LieGroup.InvariantQuadraticForm I G)
    (_hsub : ∀ p, Function.Surjective (mfderiv I' IX P.proj p))
    (A : P.connections I I' smoothP)
    (b : X) :
    EX [⋀^Fin 4]→L[ℝ] ℝ :=
  Classical.epsilon fun β ↦
    ∀ (p : P.E) (w : Fin 4 → TangentSpace I' p), P.proj p = b →
      LieGroup.invariantForms.chernWeilForm I I' B A.1 p w =
        β fun i ↦ (mfderiv I' IX P.proj p (w i) : EX)

end PrincipalBundle
