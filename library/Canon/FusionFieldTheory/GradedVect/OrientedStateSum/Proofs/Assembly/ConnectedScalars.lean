/-
Scalars at connected manifolds over the half-space from values of closed manifolds.
-/
import Canon.Lemmas.FusionFieldTheory.Closed.Congr
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.FiniteGauge.PartitionFunction
import Canon.Lemmas.FiniteGauge.BaseChange
import Canon.Manifold.Orientation.ModelChange
import Canon.Bordism.Basic
import Canon.TensorCat.TC.ScalarValue

/-!
# Connected manifolds over the half-space

A closed manifold charted over the half-space is, charted over space and back over the half-space,
the same oriented manifold.  So the scalars of a theory at connected closed manifolds are the
partition functions if a value of every closed manifold charted over space is the scalar at its
vertices and is the partition function at the connected ones.

## Main results

* `FusionFieldTheory.isScalarValue_partitionFunction_of_closedValues`.
-/

open Bundle CategoryTheory Opposite Simplicial HigherBord HigherCat TensorCat BordismB
open scoped Manifold ContDiff

noncomputable section

namespace FusionFieldTheory

variable {k : Type} [Field k] [CharZero k]
  {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (P : TCPresentation k A)
  {X Q : Type} [TopologicalSpace X] [TopologicalSpace Q] [MulAction (Matrix.rotationGroup 3) Q]
  {E : X → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 3)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 3)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 3)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 3)) E]
  {pr : Q → X} {φ : Q → (orthonormalFrameBundle 3 E).TotalSpace}
  (Z : (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3) A).Obj)

/-- **Scalars at connected manifolds from values.** If the value of every closed manifold over
space is the scalar at its vertices and is the partition function of the gauge theory at the
connected ones, the scalar at a connected manifold over the half-space is that number. -/
theorem isScalarValue_partitionFunction_of_closedValues (G : Type) [Group G] [Finite G]
    (value : ClosedOrientedManifold 3 → k)
    (hvalue : ∀ (D : ClosedOrientedManifold 3) [SecondCountableTopology D.carrier] p,
      PBordStrGamma.IsClosedOrientedManifold pr φ p (Manifold.OverHalfSpace 3 D.carrier)
        (Manifold.OverHalfSpace.orientation 3 D.orientation) → P.IsScalarValue Z p (value D))
    (hconn : ∀ (D : ClosedOrientedManifold 3) [ConnectedSpace D.carrier],
      value D = (FiniteGauge.partitionFunction G D.carrier : k))
    (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M]
    [BoundarylessManifold (𝓡∂ 3) M] [ConnectedSpace M] (o : Manifold.Orientation (𝓡∂ 3) M)
    (p : (((PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3).obj (1 : ℕ)).obj
      (op fun _ : Fin 3 => SimplexCategory.mk 1)) _⦋0⦌)
    (hp : PBordStrGamma.IsClosedOrientedManifold pr φ p M o) :
    P.IsScalarValue Z p ((FiniteGauge.partitionFunction G M : ℚ) : k) := by
  let D : ClosedOrientedManifold 3 :=
    { carrier := Manifold.OverEuclidean 3 M
      orientation := Manifold.OverEuclidean.orientation 3 o }
  have : SecondCountableTopology D.carrier :=
    inferInstanceAs (SecondCountableTopology (Manifold.OverEuclidean 3 M))
  let d₁ := Manifold.OverEuclidean.diffeomorph 3 M ∞
  let d₂ := Manifold.OverHalfSpace.diffeomorph 3 D.carrier ∞
  have : ConnectedSpace D.carrier :=
    d₁.toHomeomorph.surjective.connectedSpace d₁.continuous
  have hd : o.Preserves (Manifold.OverHalfSpace.orientation 3 D.orientation) (d₁.trans d₂) :=
    Manifold.Orientation.Preserves.diffeomorph_trans
      (Manifold.ModelChange.preserves_equiv _ _ o)
      (Manifold.ModelChange.preserves_equiv _ _ D.orientation)
  have hd' := hd.diffeomorph_symm
  have h := hvalue D p (hp.of_preserves (d₁.trans d₂).symm.contMDiff
    (d₁.trans d₂).symm.bijective hd')
  have hZ : FiniteGauge.partitionFunction G D.carrier = FiniteGauge.partitionFunction G M :=
    FiniteGauge.PrincipalBundleB.finsum_isoClass_eq_of_homeomorph d₁.toHomeomorph.symm _ _
      (fun _ => rfl) fun _ => rfl
  rwa [hconn D, hZ] at h

end FusionFieldTheory
