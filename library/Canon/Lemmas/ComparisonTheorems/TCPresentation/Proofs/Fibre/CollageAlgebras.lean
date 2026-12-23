/-
Composite algebras that are written by a collage.
-/
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.CollagePoints.Restrict
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Fibre.CellularValues
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Membership.CompositeFaces
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.RelativeTensor.EndUniversal

/-!
# Composite algebras that are written by a collage

An algebra of shape `[N]` in the category of operators that is written by a Morita collage is
composite, because the relative tensor products of the collage are colimits of bar constructions.

* `ComparisonTheorems.TCPresentation.PointReading.isComposite`: the result.
-/

universe w

open CategoryTheory Simplicial SSet Canon Published2.DuskinNerve InfinityCat

namespace ComparisonTheorems.TCPresentation

variable {k : Type w} [Field k] {E : SSet.{w + 2}}
  {t : E ⟶ duskinNerve (Chains (RexOp.{w} k) ⦋0⦌)} {p : E ⟶ NDelta.{w + 2} 1}

open FurtherNotions.CompositeChains in
/-- **Composite algebras that are written by a collage.** An algebra that is written by a Morita
collage is composite. -/
theorem PointReading.isComposite
    (sq : IsPullback t p (rowProj k ⦋0⦌) (NDelta.cut.{w + 2} 1)) {N : ℕ}
    {B : Collage k (Fin (N + 1))} (hB : B.IsMoritaDiagram)
    {X : Diagram (chainShape.{w + 2} N) (RexOp.{w} k)} (ρ : PointReading B X)
    {M : chainShape.{w + 2} N ⟶ E} (hM : IsDeltaAlg (NDelta.overProj _) p M)
    (hX : M ≫ t = Diagram.homEquiv X ≫ firstRow _) :
    DeltaAlg.IsComposite p (fun _ => ⦋N⦌) M := by
  have hq : IsSymmetricMonoidal (rowProj k ⦋0⦌) :=
    RexOp.isSymmetricMonoidal_rowsProj k (Opposite.op fun _ => ⦋0⦌)
  refine isComposite_of_triangles le_rfl (isDeltaMonoidal_of_isPullback_cut sq hq)
    (fun i D r hr => hasGoodRelativeTensorProducts_rexProj k
      (IsDeltaOfSymmetric.of_isUnderlyingMonoidal ⟨t, sq⟩ hr)) hM fun g => ?_
  obtain ⟨g, rfl⟩ : ∃ g₀ : ⦋2⦌ ⟶ ⦋N⦌, g = fun _ => g₀ :=
    ⟨g 0, funext fun i => congrArg g (Subsingleton.elim _ _)⟩
  refine isComposite_of_endPoints sq (isDeltaAlg_overFunctor_map_comp hM _)
    (X := X.comap (chainShapeMap g)) ?_
    fun h => isUniversalActive_endCocone (X := ⟨X.comap (chainShapeMap g)⟩) (ρ.restrict g)
      (Collage.IsMoritaDiagram.restrict B hB _) (h _)
  exact (Category.assoc _ _ _).trans ((congrArg (chainShapeMap g ≫ ·) hX).trans
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ firstRow _) (homEquiv_comap _ _).symm)))

end ComparisonTheorems.TCPresentation
