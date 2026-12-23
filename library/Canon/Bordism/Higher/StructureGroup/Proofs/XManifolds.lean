import Canon.Bordism.Higher.CobordismHypothesis.Proofs
import Canon.Bordism.Higher.StructureGroup.Statements
import Canon.CobordismLow.Structured.Proofs

/-!
# The cobordism hypothesis for `(X, ζ)`-manifolds: proof

The theorem for framed bordisms gives the theorem for `(X, ζ)`-structures.

## Main results

* `HigherBord.exists_isWeakEquivalence_symmMonoidalFun_equivariantHom_proved`: the theorem.
-/

open CategoryTheory Simplicial HigherCat

namespace HigherBord

-- The instances that the statements elaborate to; other imports would pick equal ones.
attribute [local instance 1100] CategoryTheory.CategoryStruct.toQuiver RCLike.instContinuousStar

/-- **The cobordism hypothesis for `(X, ζ)`-manifolds.**

Route: Lurie's deduction of 2.4.18 from 2.4.6, both sides taking homotopy colimits in the base to
limits, is `CobordismLow.framed_implies_structured_cobordism_hypothesis_proved`, the hypothesis at
a point being `HigherBord.cobordism_hypothesis_framed_proved`; the map is that of his Remark 2.4.19.
Departure: he takes the colimit property of bordisms from his Theorem 3.1.8, which is not used; in
its place excision in the base is proved directly, by `CobordismLow.isLocal_valuesOver_cover_le`
for bordisms and `CobordismLow.isLocal_pointOrbitsOver_cover` for maps out of frames, and the case
of a point is `CobordismLow.isLocal_overMap_of_contractible`. -/
theorem exists_isWeakEquivalence_symmMonoidalFun_equivariantHom_proved (n : ℕ)
    (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) (hC : IsSymmetricMonoidalComplete C)
    (hd : HasDuals C)
    {X : Type} [TopologicalSpace X] [T2Space X] [Topology.CWComplex (Set.univ : Set X)]
    (E : X → Type) [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
    [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
    [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E] :
    IsEssentiallyConstant (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n) C) ∧
      IsWeakEquivalence (PBordFrGamma.evalPoint n C) ∧
      IsWeakEquivalence (PBordStrGamma.evalFrames n E C) :=
  have h : ∀ D : SegalGamma ⥤ NUpleSimplicialSpace.{0} n, IsSymmetricMonoidalComplete D →
      HasDuals D → IsEssentiallyConstant (symmMonoidalFun (PBordFrGamma n n) D) ∧
        IsWeakEquivalence (PBordFrGamma.evalPoint n D) :=
    fun D hD hd => (cobordism_hypothesis_framed_proved n D hD).2 hd
  have hs := CobordismLow.framed_implies_structured_cobordism_hypothesis_proved n h C hC hd E
  ⟨hs.1, (h C hC hd).2, hs.2⟩

end HigherBord
