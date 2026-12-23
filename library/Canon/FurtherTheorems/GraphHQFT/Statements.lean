import Canon.DefectTQFT.HQFT.StateSumTheory
import Canon.FurtherTheory.GraphHQFT.Gluing.Theory
import Canon.FurtherTheory.GraphHQFT.SurgeryTheory
import Canon.FurtherTheorems.GraphHQFT.NeutralDimension
import Canon.FurtherTheorems.GraphHQFT.StateSum
import Canon.TensorCat.GCentre.Construction
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# The comparison of the state sum and surgery graph HQFTs

* `FurtherTheorems.GraphHQFT.exists_extends_iso`.
-/

universe w w' v' v u

open CategoryTheory MonoidalCategory TensorCat HQFT DefectTQFT FurtherTheory FurtherTheory.GraphHQFT

namespace FurtherTheorems.GraphHQFT

/-- **The state sum and surgery HQFTs extend to isomorphic graph HQFTs.**  Let `C` be an additive
spherical `G`-fusion category over an algebraically closed field with `dim C₁ ≠ 0`.  Its `G`-centre
is an anomaly free `G`-modular category, and `dim C₁` is a square root of the dimension of its
neutral component.  The state sum HQFT `H` of `C` and the surgery HQFT `H'` of the centre with this
square root exist, and extend to graph HQFTs `Y` and `Y'` over the centre.  For every coloured
`G`-graph in a closed manifold `Y` has the value of the state sum, `Y'` has that of the surgery
formula, and `Y` and `Y'` are isomorphic.

See more: turaev-virelizier-3-dimensional-homotopy p.3
Convention: manifolds are smooth and small, that is in the lowest universe; each HQFT is taken in one of its models; the surgery formula is written for graphs in connected manifolds and read off a drawing; the values of the others are products.
Catalogue: qt-thm-w-part-hqft-turaev-virelizier-1 -/
theorem exists_extends_iso {k : Type w} [Field k] [IsAlgClosed k] {G : Type w'} [Group G]
    {X : Type v'} [TopologicalSpace X] (x : X) (T : PointedEilenbergMacLaneOne G X x) {C : Type u}
    [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
    [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C] [IsAdditiveSpherical k C]
    (γ : Grading G C) (hγ : γ.IsGFusion k) (n : G → ℕ) (I : ∀ a, Fin (n a) → C)
    (hI : ∀ a, γ.IsRepresentativeSimples k a (I a)) (hdim : neutralDim k γ ≠ 0) :
    ∃ (Z : BraidedGCrossed k G γ.GCentre) (_ : RightRigidCategory γ.GCentre)
      (_ : PivotalCategoryB γ.GCentre) (hZ : IsAnomalyFree Z) (h₀ : IsGCentreConstruction γ Z)
      (H H' : HQFT.{0} X x 2 k) (Y Y' : FurtherTheory.GraphHQFT Z T),
      IsPivotalFunctor (Grading.GCentre.forget γ) ∧ IsNeutralRank Z (neutralDim k γ) ∧
      IsStateSumTheory (fun a i => ⟨I a i, (hI a).end_scalar i⟩) γ T.fundamentalGroupEquiv H ∧
      IsSurgeryHQFT Z (neutralDim k γ) T.fundamentalGroupEquiv H' ∧
      (Y.Extends H ∧ ∀ (P : ColouredXGraph Z T.fundamentalGroupEquiv)
        (Q : PlexusPresentation P.toXGraph), P.IsStateSum Q h₀ I (Y.value P Q.boundary_eq)) ∧
      (Y'.Extends H' ∧ ∀ (P : ColouredXGraph Z T.fundamentalGroupEquiv) h
        (Q : SurgeryPresentation P.toXGraph) (D : Q.Drawing T.fundamentalGroupEquiv) (m : G → ℕ)
        (J : ∀ a, Fin (m a) → γ.GCentre) (hJ : Z.grading.IsRepresentativeSet k m J),
        Y'.value P h = Q.value D hZ hJ) ∧
      Nonempty (Y.Iso Y') :=
  sorry

end FurtherTheorems.GraphHQFT
