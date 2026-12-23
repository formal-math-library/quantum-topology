import Canon.DefectTQFT.HQFT.Comparison
import Canon.DefectTQFT.HQFT.StateSumTheory
import Canon.TensorCat.GCentre.Construction
import Canon.Topology.EilenbergMacLane.Pointed
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# The comparison of the state sum and surgery HQFTs

* `DefectTQFT.stateSumHQFT_iso_surgeryHQFT`.
-/

universe w w' v' v u

open CategoryTheory MonoidalCategory TensorCat HQFT FieldTheoryResults.SurgeryHQFT

namespace DefectTQFT

/-- **The comparison of the two approaches.**  Let `C` be an additive spherical `G`-fusion
category over an algebraically closed field with `dim C₁ ≠ 0`, with representatives of the simple
objects of each degree.  Its `G`-centre, with the constructed crossing and braiding and with
the duals and pivotal structure of `C`, is `G`-modular and `dim C₁` is a square root of the
dimension of its neutral component.  The state sum HQFT of `C` and the surgery HQFT of the
centre and `dim C₁` exist and are isomorphic by a monoidal natural isomorphism: linear bijections
for all X-surfaces, compatible with X-homeomorphisms, cobordisms and disjoint unions.

First proved or stated (we believe): Turaev, Virelizier (2019), On 3-dimensional homotopy quantum field theory III: comparison of two approaches.
See more: turaev-virelizier-3-dimensional-homotopy p.3
Convention: each theory is taken in any of its models; the surgery theory is that of the restriction to surfaces and cobordisms without graphs; manifolds are smooth and small.
Catalogue: qt-thm-w-turaevvirelizier-comparison-of-the-state-sum-and -/
theorem stateSumHQFT_iso_surgeryHQFT {k : Type w} [Field k] [IsAlgClosed k] {G : Type w'}
    [Group G] {X : Type v'} [TopologicalSpace X] (x : X) (T : PointedEilenbergMacLaneOne G X x)
    {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [RightRigidCategory C] [PivotalCategoryB C] [IsAdditiveSpherical k C] (γ : Grading G C)
    (hγ : γ.IsGFusion k) (n : G → ℕ) (S : ∀ a, Fin (n a) → C)
    (hS : ∀ a, γ.IsRepresentativeSimples k a (S a))
    (hdim : ∑ i, StateSum.sphericalTrace k (S 1 i) (𝟙 _) ^ 2 ≠ 0) :
    ∃ (Z : BraidedGCrossed k G γ.GCentre) (_ : RightRigidCategory γ.GCentre)
      (_ : PivotalCategoryB γ.GCentre),
      IsPivotalFunctor (Grading.GCentre.forget γ) ∧ IsGCentreConstruction γ Z ∧ Z.IsGModular ∧
      IsNeutralRank Z (∑ i, StateSum.sphericalTrace k (S 1 i) (𝟙 _) ^ 2) ∧
      (∃ H : HQFT.{0} X x 2 k,
        IsStateSumTheory (fun a i => ⟨S a i, (hS a).end_scalar i⟩) γ T.fundamentalGroupEquiv H) ∧
      (∃ H' : HQFT.{0} X x 2 k,
        IsSurgeryHQFT Z (∑ i, StateSum.sphericalTrace k (S 1 i) (𝟙 _) ^ 2)
          T.fundamentalGroupEquiv H') ∧
      ∀ H H' : HQFT.{0} X x 2 k,
        IsStateSumTheory (fun a i => ⟨S a i, (hS a).end_scalar i⟩) γ T.fundamentalGroupEquiv H →
        IsSurgeryHQFT Z (∑ i, StateSum.sphericalTrace k (S 1 i) (𝟙 _) ^ 2)
          T.fundamentalGroupEquiv H' →
        ∃ f : HQFT.Hom H H', ∀ M, Function.Bijective (f.app M) :=
  sorry

end DefectTQFT
