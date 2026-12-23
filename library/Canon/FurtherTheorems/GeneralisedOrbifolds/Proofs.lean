/-
Reshetikhin–Turaev theories close under generalised orbifolds: the proof.
-/
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Foams.Exists
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Foams.FoamRetracts
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Foams.MonoidalSplitting
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.States.SurgeryData
import Canon.FurtherTheorems.GeneralisedOrbifolds.Statements

/-!
# Reshetikhin–Turaev theories close under generalised orbifolds

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.orbifold_isMonoidallyIsomorphic_proved`: the theorem.
-/

open CategoryTheory DefectTQFT DefectTQFT.SpecialOrbifoldDatum.CrossingObject DGGPR MonoidalCategory
  FieldTheoryResults.Orbifold

universe v u

namespace FurtherTheorems.GeneralisedOrbifolds

/-- **Reshetikhin–Turaev theories close under generalised orbifolds, in every characteristic.**

The value of a foam in `Z` and the map of its graph in `Z'` are a pair of maps that belong to one
coloured triangulated bordism.  In the pairs of all such bordisms the second map determines the
first, as a surgery exchanges solid tori for which this is so.  So the spaces of `Z'` are retracts
of the spaces of the skeleta, by maps that are natural in the foams, and hence their colimits.

Route: the modular category of bimodules with crossings: `FieldTheoryResults.Orbifold.exists_structure`; the
criterion for a monoidal isomorphism (funct_iso):
`FurtherTheorems.GeneralisedOrbifolds.exists_unique_iso_of_splitsThrough`; the equality of the closed
invariants (invariants_equal):
`FurtherTheorems.GeneralisedOrbifolds.PairSystem.SurgeryData.exists_eq_smul_id_of_total`; the
dimensions of the spaces (RT-orb_state_spaces):
`FurtherTheorems.GeneralisedOrbifolds.PairSystem.SurgeryData.exists_splitting`.  Departures: the closed
invariants are compared by changes of solid tori and tubes inside triangulated bordisms, in place of
skeleta built from the projection of a surgery link, and the spaces are compared by retracts, in
place of a formula for their dimensions. -/
theorem orbifold_isMonoidallyIsomorphic_proved {k : Type v} [Field k] [IsAlgClosed k] {C : Type u}
    [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C]
    [RigidCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] (θ : 𝟭 C ≅ 𝟭 C)
    (hC : TensorCat.IsModular k θ) (r : k) (hr : r ^ 2 = TensorCat.premodularDim k θ)
    (D : SpecialOrbifoldDatum k θ) (hD : D.IsSimple) :
    ∃ (_ : MonoidalCategory D.CrossingObject) (_ : BraidedCategory D.CrossingObject)
      (_ : RightRigidCategory D.CrossingObject) (θ' : 𝟭 D.CrossingObject ≅ 𝟭 D.CrossingObject)
      (L : (SpecialOrbifoldDatum.CrossingObject.forget D).LaxMonoidal)
      (hL : D.IsCanonicalStructure θ' L), TensorCat.IsModular k θ' ∧
      D.sqrtDim r ≠ 0 ∧ D.sqrtDim r ^ 2 = TensorCat.premodularDim k θ' ∧
      Nonempty (RTTheory k θ r) ∧ Nonempty (RTTheory k θ' (D.sqrtDim r)) ∧
      ∀ (Z : RTTheory k θ r) (Z' : RTTheory k θ' (D.sqrtDim r)),
        Nonempty (OrbifoldGraphTheory hL Z) ∧
          ∀ O : OrbifoldGraphTheory hL Z, ∃! e : ∀ S, O.obj S ≅ Z'.obj S,
            IsMonoidalIso O.map O.μ O.unit Z'.map Z'.μ Z'.unit e := by
  have := hC.1.1
  have : IsIdempotentComplete C := by
    let := TensorCat.IsLocallyFinite.toAbelian k C
    infer_instance
  obtain ⟨hL, hθ', h0, hr', hZ, hZ'⟩ := exists_structure hC hr hD
  let _ := monoidalCategory (D := D)
  let _ := braidedCategory (D := D)
  let _ := rightRigidCategory (D := D)
  refine ⟨_, _, _, orbifoldTwist D, laxForget, hL, hθ', h0, hr', hZ, hZ', fun Z Z' => ?_⟩
  have hfoam := fun {S S'} => exists_isFoamification (θ := θ) (S := S) (S' := S') hL
  have hsum : ∀ S S' : DecoratedSurface D.CrossingObject, ∃ (G : Skeleton S) (G' : Skeleton S')
      (H : Skeleton (S.sum S')), (∃ a b, OrderedTriangulation.IsSum (X := S.surface)
        (Y := S'.surface) H.triangulation G.triangulation G'.triangulation a b) ∧
        G.surface.sum G'.surface = H.surface := fun S S' =>
    let ⟨G⟩ := nonempty_skeleton S
    let ⟨G'⟩ := nonempty_skeleton S'
    ⟨G, G', exists_skeleton_sum G G'⟩
  obtain ⟨F⟩ := nonempty_foamMaps hC hr hθ' hr' Z Z'
  obtain ⟨proj, incl, hip, hp⟩ := exists_retracts_bordismPairs hC hr hD hθ' hr' Z Z'
  obtain ⟨P, J, hJP, hfoams⟩ := F.exists_retracts hC hr hD hθ' hr' hfoam proj incl hip hp
  obtain ⟨Q⟩ := exists_splitsThrough Z Z' P J hJP hfoams hsum hfoam
  exact exists_unique_iso_of_splitsThrough hL Q nonempty_skeleton hsum hfoam

end FurtherTheorems.GeneralisedOrbifolds
