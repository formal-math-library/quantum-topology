/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Orbifold.Theory.Proofs
import Canon.DefectTQFT.TuraevViroOrbifold.Proofs.CMP.Theorem
import Canon.DefectTQFT.TuraevViroOrbifold.Proofs.SphericalDatum
import Canon.DefectTQFT.TuraevViroOrbifold.Proofs.Theory
import Canon.DefectTQFT.TuraevViroOrbifold.Statements

/-!
# Turaev–Viro theory as an orbifold of the trivial Reshetikhin–Turaev theory: proof

The state sums of decorated bordisms form a theory whose points are labelled by multimodule maps.
On bordisms without points it is the trivial theory, which extends to points labelled by states.
Square roots of the dimensions give labels whose moves keep the state sums, hence an orbifold datum
for both theories; and the orbifold theory of such a datum is, in the coordinates of the colourings,
the Turaev–Viro state sum.

## Main results

* `DefectTQFT.turaevViro_iso_orbifold_trivialRT_proved`.
-/

open CategoryTheory MonoidalCategory TensorCat

universe u v₁ u₁

noncomputable section

namespace DefectTQFT

/-- **Turaev–Viro theory is an orbifold of the trivial Reshetikhin–Turaev defect theory.**

Route: the theory of state sums, `exists_trivialRTTheory`, from the invariance of the state sum
under isomorphisms, `stateSumMap_eq_of_isoRelEnds`, and gluing, `stateSumMap_union_of`; the
completion of its part without points by the states on spheres (CRS1, Proposition 2.17),
`exists_isTrivialRTTheory`; the datum of the category (CRS, Section 4.2), `exists_sphericalLabels`
with compatibility `OrbifoldLabels.isModelledAt_sphereComplex` and invariance
`DefectTQFT.stateSum_move`, which rests on the pentagon identities in the form
`relativeStateSum_simplexBoundaryBall`, carried to the completed theory by
`SameLabels.isOrbifoldTheory`; the generalised orbifold,
`exists_orbifoldTheory_proved`; the comparison with the state sum of Turaev and Viro,
`exists_isTuraevViroTQFT_and_iso`.  Departures: the trivial theory is built by contractions of
tensors on triangulated stratified bordisms rather than by surgery; the moves are checked on the
duals of both sides of the boundary of the 4-simplex rather than as identities of string
diagrams; the Turaev–Viro theory exists as this orbifold theory read on colourings. -/
theorem turaevViro_iso_orbifold_trivialRT_proved {k : Type u} [Field k] [IsAlgClosed k]
    {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [RightRigidCategory C]
    [PivotalCategoryB C] [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [IsAdditiveSpherical k C] [IsSphericalFusion k C] {N : ℕ} (S : Fin N → C)
    (hS : ∀ i, IsSimpleObject k (S i)) (hS_ne : ∀ i j, Nonempty (S i ≅ S j) → i = j)
    (hS_all : ∀ X : C, IsSimpleObject k X → ∃ i, Nonempty (X ≅ S i))
    (hdim : IsAdditiveSpherical.categoryDim k C ≠ 0) :
    ∃ (Z : DefectObj (trivialRTData k) ⥤ ModuleCat.{u} k) (_ : Z.Braided),
      IsTrivialRTTheory Z ∧
      (∃ A : OrbifoldDatum Z, IsSphericalOrbifoldDatum S hS A.toOrbifoldLabels) ∧
      ∀ A : OrbifoldDatum Z, IsSphericalOrbifoldDatum S hS A.toOrbifoldLabels →
        (∃ T : BordismB.TQFT 2 (ModuleCat.{u} k), IsOrbifoldTheory A T) ∧
        (∃ T : BordismB.TQFT 2 (ModuleCat.{u} k), IsTuraevViroTQFT (fun i => ⟨S i, hS i⟩) T) ∧
        ∀ T T' : BordismB.TQFT 2 (ModuleCat.{u} k),
          IsOrbifoldTheory A T → IsTuraevViroTQFT (fun i => ⟨S i, hS i⟩) T' →
            Nonempty (T ≅ T') := by
  obtain ⟨Z', _, hZ'⟩ := exists_trivialRTTheory (k := k)
  obtain ⟨Z, hb, hZ, hdatum, h⟩ :=
    exists_isTrivialRTTheory_and_sphericalDatum S hS hS_ne hS_all hdim hZ'
  refine ⟨Z, hb, hZ, hdatum, fun A hA => ?_⟩
  obtain ⟨A', hA', hT'⟩ := h A hA
  obtain ⟨-, T, hT, -⟩ := exists_orbifoldTheory_proved Z A
  have hcmp {T} (hT : IsOrbifoldTheory A T) :=
    exists_isTuraevViroTQFT_and_iso hS_ne hS_all hdim hZ' hA' (hT' T hT)
  exact ⟨⟨T, hT⟩, ⟨T, (hcmp hT).1⟩, fun T₁ T₂ h₁ h₂ => (hcmp h₁).2 T₂ h₂⟩

end DefectTQFT

end
