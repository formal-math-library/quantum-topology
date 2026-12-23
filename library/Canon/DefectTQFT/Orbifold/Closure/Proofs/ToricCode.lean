/-
The toric code as an orbifold of the theory of vector spaces.
-/
import Canon.DefectTQFT.Orbifold.Closure.Proofs
import Canon.Lemmas.FurtherTheory.Orbifold.ToricComplete

/-!
# The toric code as an orbifold

The finite complex matrices form the modular category of vector spaces.  The datum of the group of
order two in it is simple, and the simple bimodules with crossings over it are the four anyons of
the toric code, `FurtherTheory.simple_iff_exists_iso_chargedObject`.  So the theory of vector spaces
has an orbifold by this group, and it is isomorphic to the theory of the toric code.

## Main results

* `DefectTQFT.OrbifoldRTTheory.exists_isMonoidallyIsomorphic_twoDatum`: this orbifold.
-/

open CategoryTheory MonoidalCategory DefectTQFT.RelationModel

noncomputable section

namespace DefectTQFT.OrbifoldRTTheory

attribute [local instance] RelationModel.braided RelationModel.rightRigid

/-- **The toric code is an orbifold of the theory of vector spaces** by the group of order two. -/
theorem exists_isMonoidallyIsomorphic_twoDatum :
    ∃ (_ : MonoidalCategory twoDatum.CrossingObject) (_ : BraidedCategory twoDatum.CrossingObject)
      (_ : RightRigidCategory twoDatum.CrossingObject)
      (θ' : 𝟭 twoDatum.CrossingObject ≅ 𝟭 twoDatum.CrossingObject)
      (L : (SpecialOrbifoldDatum.CrossingObject.forget twoDatum).LaxMonoidal)
      (Z : RTTheory ℂ (Iso.refl (𝟭 HMat)) 1) (O : OrbifoldRTTheory twoDatum Z)
      (Z' : RTTheory ℂ θ' (twoDatum.sqrtDim 1)),
      twoDatum.IsCanonicalStructure θ' L ∧ O.IsMonoidallyIsomorphic Z' := by
  let _ : RigidCategory HMat := BraidedCategory.rigidCategoryOfRightRigidCategory
  obtain ⟨_, _, _, θ', L, hL, -, -, -, ⟨Z⟩, ⟨Z'⟩, h⟩ :=
    orbifold_reshetikhinTuraev_isReshetikhinTuraev_proved _ FurtherTheory.isModular_hMat 1
      (by rw [FurtherTheory.premodularDim_hMat, one_pow]) twoDatum FurtherTheory.isSimple_twoDatum
  obtain ⟨⟨O⟩, hO⟩ := h Z Z'
  exact ⟨_, _, _, θ', L, Z, O, Z', hL, (hO O).2⟩

end DefectTQFT.OrbifoldRTTheory

end
