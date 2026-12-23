/-
Having the same shifts is an admissible congruence.
-/
import Canon.Lemmas.BordismPresentation.Signature.Shift.Laws

/-!
# Admissibility of the shifts

* `BordismPresentation.Signature.isAdmissible_sameShifts`: the paragraphs with the same shifts form
  an admissible congruence, for every model and every family of loops closed under composition.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace BordismPresentation.Signature

open Planar Set SymmetricMonoidalComputad SymmetricMonoidalPresentation

attribute [local implicit_reducible] Cells Carrier

variable {P : SymmetricMonoidalPresentation.{u}} {N : SymMonBicat.{w, v, u₁}} {φ : P.Model N}
  {L : ∀ x : P.gen₀, Set (𝟙 (φ.obj x) ⟶ 𝟙 (φ.obj x))} (hL : IsLoopFamily φ L)
include hL

/-- The structure modifications are natural among the classes with the same shifts. -/
theorem laws₄_sameShifts {h₁ : Laws₁ (sameShifts φ L)} {h₂ : Laws₂ h₁} (h₃ : Laws₃ h₂) :
    Laws₄ h₃ := by
  obtain ⟨w₁, w₂, w₃, k, -⟩ := φ.isAdmissible_ker
  refine ⟨⟨⟨_, fun f g h i => ?_⟩, rfl⟩,
    ⟨TwoUnitors.ofInverse (fun a b => Iso.symm (symIso h₁ (.leftUnitor₂ a b))) (fun f g => ?_)
      (middleApp h₃) (fun f g => ?_) (rightApp h₃) (fun f g => ?_), rfl, rfl, rfl⟩,
    ⟨⟨_, fun f g h => ?_, _, fun f g h => ?_⟩, rfl, rfl⟩, ⟨_, fun f g => ?_⟩, rfl⟩
  all_goals
    change (Quot.mk _ _ : Hom₂ (sameShifts φ L) _ _) = Quot.mk _ _
    dsimp only [tensorAssociator_tensor_obj, tensorAssociator_tensor_map, tensorAssociator_assocApp,
      tensorAssociator_assocInvApp, tensorUnit_unit, tensorUnit_lApp, tensorUnit_rApp,
      braiding_bApp, braiding_bInvApp]
  on_goal 1 => refine sound_of_rigid ((pentagonator k).naturality f g h i) ?_ ?_
  on_goal 3 => refine sound_of_rigid ((twoUnitors k).left_naturality f g) ?_ ?_
  on_goal 5 => refine sound_of_rigid ((twoUnitors k).middle_naturality f g) ?_ ?_
  on_goal 7 => refine sound_of_rigid ((twoUnitors k).right_naturality f g) ?_ ?_
  on_goal 9 => refine sound_of_rigid ((hexagonators k).hexR_naturality f g h) ?_ ?_
  on_goal 11 => refine sound_of_rigid ((hexagonators k).hexS_naturality f g h) ?_ ?_
  on_goal 13 => refine sound_of_rigid ((syllepsis k).naturality f g) ?_ ?_
  all_goals repeat' first
    | with_reducible apply IsRigid.append hL | with_reducible apply IsRigid.hcomp
    | with_reducible apply IsRigid.tensor | with_reducible exact isRigid_sym hL _
    | with_reducible exact isRigid_symInv hL _ | apply IsRigid.append hL | apply IsRigid.hcomp
    | apply IsRigid.tensor | exact isRigid_sym hL _ | exact isRigid_symInv hL _

variable {h₁ : Laws₁ (sameShifts φ L)} {h₂ : Laws₂ h₁} {h₃ : Laws₃ h₂} (h₄ : Laws₄ h₃)

/-- The associahedron and the unit prisms commute. -/
theorem laws₅_sameShifts_unit :
    (pentagonator h₄).Associahedron ∧ (twoUnitors h₄).UnitPrism₂ (pentagonator h₄) ∧
      (twoUnitors h₄).UnitPrism₃ (pentagonator h₄) := by
  obtain ⟨w₁, w₂, w₃, w₄, k⟩ := φ.isAdmissible_ker
  refine ⟨fun a b c d e => ?_, fun a c d => ?_, fun a b d => ?_⟩
  all_goals
    change (Quot.mk _ _ : Hom₂ (sameShifts φ L) _ _) = Quot.mk _ _
    dsimp only [tensorAssociator_tensor_obj, tensorAssociator_tensor_map, tensorAssociator_assocApp,
      tensorAssociator_assocInvApp, tensorUnit_unit, tensorUnit_lApp, tensorUnit_rApp,
      braiding_bApp, braiding_bInvApp]
  on_goal 1 => refine sound_of_rigid (k.1 a b c d e) ?_ ?_
  on_goal 3 => refine sound_of_rigid (k.2.1 a c d) ?_ ?_
  on_goal 5 => refine sound_of_rigid (k.2.2.1 a b d) ?_ ?_
  all_goals repeat' first
    | with_reducible apply IsRigid.append hL | with_reducible apply IsRigid.hcomp
    | with_reducible apply IsRigid.tensor | with_reducible exact isRigid_sym hL _
    | with_reducible exact isRigid_symInv hL _ | apply IsRigid.append hL | apply IsRigid.hcomp
    | apply IsRigid.tensor | exact isRigid_sym hL _ | exact isRigid_symInv hL _

/-- The shuffle polytopes commute. -/
theorem laws₅_sameShifts_shuffle :
    (hexagonators h₄).ShuffleOneThree (pentagonator h₄) ∧
      (hexagonators h₄).ShuffleThreeOne (pentagonator h₄) ∧
      (hexagonators h₄).ShuffleTwoTwo (pentagonator h₄) := by
  obtain ⟨w₁, w₂, w₃, w₄, k⟩ := φ.isAdmissible_ker
  refine ⟨fun a b c d => ?_, fun a b c d => ?_, fun a b c d => ?_⟩
  all_goals
    change (Quot.mk _ _ : Hom₂ (sameShifts φ L) _ _) = Quot.mk _ _
    dsimp only [tensorAssociator_tensor_obj, tensorAssociator_tensor_map, tensorAssociator_assocApp,
      tensorAssociator_assocInvApp, tensorUnit_unit, tensorUnit_lApp, tensorUnit_rApp,
      braiding_bApp, braiding_bInvApp]
  on_goal 1 => refine sound_of_rigid (k.2.2.2.1 a b c d) ?_ ?_
  on_goal 3 => refine sound_of_rigid (k.2.2.2.2.1 a b c d) ?_ ?_
  on_goal 5 => refine sound_of_rigid (k.2.2.2.2.2.1 a b c d) ?_ ?_
  all_goals repeat' first
    | with_reducible apply IsRigid.append hL | with_reducible apply IsRigid.hcomp
    | with_reducible apply IsRigid.tensor | with_reducible exact isRigid_sym hL _
    | with_reducible exact isRigid_symInv hL _ | apply IsRigid.append hL | apply IsRigid.hcomp
    | apply IsRigid.tensor | exact isRigid_sym hL _ | exact isRigid_symInv hL _

/-- The laws of the braiding and of the syllepsis hold. -/
theorem laws₅_sameShifts_symmetric :
    (hexagonators h₄).BreenPolytope ∧ (syllepsis h₄).CompatR (hexagonators h₄) ∧
      (syllepsis h₄).CompatS (hexagonators h₄) ∧ (syllepsis h₄).Symmetric := by
  obtain ⟨w₁, w₂, w₃, w₄, k⟩ := φ.isAdmissible_ker
  refine ⟨fun a b c => ?_, fun a b c => ?_, fun a b c => ?_, fun a b => ?_⟩
  all_goals
    change (Quot.mk _ _ : Hom₂ (sameShifts φ L) _ _) = Quot.mk _ _
    dsimp only [tensorAssociator_tensor_obj, tensorAssociator_tensor_map, tensorAssociator_assocApp,
      tensorAssociator_assocInvApp, tensorUnit_unit, tensorUnit_lApp, tensorUnit_rApp,
      braiding_bApp, braiding_bInvApp]
  on_goal 1 => refine sound_of_rigid (k.2.2.2.2.2.2.1 a b c) ?_ ?_
  on_goal 3 => refine sound_of_rigid (k.2.2.2.2.2.2.2.1 a b c) ?_ ?_
  on_goal 5 => refine sound_of_rigid (k.2.2.2.2.2.2.2.2.1 a b c) ?_ ?_
  on_goal 7 => refine sound_of_rigid (k.2.2.2.2.2.2.2.2.2 a b) ?_ ?_
  all_goals repeat' first
    | with_reducible apply IsRigid.append hL | with_reducible apply IsRigid.hcomp
    | with_reducible apply IsRigid.tensor | with_reducible exact isRigid_sym hL _
    | with_reducible exact isRigid_symInv hL _ | apply IsRigid.append hL | apply IsRigid.hcomp
    | apply IsRigid.tensor | exact isRigid_sym hL _ | exact isRigid_symInv hL _

/-- The axioms of a symmetric monoidal bicategory hold. -/
theorem laws₅_sameShifts : Laws₅ h₄ :=
  have hu := laws₅_sameShifts_unit hL h₄
  have hs := laws₅_sameShifts_shuffle hL h₄
  ⟨hu.1, hu.2.1, hu.2.2, hs.1, hs.2.1, hs.2.2, laws₅_sameShifts_symmetric hL h₄⟩

/-- The paragraphs with the same shifts form an admissible congruence. -/
theorem isAdmissible_sameShifts : IsAdmissible (sameShifts φ L) :=
  ⟨laws₁_sameShifts hL, laws₂_sameShifts hL _, laws₃_sameShifts hL _, laws₄_sameShifts hL _,
    laws₅_sameShifts hL _⟩

end BordismPresentation.Signature
