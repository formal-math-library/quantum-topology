/-
Families of 2-morphisms between constant families along maps of parameters.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.ConstantRestriction
import Canon.FusionFieldTheory.Proofs.Powers.CircleMorphisms

/-!
# Families of 2-morphisms between constant families

Through a map from the families of a space to a space of morphisms between constant families a
family of endomorphisms of an object is an endomorphism of its constant family. For an invertible
map every endomorphism is one, families in one component give endomorphisms in one component, and
compatible maps carry restrictions of parameters to restrictions of families and evaluations to
values.

## Main results

* `FusionFieldTheory.Powers.endFamilyCell`: the endomorphism of a family.
* `FusionFieldTheory.Powers.objMap_pre_endFamilyCell`: **restrictions.**
* `FusionFieldTheory.Powers.π₀_mk_endFamilyCell`: families in one component.
* `FusionFieldTheory.Powers.objMap_evalPower_endFamilyCell`: values.
-/

open CategoryTheory MonoidalClosed Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
open CobordismLow.DimensionOne (constPower evalPower)

noncomputable section

namespace FusionFieldTheory.Powers

section Space

variable {n : ℕ} {Z : NUpleSimplicialSpace.{0} (n + 1)} {v : Z.Obj} {K S : SSet.{0}}
  {X Y : NUpleSimplicialSpace.{0} (n + 1)}

/-- Images along composites. -/
private theorem objMap_comp_apply {m : ℕ} {Y₁ Y₂ Y₃ : NUpleSimplicialSpace.{0} m} (φ : Y₁ ⟶ Y₂)
    (ψ : Y₂ ⟶ Y₃) (z : Y₁.Obj) : objMap (φ ≫ ψ) z = objMap ψ (objMap φ z) :=
  rfl

/-- Named images along composites of maps of spaces of morphisms. -/
private theorem objMap_homSpaceMapOfEq_comp {Y₁ Y₂ Y₃ : NUpleSimplicialSpace.{0} (n + 1)}
    (φ : Y₁ ⟶ Y₂) (ψ : Y₂ ⟶ Y₃) {χ : Y₁ ⟶ Y₃} (e : φ ≫ ψ = χ) {a b : Y₁.Obj}
    {a' b' : Y₂.Obj} {a'' b'' : Y₃.Obj} (ha : objMap φ a = a') (hb : objMap φ b = b')
    (ha' : objMap ψ a' = a'') (hb' : objMap ψ b' = b'') (ha'' : objMap χ a = a'')
    (hb'' : objMap χ b = b'') (κ : (Y₁.homSpace a b).Obj) :
    objMap (homSpaceMapOfEq ψ ha' hb') (objMap (homSpaceMapOfEq φ ha hb) κ) =
      objMap (homSpaceMapOfEq χ ha'' hb'') κ := by
  subst e
  rw [homSpaceMapOfEq_comp φ ψ ha hb ha' hb' ha'' hb'']
  rfl

/-- The endomorphism of a family along a map from families to a space. -/
def endFamilyCell (φ : powerSpace K Z ⟶ X) {u : X.Obj} (hu : objMap φ (constObj K v) = u)
    (m : K ⟶ (Z.homSpace v v).core) : (X.homSpace u u).Obj :=
  objMap (homSpaceMapOfEq φ hu hu) (objMap (powerHomSpace K Z v v) (Canon.ihomVertex m))

variable (φ : powerSpace K Z ⟶ X) {u : X.Obj} (hu : objMap φ (constObj K v) = u)

/-- Along an invertible map every endomorphism of the constant family is that of a family. -/
theorem exists_endFamilyCell_eq [IsIso φ] (P : (X.homSpace u u).Obj) :
    ∃ m, endFamilyCell φ hu m = P := by
  have := isIso_homSpaceMapOfEq φ hu hu
  have key : ∀ {m : ℕ} {Y₁ Y₂ : NUpleSimplicialSpace.{0} m} (ψ : Y₁ ⟶ Y₂) [IsIso ψ] (z : Y₂.Obj),
      ∃ w, objMap ψ w = z := fun ψ _ z ↦ ⟨objMap (inv ψ) z,
    (objMap_comp_apply _ _ _).symm.trans (congrArg (fun χ ↦ objMap χ z) (IsIso.inv_hom_id ψ))⟩
  obtain ⟨w, rfl⟩ := key (homSpaceMapOfEq φ hu hu) P
  obtain ⟨z, rfl⟩ := key (powerHomSpace K Z v v) w
  obtain ⟨m, rfl⟩ := Canon.ihomVertex_surjective z
  exact ⟨m, rfl⟩

/-- The endomorphism of a constant family is the constant family of the endomorphism. -/
theorem endFamilyCell_const (τ : Z ⟶ X) (hτ : constPower Z K ≫ φ = τ)
    (hu' : objMap φ (constObj K v) = objMap τ v) (κ : (Z.homSpace v v).Obj) :
    endFamilyCell φ hu' (SSet.const κ : K ⟶ _) = objMap (homSpaceMap τ v v) κ := by
  have h₀ : Canon.ihomVertex (SSet.const κ : K ⟶ _) = constObj K κ := ihomVertex_const κ
  refine (congrArg (fun z ↦ objMap (homSpaceMapOfEq φ hu' hu')
    (objMap (powerHomSpace K Z v v) z)) h₀).trans ?_
  rw [objMap_powerHomSpace_constObj K Z v v κ, ← homSpaceMapOfEq_rfl, ← homSpaceMapOfEq_rfl]
  exact objMap_homSpaceMapOfEq_comp _ _ hτ rfl rfl hu' hu' rfl rfl κ

/-- **Families in one component** have endomorphisms in one component. -/
theorem π₀_mk_endFamilyCell {m m' : K ⟶ (Z.homSpace v v).core}
    (h : SSet.π₀.mk (Canon.ihomVertex m) = SSet.π₀.mk (Canon.ihomVertex m')) :
    SSet.π₀.mk (X := (X.homSpace u u).core) (endFamilyCell φ hu m) =
      SSet.π₀.mk (endFamilyCell φ hu m') :=
  Bridge.π₀_mk_app_eq ((homSpaceMapOfEq φ hu hu).app _)
    (Bridge.π₀_mk_app_eq ((powerHomSpace K Z v v).app _) h)

/-- **Restrictions.** Maps compatible with restricting parameters restrict the family. -/
theorem objMap_pre_endFamilyCell (r : K ⟶ S) (φ' : powerSpace S Z ⟶ Y) {u' : Y.Obj}
    (hu' : objMap φ' (constObj S v) = u') (ψ : Y ⟶ X)
    (e : φ' ≫ ψ = Functor.whiskerLeft Z (pre r) ≫ φ) (hv : objMap ψ u' = u)
    (m : S ⟶ (Z.homSpace v v).core) :
    objMap (homSpaceMapOfEq ψ hv hv) (endFamilyCell φ' hu' m) = endFamilyCell φ hu (r ≫ m) := by
  have hc : objMap (Functor.whiskerLeft Z (pre r)) (constObj S v) = constObj K v :=
    congrArg (fun F ↦ objMap F v) (constPower_whiskerLeft_pre Z r)
  have h₁ := Extension.objMap_homSpaceMapOfEq_powerHomSpace_ihomVertex r
    (Functor.whiskerLeft Z (pre r)) rfl hc hc m
  have h₂ : objMap (φ' ≫ ψ) (constObj S v) = u :=
    (objMap_comp_apply _ _ _).trans ((congrArg (objMap ψ) hu').trans hv)
  refine Eq.trans ?_ (congrArg (objMap (homSpaceMapOfEq φ hu hu)) h₁)
  exact (objMap_homSpaceMapOfEq_comp φ' ψ rfl hu' hu' hv hv h₂ h₂ _).trans
    (objMap_homSpaceMapOfEq_comp (Functor.whiskerLeft Z (pre r)) φ e.symm hc hc hu hu h₂ h₂ _).symm

/-- The value at a parameter of the endomorphism of a family is that of the family. -/
theorem objMap_evalPower_endFamilyCell (s : K _⦋0⦌) (B : X ⟶ Z) (e : φ ≫ B = evalPower Z s)
    (hv : objMap B u = v) (m : K ⟶ (Z.homSpace v v).core) :
    objMap (homSpaceMapOfEq B hv hv) (endFamilyCell φ hu m) = m.app (op ⦋0⦌) s := by
  refine (objMap_homSpaceMapOfEq_comp φ B e hu hu hv hv (objMap_evalPower_constObj s v)
    (objMap_evalPower_constObj s v) _).trans ?_
  exact ((objMap_comp_apply _ _ _).symm.trans (congrArg (fun F ↦ objMap F (Canon.ihomVertex m))
    (powerHomSpace_evalPower K Z s v v _ _))).trans (Canon.evalVertex_ihomVertex m s)

end Space

end FusionFieldTheory.Powers
