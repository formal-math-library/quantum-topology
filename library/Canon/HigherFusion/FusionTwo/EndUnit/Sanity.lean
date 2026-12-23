import Canon.HigherFusion.FusionTwo.EndMonoidal
import Canon.HigherFusion.FusionTwo.EndUnit
import Canon.Lemmas.Bicategory.Presemisimple.ZeroObject
import Canon.Lemmas.FurtherTheory.FusionTwo.CentralTwist
import Canon.Lemmas.HigherFusion.FusionTwo.Module.DiscScaled
import Canon.Lemmas.HigherFusion.FusionTwo.Module.LinearEndModels
import Canon.Lemmas.FurtherNotions.FusionTwo.UnitUnique

/-!
# Tests of the unit for composition

The unit fixes objects, 1-cells and 2-cells, so composing with it on either side leaves a
translation as it is. Both unitors have identity components, which in the skew sum are `0`, and
inverse components isomorphic to identities. Their comparisons are those of
`leftUnitTransformation` and `rightUnitTransformation`: on the discrete delooping the unit
constraint of the functor and `0`. The unit constraints of the unit are identities. With the
associator the unitors satisfy the triangles, which another equivalence in the place of either
unitor fails. Any other unit for composition is equivalent to it, by an equivalence that carries the
unitors to each other when the triangles hold; so beside one unitor the other is determined up to
isomorphism.
-/

namespace HigherFusion.EndUnitSanity

open CategoryTheory Bicategory LinearEndModels ChaoticEndo
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

attribute [local instance] fact_prime_two subsingleton_units_two skewPreadditive skewLinear

universe w w₁ v₁ u₁ w₂ v₂ u₂

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] (k : Type w) [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] (A : ModuleTwoCategory MC M)

/-- The unit fixes objects, 1-cells and 2-cells. -/
theorem unit_apply {m n : M} (f g : m ⟶ n) (η : f ⟶ g) :
    (LinearModuleEnd.tensorUnit k A).unit.1.obj m = m ∧
      (LinearModuleEnd.tensorUnit k A).unit.1.map f = f ∧
      HEq ((LinearModuleEnd.tensorUnit k A).unit.1.map₂ η) η :=
  ⟨rfl, rfl, HEq.rfl⟩

/-- The components of the left unitor are identities. -/
theorem lApp_component (F : LinearModuleEnd k A) (m : M) :
    ((LinearModuleEnd.tensorUnit k A).lApp F).hom.trans.app m = 𝟙 (F.1.obj m) :=
  rfl

/-- The components of the right unitor are identities. -/
theorem rApp_component (F : LinearModuleEnd k A) (m : M) :
    ((LinearModuleEnd.tensorUnit k A).rApp F).hom.trans.app m = 𝟙 (F.1.obj m) :=
  rfl

/-- The components of the inverse of the left unitor are isomorphic to identities. -/
theorem l_inv_component (F : LinearModuleEnd k A) (m : M) :
    Nonempty (((LinearModuleEnd.tensorUnit k A).leftUnitor.inv.app F).hom.trans.app m ≅
      𝟙 (F.1.obj m)) := by
  let u := (LinearModuleEnd.tensorUnit k A).leftUnitor.unit
  refine ⟨(λ_ _).symm ≪≫ Iso.symm ⟨(u.hom.as.app F).hom.1.as.app m,
    (u.inv.as.app F).hom.1.as.app m, ?_, ?_⟩⟩
  · exact congrArg (fun t => (t.as.app F).hom.1.as.app m) u.hom_inv_id
  · exact congrArg (fun t => (t.as.app F).hom.1.as.app m) u.inv_hom_id

/-- The components of the inverse of the right unitor are isomorphic to identities. -/
theorem r_inv_component (F : LinearModuleEnd k A) (m : M) :
    Nonempty (((LinearModuleEnd.tensorUnit k A).rightUnitor.inv.app F).hom.trans.app m ≅
      𝟙 (F.1.obj m)) := by
  let u := (LinearModuleEnd.tensorUnit k A).rightUnitor.unit
  refine ⟨(λ_ _).symm ≪≫ Iso.symm ⟨(u.hom.as.app F).hom.1.as.app m,
    (u.inv.as.app F).hom.1.as.app m, ?_, ?_⟩⟩
  · exact congrArg (fun t => (t.as.app F).hom.1.as.app m) u.hom_inv_id
  · exact congrArg (fun t => (t.as.app F).hom.1.as.app m) u.inv_hom_id

/-- Every inverse of the left unitor agrees with the chosen one. -/
theorem l_inv_unique {g}
    (u : 𝟙 _ ≅ (LinearModuleEnd.tensorUnit k A).leftUnitor.hom ≫ g) :
    Nonempty ((LinearModuleEnd.tensorUnit k A).leftUnitor.inv ≅ g) :=
  let e := (LinearModuleEnd.tensorUnit k A).leftUnitor
  ⟨(ρ_ e.inv).symm ≪≫ whiskerLeftIso _ u ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso e.counit _ ≪≫ λ_ g⟩

/-- Every inverse of the right unitor agrees with the chosen one. -/
theorem r_inv_unique {g}
    (u : 𝟙 _ ≅ (LinearModuleEnd.tensorUnit k A).rightUnitor.hom ≫ g) :
    Nonempty ((LinearModuleEnd.tensorUnit k A).rightUnitor.inv ≅ g) :=
  let e := (LinearModuleEnd.tensorUnit k A).rightUnitor
  ⟨(ρ_ e.inv).symm ≪≫ whiskerLeftIso _ u ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso e.counit _ ≪≫ λ_ g⟩

/-- Every unit for composition is equivalent to the identity 2-functor. -/
theorem unit_unique (U : TensorUnit (LinearModuleEnd.tensorAssociator k A)) :
    Bicategory.Equivalent (LinearModuleEnd k A) U.unit
      (LinearModuleEnd.tensorUnit k A).unit := by
  let V := LinearModuleEnd.tensorUnit k A
  obtain ⟨g, ⟨η⟩, ⟨ε⟩⟩ := FurtherNotions.UnitUnique.isEquivalence_rApp V U.unit
  have h₁ : Bicategory.IsEquivalence g := ⟨_, ⟨ε.symm⟩, ⟨η.symm⟩⟩
  have h₂ : Bicategory.IsEquivalence (U.lApp V.unit) :=
    FurtherNotions.UnitUnique.isEquivalence_lApp U _
  exact ⟨_, Bicategory.IsEquivalence.comp h₁ h₂⟩

/-- A unit whose unitors satisfy the triangles is equivalent to the identity 2-functor by a
transformation that carries its unitors to the given ones. -/
theorem unit_unique_unitors {U : TensorUnit (LinearModuleEnd.tensorAssociator k A)}
    (T : TwoUnitors U) :
    let S := LinearModuleEnd.tensorAssociator k A
    let V := LinearModuleEnd.tensorUnit k A
    ∃ u : U.unit ⟶ V.unit, Bicategory.IsEquivalence u ∧ ∀ F : LinearModuleEnd k A,
      Nonempty (S.tensorHom u (𝟙 F) ≫ V.lApp F ≅ U.lApp F) ∧
        Nonempty (S.tensorHom (𝟙 F) u ≫ V.rApp F ≅ U.rApp F) := by
  obtain ⟨u, hu, hl, hr⟩ :=
    FurtherNotions.UnitUnique.exists_equivalence_unit T (LinearModuleEnd.twoUnitors k A)
  exact ⟨u, hu, fun F => ⟨hl F, hr F⟩⟩

/-- Beside the right unitor every left unitor for which the triangles hold agrees with the given
one. -/
theorem left_unitor_unique {l}
    (T : TwoUnitors (S := LinearModuleEnd.tensorAssociator k A)
      ⟨LinearModuleEnd.unit k A, l, (LinearModuleEnd.tensorUnit k A).rightUnitor⟩)
    (F : LinearModuleEnd k A) :
    Nonempty (l.hom.app F ≅ (LinearModuleEnd.tensorUnit k A).lApp F) :=
  FurtherNotions.UnitUnique.lApp_iso T (LinearModuleEnd.twoUnitors k A) F

/-- Beside the left unitor every right unitor for which the triangles hold agrees with the given
one. -/
theorem right_unitor_unique {r}
    (T : TwoUnitors (S := LinearModuleEnd.tensorAssociator k A)
      ⟨LinearModuleEnd.unit k A, (LinearModuleEnd.tensorUnit k A).leftUnitor, r⟩)
    (F : LinearModuleEnd k A) :
    Nonempty (r.hom.app F ≅ (LinearModuleEnd.tensorUnit k A).rApp F) :=
  FurtherNotions.UnitUnique.rApp_iso T (LinearModuleEnd.twoUnitors k A) F

/-- The unit has identities as its unit and composition constraints and as its cells of `χ`. -/
theorem unit_constraints {m n p : M} (f : m ⟶ n) (g : n ⟶ p) :
    (LinearModuleEnd.tensorUnit k A).unit.1.toPseudofunctor.mapId m = Iso.refl (𝟙 m) ∧
      (LinearModuleEnd.tensorUnit k A).unit.1.toPseudofunctor.mapComp f g = Iso.refl (f ≫ g) :=
  ⟨rfl, rfl⟩

/-- The unitors are the transformations that compare a 2-functor with its composites with `1`. -/
theorem unitor_hom (F : LinearModuleEnd k A) :
    ((LinearModuleEnd.tensorUnit k A).lApp F).hom =
        ModuleTwoFunctor.leftUnitTransformation F.1 ∧
      ((LinearModuleEnd.tensorUnit k A).rApp F).hom =
        ModuleTwoFunctor.rightUnitTransformation F.1 :=
  ⟨rfl, rfl⟩

/-- With the associator the unitors satisfy the triangles, and these satisfy their two axioms. -/
theorem unit_triangles : ∃ T : TwoUnitors (LinearModuleEnd.tensorUnit k A),
    T.UnitPrism₂ (LinearModuleEnd.pentagonator k A) ∧
      T.UnitPrism₃ (LinearModuleEnd.pentagonator k A) :=
  ⟨LinearModuleEnd.twoUnitors k A, LinearModuleEnd.unitPrism₂ k A, LinearModuleEnd.unitPrism₃ k A⟩

section Loops

open FurtherTheory.CentralTwist

/-- The triangles on the 2-category whose 1-cells form a group of two elements, where isomorphic
1-cells are equal. -/
theorem triangles_loops :
    Nonempty (TwoUnitors (LinearModuleEnd.tensorUnit (ZMod 2) loopModule)) :=
  ⟨LinearModuleEnd.twoUnitors (ZMod 2) loopModule⟩

/-- There the triangles are a condition: either unitor can be replaced by another equivalence,
natural in the endofunctor, for which they fail. -/
theorem exists_unitor_without_triangles :
    let U := LinearModuleEnd.tensorUnit (ZMod 2) loopModule
    let S := LinearModuleEnd.tensorAssociator (ZMod 2) loopModule
    (∃ l, IsEmpty (TwoUnitors (S := S) ⟨U.unit, l, U.rightUnitor⟩)) ∧
      ∃ r, IsEmpty (TwoUnitors (S := S) ⟨U.unit, U.leftUnitor, r⟩) :=
  let U := LinearModuleEnd.tensorUnit (ZMod 2) loopModule
  let e := (LinearModuleEnd.tensorAssociator (ZMod 2) loopModule).associator
  ⟨exists_isEmpty_twoUnitors_left (e := e) (l := U.leftUnitor) (fun _ _ => rfl) (fun _ _ => rfl)
      fun _ _ => rfl,
    exists_isEmpty_twoUnitors_right (e := e) (r := U.rightUnitor) (fun _ _ => rfl) (fun _ _ => rfl)
      fun _ _ => rfl⟩

end Loops

open DiscDeloop DiscBase in
set_option backward.isDefEq.respectTransparency false in
/-- On the regular module of `DiscDeloop G A` the comparison of the left unitor is the unit
constraint at the source of the component of `χ`, and that of the right unitor is `0`. -/
theorem unitor_comparison_values {G A : Type} [AddMonoid G] [AddCommGroup A]
    {f : G → G → G → G → A}
    {hf : ∀ a b c d e : G, f b c d e + f a (b + c) d e + f a b c (d + e) =
      f a b c d + f a b (c + d) e + f (a + b) c d e}
    {h₂ : ∀ a c d : G, f a 0 c d = 0} {h₃ : ∀ a b d : G, f a b 0 d = 0}
    (d : G → A) (c m : DiscDeloop G A) :
    val A ((ModuleTwoFunctor.leftUnitTransformation
        (DiscScaled.endo f hf h₂ h₃ d)).comparison c m).hom = d (c.pt + m.pt) ∧
      val A ((ModuleTwoFunctor.rightUnitTransformation
        (DiscScaled.endo f hf h₂ h₃ d)).comparison c m).hom = 0 := by
  simp [ModuleTwoFunctor.leftUnitTransformation, ModuleTwoFunctor.rightUnitTransformation,
    ModuleTwoFunctor.leftUnitχIso, ModuleTwoFunctor.rightUnitχIso,
    ModuleTwoFunctor.Transformation.id, ModuleTwoFunctor.idComparison]
  simp only [DiscEndo.regular_actObj, DiscScaled.endo_obj]
  exact rfl

/-- Composing with the unit on either side does not change a translation. -/
theorem unit_shift (σ π : S₃) :
    let S := LinearModuleEnd.tensorAssociator (ZMod 2) permModule
    let I := (LinearModuleEnd.tensorUnit (ZMod 2) permModule).unit
    (S.tensorObj I (shift σ)).1.obj ⟨⟨π⟩⟩ = ⟨⟨π * σ⟩⟩ ∧
      (S.tensorObj (shift σ) I).1.obj ⟨⟨π⟩⟩ = ⟨⟨π * σ⟩⟩ :=
  ⟨rfl, rfl⟩

/-- A translation by a nontrivial permutation is not the unit. -/
theorem unit_ne_shift (σ : S₃) (h : σ ≠ 1) :
    (LinearModuleEnd.tensorUnit (ZMod 2) permModule).unit ≠ shift σ := by
  intro e
  have h' := congrArg (fun F : LinearModuleEnd (ZMod 2) permModule =>
    (F.1.obj ⟨⟨(1 : S₃)⟩⟩).as.as) e
  exact h ((one_mul σ).symm.trans h'.symm)

/-- In the skew sum both unitors have component `0`. -/
theorem app_skew (φ : ℕ → ℕ) (x : ℕ) (m : Skew) :
    num (((LinearModuleEnd.tensorUnit ℚ ChaoticEndo.module).lApp (skewEnd φ x)).hom.trans.app m) =
        0 ∧
      num (((LinearModuleEnd.tensorUnit ℚ ChaoticEndo.module).rApp (skewEnd φ x)).hom.trans.app
        m) = 0 :=
  ⟨rfl, rfl⟩

end HigherFusion.EndUnitSanity
