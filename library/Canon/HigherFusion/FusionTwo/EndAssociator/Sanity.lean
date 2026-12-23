import Canon.HigherFusion.FusionTwo.EndAssociator
import Canon.HigherFusion.FusionTwo.EndMonoidal
import Canon.Lemmas.FurtherTheory.FusionTwo.CentralTwist
import Canon.Lemmas.HigherFusion.FusionTwo.Module.DiscScaled
import Canon.Lemmas.HigherFusion.FusionTwo.Module.LinearEndModels

/-!
# Tests of the associator of composition

The associator has identity components, so in the skew sum they are `0`, which is no unit for
composition there. The chosen inverse has components isomorphic to identities and agrees with any
other inverse. It satisfies the pentagon and, with the unitors, the triangles, up to coherent
invertible modifications; the pentagon is a condition, which another equivalence between the two
bracketings fails. Its comparisons are those of `assocTransformation`, which on the discrete delooping
carry the composition constraint of the last factor. Both bracketings of three translations multiply the
three permutations in order.
-/

namespace HigherFusion.EndAssociatorSanity

open CategoryTheory Bicategory LinearEndModels ChaoticEndo
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

attribute [local instance] fact_prime_two subsingleton_units_two skewPreadditive skewLinear

universe w w₁ v₁ u₁ w₂ v₂ u₂

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] (k : Type w) [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] (A : ModuleTwoCategory MC M)

/-- The components of the associator are identities. -/
theorem assocApp_component (E F G : LinearModuleEnd k A) (m : M) :
    ((LinearModuleEnd.tensorAssociator k A).assocApp E F G).hom.trans.app m =
      𝟙 (G.1.obj (F.1.obj (E.1.obj m))) :=
  rfl

/-- The components of the inverse are isomorphic to identities. -/
theorem assoc_inv_component (E F G : LinearModuleEnd k A) (m : M) :
    Nonempty (((LinearModuleEnd.tensorAssociator k A).associator.inv.app
      ((E, F), G)).hom.trans.app m ≅ 𝟙 (G.1.obj (F.1.obj (E.1.obj m)))) := by
  let u := (LinearModuleEnd.tensorAssociator k A).associator.unit
  let X := ((E, F), G)
  refine ⟨(λ_ _).symm ≪≫ Iso.symm ⟨(u.hom.as.app X).hom.1.as.app m,
    (u.inv.as.app X).hom.1.as.app m, ?_, ?_⟩⟩
  · exact congrArg (fun t => (t.as.app X).hom.1.as.app m) u.hom_inv_id
  · exact congrArg (fun t => (t.as.app X).hom.1.as.app m) u.inv_hom_id

/-- Every inverse of the associator agrees with the chosen one. -/
theorem assoc_inv_unique {g}
    (u : 𝟙 _ ≅ (LinearModuleEnd.tensorAssociator k A).associator.hom ≫ g) :
    Nonempty ((LinearModuleEnd.tensorAssociator k A).associator.inv ≅ g) :=
  let e := (LinearModuleEnd.tensorAssociator k A).associator
  ⟨(ρ_ e.inv).symm ≪≫ whiskerLeftIso _ u ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso e.counit _ ≪≫ λ_ g⟩

/-- The component in the skew sum is `0`, and composing with it is not trivial. -/
theorem assocApp_skew (φ φ' φ'' : ℕ → ℕ) (x x' x'' y : ℕ) (m : Skew) :
    let E := skewEnd φ x
    let F := skewEnd φ' x'
    let G := skewEnd φ'' x''
    let a := (LinearModuleEnd.tensorAssociator ℚ ChaoticEndo.module).assocApp E F G
    num (a.hom.trans.app m) = 0 ∧
      ∀ θ : (LinearModuleEnd.tensorAssociator ℚ ChaoticEndo.module).tensorObj E
          ((LinearModuleEnd.tensorAssociator ℚ ChaoticEndo.module).tensorObj F G) ⟶ E,
        num (θ.hom.trans.app m) = y → num ((a ≫ θ).hom.trans.app m) = y + 1 :=
  ⟨rfl, fun θ h => by
    show 2 * 0 + num (θ.hom.trans.app m) + 1 = y + 1
    rw [h, Nat.mul_zero, Nat.zero_add]⟩

/-- The comparisons of the associator are those of the bracketing transformation. -/
theorem assocApp_hom (E F G : LinearModuleEnd k A) :
    ((LinearModuleEnd.tensorAssociator k A).assocApp E F G).hom =
      ModuleTwoFunctor.assocTransformation E.1 F.1 G.1 :=
  rfl

/-- The associator satisfies the pentagon, up to an invertible modification that is coherent. -/
theorem assoc_pentagon :
    ∃ P : Pentagonator (LinearModuleEnd.tensorAssociator k A), P.Associahedron :=
  ⟨LinearModuleEnd.pentagonator k A, LinearModuleEnd.pentagonator_associahedron k A⟩

section Loops

open FurtherTheory.CentralTwist

/-- The pentagon on the 2-category whose 1-cells form a group of two elements, where isomorphic 1-cells
are equal. -/
theorem pentagon_loops :
    Nonempty (Pentagonator (LinearModuleEnd.tensorAssociator (ZMod 2) loopModule)) :=
  ⟨LinearModuleEnd.pentagonator (ZMod 2) loopModule⟩

/-- There the pentagon is a condition: another equivalence between the two bracketings, natural in the
three endofunctors, admits no pentagonator. -/
theorem exists_associator_without_pentagon :
    ∃ e, IsEmpty (Pentagonator
      ⟨(LinearModuleEnd.tensorAssociator (ZMod 2) loopModule).tensor, e⟩) :=
  exists_isEmpty_pentagonator (LinearModuleEnd.tensorAssociator (ZMod 2) loopModule).associator
    fun _ _ => rfl

end Loops

/-- With the unitors the associator satisfies the triangles, up to invertible modifications. -/
theorem assoc_triangles : Nonempty (TwoUnitors (LinearModuleEnd.tensorUnit k A)) :=
  ⟨LinearModuleEnd.twoUnitors k A⟩

open DiscDeloop DiscBase in
set_option backward.isDefEq.respectTransparency false in
/-- On the regular module of `DiscDeloop G A` the comparison of the associator is the composition
constraint of the last factor at the source of the component of `χ`, whatever the other two are. -/
theorem assoc_comparison_value {G A : Type} [AddMonoid G] [AddCommGroup A]
    {f : G → G → G → G → A}
    {hf : ∀ a b c d e : G, f b c d e + f a (b + c) d e + f a b c (d + e) =
      f a b c d + f a b (c + d) e + f (a + b) c d e}
    {h₂ : ∀ a c d : G, f a 0 c d = 0} {h₃ : ∀ a b d : G, f a b 0 d = 0}
    (d d' d'' : G → A) (c m : DiscDeloop G A) :
    val A ((ModuleTwoFunctor.assocTransformation (DiscScaled.endo f hf h₂ h₃ d)
      (DiscScaled.endo f hf h₂ h₃ d') (DiscScaled.endo f hf h₂ h₃ d'')).comparison c m).hom =
        -d'' (c.pt + m.pt) := by
  simp [ModuleTwoFunctor.assocTransformation, ModuleTwoFunctor.assocχIso,
    ModuleTwoFunctor.Transformation.id, ModuleTwoFunctor.idComparison]
  simp only [DiscEndo.regular_actObj, DiscScaled.endo_obj]

/-- Both bracketings translate by the product in order. -/
theorem tensorObj_shift (σ τ υ : S₃) :
    let S := LinearModuleEnd.tensorAssociator (ZMod 2) permModule
    (S.tensorObj (S.tensorObj (shift σ) (shift τ)) (shift υ)).1.obj ⟨⟨1⟩⟩ = ⟨⟨1 * σ * τ * υ⟩⟩ ∧
      (S.tensorObj (shift σ) (S.tensorObj (shift τ) (shift υ))).1.obj ⟨⟨1⟩⟩ =
        ⟨⟨1 * σ * τ * υ⟩⟩ :=
  ⟨rfl, rfl⟩

end HigherFusion.EndAssociatorSanity
