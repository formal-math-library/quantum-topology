import Canon.Lemmas.DouglasReutter.Strictification.Delooping

/-!
# Every ribbon category has a delooping

Let `C` be a ribbon category over a field whose tensor product is linear in each variable.  The
2-category of signed words of `C`, with the dual words as dual objects, is a delooping of `C`.
Neither semisimplicity of `C` nor finiteness of its spaces of morphisms is needed.

## Main results

* `Checks.RibbonDelooping.exists_isRibbonDelooping`: the delooping, a spherical pivotal
  2-category.
-/

universe w v u

open CategoryTheory MonoidalCategory TensorCat DouglasReutter

namespace Checks.RibbonDelooping

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]

/-- Horizontal composition of signed words is linear in each 2-morphism. -/
theorem whisker_add_smul :
    (∀ (a b c : Deloop C) (f : a ⟶ b) (g g' : b ⟶ c) (r : k) (η η' : g ⟶ g'),
        Bicategory.whiskerLeft f (r • η + η') =
          r • Bicategory.whiskerLeft f η + Bicategory.whiskerLeft f η') ∧
      ∀ (a b c : Deloop C) (f f' : a ⟶ b) (g : b ⟶ c) (r : k) (η η' : f ⟶ f'),
        Bicategory.whiskerRight (r • η + η') g =
          r • Bicategory.whiskerRight η g + Bicategory.whiskerRight η' g := by
  have hp : MonoidalPreadditive (SignedWord C) :=
    monoidalPreadditive_of_faithful (SignedWord.forget C)
  have hl : MonoidalLinear k (SignedWord C) := MonoidalLinear.ofFaithful k (SignedWord.forget C)
  refine ⟨fun _ _ _ f _ _ r η η' => ?_, fun _ _ _ _ _ g r η η' => ?_⟩
  · exact (hp.whiskerLeft_add (X := (f : SignedWord C)) (r • η) η').trans
      (congrArg (· + _) (hl.whiskerLeft_smul (f : SignedWord C) r η))
  · exact (hp.add_whiskerRight (X := (g : SignedWord C)) (r • η) η').trans
      (congrArg (· + _) (hl.smul_whiskerRight r η (g : SignedWord C)))

/-- Every ribbon category over a field with linear tensor product has a delooping, which is a
spherical pivotal 2-category. -/
theorem exists_isRibbonDelooping [BraidedCategory C] (θ : 𝟭 C ≅ 𝟭 C) (hR : IsRibbon θ) :
    ∃ (B : Type u) (_ : Bicategory.{v, u} B) (_ : Bicategory.Strict B)
      (_ : ∀ a b : B, Preadditive (a ⟶ b)) (_ : ∀ a b : B, Linear k (a ⟶ b))
      (M : Bicategory.SemistrictMonoidal B) (P : M.PlanarPivotal)
      (S : Bicategory.SemistrictMonoidal.Pivotal P),
      S.IsSpherical ∧ IsRibbonDelooping k θ S := by
  refine ⟨Deloop C, inferInstance, inferInstance, inferInstance, inferInstance,
    Deloop.semistrict C, Deloop.planar hR.1, Deloop.pivotal hR,
    Deloop.isSpherical_pivotal hR, ?_⟩
  have hi : ∀ A : Deloop C, ∃ h : _ = _, (Deloop.pivotal hR).coev A = eqToHom h :=
    fun _ => ⟨rfl, Deloop.hom_eq_of_letters_eq rfl⟩
  have he : ∀ A : Deloop C, ∃ h : _ = _, (Deloop.pivotal hR).ev A = eqToHom h :=
    fun _ => ⟨rfl, Deloop.hom_eq_of_letters_eq rfl⟩
  have hC : ∀ A : Deloop C, ∃ h : _ = _, ((Deloop.pivotal hR).cuspC A).hom = eqToHom h :=
    fun _ => ⟨Deloop.hom_eq_of_letters_eq rfl, rfl⟩
  have hD : ∀ A : Deloop C, ∃ h : _ = _, ((Deloop.pivotal hR).cuspD A).hom = eqToHom h :=
    fun _ => ⟨Deloop.hom_eq_of_letters_eq rfl, rfl⟩
  have hτ : ∀ X : C, ∃ τ, Bicategory.SemistrictMonoidal.IsRightOverTwist (Deloop.semistrict C)
      (Deloop.pivotal hR).dualObj (Deloop.pivotal hR).coev (Deloop.pivotal hR).ev
      (Deloop.pivotal hR).dualObj_dualObj (Deloop.planar hR.1) (Deloop.pivotal hR).cuspC
      (Deloop.pivotal hR).cuspD (((Deloop.functor C).obj X).unmop :
        (Deloop.semistrict C).tensorUnit ⟶ (Deloop.semistrict C).tensorUnit) τ ∧
      HEq τ ((Deloop.functor C).map (θ.hom.app X)).unmop := fun X => by
    obtain ⟨τ, hτ⟩ := Deloop.exists_isRightOverTwist hR
      (((Deloop.functor C).obj X).unmop :
        (Deloop.semistrict C).tensorUnit ⟶ (Deloop.semistrict C).tensorUnit)
    refine ⟨τ, hτ, ?_⟩
    exact (Deloop.isTransport_of_isRightOverTwist hR _ hτ).heq.trans
      (heq_of_eq (Deloop.inverse_map_twist θ X).symm)
  refine ⟨hR, inferInstance, hi, he, hC, hD, whisker_add_smul k,
    Deloop.functor C, Deloop.functorBraided, inferInstance,
    fun X => exists_iso_endDual_of_rightOverTwist (hF := Deloop.functorBraided)
      (Deloop.pivotal hR) hi he hC hD hτ X,
    ?_, ?_, hτ⟩
  · intro X Y α β
    have : (SignedWord.forget C).asEquivalence.functor.Additive :=
      inferInstanceAs ((SignedWord.forget C).Additive)
    exact (SignedWord.forget C).asEquivalence.inverse.map_add (f := α) (g := β)
  · intro X Y r α
    have : (SignedWord.forget C).asEquivalence.functor.Linear k :=
      inferInstanceAs ((SignedWord.forget C).Linear k)
    exact (SignedWord.forget C).asEquivalence.inverse.map_smul r α

end Checks.RibbonDelooping
