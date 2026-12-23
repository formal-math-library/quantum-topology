import Canon.DouglasReutter.Delooping
import Canon.DouglasReutter.State
import Canon.Lemmas.DouglasReutter.DeloopingDual
import Canon.Lemmas.DouglasReutter.Strictification.Folds
import Canon.Lemmas.DouglasReutter.Strictification.Prefusion
import Canon.Lemmas.TensorCat.Functor

/-!
# Every pre-modular category has a delooping

The 2-category of signed words of a pre-modular category is a spherical prefusion 2-category
and a delooping of the category: the category is equivalent to the category of signed words,
which with the reversed multiplication is the category of endomorphisms of the unit object.
A prefusion 2-category with only one object has a simplicial skeleton.

## Main results

* `DouglasReutter.exists_isRibbonDelooping`: the delooping.
* `DouglasReutter.nonempty_skeleton`: the skeleton.
-/

universe w v u

open CategoryTheory MonoidalCategory TensorCat

namespace DouglasReutter

section Skeleton

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B]
  [∀ a b : B, Preadditive (a ⟶ b)]

/-- A semistrict monoidal 2-category with only one object has a simplicial skeleton. -/
theorem nonempty_skeleton [Subsingleton B] (M : Bicategory.SemistrictMonoidal B) :
    Nonempty (Skeleton M) :=
  ⟨{ obj := {A | Bicategory.IsSimple A}
     hom := fun A X Y => {f | Bicategory.IsSimple A ∧ Bicategory.IsSimple X ∧
      Bicategory.IsSimple Y ∧ ∃ x : Quotient (isIsomorphicSetoid (M.tensorObj A X ⟶ Y)),
        Simple x.out ∧ f = x.out}
     isSimple_of_mem := fun h => h
     simple_of_mem := fun ⟨_, _, _, x, hx, hf⟩ => hf ▸ hx
     mem_obj_of_mem_hom := fun ⟨hA, hX, hY, _⟩ => ⟨hA, hX, hY⟩
     existsUnique_obj := fun A hA => ⟨A, ⟨hA, ⟨Bicategory.Equivalence.id A⟩⟩,
      fun _ _ => Subsingleton.elim _ _⟩
     existsUnique_hom := fun f hA hX hY hf => by
      have := hf
      obtain ⟨e⟩ := Quotient.mk_out (s := isIsomorphicSetoid _) f
      refine ⟨_, ⟨⟨hA, hX, hY, ⟦f⟧, Simple.of_iso e, rfl⟩, ⟨e.symm⟩⟩, ?_⟩
      rintro g ⟨⟨-, -, -, x, -, rfl⟩, ⟨e'⟩⟩
      exact congrArg Quotient.out ((Quotient.out_eq x).symm.trans
        (Quotient.sound ⟨e'.symm⟩)) }⟩

end Skeleton

namespace Deloop

open Bicategory MonoidalOpposite

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C]

/-- The endomorphisms of the unit object with the reversed interchange as braiding. -/
noncomputable abbrev reverseEndBraided :
    BraidedCategory (EndMonoidal (semistrict C).toGrayMonoid.tensorUnit) :=
  @reverseBraiding _ _ _ (semistrict C).toGrayMonoid.endUnitInterchangeBraided

attribute [local instance] reverseEndBraided

variable (C) in
/-- The identity functor from the signed words to the endomorphisms of the unit object. -/
def toEnd : SignedWord C ⥤ EndMonoidal (semistrict C).toGrayMonoid.tensorUnit :=
  𝟭 (SignedWord C)

noncomputable instance : (toEnd C).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => Iso.refl _
      μIso_hom_natural_left := fun _ _ => (Category.comp_id _).trans (Category.id_comp _).symm
      μIso_hom_natural_right := fun _ _ => (Category.comp_id _).trans (Category.id_comp _).symm
      associativity := fun u v w => by
        exact (by simp : 𝟙 (u ⊗ v) ▷ w ≫ 𝟙 ((u ⊗ v) ⊗ w) ≫ (α_ u v w).hom =
          (α_ u v w).hom ≫ u ◁ 𝟙 (v ⊗ w) ≫ 𝟙 (u ⊗ (v ⊗ w)))
      left_unitality := fun u => by
        exact (by simp : (λ_ u).hom = 𝟙 (𝟙_ _) ▷ u ≫ 𝟙 (𝟙_ _ ⊗ u) ≫ (λ_ u).hom)
      right_unitality := fun u => by
        exact (by simp : (ρ_ u).hom = u ◁ 𝟙 (𝟙_ _) ≫ 𝟙 (u ⊗ 𝟙_ _) ≫ (ρ_ u).hom) }

noncomputable instance : (toEnd C).Braided where
  braided u v := by
    refine ((Category.id_comp _).trans ?_).trans (Category.comp_id _).symm
    exact (eq_of_heq ((semistrict C).toGrayMonoid.endUnitBraiding_inv
      ((toEnd C).obj v) ((toEnd C).obj u))).symm

variable (C) in
/-- The equivalence from the category to the endomorphisms of the unit object, with the
opposite multiplication. -/
noncomputable def functor : C ⥤ (EndMonoidal (semistrict C).toGrayMonoid.tensorUnit)ᴹᵒᵖ :=
  (SignedWord.forget C).asEquivalence.inverse ⋙ toEnd C ⋙ mopFunctor _

instance : (toEnd C).IsEquivalence :=
  inferInstanceAs (𝟭 (SignedWord C)).IsEquivalence

instance : (functor C).IsEquivalence := by
  have : (mopFunctor (EndMonoidal (semistrict C).toGrayMonoid.tensorUnit)).IsEquivalence :=
    (MonoidalOpposite.mopEquiv _).isEquivalence_functor
  unfold functor
  infer_instance

/-- The equivalence is braided for the interchange. -/
@[instance_reducible]
noncomputable def functorBraided :
    @Functor.Braided C _ _ _ (EndMonoidal (semistrict C).toGrayMonoid.tensorUnit)ᴹᵒᵖ _ _
      (semistrict C).toGrayMonoid.endUnitBraided (functor C) :=
  let _ : (SignedWord.forget C).asEquivalence.functor.Braided :=
    inferInstanceAs (SignedWord.forget C).Braided
  let _ := TensorCat.inverseBraided (SignedWord.forget C).asEquivalence
  inferInstanceAs ((SignedWord.forget C).asEquivalence.inverse ⋙ toEnd C ⋙ mopFunctor _).Braided

omit [BraidedCategory C] in
/-- The inverse of the functor to the category takes the twist to the twist of the words. -/
theorem inverse_map_twist (θ : 𝟭 C ≅ 𝟭 C) (X : C) :
    (SignedWord.forget C).asEquivalence.inverse.map (θ.hom.app X) =
      (SignedWord.twist θ).hom.app ((SignedWord.forget C).asEquivalence.inverse.obj X) := by
  apply (SignedWord.forget C).map_injective
  let e := (SignedWord.forget C).asEquivalence
  exact (cancel_mono (e.counitIso.hom.app X)).1 ((e.counitIso.hom.naturality (θ.hom.app X)).trans
    (θ.hom.naturality (e.counitIso.hom.app X)))

end Deloop

/-- Every pre-modular category has a delooping that is a spherical prefusion 2-category. -/
theorem exists_isRibbonDelooping (k : Type w) [Field k] {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
    (θ : 𝟭 C ≅ 𝟭 C) (hθ : IsPremodular k θ) :
    ∃ (B : Type u) (_ : Bicategory.{v, u} B) (_ : Bicategory.Strict B)
      (_ : ∀ a b : B, Preadditive (a ⟶ b)) (_ : ∀ a b : B, Linear k (a ⟶ b))
      (M : Bicategory.SemistrictMonoidal B) (P : M.PlanarPivotal)
      (S : Bicategory.SemistrictMonoidal.Pivotal P),
      M.IsPrefusion k ∧ S.IsSpherical ∧ IsRibbonDelooping k θ S := by
  obtain ⟨hF, hR⟩ := hθ
  refine ⟨Deloop C, inferInstance, inferInstance, inferInstance, inferInstance,
    Deloop.semistrict C, Deloop.planar hR.1, Deloop.pivotal hR,
    Deloop.isPrefusion_semistrict k θ, Deloop.isSpherical_pivotal hR, ?_⟩
  have hl := Deloop.locallyLinear k (C := C)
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
    refine (Deloop.isTransport_of_isRightOverTwist hR _ hτ).heq.trans (heq_of_eq ?_)
    exact (Deloop.inverse_map_twist θ X).symm
  refine ⟨hR, inferInstance, hi, he, hC, hD,
    ⟨fun _ _ _ f _ _ r η η' => by rw [hl.whiskerLeft_add, hl.whiskerLeft_smul],
      fun _ _ _ _ _ g r η η' => by rw [hl.add_whiskerRight, hl.smul_whiskerRight]⟩,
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

end DouglasReutter
