import Canon.CategoryTheory.Bicategory.Semistrict.Prefusion
import Canon.Lemmas.Bicategory.Presemisimple.Unfold
import Canon.Lemmas.DouglasReutter.Strictification.Deloop
import Canon.Lemmas.TensorCat.SemisimpleDirectSum
import Canon.Lemmas.TensorCat.SplitSimple
import Canon.TensorCat.Modular
import Mathlib.CategoryTheory.Abelian.Transfer

/-!
# The 2-category of signed words of a fusion category is prefusion

The functor from the signed words of a fusion category to the category is an equivalence, so
the words are finite semisimple.  A fully faithful word is invertible because of the braiding,
so the only object is simple.

## Main results

* `DouglasReutter.Deloop.isPrefusion_semistrict`: the 2-category of signed words of a braided
  fusion category with a twist is prefusion.
-/

universe w v u

open CategoryTheory MonoidalCategory Limits TensorCat

namespace DouglasReutter

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] [IsFusion k C]

namespace SignedWord

include k in
/-- The tensor product of words is additive. -/
theorem monoidalPreadditive : MonoidalPreadditive (SignedWord C) :=
  haveI := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  monoidalPreadditive_of_faithful (forget C)

/-- The tensor product of words is linear. -/
theorem monoidalLinear :
    @MonoidalLinear k _ (SignedWord C) _ _ _ _ (monoidalPreadditive k) :=
  haveI := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  haveI := IsMultitensor.monoidalLinear (k := k) (C := C)
  haveI := monoidalPreadditive k (C := C)
  MonoidalLinear.ofFaithful k (forget C)

/-- The spaces of morphisms of words are finite-dimensional. -/
theorem finiteDimensional_hom (X Y : SignedWord C) : FiniteDimensional k (X ⟶ Y) := by
  have : Module.Finite k ((forget C).obj X ⟶ (forget C).obj Y) :=
    IsLocallyFinite.finite_hom (k := k) X.obj Y.obj
  exact Module.Finite.of_injective ((forget C).mapLinearMap k) (forget C).map_injective

include k in
/-- The unit word is simple. -/
theorem simple_unit : Simple (𝟙_ (SignedWord C)) := by
  have := simple_unit_of_isSemisimple k (C := C)
  exact (simple_obj_iff (forget C) _).1 this

/-- The words of a fusion category form a finite semisimple category. -/
theorem isFiniteSemisimpleCategory : IsFiniteSemisimpleCategory (SignedWord C) k := by
  obtain ⟨a, ha⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  subst ha
  let e := (forget C).asEquivalence
  have : HasFiniteProducts (SignedWord C) :=
    ⟨fun _ => Adjunction.hasLimitsOfShape_of_equivalence (forget C)⟩
  let _ : Abelian (SignedWord C) := abelianOfEquivalence (forget C)
  refine
    { toIsSemisimpleCategory :=
        { toHasFiniteBiproducts := HasFiniteBiproducts.of_hasFiniteProducts
          isSemisimpleObject := fun X => ?_
          comp_ne_zero := fun {X Y Z} _ _ _ {f g} hf hg hfg => ?_ }
      finiteDimensional_hom := finiteDimensional_hom k
      finite_simpleClasses := ?_ }
  · obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨i⟩⟩ := exists_bicone_simple k X.obj
    let T : Fin n → SignedWord C := fun j => ⟨[(S j, true)]⟩
    have hT : ∀ j, Simple (T j) := fun j => by
      have := hS j
      have : Simple ((forget C).obj (T j)) := Simple.of_iso (ρ_ (S j))
      exact (simple_obj_iff (forget C) _).1 this
    let P : SignedWord C := ⟨[(b.pt, true)]⟩
    let B : Bicone T :=
      { pt := P
        π := fun j => ⟨(ρ_ b.pt).hom ≫ b.π j ≫ (ρ_ (S j)).inv⟩
        ι := fun j => ⟨(ρ_ (S j)).hom ≫ b.ι j ≫ (ρ_ b.pt).inv⟩
        ι_π := fun j j' => by
          have key : ((ρ_ (S j)).hom ≫ b.ι j ≫ (ρ_ b.pt).inv) ≫
              (ρ_ b.pt).hom ≫ b.π j' ≫ (ρ_ (S j')).inv =
            (ρ_ (S j)).hom ≫ (if h : j = j' then eqToHom (congrArg S h) else 0) ≫
              (ρ_ (S j')).inv := by
            simp only [Category.assoc, Iso.inv_hom_id_assoc]
            rw [← Category.assoc (b.ι j), b.ι_π]
            split_ifs <;> rfl
          refine SignedWord.hom_ext (key.trans ?_)
          by_cases h : j = j'
          · subst h
            rw [dif_pos rfl, dif_pos rfl]
            simp
            rfl
          · rw [dif_neg h, dif_neg h]
            simp
            rfl }
    refine ⟨n, T, B, hT, ⟨isBilimitOfTotal B ?_⟩, ⟨fullyFaithfulForget.preimageIso
      (ρ_ b.pt ≪≫ i.symm)⟩⟩
    refine (forget C).map_injective ?_
    rw [Functor.map_sum, (forget C).map_id]
    change ∑ j, ((ρ_ b.pt).hom ≫ b.π j ≫ (ρ_ (S j)).inv) ≫
      ((ρ_ (S j)).hom ≫ b.ι j ≫ (ρ_ b.pt).inv) = 𝟙 (b.pt ⊗ 𝟙_ C)
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [← Preadditive.comp_sum]
    simp only [← Category.assoc (b.π _)]
    rw [← Preadditive.sum_comp, IsBilimit.total hb]
    simp
  · have := isIso_of_hom_simple hf
    exact hg (by rw [← IsIso.inv_hom_id_assoc f g, hfg, comp_zero])
  · obtain ⟨n, S, hS, hex⟩ := IsMultifusion.finite_simples (k := k) (C := C)
    refine Finite.of_injective (β := Fin n) (fun x =>
      (hex x.1.out.obj (by
        have := x.2
        exact simple_obj (forget C) x.1.out)).choose) fun x y h => ?_
    obtain ⟨i₁⟩ := (hex x.1.out.obj (haveI := x.2; simple_obj (forget C) x.1.out)).choose_spec
    obtain ⟨i₂⟩ := (hex y.1.out.obj (haveI := y.2; simple_obj (forget C) y.1.out)).choose_spec
    apply Subtype.ext
    rw [← Quotient.out_eq x.1, ← Quotient.out_eq y.1]
    refine Quotient.sound ⟨fullyFaithfulForget.preimageIso (i₁ ≪≫ eqToIso ?_ ≪≫ i₂.symm)⟩
    exact congrArg S h

end SignedWord

namespace Deloop

variable [BraidedCategory C]

omit [Preadditive C] [Linear k C] [IsFusion k C] in
/-- A fully faithful word is an equivalence, with its dual word as inverse. -/
theorem exists_equivalence_of_isFullyFaithful (θ : 𝟭 C ≅ 𝟭 C) {a b : Deloop C} (V : a ⟶ b)
    (hV : Bicategory.IsFullyFaithful V) :
    ∃ e : Bicategory.Equivalence a b, Nonempty (e.hom ≅ V) := by
  obtain ⟨w, hw⟩ : ∃ w : SignedWord C, w = V := ⟨V, rfl⟩
  subst hw
  let _ := SignedWord.rightRigid θ
  obtain ⟨hfull, hfaith⟩ := hV a
  have : (MonoidalCategory.tensorRight w).Full := hfull
  have : (MonoidalCategory.tensorRight w).Faithful := hfaith
  let u : 𝟙_ (SignedWord C) ≅ w ⊗ (wᘁ : SignedWord C) :=
    asIso ((tensorRightAdjunction w (wᘁ : SignedWord C)).unit.app (𝟙_ _)) ≪≫
      whiskerRightIso (MonoidalCategoryStruct.leftUnitor w) (wᘁ : SignedWord C)
  exact ⟨Bicategory.Equivalence.mkOfAdjointifyCounit (f := (w : a ⟶ b))
    (g := ((wᘁ : SignedWord C) : b ⟶ a)) u ((β_ (wᘁ : SignedWord C) w) ≪≫ u.symm),
    ⟨Iso.refl _⟩⟩

include k in
/-- The object of the 2-category of signed words is simple. -/
theorem isSimple (θ : 𝟭 C ≅ 𝟭 C) (X : Deloop C) : Bicategory.IsSimple X :=
  ⟨fun hz => haveI := SignedWord.simple_unit k (C := C)
    Simple.not_isZero (𝟙_ (SignedWord C)) (hz.isZero (𝟙 X)),
    fun _ f hf => Or.inr (exists_equivalence_of_isFullyFaithful θ f hf)⟩

omit [BraidedCategory C] in
/-- The 2-category of signed words of a fusion category is a linear 2-category. -/
theorem locallyLinear : Bicategory.LocallyLinear k (Deloop C) where
  homFinite _ _ := ⟨SignedWord.finiteDimensional_hom k⟩
  whiskerLeft_add f _ _ η η' :=
    (SignedWord.monoidalPreadditive k).whiskerLeft_add (X := (f : SignedWord C)) η η'
  whiskerLeft_smul f _ _ r η :=
    @MonoidalLinear.whiskerLeft_smul k _ (SignedWord C) _ _ _ _ (SignedWord.monoidalPreadditive k)
      (SignedWord.monoidalLinear k) (f : SignedWord C) _ _ r η
  add_whiskerRight η η' h :=
    (SignedWord.monoidalPreadditive k).add_whiskerRight (X := (h : SignedWord C)) η η'
  smul_whiskerRight r η h :=
    @MonoidalLinear.smul_whiskerRight k _ (SignedWord C) _ _ _ _ (SignedWord.monoidalPreadditive k)
      (SignedWord.monoidalLinear k) r _ _ η (h : SignedWord C)

/-- The 2-category of signed words of a fusion category is presemisimple. -/
theorem isPresemisimple (θ : 𝟭 C ≅ 𝟭 C) :
    haveI := locallyLinear k (C := C)
    Bicategory.Presemisimple k (Deloop C) := by
  have hlin := locallyLinear k (C := C)
  have hC := SignedWord.isFiniteSemisimpleCategory k (C := C)
  have hL : Bicategory.IsLocallyAdditive (Deloop C) :=
    { homBiproducts := fun _ _ => inferInstanceAs (HasFiniteBiproducts (SignedWord C))
      whiskerLeft_add := fun f _ _ η η' => hlin.whiskerLeft_add f η η'
      add_whiskerRight := fun η η' h => hlin.add_whiskerRight η η' h }
  refine Bicategory.Presemisimple.mk_of_isLocallySemisimple
    { toIsLocallyAdditive := hL
      isSemisimpleCategory := fun _ _ => inferInstanceAs (IsSemisimpleCategory (SignedWord C)) }
    (fun f => Bicategory.IsLeftAdjoint.mk (adjunction θ f)) (fun {a b} f => ?_)
    (fun X => Bicategory.exists_isDirectSum_of_isSimple (isSimple k θ X))
    fun _ => SignedWord.simple_unit k (C := C)
  suffices h : ∀ g : a ⟶ b, g = SignedWord.dual (C := C) (SignedWord.dual (C := C) f) →
      Bicategory.IsRightAdjoint g from h f (SignedWord.dual_dual (C := C) f).symm
  rintro g rfl
  exact Bicategory.IsRightAdjoint.mk
    (adjunction θ (hom (SignedWord.dual (C := C) f) : b ⟶ a))

/-- The 2-category of signed words of a braided fusion category with a twist is a prefusion
2-category. -/
theorem isPrefusion_semistrict (θ : 𝟭 C ≅ 𝟭 C) : (semistrict C).IsPrefusion k where
  locallyLinear := locallyLinear k
  isPresemisimple := isPresemisimple k θ
  isFiniteSemisimpleCategory _ _ := SignedWord.isFiniteSemisimpleCategory k
  finite_simple := Finite.of_surjective _ Quot.mk_surjective
  tensorLeft_map_add _ _ _ _ _ _ _ := rfl
  tensorLeft_map_smul _ _ _ _ _ _ _ := rfl
  tensorRight_map_add _ _ _ _ _ _ _ := rfl
  tensorRight_map_smul _ _ _ _ _ _ _ := rfl
  exists_isRightDual A := ⟨A, hom (𝟙_ (SignedWord C)), hom (𝟙_ (SignedWord C)),
    ⟨Iso.refl _⟩, ⟨Iso.refl _⟩⟩
  exists_isLeftDual A := ⟨A, hom (𝟙_ (SignedWord C)), hom (𝟙_ (SignedWord C)),
    ⟨Iso.refl _⟩, ⟨Iso.refl _⟩⟩
  isSimple_tensorUnit := isSimple k θ _

end Deloop

end DouglasReutter
