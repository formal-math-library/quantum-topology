/-
The tensor category of graded vector spaces on words maps to every tensor category, with the
letters sent to given objects.
-/
import Canon.Lemmas.BraidedDualizability.FreeTest.Graded
import Canon.Lemmas.BraidedDualizability.FreeTest.Words
import Canon.Lemmas.PrTensor.EilenbergWatts
import Mathlib.CategoryTheory.Adjunction.Additive
import Mathlib.CategoryTheory.Monoidal.Functor

/-!
# The universal property of graded vector spaces on words

For a family `t : S → C` of objects of a tensor category `C` in the presentable setting, the
functor `wordHom C t`, sending `x` to the spaces `Hom(wordObj t w, x)`, is lax monoidal. Its left
adjoint `wordFunctor C t` is monoidal, cocontinuous and linear and sends the line at a word to
the tensor product of its letters.
-/

namespace BraidedDualizability.FreeTest

open CategoryTheory CategoryTheory.Limits MonoidalCategory GradedObject PrTensor PrTensorLemmas

universe u

/-- Equality of words is decidable, classically. -/
@[instance_reducible]
noncomputable def wordDecidableEq (S : Type u) : DecidableEq (FreeAddMonoid S) :=
  Classical.decEq _

attribute [local instance] preservesColimits_curriedTensor_left
  preservesColimits_curriedTensor_right gradedObjectPreadditive gradedObjectLinear
  wordDecidableEq gradedMonoidal

variable {k : Type u} [Field k] {S : Type u} (C : TensCat k) (t : S → C.carrier)

/-- The tensor category of vector spaces graded by the words on `S`. -/
abbrev WordSpace (k : Type u) [Field k] (S : Type u) : Type (u + 1) :=
  Graded k (FreeAddMonoid S)

/-- The spaces of morphisms out of the tensor products of words. -/
noncomputable abbrev wordHom : C.carrier ⥤ WordSpace k S where
  obj x w := ModuleCat.of k (wordObj t w ⟶ x)
  map f w := ModuleCat.ofHom (Linear.rightComp k (wordObj t w) f)
  map_id x := by
    funext w
    exact ModuleCat.hom_ext (LinearMap.ext fun g => Category.comp_id g)
  map_comp f f' := by
    funext w
    exact ModuleCat.hom_ext (LinearMap.ext fun g => (Category.assoc g f f').symm)

/-- The product of morphisms out of two words. -/
noncomputable def wordMul (x y : C.carrier) (i j : FreeAddMonoid S) :
    (wordObj t i ⟶ x) →ₗ[k] (wordObj t j ⟶ y) →ₗ[k] (wordObj t (i + j) ⟶ x ⊗ y) :=
  have := C.isPrTensor.monoidalPreadditiveB
  have := C.isPrTensor.monoidalLinear
  LinearMap.mk₂ k (fun f g => (wordIso t i j).inv ≫ (f ⊗ₘ g))
    (fun f f' g => by rw [MonoidalPreadditive.add_tensor, Preadditive.comp_add])
    (fun c f g => by
      rw [tensorHom_def, MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul,
        ← tensorHom_def])
    (fun f g g' => by rw [MonoidalPreadditive.tensor_add, Preadditive.comp_add])
    (fun c f g => by
      rw [tensorHom_def, MonoidalLinear.whiskerLeft_smul, Linear.comp_smul, Linear.comp_smul,
        ← tensorHom_def])

/-- The tensorator of `wordHom`. -/
noncomputable def wordHomμ (x y : C.carrier) :
    (wordHom C t).obj x ⊗ (wordHom C t).obj y ⟶ (wordHom C t).obj (x ⊗ y) :=
  tensorDesc fun i j => ModuleCat.ofHom (TensorProduct.lift (wordMul C t x y i j))

/-- The tensorator of `wordHom` on elementary tensors. -/
theorem wordHomμ_apply (x y : C.carrier) (i j n : FreeAddMonoid S) (h : i + j = n)
    (f : wordObj t i ⟶ x) (g : wordObj t j ⟶ y) :
    wordHomμ C t x y n
        (ιT ((wordHom C t).obj x) ((wordHom C t).obj y) i j n h (f ⊗ₜ g)) =
      eqToHom (congrArg (wordObj t) h.symm) ≫ (wordIso t i j).inv ≫ (f ⊗ₘ g) := by
  subst h
  rw [eqToHom_refl, Category.id_comp]
  change (ιT ((wordHom C t).obj x) ((wordHom C t).obj y) i j (i + j) rfl ≫
    wordHomμ C t x y (i + j)) (f ⊗ₜ g) = _
  rw [wordHomμ, ιT_tensorDesc]
  rfl

/-- The left unit law of the products of morphisms out of words. -/
theorem word_leftUnit {x : C.carrier} (n : FreeAddMonoid S) (f : wordObj t n ⟶ x) :
    f = (eqToHom (congrArg (wordObj t) (zero_add n).symm) ≫ (wordIso t 0 n).inv ≫
      ((𝟙 (wordObj t 0) : wordObj t 0 ⟶ 𝟙_ C.carrier) ⊗ₘ f)) ≫ (λ_ x).hom := by
  have h : eqToHom (congrArg (wordObj t) (zero_add n).symm) ≫ (wordIso t 0 n).inv =
      (λ_ (wordObj t n)).inv :=
    congrArg Iso.inv (Iso.ext (wordIso_zero_left t n) :
      wordIso t 0 n ≪≫ eqToIso (congrArg (wordObj t) (zero_add n)) = λ_ (wordObj t n))
  have e : f = ((λ_ (wordObj t n)).inv ≫ (𝟙 (𝟙_ C.carrier) ⊗ₘ f)) ≫ (λ_ x).hom := by simp
  exact e.trans (congrArg (· ≫ (λ_ x).hom)
    ((congrArg (· ≫ (𝟙 (𝟙_ C.carrier) ⊗ₘ f)) h.symm).trans (Category.assoc _ _ _)))

/-- The right unit law of the products of morphisms out of words. -/
theorem word_rightUnit {x : C.carrier} (n : FreeAddMonoid S) (f : wordObj t n ⟶ x) :
    f = (eqToHom (congrArg (wordObj t) (add_zero n).symm) ≫ (wordIso t n 0).inv ≫
      (f ⊗ₘ (𝟙 (wordObj t 0) : wordObj t 0 ⟶ 𝟙_ C.carrier))) ≫ (ρ_ x).hom := by
  have h : eqToHom (congrArg (wordObj t) (add_zero n).symm) ≫ (wordIso t n 0).inv =
      (ρ_ (wordObj t n)).inv :=
    congrArg Iso.inv (Iso.ext (wordIso_zero_right t n) :
      wordIso t n 0 ≪≫ eqToIso (congrArg (wordObj t) (add_zero n)) = ρ_ (wordObj t n))
  have e : f = ((ρ_ (wordObj t n)).inv ≫ (f ⊗ₘ 𝟙 (𝟙_ C.carrier))) ≫ (ρ_ x).hom := by simp
  exact e.trans (congrArg (· ≫ (ρ_ x).hom)
    ((congrArg (· ≫ (f ⊗ₘ 𝟙 (𝟙_ C.carrier))) h.symm).trans (Category.assoc _ _ _)))

/-- The unit of `wordHom`. -/
noncomputable def wordHomε : 𝟙_ (WordSpace k S) ⟶ (wordHom C t).obj (𝟙_ C.carrier) :=
  gradedUnitDesc (w := (0 : FreeAddMonoid S)) (Y := (wordHom C t).obj (𝟙_ C.carrier)) (𝟙 _)

/-- The functor `wordHom` is lax monoidal. -/
@[instance_reducible]
noncomputable def wordHomLaxMonoidal : (wordHom C t).LaxMonoidal :=
  Functor.LaxMonoidal.ofTensorHom
    (ε := wordHomε C t)
    (μ := wordHomμ C t)
    (μ_natural := fun {x x' y y'} f g => by
      apply tensor_hom_ext
      intro i j
      apply ModuleCat.MonoidalCategory.tensor_ext
      intro a b
      have h₁ := wordHomμ_apply C t x' y' i j (i + j) rfl (a ≫ f) (b ≫ g)
      have h₂ := wordHomμ_apply C t x y i j (i + j) rfl a b
      change wordHomμ C t x' y' (i + j) ((ιT _ _ i j (i + j) rfl ≫
          ((wordHom C t).map f ⊗ₘ (wordHom C t).map g) (i + j)) (a ⊗ₜ b)) = _
      rw [ιT_tensorHom]
      refine h₁.trans ?_
      change _ = ((show wordObj t (i + j) ⟶ x ⊗ y from wordHomμ C t x y (i + j) (ιT _ _ i j _ rfl
        (a ⊗ₜ b))) ≫ (f ⊗ₘ g))
      rw [h₂]
      simp only [Category.assoc]
      exact congrArg (eqToHom _ ≫ (wordIso t i j).inv ≫ ·)
        (tensorHom_comp_tensorHom _ _ _ _).symm)
    (associativity := fun x y z => by
      funext n
      refine GradedObject.Monoidal.tensorObj₃'_ext _ _ ?_
      intro i j l h
      cases h
      apply ModuleCat.MonoidalCategory.tensor_ext₃'
      intro f g w
      let P := (wordHom C t).obj x
      let Q := (wordHom C t).obj y
      let R := (wordHom C t).obj z
      have hL : GradedObject.Monoidal.ιTensorObj₃' P Q R i j l (i + j + l) rfl ≫
          ((wordHomμ C t x y) ▷ R : (P ⊗ Q) ⊗ R ⟶ _) (i + j + l) =
          ((ιT P Q i j (i + j) rfl ≫ wordHomμ C t x y (i + j)) ▷ R l) ≫
            ιT _ R (i + j) l (i + j + l) rfl := by
        rw [GradedObject.Monoidal.ιTensorObj₃'_eq P Q R i j l _ rfl _ rfl]
        refine (Category.assoc _ _ _).trans ?_
        rw [comp_whiskerRight, Category.assoc, ← ιT_whiskerRight]
        rfl
      have hR : GradedObject.Monoidal.ιTensorObj₃ P Q R i j l (i + j + l) rfl ≫
          (P ◁ (wordHomμ C t y z) : P ⊗ (Q ⊗ R) ⟶ _) (i + j + l) =
          (P i ◁ (ιT Q R j l (j + l) rfl ≫ wordHomμ C t y z (j + l))) ≫
            ιT P _ i (j + l) (i + j + l) (add_assoc i j l).symm := by
        rw [GradedObject.Monoidal.ιTensorObj₃_eq P Q R i j l _ rfl _ rfl]
        refine (Category.assoc _ _ _).trans ?_
        rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, ← ιT_whiskerLeft]
        rfl
      have eL : ((GradedObject.Monoidal.ιTensorObj₃' P Q R i j l (i + j + l) rfl ≫
          ((wordHomμ C t x y ⊗ₘ 𝟙 R) ≫ wordHomμ C t (x ⊗ y) z ≫
            (wordHom C t).map (α_ x y z).hom : (P ⊗ Q) ⊗ R ⟶ _) (i + j + l))
            ((f ⊗ₜ g) ⊗ₜ w)) =
          (((wordIso t (i + j) l).inv ≫ (((wordIso t i j).inv ≫ (f ⊗ₘ g)) ⊗ₘ w)) ≫
            (α_ x y z).hom) := by
        rw [tensorHom_id]
        change ((GradedObject.Monoidal.ιTensorObj₃' P Q R i j l (i + j + l) rfl ≫
          ((wordHomμ C t x y) ▷ R : (P ⊗ Q) ⊗ R ⟶ _) (i + j + l)) ≫
            wordHomμ C t (x ⊗ y) z (i + j + l) ≫ (wordHom C t).map (α_ x y z).hom (i + j + l))
              ((f ⊗ₜ g) ⊗ₜ w) = _
        rw [hL]
        change (wordHomμ C t (x ⊗ y) z (i + j + l) (ιT _ R (i + j) l _ rfl
          (wordHomμ C t x y (i + j) (ιT P Q i j _ rfl (f ⊗ₜ g)) ⊗ₜ w))) ≫ (α_ x y z).hom = _
        rw [wordHomμ_apply, wordHomμ_apply]
        simp only [eqToHom_refl, Category.id_comp]
      have eR : ((GradedObject.Monoidal.ιTensorObj₃' P Q R i j l (i + j + l) rfl ≫
          ((α_ P Q R).hom ≫ (𝟙 P ⊗ₘ wordHomμ C t y z) ≫ wordHomμ C t x (y ⊗ z) :
            (P ⊗ Q) ⊗ R ⟶ _) (i + j + l)) ((f ⊗ₜ g) ⊗ₜ w)) =
          eqToHom (congrArg (wordObj t) (add_assoc i j l)) ≫ (wordIso t i (j + l)).inv ≫
            (f ⊗ₘ ((wordIso t j l).inv ≫ (g ⊗ₘ w))) := by
        rw [id_tensorHom]
        change ((GradedObject.Monoidal.ιTensorObj₃' P Q R i j l (i + j + l) rfl ≫
          (GradedObject.Monoidal.associator P Q R).hom (i + j + l)) ≫
            (P ◁ (wordHomμ C t y z) : P ⊗ (Q ⊗ R) ⟶ _) (i + j + l) ≫
              wordHomμ C t x (y ⊗ z) (i + j + l)) ((f ⊗ₜ g) ⊗ₜ w) = _
        rw [GradedObject.Monoidal.ιTensorObj₃'_associator_hom, Category.assoc,
          ← Category.assoc (GradedObject.Monoidal.ιTensorObj₃ P Q R i j l _ rfl), hR]
        change wordHomμ C t x (y ⊗ z) (i + j + l) (ιT P _ i (j + l) _ _
          (f ⊗ₜ wordHomμ C t y z (j + l) (ιT Q R j l _ rfl (g ⊗ₜ w)))) = _
        rw [wordHomμ_apply, wordHomμ_apply]
        simp only [eqToHom_refl, Category.id_comp]
      refine eL.trans (Eq.trans ?_ eR.symm)
      have h := wordIso_assoc t i j l
      have h' : (wordIso t (i + j) l).inv ≫ (wordIso t i j).inv ▷ wordObj t l ≫
          (α_ (wordObj t i) (wordObj t j) (wordObj t l)).hom =
          eqToHom (congrArg (wordObj t) (add_assoc i j l)) ≫ (wordIso t i (j + l)).inv ≫
            wordObj t i ◁ (wordIso t j l).inv := by
        rw [← cancel_mono (wordObj t i ◁ (wordIso t j l).hom ≫ (wordIso t i (j + l)).hom)]
        simp only [Category.assoc]
        rw [← h]
        simp
      calc _ = ((wordIso t (i + j) l).inv ≫ (wordIso t i j).inv ▷ wordObj t l ≫
            (α_ (wordObj t i) (wordObj t j) (wordObj t l)).hom) ≫ (f ⊗ₘ (g ⊗ₘ w)) := by
            simp only [Category.assoc]
            rw [← associator_naturality, ← tensorHom_id, tensorHom_comp_tensorHom_assoc,
              Category.id_comp]
        _ = _ := by
            rw [h']
            simp only [Category.assoc]
            rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp])
    (left_unitality := fun x => by
      rw [← cancel_epi (λ_ ((wordHom C t).obj x)).inv, Iso.inv_hom_id]
      funext n
      refine ModuleCat.hom_ext (LinearMap.ext fun f => ?_)
      let P := (wordHom C t).obj x
      have e : ιT (𝟙_ (WordSpace k S)) P 0 n n (zero_add n) ≫
          (wordHomε C t ▷ P : 𝟙_ _ ⊗ P ⟶ _) n =
          (wordHomε C t 0 ▷ P n) ≫ ιT _ P 0 n n (zero_add n) := ιT_whiskerRight _ _ _ _ _ _
      rw [tensorHom_id]
      change f = (((λ_ (P n)).inv ≫ Monoidal.tensorUnit₀.inv ▷ P n ≫
        (ιT (𝟙_ (WordSpace k S)) P 0 n n (zero_add n) ≫
          (wordHomε C t ▷ P : 𝟙_ _ ⊗ P ⟶ _) n)) ≫ wordHomμ C t (𝟙_ _) x n ≫
            (wordHom C t).map (λ_ x).hom n) f
      rw [e]
      change f = (wordHomμ C t (𝟙_ _) x n (ιT _ P 0 n n (zero_add n)
        (wordHomε C t 0 (gradedUnitGen k (FreeAddMonoid S) 0) ⊗ₜ f))) ≫ (λ_ x).hom
      rw [show wordHomε C t 0 (gradedUnitGen k (FreeAddMonoid S) 0) = 𝟙 _ from
        gradedUnitDesc_gen _]
      exact (word_leftUnit C t n f).trans
        (congrArg (· ≫ _) (wordHomμ_apply C t _ _ _ _ _ _ _ _)).symm)
    (right_unitality := fun x => by
      rw [← cancel_epi (ρ_ ((wordHom C t).obj x)).inv, Iso.inv_hom_id]
      funext n
      refine ModuleCat.hom_ext (LinearMap.ext fun f => ?_)
      let P := (wordHom C t).obj x
      have e : ιT P (𝟙_ (WordSpace k S)) n 0 n (add_zero n) ≫
          (P ◁ wordHomε C t : P ⊗ 𝟙_ _ ⟶ _) n =
          (P n ◁ wordHomε C t 0) ≫ ιT P _ n 0 n (add_zero n) := ιT_whiskerLeft _ _ _ _ _ _
      rw [id_tensorHom]
      change f = (((ρ_ (P n)).inv ≫ P n ◁ Monoidal.tensorUnit₀.inv ≫
        (ιT P (𝟙_ (WordSpace k S)) n 0 n (add_zero n) ≫
          (P ◁ wordHomε C t : P ⊗ 𝟙_ _ ⟶ _) n)) ≫ wordHomμ C t x (𝟙_ _) n ≫
            (wordHom C t).map (ρ_ x).hom n) f
      rw [e]
      change f = (wordHomμ C t x (𝟙_ _) n (ιT P _ n 0 n (add_zero n)
        (f ⊗ₜ wordHomε C t 0 (gradedUnitGen k (FreeAddMonoid S) 0)))) ≫ (ρ_ x).hom
      rw [show wordHomε C t 0 (gradedUnitGen k (FreeAddMonoid S) 0) = 𝟙 _ from
        gradedUnitDesc_gen _]
      exact (word_rightUnit C t n f).trans
        (congrArg (· ≫ _) (wordHomμ_apply C t _ _ _ _ _ _ _ _)).symm)

/-- The index of the summands of the left adjoint at `V`. -/
abbrev WordIndex (V : WordSpace k S) : Type u :=
  Σ w, Module.Basis.ofVectorSpaceIndex k (V w)

/-- Morphisms out of the coproduct of the words of the basis vectors of `V` are morphisms from
`V` to `wordHom`. -/
noncomputable def wordHomEquiv [HasColimitsOfSize.{u, u} C.carrier] (V : WordSpace k S)
    (x : C.carrier) :
    ((∐ fun p : WordIndex V => wordObj t p.1) ⟶ x) ≃ (V ⟶ (wordHom C t).obj x) where
  toFun f w := ModuleCat.ofHom ((Module.Basis.ofVectorSpace k (V w)).constr k fun b =>
    Sigma.ι (fun p : WordIndex V => wordObj t p.1) ⟨w, b⟩ ≫ f)
  invFun g := Sigma.desc fun p => g p.1 (Module.Basis.ofVectorSpace k (V p.1) p.2)
  left_inv _ := Sigma.hom_ext _ _ fun p =>
    (Sigma.ι_desc _ p).trans ((Module.Basis.ofVectorSpace k (V p.1)).constr_basis k _ p.2)
  right_inv _ := funext fun w => ModuleCat.hom_ext <|
    (Module.Basis.ofVectorSpace k (V w)).ext fun b =>
      ((Module.Basis.ofVectorSpace k (V w)).constr_basis k _ b).trans (Sigma.ι_desc _ _)

variable [HasColimitsOfSize.{u, u} C.carrier]

/-- The bijection `wordHomEquiv` is natural in the target. -/
theorem wordHomEquiv_comp (V : WordSpace k S) (x x' : C.carrier) (g : x ⟶ x')
    (h : (∐ fun p : WordIndex V => wordObj t p.1) ⟶ x) :
    wordHomEquiv C t V x' (h ≫ g) = wordHomEquiv C t V x h ≫ (wordHom C t).map g := by
  apply (wordHomEquiv C t V x').symm.injective
  rw [Equiv.symm_apply_apply]
  refine Sigma.hom_ext _ _ fun p => Eq.trans ?_ (Sigma.ι_desc _ p).symm
  change Sigma.ι _ p ≫ h ≫ g = wordHomEquiv C t V x h p.1 _ ≫ g
  rw [← Category.assoc]
  exact congrArg (· ≫ g)
    ((congrArg (Sigma.ι (fun q : WordIndex V => wordObj t q.1) p ≫ ·)
      ((wordHomEquiv C t V x).symm_apply_apply h)).symm.trans (Sigma.ι_desc _ p))

/-- The functor from graded vector spaces on words to `C` with the letters sent to `t`. -/
noncomputable def wordFunctor : WordSpace k S ⥤ C.carrier :=
  Adjunction.leftAdjointOfEquiv (G := wordHom C t) (wordHomEquiv C t) (wordHomEquiv_comp C t)

/-- `wordFunctor` is left adjoint to `wordHom`. -/
noncomputable def wordAdjunction : wordFunctor C t ⊣ wordHom C t :=
  Adjunction.adjunctionOfEquivLeft (wordHomEquiv C t) (wordHomEquiv_comp C t)

/-- The morphism from a word to the value of `wordFunctor` at a vector. -/
noncomputable def wordVec (V : WordSpace k S) (w : FreeAddMonoid S) (v : V w) :
    wordObj t w ⟶ (wordFunctor C t).obj V :=
  (wordAdjunction C t).unit.app V w v

/-- The morphisms at vectors are natural. -/
theorem wordVec_map {V V' : WordSpace k S} (g : V ⟶ V') (w : FreeAddMonoid S) (v : V w) :
    wordVec C t V w v ≫ (wordFunctor C t).map g = wordVec C t V' w (g w v) :=
  (congrArg (fun φ : V ⟶ (wordHom C t).obj ((wordFunctor C t).obj V') => φ w v)
    ((wordAdjunction C t).unit.naturality g)).symm

/-- The morphism out of `wordFunctor` adjoint to `g`, at a vector. -/
theorem wordVec_homEquiv_symm {V : WordSpace k S} {x : C.carrier}
    (g : V ⟶ (wordHom C t).obj x) (w : FreeAddMonoid S) (v : V w) :
    wordVec C t V w v ≫ ((wordAdjunction C t).homEquiv V x).symm g = g w v :=
  congrArg (fun φ : V ⟶ (wordHom C t).obj x => φ w v)
    (((wordAdjunction C t).homEquiv_unit V x _).symm.trans
      (((wordAdjunction C t).homEquiv V x).apply_symm_apply g))

/-- The tensor product of a word is the value at its line. -/
theorem isIso_wordVec_gen (w : FreeAddMonoid S) :
    IsIso (wordVec C t (gradedUnitAt k _ w) w (gradedUnitGen k _ w)) := by
  refine ⟨⟨((wordAdjunction C t).homEquiv _ _).symm (gradedUnitDesc
    (Y := (wordHom C t).obj (wordObj t w)) (𝟙 _)), ?_, ?_⟩⟩
  · exact (wordVec_homEquiv_symm C t _ _ _).trans (gradedUnitDesc_gen _)
  · apply ((wordAdjunction C t).homEquiv _ _).injective
    rw [Adjunction.homEquiv_naturality_right, Equiv.apply_symm_apply, Adjunction.homEquiv_id]
    apply gradedUnit_hom_ext
    change (show wordObj t w ⟶ _ from gradedUnitDesc (Y := (wordHom C t).obj (wordObj t w))
      (𝟙 (wordObj t w)) w (gradedUnitGen k _ w)) ≫ wordVec C t _ w (gradedUnitGen k _ w) = _
    rw [gradedUnitDesc_gen]
    exact Category.id_comp _

/-- The functor is additive. -/
theorem wordFunctor_additive : (wordFunctor C t).Additive := by
  have : (wordHom C t).Additive := ⟨fun {x y f g} => funext fun w =>
    ModuleCat.hom_ext (LinearMap.ext fun a => Preadditive.comp_add _ _ _ a f g)⟩
  exact (wordAdjunction C t).left_adjoint_additive

/-- The functor is cocontinuous and linear. -/
theorem isCocontinuousLinear_wordFunctor : IsCocontinuousLinear k (wordFunctor C t) := by
  have hadd := wordFunctor_additive C t
  refine ⟨hadd, ⟨fun {V W} f r => ((wordAdjunction C t).homEquiv _ _).injective ?_⟩,
    (wordAdjunction C t).leftAdjoint_preservesColimits⟩
  have : (wordHom C t).Linear k := ⟨fun {x y} g c => funext fun w =>
    ModuleCat.hom_ext (LinearMap.ext fun a => Linear.comp_smul _ _ _ a c g)⟩
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit,
    (wordAdjunction C t).unit_naturality, (wordHom C t).map_smul, Linear.comp_smul,
    (wordAdjunction C t).unit_naturality, Linear.smul_comp]

attribute [local instance] wordHomLaxMonoidal

/-- The functor is oplax monoidal, as the left adjoint of a lax monoidal functor. -/
@[instance_reducible]
noncomputable def wordFunctorOplaxMonoidal : (wordFunctor C t).OplaxMonoidal :=
  (wordAdjunction C t).leftAdjointOplaxMonoidal

attribute [local instance] wordFunctorOplaxMonoidal

open Functor.OplaxMonoidal Functor.LaxMonoidal

/-- The comparison of `wordFunctor` at elementary tensors. -/
theorem wordVec_comp_δ (V V' : WordSpace k S) (i j : FreeAddMonoid S) (v : V i) (v' : V' j) :
    wordVec C t (V ⊗ V') (i + j) (ιT V V' i j (i + j) rfl (v ⊗ₜ v')) ≫
        δ (wordFunctor C t) V V' =
      (wordIso t i j).inv ≫ (wordVec C t V i v ⊗ₘ wordVec C t V' j v') := by
  rw [Adjunction.leftAdjointOplaxMonoidal_δ]
  refine (wordVec_homEquiv_symm C t _ _ _).trans ?_
  change ((ιT V V' i j (i + j) rfl ≫
    ((wordAdjunction C t).unit.app V ⊗ₘ (wordAdjunction C t).unit.app V') (i + j)) ≫
      wordHomμ C t _ _ (i + j)) (v ⊗ₜ v') = _
  rw [ιT_tensorHom]
  refine Eq.trans (wordHomμ_apply C t _ _ i j (i + j) rfl (wordVec C t V i v)
    (wordVec C t V' j v')) ?_
  rw [eqToHom_refl, Category.id_comp]

/-- The counit of `wordFunctor` at the unit object is invertible. -/
theorem isIso_η_wordFunctor : IsIso (η (wordFunctor C t)) := by
  have := isIso_wordVec_gen C t 0
  have h : wordVec C t (gradedUnitAt k _ 0) 0 (gradedUnitGen k _ 0) ≫ η (wordFunctor C t) =
      𝟙 (𝟙_ C.carrier) := by
    rw [Adjunction.leftAdjointOplaxMonoidal_η]
    exact (wordVec_homEquiv_symm C t _ _ _).trans (gradedUnitDesc_gen _)
  exact @IsIso.of_isIso_fac_left _ _ _ _ _ _ _ _ this (IsIso.id _) h

/-- The product of two lines is the line at the concatenation. -/
theorem isIso_gradedUnitDesc_tensor (i j : FreeAddMonoid S) :
    IsIso (gradedUnitDesc (k := k) (w := i + j)
      (Y := (gradedUnitAt k (FreeAddMonoid S) i ⊗ gradedUnitAt k (FreeAddMonoid S) j :
        WordSpace k S))
      (ιT (gradedUnitAt k (FreeAddMonoid S) i) (gradedUnitAt k (FreeAddMonoid S) j) i j (i + j)
        rfl (gradedUnitGen k (FreeAddMonoid S) i ⊗ₜ[k]
          gradedUnitGen k (FreeAddMonoid S) j))) := by
  let F : ∀ a, gradedUnitAt k (FreeAddMonoid S) i a ⟶
      gradedUnitAt k (FreeAddMonoid S) (i + j) (a + j) :=
    gradedUnitDesc (w := i) (Y := fun a => gradedUnitAt k (FreeAddMonoid S) (i + j) (a + j))
      (gradedUnitGen k (FreeAddMonoid S) (i + j))
  let g := gradedUnitDesc (w := j) (Y := (innerHomLeft (gradedUnitAt k (FreeAddMonoid S) i)).obj
    (gradedUnitAt k (FreeAddMonoid S) (i + j))) F
  let r : (gradedUnitAt k (FreeAddMonoid S) i ⊗ gradedUnitAt k (FreeAddMonoid S) j :
      WordSpace k S) ⟶ gradedUnitAt k (FreeAddMonoid S) (i + j) :=
    tensorDesc (uncurryLeft fun b => (g b).hom)
  let y := ιT (gradedUnitAt k (FreeAddMonoid S) i) (gradedUnitAt k (FreeAddMonoid S) j) i j
    (i + j) rfl (gradedUnitGen k (FreeAddMonoid S) i ⊗ₜ[k] gradedUnitGen k (FreeAddMonoid S) j)
  let d := gradedUnitDesc (w := i + j) (Y := (gradedUnitAt k (FreeAddMonoid S) i ⊗
    gradedUnitAt k (FreeAddMonoid S) j : WordSpace k S)) y
  have hr : r (i + j) y = gradedUnitGen k (FreeAddMonoid S) (i + j) := by
    change (ιT _ _ i j (i + j) rfl ≫ tensorDesc (uncurryLeft fun b => (g b).hom) (i + j))
      (gradedUnitGen k (FreeAddMonoid S) i ⊗ₜ[k] gradedUnitGen k (FreeAddMonoid S) j) = _
    rw [ιT_tensorDesc]
    change (g j (gradedUnitGen k (FreeAddMonoid S) j)) i (gradedUnitGen k (FreeAddMonoid S) i) = _
    refine (congrArg (fun z : ∀ a, gradedUnitAt k (FreeAddMonoid S) i a ⟶
      gradedUnitAt k (FreeAddMonoid S) (i + j) (a + j) => z i (gradedUnitGen k _ i))
        (gradedUnitDesc_gen (Y := (innerHomLeft (gradedUnitAt k (FreeAddMonoid S) i)).obj
          (gradedUnitAt k (FreeAddMonoid S) (i + j))) F)).trans ?_
    exact gradedUnitDesc_gen _
  have hext : ∀ f : (gradedUnitAt k (FreeAddMonoid S) i ⊗ gradedUnitAt k (FreeAddMonoid S) j :
      WordSpace k S) ⟶ gradedUnitAt k (FreeAddMonoid S) i ⊗ gradedUnitAt k (FreeAddMonoid S) j,
      f (i + j) y = y → f = 𝟙 _ := by
    intro f hf
    have back : ∀ φ : (gradedUnitAt k (FreeAddMonoid S) i ⊗ gradedUnitAt k (FreeAddMonoid S) j :
        WordSpace k S) ⟶ gradedUnitAt k (FreeAddMonoid S) i ⊗ gradedUnitAt k (FreeAddMonoid S) j,
        tensorDesc (uncurryLeft fun b => curryLeft φ b) = φ := fun φ => by
      apply tensor_hom_ext
      intro a b
      rw [ιT_tensorDesc]
      apply ModuleCat.MonoidalCategory.tensor_ext
      intro p q
      rfl
    rw [← back f, ← back (𝟙 _)]
    refine congrArg (fun z => tensorDesc (uncurryLeft z)) ?_
    let P : WordSpace k S :=
      gradedUnitAt k (FreeAddMonoid S) i ⊗ gradedUnitAt k (FreeAddMonoid S) j
    let cur : (P ⟶ P) → (gradedUnitAt k (FreeAddMonoid S) j ⟶
        (innerHomLeft (gradedUnitAt k (FreeAddMonoid S) i)).obj P) :=
      fun φ b => ModuleCat.ofHom (curryLeft φ b)
    have hcur : cur f = cur (𝟙 P) := by
      apply gradedUnit_hom_ext
      exact gradedUnit_hom_ext (w := i) (Y := fun a => P (a + j)) hf
    funext b
    exact congrArg (fun z : gradedUnitAt k (FreeAddMonoid S) j ⟶
        (innerHomLeft (gradedUnitAt k (FreeAddMonoid S) i)).obj P => (z b).hom) hcur
  refine ⟨⟨r, ?_, hext _ ?_⟩⟩
  · apply gradedUnit_hom_ext
    change r (i + j) (d (i + j) (gradedUnitGen k (FreeAddMonoid S) (i + j))) = _
    rw [gradedUnitDesc_gen, hr]
    rfl
  · change d (i + j) (r (i + j) y) = y
    rw [hr, gradedUnitDesc_gen]

omit [HasColimitsOfSize.{u, u} C.carrier] in
/-- A natural transformation between functors preserving small colimits is invertible when it is
invertible at every line. -/
theorem isIso_app_of_isIso_lines {F F' : WordSpace k S ⥤ C.carrier}
    [PreservesColimitsOfSize.{u, u} F] [PreservesColimitsOfSize.{u, u} F'] (a : F ⟶ F')
    (h : ∀ w, IsIso (a.app (gradedUnitAt k _ w))) (V : WordSpace k S) : IsIso (a.app V) := by
  let D : Discrete (WordIndex V) ⥤ WordSpace k S :=
    Discrete.functor fun p => gradedUnitAt k _ p.1
  have : ∀ p, IsIso ((Functor.whiskerLeft D a).app p) := fun p => h _
  have : IsIso (Functor.whiskerLeft D a) := NatIso.isIso_of_isIso_app _
  have hF := isColimitOfPreserves F (isColimitBasisCofan V)
  have hF' := isColimitOfPreserves F' (isColimitBasisCofan V)
  have e : a.app V = (hF.coconePointsIsoOfNatIso hF' (asIso (Functor.whiskerLeft D a))).hom :=
    hF.hom_ext fun p => by
      rw [IsColimit.comp_coconePointsIsoOfNatIso_hom]
      exact a.naturality _
  rw [e]
  infer_instance

/-- The comparison of two lines is invertible. -/
theorem isIso_δ_lines (i j : FreeAddMonoid S) :
    IsIso (δ (wordFunctor C t) (gradedUnitAt k _ i) (gradedUnitAt k _ j)) := by
  have := isIso_gradedUnitDesc_tensor (k := k) i j
  have := isIso_wordVec_gen C t i
  have := isIso_wordVec_gen C t j
  have := isIso_wordVec_gen C t (i + j)
  have h := wordVec_comp_δ C t (gradedUnitAt k _ i) (gradedUnitAt k _ j) i j
    (gradedUnitGen k _ i) (gradedUnitGen k _ j)
  let d := gradedUnitDesc (w := i + j) (Y := gradedUnitAt k _ i ⊗ gradedUnitAt k _ j)
    (ιT _ _ i j (i + j) rfl
      (gradedUnitGen k (FreeAddMonoid S) i ⊗ₜ[k] gradedUnitGen k (FreeAddMonoid S) j))
  have hd : wordVec C t _ (i + j) (gradedUnitGen k _ (i + j)) ≫ (wordFunctor C t).map d =
      wordVec C t _ (i + j)
        (ιT _ _ i j (i + j) rfl
          (gradedUnitGen k (FreeAddMonoid S) i ⊗ₜ[k] gradedUnitGen k (FreeAddMonoid S) j)) := by
    rw [wordVec_map, gradedUnitDesc_gen]
  rw [← hd, Category.assoc, ← Category.assoc] at h
  exact IsIso.of_isIso_fac_left h

/-- The comparisons of `wordFunctor` are invertible. -/
theorem isIso_δ_wordFunctor (V V' : WordSpace k S) : IsIso (δ (wordFunctor C t) V V') := by
  have := C.isPrTensor.preservesColimits_tensorLeft
  have := C.isPrTensor.preservesColimits_tensorRight
  have := (isPrTensor_graded k (FreeAddMonoid S)).preservesColimits_tensorLeft
  have := (isPrTensor_graded k (FreeAddMonoid S)).preservesColimits_tensorRight
  have : PreservesColimitsOfSize.{u, u} (wordFunctor C t) :=
    (wordAdjunction C t).leftAdjoint_preservesColimits
  have h₁ : ∀ i V', IsIso (δ (wordFunctor C t) (gradedUnitAt k _ i) V') := fun i V' =>
    isIso_app_of_isIso_lines C
      (F := tensorLeft (gradedUnitAt k (FreeAddMonoid S) i) ⋙ wordFunctor C t)
      (F' := wordFunctor C t ⋙ tensorLeft ((wordFunctor C t).obj (gradedUnitAt k _ i)))
      { app := fun W => δ (wordFunctor C t) (gradedUnitAt k _ i) W
        naturality := fun W W' f => (δ_natural_right (wordFunctor C t) _ f).symm }
      (isIso_δ_lines C t i) V'
  exact isIso_app_of_isIso_lines C
    (F := tensorRight V' ⋙ wordFunctor C t)
    (F' := wordFunctor C t ⋙ tensorRight ((wordFunctor C t).obj V'))
    { app := fun W => δ (wordFunctor C t) W V'
      naturality := fun W W' f => (δ_natural_left (wordFunctor C t) f _).symm }
    (fun i => h₁ i V') V

/-- The functor is monoidal. -/
@[instance_reducible]
noncomputable def wordFunctorMonoidal : (wordFunctor C t).Monoidal :=
  have := isIso_η_wordFunctor C t
  have := isIso_δ_wordFunctor C t
  Functor.Monoidal.ofOplaxMonoidal _

/-- The functor sends the line at a letter to the given object. -/
theorem nonempty_iso_wordFunctor_of (s : S) :
    Nonempty ((wordFunctor C t).obj (gradedUnitAt k _ (FreeAddMonoid.of s)) ≅ t s) :=
  have := isIso_wordVec_gen C t (FreeAddMonoid.of s)
  ⟨(asIso (wordVec C t _ _ (gradedUnitGen k _ (FreeAddMonoid.of s)))).symm ≪≫
    wordObjOfIso t s⟩

end BraidedDualizability.FreeTest
