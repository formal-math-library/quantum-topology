/-
Tests for monoidal bimodules with a given right module.
-/
import Canon.FurtherTheory.MonoidalBimodule
import Canon.FurtherTheory.MonoidalRightModule.Sanity
import Canon.Lemmas.DeligneProduct.BraidedExtension
import Canon.Lemmas.DrinfeldCenter.EmbeddingPair
import Canon.Lemmas.FurtherTheory.CentralHopfMonad.SemionExample
import Canon.Lemmas.FurtherTheory.TensorCat.CentralizeOpposite
import Canon.Lemmas.FurtherTheory.TensorCat.CommutingModules
import Canon.Lemmas.FurtherTheory.TensorCat.SemionCentre
import Canon.Lemmas.PrTensor.ProdSectMonoidal
import Canon.Lemmas.TensorCat.Centralizer
import Canon.TensorCat.Bimodule
import Canon.TensorCat.CentralBimodule.Sanity

/-!
# Tests for monoidal bimodules

* The source's datum: a monoidal bimodule `T` on a right module `S` gives the braided functor
  `(a, b) ↦ T a ⊗ S b` on pairs, so a `TensorCat.CentralBimodule`, and a functor on the Deligne
  product; each functor on pairs comes from its restrictions to the two factors, and `T` and `S` are
  these restrictions; a braided functor on the Deligne product gives a monoidal bimodule.
* The source's second form of the datum: central functors from `A` whose half-braidings are inverse
  to those of `S`.
* Without the braidings and the tensor product of `P`, a monoidal bimodule is an ordinary bimodule
  category.
* Reversal: with the reversed tensor product a monoidal `A`–`B`-bimodule becomes a monoidal
  `B`–`A`-bimodule.
* Values: a scalar self-braiding of an object of `A` is inverted; only transparent central objects
  act from the left on a category with the right action of its centre; the semion category acts from
  the left on itself with its right action, and the reversed semion category does not.
* Examples: a braided category acts on itself from the right by its braiding and from the left by
  the inverse braiding; the bimodule endofunctors of a finite bimodule category from `C` to `D` are
  a monoidal bimodule over `Z(C)` and `Z(D)`, with the reversed composition over `Z(D)` and `Z(C)`.
* Non-examples: for the toric code the two centres cannot change places; on the semion category the
  functor of the right action is no left action of the reversed semion category, as the semion does
  not centralise itself.
-/

noncomputable section

namespace FurtherTheory.MonoidalBimoduleSanity

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal TensorCat
  MonoidalRightModuleSanity

universe w v u v₁ u₁ v₂ u₂

variable {k : Type w} [Field k] {A : Type u₁} [Category.{v₁} A] [Preadditive A] [Linear k A]
  [MonoidalCategory A] {bA : BraidedCategory A} {B : Type u₂} [Category.{v₂} B] [Preadditive B]
  [Linear k B] [MonoidalCategory B] {bB : BraidedCategory B} {P : LinearMonoidalCat.{w, v, u} k}

/-- The functor of a monoidal right module, for any braiding of `A`. -/
abbrev moduleFunctor {b : BraidedCategory A} (S : MonoidalRightModule k A P) :
    A ⥤ DrinfeldCenter P :=
  S.functor

/-- The functor by which `A` acts on a monoidal `A`–`B`-bimodule. -/
abbrev leftFunctor {S : MonoidalRightModule k B P} (T : MonoidalBimodule A (braiding := bA) S) :
    A ⥤ DrinfeldCenter P :=
  moduleFunctor T.toMonoidalRightModule

/-- Value. A scalar self-braiding of an object of `A` is inverted. -/
theorem braiding_left_of_scalar {S : MonoidalRightModule k B P}
    (T : MonoidalBimodule A (braiding := bA) S) (a : A) (q : kˣ)
    (h : (β_ a a).hom = (q : k) • 𝟙 (a ⊗ a)) :
    (β_ ((leftFunctor T).obj a) ((leftFunctor T).obj a)).hom = ((q⁻¹ : kˣ) : k) • 𝟙 _ :=
  @braiding_of_scalar k _ A _ _ _ _ (reverseBraiding A) P T.toMonoidalRightModule a _ (by
    change (β_ a a).inv = _
    rw [← cancel_epi (β_ a a).hom, Iso.hom_inv_id, h, Linear.smul_comp, Category.id_comp,
      smul_smul, Units.mul_inv, one_smul])

/-- Property. On a monoidal category with the right action of its centre, only transparent central
objects act from the left. -/
theorem transparent_of_centreModule (T : MonoidalBimodule A (braiding := bA) (centreModule P))
    (a : A) : mugerCenter (DrinfeldCenter P) ((leftFunctor T).obj a) :=
  fun Y _ => (T.centralize a Y).symm

theorem bimodule_ext {S : MonoidalRightModule k B P} {T T' : MonoidalBimodule A (braiding := bA) S}
    (h : T.toMonoidalRightModule = T'.toMonoidalRightModule) : T = T' := by
  cases T
  cases T'
  cases h
  rfl

/-- Characterisation, the source's second form of the datum. Over a category with finite colimits
and right exact tensor product, a monoidal bimodule on `S` is a central functor `f` from `A` with
the reversed braiding such that moving `f a` past a value of `S` undoes the half-braiding of that
value. -/
def equivLeftCentralFunctor (S : MonoidalRightModule k B P) [Limits.HasFiniteColimits P.carrier]
    [∀ y : P.carrier, Limits.PreservesFiniteColimits (tensorLeft y)]
    [∀ y : P.carrier, Limits.PreservesFiniteColimits (tensorRight y)] :
    MonoidalBimodule A (braiding := bA) S ≃
      (letI := reverseBraiding A
      { f : CentralFunctor k A P // ∀ (a : A) (b : B),
        (DrinfeldCenter.halfBraiding (S.functor.obj b) (f.functor.obj a)).hom ≫
          ((f.halfBraiding a).β ((under S).obj b)).hom = 𝟙 _ }) :=
  letI := reverseBraiding A
  { toFun := fun T => ⟨toCentralFunctor T.toMonoidalRightModule,
      fun a b => congrArg (DrinfeldCenter.forget P.carrier).map (T.centralize a b)⟩
    invFun := fun f =>
      { toMonoidalRightModule := ofCentralFunctor f.1
        centralize := fun a b => DrinfeldCenter.hom_ext (f.2 a b) }
    left_inv := fun T => bimodule_ext (equivCentralFunctor.left_inv T.toMonoidalRightModule)
    right_inv := fun f => Subtype.ext (equivCentralFunctor.right_inv f.1) }

section Ordinary

attribute [local instance] endofunctorMonoidalCategory

variable {A B : Type u} [Category.{v} A] [Preadditive A] [Linear k A] [MonoidalCategory A]
  {bA : BraidedCategory A} [Category.{v} B] [Preadditive B] [Linear k B] [MonoidalCategory B]
  {bB : BraidedCategory B} {S : MonoidalRightModule k B P}
  (T : MonoidalBimodule A (braiding := bA) S)

/-- The functor `f` from `A` to `P` by which `A` acts, without the half-braidings. -/
abbrev leftUnder : A ⥤ P.carrier :=
  leftFunctor T ⋙ DrinfeldCenter.forget P.carrier

/-- The left action `(a, x) ↦ f a ⊗ x` of `A` on `P`. -/
@[instance_reducible]
def leftAction : MonoidalLeftAction A P.carrier :=
  MonoidalLeftAction.actionOfMonoidalFunctorToEndofunctorMop
    (leftUnder T ⋙ MonoidalLeftAction.curriedActionMop P.carrier P.carrier)

theorem leftAction_associator (a a' : A) (x : P.carrier) :
    ((leftAction T).actionAssocIso a a' x).hom = δ (leftUnder T) a a' ▷ x ≫ (α_ _ _ _).hom :=
  congrArg Iso.hom (Iso.ext_inv (congrArg (fun t => t.unmop.app x)
      (comp_μ (leftUnder T) (MonoidalLeftAction.curriedActionMop P.carrier P.carrier) a a')) :
    (leftAction T).actionAssocIso a a' x =
      whiskerRightIso (Functor.Monoidal.μIso (leftUnder T) a a').symm x ≪≫ α_ _ _ _)

theorem leftAction_unitor (x : P.carrier) :
    ((leftAction T).actionUnitIso x).hom = η (leftUnder T) ▷ x ≫ (λ_ x).hom :=
  congrArg Iso.hom (Iso.ext_inv (congrArg (fun t => t.unmop.app x)
      (comp_ε (leftUnder T) (MonoidalLeftAction.curriedActionMop P.carrier P.carrier))) :
    (leftAction T).actionUnitIso x =
      whiskerRightIso (Functor.Monoidal.εIso (leftUnder T)).symm x ≪≫ λ_ x)

theorem rightAction_associator_hom (S : MonoidalRightModule k B P) (x : P.carrier) (b b' : B) :
    ((rightAction S).actionAssocIso x b b').hom = x ◁ δ (under S) b b' ≫ (α_ _ _ _).inv :=
  congrArg Iso.hom (Iso.ext_inv (rightAction_associator S x b b') :
    (rightAction S).actionAssocIso x b b' =
      whiskerLeftIso x (Functor.Monoidal.μIso (under S) b b').symm ≪≫ (α_ _ _ _).symm)

theorem rightAction_unitor_hom (S : MonoidalRightModule k B P) (x : P.carrier) :
    ((rightAction S).actionUnitIso x).hom = x ◁ η (under S) ≫ (ρ_ x).hom :=
  congrArg Iso.hom (Iso.ext_inv (rightAction_unitor S x) :
    (rightAction S).actionUnitIso x =
      whiskerLeftIso x (Functor.Monoidal.εIso (under S)).symm ≪≫ ρ_ x)

/-- Property. Without the braidings and the tensor product of `P`, the actions `f a ⊗ x` and
`x ⊗ g b` make `P` an ordinary bimodule category, by its associator. -/
@[instance_reducible]
def ordinaryBimodule :
    letI := leftAction T
    letI := rightAction S
    BimoduleCategory A B P.carrier :=
  letI := leftAction T
  letI := rightAction S
  { middleAssocIso := fun a x b => α_ ((leftUnder T).obj a) x ((under S).obj b)
    middleAssocIso_hom_naturality := fun {a a' x x' b b'} f g h => by
      change (((leftUnder T).map f ▷ x ≫ (leftUnder T).obj a' ◁ g) ▷ (under S).obj b ≫
          ((leftUnder T).obj a' ⊗ x') ◁ (under S).map h) ≫ (α_ _ _ _).hom =
        (α_ _ _ _).hom ≫ (leftUnder T).map f ▷ (x ⊗ (under S).obj b) ≫
          (leftUnder T).obj a' ◁ (g ▷ (under S).obj b ≫ x' ◁ (under S).map h)
      simp
    pentagon_left := fun a a' x b => by
      have aux {U V W X Y : P.carrier} (d : U ⟶ V ⊗ W) : (d ▷ X ≫ (α_ _ _ _).hom) ▷ Y ≫
          (α_ _ _ _).hom ≫ V ◁ (α_ W X Y).hom =
            (α_ _ _ _).hom ≫ d ▷ (X ⊗ Y) ≫ (α_ _ _ _).hom := by simp
      exact (congrArg (· ▷ (under S).obj b ≫ _) (leftAction_associator T a a' x)).trans
        ((aux _).trans (congrArg (_ ≫ ·)
          (leftAction_associator T a a' (x ⊗ (under S).obj b))).symm)
    pentagon_right := fun a x b b' => by
      have aux {U V W X Y : P.carrier} (d : U ⟶ V ⊗ W) : (α_ X Y U).hom ≫
          X ◁ (Y ◁ d ≫ (α_ _ _ _).inv) = ((X ⊗ Y) ◁ d ≫ (α_ _ _ _).inv) ≫
            (α_ _ _ _).hom ▷ W ≫ (α_ _ _ _).hom := by simp
      exact (congrArg (_ ≫ _ ◁ ·) (rightAction_associator_hom S x b b')).trans
        ((aux _).trans (congrArg (· ≫ _) (rightAction_associator_hom S _ b b')).symm)
    triangle_left := fun x b => by
      have aux {U X Y : P.carrier} (d : U ⟶ 𝟙_ _) : (α_ U X Y).hom ≫ d ▷ (X ⊗ Y) ≫ (λ_ _).hom =
          (d ▷ X ≫ (λ_ _).hom) ▷ Y := by simp
      exact (congrArg (_ ≫ ·) (leftAction_unitor T (x ⊗ (under S).obj b))).trans
        ((aux _).trans (congrArg (· ▷ (under S).obj b) (leftAction_unitor T x)).symm)
    triangle_right := fun a x => by
      have aux {U X Y : P.carrier} (d : U ⟶ 𝟙_ _) : (α_ X Y U).hom ≫ X ◁ (Y ◁ d ≫ (ρ_ _).hom) =
          (X ⊗ Y) ◁ d ≫ (ρ_ _).hom := by simp
      exact (congrArg (_ ≫ _ ◁ ·) (rightAction_unitor_hom S x)).trans
        ((aux _).trans (rightAction_unitor_hom S _).symm) }

end Ordinary

section Pairs

attribute [local instance] PrTensor.sectLMonoidal PrTensor.sectRMonoidal

variable {B : Type u₁} [Category.{v₁} B] [Preadditive B] [Linear k B] [MonoidalCategory B]
  {bB : BraidedCategory B} {S : MonoidalRightModule k B P}

/-- The functor `(a, b) ↦ T a ⊗ S b` of a monoidal bimodule `T` on the right module `S`. -/
abbrev pairFunctor (T : MonoidalBimodule A (braiding := bA) S) : A × B ⥤ DrinfeldCenter P :=
  (leftFunctor T).prod S.functor ⋙ tensor (DrinfeldCenter P)

/-- Tensoring with a central object is right exact if the tensor product of `P` is. -/
theorem preservesFiniteColimits_tensor [Limits.HasFiniteColimits P.carrier]
    [∀ y : P.carrier, Limits.PreservesFiniteColimits (tensorLeft y)]
    [∀ y : P.carrier, Limits.PreservesFiniteColimits (tensorRight y)] (X : DrinfeldCenter P) :
    Limits.PreservesFiniteColimits (tensorLeft X) ∧
      Limits.PreservesFiniteColimits (tensorRight X) := by
  have := DrinfeldCenter.preservesFiniteColimits_forget (C := P.carrier)
  let x := (DrinfeldCenter.forget P.carrier).obj X
  have : Limits.PreservesFiniteColimits (tensorLeft X ⋙ DrinfeldCenter.forget P.carrier) :=
    Limits.comp_preservesFiniteColimits (DrinfeldCenter.forget P.carrier) (tensorLeft x)
  have : Limits.PreservesFiniteColimits (tensorRight X ⋙ DrinfeldCenter.forget P.carrier) :=
    Limits.comp_preservesFiniteColimits (DrinfeldCenter.forget P.carrier) (tensorRight x)
  exact ⟨DrinfeldCenter.preservesFiniteColimits_of_comp_forget _,
    DrinfeldCenter.preservesFiniteColimits_of_comp_forget _⟩

/-- Example, linking the two notions. A monoidal bimodule on a right module is a monoidal bimodule
given by a functor on pairs. -/
def toCentralBimodule [Limits.HasFiniteColimits P.carrier]
    [∀ y : P.carrier, Limits.PreservesFiniteColimits (tensorLeft y)]
    [∀ y : P.carrier, Limits.PreservesFiniteColimits (tensorRight y)]
    (T : MonoidalBimodule A (braiding := bA) S) : CentralBimodule.{w, v, u} k A B :=
  have (a : A) := (preservesFiniteColimits_tensor ((leftFunctor T).obj a)).1
  have (b : B) := (preservesFiniteColimits_tensor (S.functor.obj b)).2
  @MonoidalRightModule.toCentralBimodule k _ A _ _ _ _ (reverseBraiding A) B _ _ _ _ _ P
    T.toMonoidalRightModule S (fun a b => (T.centralize a b).symm) _ _

theorem toCentralBimodule_functor [Limits.HasFiniteColimits P.carrier]
    [∀ y : P.carrier, Limits.PreservesFiniteColimits (tensorLeft y)]
    [∀ y : P.carrier, Limits.PreservesFiniteColimits (tensorRight y)]
    (T : MonoidalBimodule A (braiding := bA) S) :
    (toCentralBimodule T).functor = pairFunctor T :=
  rfl

/-- Example, linking the two notions. The restriction to `A` of the functor on pairs is a monoidal
bimodule on the right module given by its restriction to `B`. -/
def ofCentralBimodule (Q : CentralBimodule.{w, v, u} k A B) :
    MonoidalBimodule A (braiding := bA) (MonoidalRightModuleSanity.ofCentralBimodule Q) where
  functor := Prod.sectL A (𝟙_ B) ⋙ Q.functor
  monoidal := inferInstance
  additive := Q.additive_left _
  linear := Q.linear_left _
  preservesFiniteColimits := Q.preservesFiniteColimits_left _
  braided := @PrTensorLemmas.braided_sectL A _ _ (reverseBraiding A) B _ _ _ _ _ _ _ Q.functor _
    Q.isProdBraided
  centralize a b := Centralize.symm (@PrTensorLemmas.centralize_sectL_sectR A _ _
    (reverseBraiding A) B _ _ _ _ _ _ _ Q.functor _ Q.isProdBraided a b)

/-- Characterisation. A functor on pairs is recovered from its restrictions to the two factors. -/
theorem exists_iso_pairFunctor (Q : CentralBimodule.{w, v, u} k A B) :
    ∃ e : pairFunctor (ofCentralBimodule Q) ≅ Q.functor, NatTrans.IsMonoidal e.hom :=
  ⟨PrTensorLemmas.prodSectIso Q.functor,
    @PrTensorLemmas.isMonoidal_prodSectIso A _ _ (reverseBraiding A) B _ _ _ _ _ _ _ Q.functor _
      _ _ rfl (fun _ _ => rfl) rfl (fun _ _ => rfl) Q.isProdBraided⟩

/-- Characterisation. The left and the right action are recovered from the functor on pairs. -/
theorem exists_iso_restrictions (T : MonoidalBimodule A (braiding := bA) S) :
    (∃ e : Prod.sectL A (𝟙_ B) ⋙ pairFunctor T ≅ leftFunctor T, NatTrans.IsMonoidal e.hom) ∧
      ∃ e : Prod.sectR (𝟙_ A) B ⋙ pairFunctor T ≅ S.functor, NatTrans.IsMonoidal e.hom :=
  ⟨⟨PrTensorLemmas.sectLCompProdCompTensorIso (leftFunctor T) S.functor,
      PrTensorLemmas.isMonoidal_sectLCompProdCompTensorIso (leftFunctor T) S.functor rfl
        fun _ _ => rfl⟩,
    ⟨PrTensorLemmas.sectRCompProdCompTensorIso (leftFunctor T) S.functor,
      PrTensorLemmas.isMonoidal_sectRCompProdCompTensorIso (leftFunctor T) S.functor rfl
        fun _ _ => rfl⟩⟩

/-- Characterisation, the source's datum. A monoidal bimodule gives a linear braided functor from
any Deligne product of `A`, with the reversed braiding, and `B`. -/
theorem exists_functor_deligneProduct {A B E : Type u} [Category.{v} A] [Preadditive A]
    [Linear k A] [MonoidalCategory A] [MonoidalPreadditive A] [MonoidalLinear k A]
    [bA : BraidedCategory A] [Category.{v} B] [Preadditive B] [Linear k B] [MonoidalCategory B]
    [MonoidalPreadditive B] [MonoidalLinear k B] [BraidedCategory B] [Category.{v} E]
    [Preadditive E] [Linear k E] [MonoidalCategory E] [MonoidalPreadditive E] [BraidedCategory E]
    {S : MonoidalRightModule k B P} (T : MonoidalBimodule A (braiding := bA) S)
    [Limits.HasFiniteBiproducts P.carrier] {D : A × B ⥤ E} [D.Monoidal]
    (hD : IsDeligneProduct k D) (hb : letI := reverseBraiding A; IsProdBraided D) :
    ∃ (Φ : E ⥤ DrinfeldCenter P) (_ : Φ.Braided), Φ.Additive ∧ Φ.Linear k ∧
      ∀ x, Nonempty (Φ.obj (D.obj x) ≅ (pairFunctor T).obj x) := by
  have : Limits.HasFiniteBiproducts (DrinfeldCenter P.carrier) :=
    CenterBiproduct.hasFiniteBiproducts
  let _ : BraidedCategory A := reverseBraiding A
  let _ : T.functor.Braided := { braided := T.braided }
  let _ : S.functor.Braided := { braided := S.braided }
  have := T.additive
  have := T.linear
  have := S.additive
  have := S.linear
  obtain ⟨Φ, hΦ, ha, hl, h⟩ := hD.exists_braided_extension hb T.functor S.functor
    fun a b => (T.centralize a b).symm
  exact ⟨Φ, hΦ, ha, hl, fun x => h x.1 x.2⟩

/-- Characterisation, the source's datum. On a Deligne tensor product of `A` and `B` a monoidal
bimodule with abelian centre is a linear right exact functor. -/
theorem exists_rightExactLinear_deligneProduct {A B E : Type (max u v)} [Category.{v} A]
    [Preadditive A] [Linear k A] [MonoidalCategory A] [bA : BraidedCategory A] [Category.{v} B]
    [Preadditive B] [Linear k B] [MonoidalCategory B] [BraidedCategory B] [Category.{v} E]
    [Preadditive E] [Linear k E] [Limits.HasFiniteColimits P.carrier]
    [∀ y : P.carrier, Limits.PreservesFiniteColimits (tensorLeft y)]
    [∀ y : P.carrier, Limits.PreservesFiniteColimits (tensorRight y)]
    {S : MonoidalRightModule k B P} (T : MonoidalBimodule A (braiding := bA) S) {D : A × B ⥤ E}
    (hD : IsDeligneTensorProduct k (Functor.curry.obj D))
    (hP : ∃ a : Abelian (DrinfeldCenter P.carrier),
      a.toPreadditive = (inferInstance : Preadditive (DrinfeldCenter P.carrier))) :
    ∃ Φ : E ⥤ DrinfeldCenter P, IsRightExactLinear k Φ ∧ Nonempty (D ⋙ Φ ≅ pairFunctor T) :=
  CentralBimoduleSanity.exists_rightExactLinear_of_deligneTensorProduct hD (toCentralBimodule T) hP

/-- Example, the source's datum. A linear right exact braided functor to the centre from a Deligne
tensor product of `A`, with the reversed braiding, and `B` gives a monoidal bimodule. -/
def ofDeligneFunctor {A B E : Type u} [Category.{v} A] [Preadditive A] [Linear k A]
    [MonoidalCategory A] [bA : BraidedCategory A] [Category.{v} B] [Preadditive B] [Linear k B]
    [MonoidalCategory B] [BraidedCategory B] [Category.{v} E] [Preadditive E] [Linear k E]
    [MonoidalCategory E] [BraidedCategory E] {D : A × B ⥤ E} [D.Monoidal]
    (hD : IsDeligneTensorProduct k (Functor.curry.obj D))
    (hb : letI := reverseBraiding A; IsProdBraided D) (Φ : E ⥤ DrinfeldCenter P) [Φ.Braided]
    [Φ.Additive] [Φ.Linear k] [Limits.PreservesFiniteColimits Φ] :
    MonoidalBimodule A (braiding := bA) (MonoidalRightModuleSanity.ofCentralBimodule
      (CentralBimoduleSanity.ofDeligneFunctor hD hb P Φ)) :=
  ofCentralBimodule (CentralBimoduleSanity.ofDeligneFunctor hD hb P Φ)

end Pairs

section Reverse

/-- Property, the source's remark. With the reversed tensor product a monoidal `A`–`B`-bimodule
becomes a monoidal `B`–`A`-bimodule. -/
def reverseBimodule {S : MonoidalRightModule k B P} (T : MonoidalBimodule A (braiding := bA) S) :
    MonoidalBimodule B (braiding := bB) (P := reverseCat P)
      (show MonoidalRightModule k A (reverseCat P) from
        @reverseModule k _ A _ _ _ _ (reverseBraiding A) P T.toMonoidalRightModule) where
  toMonoidalRightModule := reverseModule S
  centralize b a := centralize_toMonoidalOpposite (T.centralize a b).symm

end Reverse

section Braided

/-- Example. A linear braided category with right exact tensor product is a monoidal bimodule over
itself: from the right by its braiding and from the left by the inverse braiding. -/
def braidedBimodule (B : LinearMonoidalCat.{w, v, u} k) [BraidedCategory B.carrier]
    [∀ y : B.carrier, Limits.PreservesFiniteColimits (tensorRight y)] :
    MonoidalBimodule B.carrier (braiding := inferInstance) (braidedModule B) where
  functor := DrinfeldCenter.ofReverseBraided B.carrier
  monoidal := inferInstance
  additive := ⟨DrinfeldCenter.hom_ext rfl⟩
  linear := { map_smul := fun _ _ => DrinfeldCenter.hom_ext rfl }
  preservesFiniteColimits :=
    have : Limits.PreservesFiniteColimits
        (DrinfeldCenter.ofReverseBraided B.carrier ⋙ DrinfeldCenter.forget B.carrier) :=
      (inferInstance : Limits.PreservesFiniteColimits (𝟭 B.carrier))
    DrinfeldCenter.preservesFiniteColimits_of_comp_forget _
  braided X Y := @Functor.LaxBraided.braided _ _ _ (reverseBraiding B.carrier) _ _ _ _ _
    (@Functor.Braided.toLaxBraided _ _ _ (reverseBraiding B.carrier) _ _ _ _ _
      (DrinfeldCenter.ofReverseBraidedBundle B.carrier).2) X Y
  centralize a b := by
    refine Center.ext _ _ ?_
    change (β_ b a).hom ≫ (β_ b a).inv = 𝟙 _
    rw [Iso.hom_inv_id]

open VecG groupCohomology

/-- The semion category: complex vector spaces graded by `ℤ/2`, where the associator of three odd
lines is `-1` and the braiding of two odd lines is `i`. -/
abbrev semions : LinearMonoidalCat.{0} ℂ :=
  { carrier := VecG ℂ (mulAbelianCocycles₃.toCocycle semion) }

/-- Example. The semion category acts on itself from the right by its braiding and from the left by
the inverse braiding. -/
theorem exists_semion_bimodule :
    ∃ (S : MonoidalRightModule ℂ semions.carrier semions)
      (T : MonoidalBimodule semions.carrier (braiding := inferInstance) S),
      Nonempty (S.functor ≅ DrinfeldCenter.ofBraided semions.carrier) ∧
        Nonempty (leftFunctor T ≅ DrinfeldCenter.ofReverseBraided semions.carrier) :=
  haveI := preservesFiniteColimits_semionCat
  ⟨semionModule, braidedBimodule semions, ⟨Iso.refl _⟩, ⟨Iso.refl _⟩⟩

/-- The category `A` with the braiding `b` acts from the left on a monoidal right module. -/
abbrev ActsFromLeft (A : Type u₁) [Category.{v₁} A] [Preadditive A] [Linear k A]
    [MonoidalCategory A] (b : BraidedCategory A) (S : MonoidalRightModule k B P) : Prop :=
  Nonempty (MonoidalBimodule A (braiding := b) S)

/-- Value. On the semion category with its right action on itself, the semion category acts from the
left, and the reversed semion category does not: no central object that centralises the right action
has its self-braiding. -/
theorem exists_semion_leftAction :
    ∃ S : MonoidalRightModule ℂ semions.carrier semions,
      Nonempty (S.functor ≅ DrinfeldCenter.ofBraided semions.carrier) ∧
        ActsFromLeft semions.carrier inferInstance S ∧
          ¬ ActsFromLeft semions.carrier (reverseBraiding semions.carrier) S :=
  haveI := preservesFiniteColimits_semionCat
  ⟨semionModule, ⟨Iso.refl _⟩, ⟨braidedBimodule semions⟩, fun ⟨T⟩ =>
    letI : (leftFunctor T).Monoidal := T.monoidal
    have : (leftFunctor T).Linear ℂ := T.linear
    not_centralize_ofBraided_semion (leftFunctor T) (fun s => T.braided s s) T.centralize⟩

/-- Non-example. The reversed semion category does not act from the left by the functor by which the
semion category acts from the right: the semion does not centralise itself. -/
theorem not_semion_bimodule_same_functor (S : MonoidalRightModule ℂ semions.carrier semions)
    (hS : Nonempty (S.functor ≅ DrinfeldCenter.ofBraided semions.carrier)) :
    ¬ ∃ T : MonoidalBimodule semions.carrier (braiding := reverseBraiding semions.carrier) S,
      Nonempty (leftFunctor T ≅ DrinfeldCenter.ofBraided semions.carrier) := by
  rintro ⟨T, ⟨e⟩⟩
  obtain ⟨i⟩ := hS
  have h : Centralize ((DrinfeldCenter.ofBraided semions.carrier).obj oddLine)
      ((DrinfeldCenter.ofBraided semions.carrier).obj oddLine) :=
    ((T.centralize oddLine oddLine).of_iso_right (e.app oddLine)).of_iso_left (i.app oddLine)
  exact CentralHopfMonad.semion_braiding_comp_ne
    (congrArg (DrinfeldCenter.forget semions.carrier).map h)

end Braided

section Endofunctors

variable {C D : FinTensorCat.{w, v, u} k} (M : FinBimodCat k C D)

/-- Example. The bimodule endofunctors of a finite bimodule category `M` from `C` to `D`, with
`F ⊗ G = G ∘ F`, are a monoidal bimodule over the centres of `D` and `C`. -/
def endofunctorBimodule :
    MonoidalBimodule (DrinfeldCenter D.carrier) (braiding := inferInstance)
      (endofunctorModule M) where
  toMonoidalRightModule :=
    let b : BraidedCategory (DrinfeldCenter D.carrier) := reverseBraiding (DrinfeldCenter D.carrier)
    letI : @Functor.Braided _ _ _ b _ _ _ _ (CentreFactors.right M) := M.rightCentreBraided
    have := CentreFactors.additive_right M
    have := CentreFactors.linear_right M
    have := CentreFactors.preservesFiniteColimits_right M
    @ofBraidedFunctor k _ (DrinfeldCenter D.carrier) _ _ _ _ b M.oppositeEndCat
      (CentreFactors.right M) _ _ _ _
  centralize w z := M.centralize_leftCentre_rightCentre z w

/-- Example, the source's. The bimodule endofunctors of a finite bimodule category `M` from `C` to
`D`, with `F ⊗ G = F ∘ G`, are a monoidal bimodule over the centres of `C` and `D`. -/
def endofunctorCompBimodule :
    MonoidalBimodule (DrinfeldCenter C.carrier) (braiding := inferInstance)
      (endofunctorRightModule M) :=
  reverseBimodule (endofunctorBimodule M)

/-- Non-example, the source's. With `F ⊗ G = F ∘ G` the functors of this bimodule do not make the
endofunctors a monoidal bimodule over the centres in the other order: for the toric code that of the
left action underlies no right action. -/
theorem not_endofunctorCompBimodule_swapped :
    ¬ ∃ (S : MonoidalRightModule ℚ (DrinfeldCenter toricCode.carrier)
          (FinBimodCat.regular toricCode).endCat)
        (_ : MonoidalBimodule (DrinfeldCenter toricCode.carrier) (braiding := inferInstance) S)
        (e : S.functor ≅ leftFunctor (endofunctorCompBimodule (FinBimodCat.regular toricCode))),
      NatTrans.IsMonoidal e.hom := by
  rintro ⟨S, -, e, he⟩
  obtain ⟨a, b, hab⟩ := exists_braiding_ne_reverse
  let T := endofunctorCompBimodule (FinBimodCat.regular toricCode)
  let F := leftFunctor T
  have h1 : μ F a b ≫ F.map (β_ b a).inv = (β_ (F.obj a) (F.obj b)).hom ≫ μ F b a :=
    @MonoidalRightModule.braided _ _ _ _ _ _ _ (reverseBraiding _) _ T.toMonoidalRightModule a b
  have h2 := congrArg (· ≫ e.hom.app (b ⊗ a)) (S.braided a b)
  simp only [Category.assoc] at h2
  rw [e.hom.naturality, reassoc_of% (he.tensor a b), he.tensor b a,
    ← BraidedCategory.braiding_naturality_assoc] at h2
  have h3 : F.map (β_ a b).hom = F.map (β_ b a).inv :=
    (cancel_epi (μ F a b)).1 (((cancel_epi _).1 h2).trans h1.symm)
  have h4 := congrArg (fun t => ((FinBimodCat.endCat.toHom _).map
    ((DrinfeldCenter.forget _).map t)).1.app (𝟙_ toricCode.carrier)) h3
  exact hab (DrinfeldCenter.hom_ext ((MonoidalCategory.whiskerRight_iff _ _).1 h4))

end Endofunctors

end FurtherTheory.MonoidalBimoduleSanity

end
