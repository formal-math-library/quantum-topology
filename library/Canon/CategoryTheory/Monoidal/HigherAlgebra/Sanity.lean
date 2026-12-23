import Canon.CategoryTheory.Monoidal.HigherAlgebra
import Mathlib.CategoryTheory.Monoidal.Internal.Module
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.CategoryTheory.Preadditive.SingleObj
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed

universe w v u

open CategoryTheory MonoidalCategory Limits
open scoped MonObj

namespace CategoryTheory.HigherAlgebraSanity

/-- m-algebra at `m = 1`: a 1-algebra (monoid object) in `Vect_K` is an ordinary associative
`K`-algebra. Catches a level-one carrier that is not Mathlib's `Mon` (e.g. a bare object of `C`).
Catalogue: qt-def-m-algebra. -/
theorem oneAlgebra_equiv_algCat (K : Type u) [Field K] :
    Nonempty (Mon (ModuleCat.{u} K) ≌ AlgCat.{u} K) :=
  ⟨ModuleCat.monModuleEquivalenceAlgebra⟩

section Plumbing

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Degenerate case of `Bimod.restrictRight`: restricting along the identity monoid morphism leaves
the right action unchanged. Catches a restriction that forgets or replaces the original action.
Catalogue: qt-def-2-algebra-and-morphism-of-2-algebras-explicit-data. -/
theorem restrictRight_id_actRight {A B : Mon C} (M : Bimod A B) :
    (M.restrictRight (𝟙 B)).actRight = M.actRight := by
  rw [Bimod.restrictRight_actRight, Mon.id_hom', MonoidalCategory.whiskerLeft_id,
    Category.id_comp]

end Plumbing

section Morita

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

attribute [local instance] Bimod.monBicategory

/-- m-algebra characterisation at `m = 1`: a 1-cell `A ⟶ B` of the 2-category `Alg₂` of
1-algebras is an `(A, B)`-bimodule. Catches a level-one 2-category whose 1-cells are algebra maps.
Catalogue: qt-def-m-algebra. -/
theorem oneMorphism_eq_bimod (A B : Mon C) : (A ⟶ B) = Bimod A B :=
  rfl

/-- For 1-algebras: a Morita context between `A` and `B` makes them quasi-isomorphic in
`Alg₂`. Catches a relation stronger than equivalence (an isomorphism of objects).
Catalogue: qt-def-equivalence-quasi-isomorphism-of-m-algebras. -/
theorem quasiIsomorphic_of_moritaContext {A B : Mon C} (e : MoritaContext A B) :
    Bicategory.QuasiIsomorphic B A :=
  ⟨Bicategory.Equivalence.mkOfAdjointifyCounit (asIso e.adj.unit) (asIso e.adj.counit)⟩

/-- For 1-algebras (FHLT), converse: quasi-isomorphic algebras in `Alg₂` have a Morita
context. Catches a relation weaker than equivalence (a one-sided retract).
Catalogue: qt-def-equivalence-quasi-isomorphism-of-m-algebras. -/
theorem moritaContext_of_quasiIsomorphic {A B : Mon C} (h : Bicategory.QuasiIsomorphic B A) :
    Nonempty (MoritaContext A B) :=
  let ⟨e⟩ := h
  ⟨{ M := e.hom
     N := e.inv
     adj := ⟨e.unit.hom, e.counit.hom, e.left_triangle_hom, e.right_triangle_hom⟩ }⟩

/-- Degenerate case: every algebra is quasi-isomorphic to itself in `Alg₂`. Catches an irreflexive
relation.
Catalogue: qt-def-equivalence-quasi-isomorphism-of-m-algebras. -/
theorem quasiIsomorphic_refl_mon (A : Mon C) : Bicategory.QuasiIsomorphic A A :=
  ⟨Bicategory.Equivalence.id A⟩

end Morita

section Alg

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

attribute [local instance] Bimod.monBicategory

/-- `Rep` sends an algebra `A` to the category of left `A`-modules, `(A, 𝟙)`-bimodules.
Catches a represented object other than the ground algebra `𝟙`, or right modules.
Catalogue: qt-con-the-representation-2-functor-rep. -/
theorem rep_obj (A : Mon C) :
    (Bimod.rep C).obj (Opposite.op A) = Cat.of (Bimod A (𝟙_ (Mon C))) :=
  rfl

/-- Characterisation: `Rep` sends a `(B, A)`-bimodule `M` to `N ↦ M ⊗_A N`. Catches the wrong
representing object or the opposite variance.
Catalogue: qt-con-the-representation-2-functor-rep. -/
theorem rep_map_obj {A B : Mon C} (M : Bimod B A) (N : Bimod A (𝟙_ (Mon C))) :
    ((Bimod.rep C).map (Quiver.Hom.op (show B ⟶ A from M))).toFunctor.obj N =
      M.tensorBimod N :=
  rfl

end Alg

/-- Characterisation: quasi-isomorphism is the existence of 1-cells `f`, `g` with `f ≫ g ≅ 𝟙` and
`g ≫ f ≅ 𝟙` (adjointification). Catches a one-sided condition or a non-invertible 2-cell.
Catalogue: qt-def-equivalence-quasi-isomorphism-of-m-algebras. -/
theorem quasiIsomorphic_iff_exists {B : Type u} [Bicategory.{w, v} B] (a b : B) :
    Bicategory.QuasiIsomorphic a b ↔
      ∃ (f : a ⟶ b) (g : b ⟶ a), Nonempty (f ≫ g ≅ 𝟙 a) ∧ Nonempty (g ≫ f ≅ 𝟙 b) :=
  ⟨fun ⟨e⟩ => ⟨e.hom, e.inv, ⟨e.unit.symm⟩, ⟨e.counit⟩⟩,
    fun ⟨_, _, ⟨u⟩, ⟨c⟩⟩ => ⟨Bicategory.Equivalence.mkOfAdjointifyCounit u.symm c⟩⟩

/-- Characterisation: quasi-isomorphism is symmetric. Catches a one-sided (retract) relation.
Catalogue: qt-def-equivalence-quasi-isomorphism-of-m-algebras. -/
theorem quasiIsomorphic_symm {B : Type u} [Bicategory.{w, v} B] {a b : B}
    (h : Bicategory.QuasiIsomorphic a b) : Bicategory.QuasiIsomorphic b a :=
  let ⟨e⟩ := h
  ⟨Bicategory.Equivalence.mkOfAdjointifyCounit e.counit.symm e.unit.symm⟩

/-- Degenerate case: `A[2]` is strict, the left unitor of the unit object is the identity. Catches
non-trivial unitors (e.g. multiplication by `-1`).
Catalogue: qt-not-notation-a-2-for-a-commutative-algebra-regarded-as-a-2-algeb. -/
theorem singleObj_leftUnitor (A : Type u) [CommRing A] :
    (λ_ (𝟙_ (SingleObj A))).hom = 𝟙 _ :=
  rfl

/-- Characterisation: in `A[2]` the tensor product of endomorphisms `a ⊗ b` is `a * b`. Catches a
tensor product that is not multiplication (e.g. addition or a projection).
Catalogue: qt-not-notation-a-2-for-a-commutative-algebra-regarded-as-a-2-algeb. -/
theorem singleObj_tensorHom (A : Type u) [CommRing A] (a b : A) :
    @Eq (SingleObj.star A ⟶ SingleObj.star A)
      (MonoidalCategoryStruct.tensorHom (X₁ := SingleObj.star A) (Y₁ := SingleObj.star A)
        (X₂ := SingleObj.star A) (Y₂ := SingleObj.star A) a b) (a * b) :=
  rfl

/-- Characterisation (Eckmann–Hilton): in `A[2]` the tensor product of endomorphisms of the unit
agrees with composition. Catches a tensor product unrelated to the ring multiplication.
Catalogue: qt-not-notation-a-2-for-a-commutative-algebra-regarded-as-a-2-algeb. -/
theorem singleObj_tensorHom_eq_comp (A : Type u) [CommRing A]
    (a b : 𝟙_ (SingleObj A) ⟶ 𝟙_ (SingleObj A)) : a ⊗ₘ b = a ≫ b :=
  mul_comm (a : A) (b : A)

/-- Characterisation: with Mathlib's `Preadditive (SingleObj A)` (hom-groups the additive group of
`A`), `A[2]` is a linear tensor category: whiskering is additive. Catches a monoidal structure that
is not compatible with the additive structure of the endomorphism ring `A`.
Catalogue: qt-not-notation-a-2-for-a-commutative-algebra-regarded-as-a-2-algeb. -/
theorem singleObj_monoidalPreadditive (A : Type u) [CommRing A] :
    MonoidalPreadditive (SingleObj A) where
  whiskerLeft_zero := rfl
  zero_whiskerRight := rfl
  whiskerLeft_add _ _ := rfl
  add_whiskerRight _ _ := rfl

/-- Characterisation: in `A[2]` the tensor product of endomorphisms of the unit is bilinear for
Mathlib's `Preadditive (SingleObj A)`. Catches a tensor product that is not biadditive (e.g.
addition, a projection, or `a ⊗ b = a * b + 1`).
Catalogue: qt-not-notation-a-2-for-a-commutative-algebra-regarded-as-a-2-algeb. -/
theorem singleObj_tensorHom_bilinear (A : Type u) [CommRing A]
    (a a' b b' : 𝟙_ (SingleObj A) ⟶ 𝟙_ (SingleObj A)) :
    (a + a') ⊗ₘ b = a ⊗ₘ b + a' ⊗ₘ b ∧ a ⊗ₘ (b + b') = a ⊗ₘ b + a ⊗ₘ b' :=
  ⟨add_mul (a : A) a' b, mul_add (a : A) b b'⟩

/-- The central structure `Center.ofBraided` is braided. -/
noncomputable abbrev ofBraided_braided (T : Type u) [Category.{v} T] [MonoidalCategory T]
    [BraidedCategory T] : (Center.ofBraided T).Braided :=
  { (inferInstance : (Center.ofBraided T).Monoidal) with
    braided := fun X Y => by
      ext
      exact (Category.id_comp _).trans (Category.comp_id _).symm }

attribute [local instance] ofBraided_braided

/-- The identity 1-morphism `A ⟶ A` of `C`: `A` with `a ↦ (a, β⁻¹_{-,a})` (reversed braiding)
and `a ↦ (a, β_{a,-})` into `Z(A)`. -/
noncomputable def idHalfBraidedBialgebra (A : BraidedTensorCat.{u, v}) : A.HalfBraidedBialgebra A :=
  @BraidedTensorCat.HalfBraidedBialgebra.mk A A A.carrier _ _
    (@Center.ofBraided A.carrier _ _ (reverseBraiding A.carrier))
    (@ofBraided_braided A.carrier _ _ (reverseBraiding A.carrier))
    (Center.ofBraided A.carrier) inferInstance
    (fun a b => by ext; exact Iso.inv_hom_id (β_ b a))

/-- FHLT characterisation: every braided tensor category has an identity 1-morphism in `C`, the
half-braided bi-algebra category `A` itself, acted on through the braiding and the reversed
braiding. Catches the wrong braiding demanded of the `A`-action or an over-strong `commute` field.
Catalogue: qt-def-simplified-4-category-c-of-braided-tensor-categories. -/
theorem halfBraided_id_exists (A : BraidedTensorCat.{u, v}) :
    ∃ H : A.HalfBraidedBialgebra A, H.carrier = A.carrier :=
  ⟨idHalfBraidedBialgebra A, rfl⟩

/-- Characterisation: the central actions of a half-braided bi-algebra category commute (trivial
double braiding). Catches a 1-morphism of `C` with independent actions.
Catalogue: qt-def-simplified-4-category-c-of-braided-tensor-categories. -/
theorem halfBraidedBialgebra_commute {A B : BraidedTensorCat.{v, u}}
    (M : A.HalfBraidedBialgebra B) (a : A.carrier) (b : B.carrier) :
    (β_ (M.actA.obj a) (M.actB.obj b)).hom ≫ (β_ (M.actB.obj b) (M.actA.obj a)).hom = 𝟙 _ :=
  M.commute a b

/-- Property: the central action of `A` reverses the braiding: the braiding of the images of `a` and
`a'` is the image of the inverse braiding of `a'` and `a`. -/
theorem halfBraidedBialgebra_actA_braiding {A B : BraidedTensorCat.{v, u}}
    (M : A.HalfBraidedBialgebra B) : ∃ e : ∀ a a' : A.carrier,
      M.actA.obj a ⊗ M.actA.obj a' ≅ M.actA.obj (a ⊗ a'), ∀ a a' : A.carrier,
      (e a a').hom ≫ M.actA.map (β_ a' a).inv =
        (β_ (M.actA.obj a) (M.actA.obj a')).hom ≫ (e a' a).hom :=
  letI := reverseBraiding A.carrier
  have := M.actA_braided
  ⟨fun a a' => Functor.Monoidal.μIso M.actA a a', fun a a' => Functor.LaxBraided.braided a a'⟩

/-- Characterisation: the central action of `B` is monoidal, so it sends `𝟙` to the unit of `Z(M)`.
Catches an action that is a bare functor.
Catalogue: qt-def-simplified-4-category-c-of-braided-tensor-categories. -/
theorem halfBraidedBialgebra_actB_unit {A B : BraidedTensorCat.{v, u}}
    (M : A.HalfBraidedBialgebra B) : Nonempty (M.actB.obj (𝟙_ B.carrier) ≅ 𝟙_ (Center M.carrier)) :=
  ⟨(Functor.Monoidal.εIso M.actB).symm⟩

/-- `A` with the reversed braiding, as an object of `C`. -/
def reverseBraidedTensorCat (A : BraidedTensorCat.{u, v}) : BraidedTensorCat.{u, v} :=
  @BraidedTensorCat.mk A.carrier _ _ (reverseBraiding A.carrier)

/-- Non-instance: commuting central actions are not automatic. Take `M = A`, `B = A^rev` and both
central actions `a ↦ (a, β⁻¹_{-,a})`; this data is a half-braided bi-algebra category iff `A` is
symmetric. Catches a dropped or vacuous `commute` field.
Catalogue: qt-def-simplified-4-category-c-of-braided-tensor-categories. -/
theorem exists_halfBraided_reverse_iff (A : BraidedTensorCat.{u, v}) :
    (∃ H : A.HalfBraidedBialgebra (reverseBraidedTensorCat A),
      (⟨H.carrier, H.cat, H.monoidal, H.actA, H.actB⟩ : Σ' (M : Type u) (c : Category.{v} M)
        (m : MonoidalCategory M), (A.carrier ⥤ @Center M c m) ×' (A.carrier ⥤ @Center M c m)) =
        ⟨A.carrier, inferInstance, inferInstance,
          @Center.ofBraided A.carrier _ _ (reverseBraiding A.carrier),
          @Center.ofBraided A.carrier _ _ (reverseBraiding A.carrier)⟩) ↔
      ∀ a b : A.carrier, (β_ a b).hom ≫ (β_ b a).hom = 𝟙 _ := by
  constructor
  · rintro ⟨⟨M, fA, hA, fB, comm⟩, he⟩ a b
    cases he
    have h : (β_ b a).inv ≫ (β_ a b).inv = 𝟙 _ := congrArg Center.Hom.f (comm a b)
    rw [Iso.inv_comp_eq, Category.comp_id] at h
    rw [← h, Iso.hom_inv_id]
  · intro h
    refine ⟨@BraidedTensorCat.HalfBraidedBialgebra.mk A (reverseBraidedTensorCat A) A.carrier _ _
      (@Center.ofBraided A.carrier _ _ (reverseBraiding A.carrier))
      (@ofBraided_braided A.carrier _ _ (reverseBraiding A.carrier))
      (@Center.ofBraided A.carrier _ _ (reverseBraiding A.carrier))
      (@ofBraided_braided A.carrier _ _ (reverseBraiding A.carrier)) ?_, rfl⟩
    intro (a : A.carrier) (b : A.carrier)
    ext
    change (β_ b a).inv ≫ (β_ a b).inv = 𝟙 _
    rw [← (Iso.hom_comp_eq_id (β_ a b)).1 (h a b), Iso.inv_hom_id]

/-- Characterisation: every 1-cell of `Vect2` is a `K`-linear functor. Catches 1-cells required only
to be additive.
Catalogue: qt-def-the-bicategory-vect2. -/
theorem vect2_hom_linear (K : Type w) [Field K] {X Y : LinearAbelianCat.{w, u, u} K}
    (f : Cat.of X.carrier ⟶ Cat.of Y.carrier) (hf : LinearAbelianCat.IsLinearHom K f) :
    ∃ F : X.carrier ⥤ Y.carrier, f.toFunctor = F ∧ F.Linear K :=
  let ⟨F, hF, _, hL⟩ := hf
  ⟨F, hF, hL⟩

/-- Non-instance: the constant functor at `K` on `K`-Mod is not a 1-cell of `Vect2` (it does not
preserve the zero morphism). Catches a 1-cell predicate accepting every functor.
Catalogue: qt-def-the-bicategory-vect2. -/
theorem not_isLinearHom_const (K : Type) [Field K] :
    ¬ LinearAbelianCat.IsLinearHom K (X := ⟨ModuleCat.{0} K⟩) (Y := ⟨ModuleCat.{0} K⟩)
      ((Functor.const (ModuleCat.{0} K)).obj (ModuleCat.of K K)).toCatHom := by
  rintro ⟨F, hF, _, -⟩
  have h := F.map_zero (ModuleCat.of K K) (ModuleCat.of K K)
  rw [← hF] at h
  have h1 := congrArg (fun f => ModuleCat.Hom.hom f (1 : K)) h
  first | exact one_ne_zero h1 | simp at h1

/-- Non-instance at the level of the 1-cell class of `Vect2`: the constant functor at `K` on `K`-Mod
is not a member. Catches a class accepting every functor.
Catalogue: qt-def-the-bicategory-vect2. -/
theorem not_mem_linearFunctorClass_const (K : Type) [Field K] :
    ¬ (LinearAbelianCat.linearFunctorClass K).mem
      (a := (⟨ModuleCat.{0} K⟩ : LinearAbelianCat K))
      (b := (⟨ModuleCat.{0} K⟩ : LinearAbelianCat K))
      (Bicategory.InducedBicategory.mkHom
        ((Functor.const (ModuleCat.{0} K)).obj (ModuleCat.of K K)).toCatHom) :=
  not_isLinearHom_const K

/-- The 2-cells of `Vect2` between `F` and `G` are the natural transformations between the
underlying functors. -/
def vect2TwoCellEquiv (K : Type w) [Field K] {X Y : Vect2Abelian.{w, u, v} K} (F G : X ⟶ Y) :
    (F ⟶ G) ≃ (F.1.hom.toFunctor ⟶ G.1.hom.toFunctor) where
  toFun t := t.hom.toNatTrans
  invFun τ := ⟨τ.toCatHom₂⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Characterisation: the 2-cells of `Vect2` are the natural transformations of the underlying
functors. Catches a 2-cell type restricted to isomorphisms or otherwise changed.
Catalogue: qt-def-the-bicategory-vect2. -/
theorem vect2_twoCell_equiv (K : Type w) [Field K] {X Y : Vect2Abelian.{w, u, v} K} (F G : X ⟶ Y) :
    Nonempty ((F ⟶ G) ≃ (F.1.hom.toFunctor ⟶ G.1.hom.toFunctor)) :=
  ⟨vect2TwoCellEquiv K F G⟩

/-- `Vect_K = ModuleCat.{u} K` (carrier in `Type (u + 1)`, morphisms in `Type u`) is an
object of `Vect2Abelian.{u, u + 1, u} K`. Catches a universe order that cannot hold `Vect_K`.
Catalogue: qt-def-the-bicategory-vect2. -/
theorem moduleCat_mem_vect2 (K : Type u) [Field K] :
    ∃ X : Vect2Abelian.{u, u + 1, u} K,
      (show LinearAbelianCat.{u, u + 1, u} K from X.as).carrier = ModuleCat.{u} K :=
  ⟨⟨(⟨ModuleCat.{u} K⟩ : LinearAbelianCat.{u, u + 1, u} K)⟩, rfl⟩

/-- `Vect_ℚ` with its symmetric braiding, an object of FHLT's 4-category `C`.
Catalogue: qt-def-simplified-4-category-c-of-braided-tensor-categories. -/
noncomputable def vectBr_prepWitness : BraidedTensorCat.{1, 0} :=
  BraidedTensorCat.mk (ModuleCat.{0} ℚ)

/-- The identity 1-morphism `Vect_ℚ → Vect_ℚ` of `C`: `Vect_ℚ` acted on centrally through the
braiding and the reversed braiding.
Catalogue: qt-def-simplified-4-category-c-of-braided-tensor-categories. -/
noncomputable def vHB_prepWitness : vectBr_prepWitness.HalfBraidedBialgebra vectBr_prepWitness :=
  idHalfBraidedBialgebra vectBr_prepWitness

/-- `Vect_ℚ`, a `ℚ`-linear abelian category: an object of HSV's `Vect2`.
Catalogue: qt-def-the-bicategory-vect2. -/
noncomputable def vectLin_prepWitness : LinearAbelianCat.{0, 1, 0} ℚ :=
  LinearAbelianCat.mk (ModuleCat.{0} ℚ)

end CategoryTheory.HigherAlgebraSanity
