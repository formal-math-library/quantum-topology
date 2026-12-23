import Canon.CategoryTheory.Enriched.Ordinary.Basic
import Mathlib.CategoryTheory.Enriched.Ordinary.Basic
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Closed.Enrichment
import Mathlib.CategoryTheory.Monoidal.Closed.Types
import Mathlib.Topology.Category.CompactlyGenerated

namespace CategoryTheory.EnrichedOrdinaryBasicSanity

open Opposite MonoidalCategory MonoidalClosed

universe v u

section Underlying

/-- Test for the underlying category (Riehl, Lemma 3.4.9): for a closed monoidal `V`, the
underlying category of `V` regarded as a `V`-category over itself is equivalent to `V`, by an
equivalence that is the identity on objects.
Catalogue: ht-def-underlying-category-of-an-enriched-category. -/
theorem forgetEnrichment_self_equiv (V : Type u) [Category.{v} V] [MonoidalCategory V]
    [MonoidalClosed V] :
    ∃ e : ForgetEnrichment V V ≌ V, ∀ X : ForgetEnrichment V V,
      e.functor.obj X = ForgetEnrichment.to V X :=
  ⟨ForgetEnrichment.equiv V, fun _ => rfl⟩

/-- Characterisation for `V = Type v`: the underlying functor `V(*, -)` is the usual underlying
set, so a morphism `X ⟶ Y` of the underlying category of a `Type v`-category `C` is the same as an
element of the hom-object `X ⟶[Type v] Y`, by evaluation at `PUnit.unit`.
Catalogue: ht-def-underlying-category-of-an-enriched-category. -/
theorem forgetEnrichment_type_hom_equiv {C : Type u} [EnrichedCategory (Type v) C] (X Y : C) :
    ∃ e : (ForgetEnrichment.of (Type v) X ⟶ ForgetEnrichment.of (Type v) Y) ≃ (X ⟶[Type v] Y),
      ∀ f, e f = ForgetEnrichment.homTo (Type v) f PUnit.unit :=
  ⟨{ toFun := fun f => ForgetEnrichment.homTo (Type v) f PUnit.unit
     invFun := fun x => ForgetEnrichment.homOf (Type v) (TypeCat.ofHom fun _ => x)
     left_inv := fun f => by
       conv_rhs => rw [← ForgetEnrichment.homOf_homTo (Type v) f]
       congr 1
     right_inv := fun x => by
       simp only [ForgetEnrichment.homTo_homOf, ForgetEnrichment.to_of, TypeCat.hom_ofHom,
         TypeCat.Fun.coe_mk] }, fun _ => rfl⟩

end Underlying

section TwoVariable

variable (C : Type u) [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [MonoidalClosed C]

/-- The two-variable adjunction `(⊗, [-,-], [-,-])` of a braided closed monoidal category: the
second parametrized adjunction is `- ⊗ X ≅ X ⊗ - ⊣ [X, -]`, transported along the braiding.
Catalogue: ht-def-two-variable-adjunction. -/
noncomputable def closedTwoVariableAdjunction :
    TwoVariableAdjunction (curriedTensor C) internalHom internalHom where
  adj₁ := internalHomAdjunction₂
  adj₂ := ParametrizedAdjunction.mk'
    (fun A => (ihom.adjunction A).ofNatIsoLeft (BraidedCategory.tensorLeftIsoTensorRight A))
    (by
      intro A B φ S T ψ
      have hB := Adjunction.homEquiv_ofNatIsoLeft_apply (ihom.adjunction B)
        (BraidedCategory.tensorLeftIsoTensorRight B) ψ
      have hA := Adjunction.homEquiv_ofNatIsoLeft_apply (ihom.adjunction A)
        (BraidedCategory.tensorLeftIsoTensorRight A) (((curriedTensor C).flip.map φ).app S ≫ ψ)
      refine Eq.trans hA ?_
      refine Eq.trans ?_ (congrArg (· ≫ (pre φ).app T) hB).symm
      iterate 2 rw [homEquiv_apply_eq]
      rw [curry_pre_app]
      congr 1
      simp only [curriedTensor_obj_obj, Functor.flip_obj_obj,
        BraidedCategory.tensorLeftIsoTensorRight_hom_app, Functor.flip_map_app,
        curriedTensor_obj_map, BraidedCategory.braiding_naturality_left_assoc])

/-- Riehl's first example (§10.1): in a braided (in particular symmetric) closed monoidal
category, the tensor product and the internal hom, used twice, form a two-variable adjunction.
Catalogue: ht-def-two-variable-adjunction. -/
theorem closed_monoidal_twoVariableAdjunction :
    Nonempty (TwoVariableAdjunction (curriedTensor C) internalHom internalHom) :=
  ⟨closedTwoVariableAdjunction C⟩

end TwoVariable

/-- Non-instance: the constant bifunctor `Type ⥤ Type ⥤ Type` with value the one-point type is
not the left adjoint of any two-variable adjunction (a left adjoint in the second variable
preserves the empty type, the initial object).
Catalogue: ht-def-two-variable-adjunction. -/
theorem const_punit_not_twoVariableAdjunction (G : (Type u)ᵒᵖ ⥤ Type u ⥤ Type u)
    (H : (Type u)ᵒᵖ ⥤ Type u ⥤ Type u) :
    IsEmpty (TwoVariableAdjunction
      ((Functor.const (Type u)).obj ((Functor.const (Type u)).obj PUnit.{u + 1})) G H) := by
  refine ⟨fun A => ?_⟩
  let φ : PEmpty.{u + 1} ⟶ (G.obj (op PUnit.{u + 1})).obj PEmpty.{u + 1} :=
    TypeCat.ofHom (fun x => x.elim)
  have ψ : (PUnit.{u + 1} : Type u) ⟶ PEmpty.{u + 1} :=
    (A.adj₁.homEquiv (X₁ := PUnit.{u + 1}) (X₂ := PEmpty.{u + 1})
      (X₃ := PEmpty.{u + 1})).symm φ
  exact (ψ PUnit.unit).elim

section ClosedModule

/-- Test for closed `V`-modules (Riehl, Lemma 3.7.7, in its simplest instance): a braided
closed monoidal category `V`, a tensored and cotensored `V`-category over itself, is a closed
`V`-module under its left action on itself, with cotensor and hom both the internal hom.
Catalogue: ht-def-closed-v-module. -/
theorem self_closedModule (V : Type u) [Category.{v} V] [MonoidalCategory V] [BraidedCategory V]
    [MonoidalClosed V] : Nonempty (ClosedModule V V) :=
  ⟨{ cotensor := internalHom
     enrichedHom := internalHom
     twoVariableAdjunction := closedTwoVariableAdjunction V }⟩

/-- Characterisation in its easiest instance: in a closed `V`-module the morphisms `m ⟶ p` of
`M` are the global elements `𝟙_ V ⟶ hom(m, p)` (through the unit isomorphism
`𝟙_ V ⊙ₗ m ≅ m` and the second adjunction), so `M` is the underlying category of its
`V`-enrichment.
Catalogue: ht-def-closed-v-module. -/
theorem closedModule_hom_equiv_unit {V : Type u} [Category.{v} V] [MonoidalCategory V]
    {M : Type u} [Category.{v} M] [MonoidalLeftAction V M] (A : ClosedModule V M) (m p : M) :
    Nonempty ((m ⟶ p) ≃ (𝟙_ V ⟶ (A.enrichedHom.obj (op m)).obj p)) :=
  ⟨((MonoidalLeftActionStruct.actionUnitIso (C := V) m).homCongr (Iso.refl p)).symm.trans
    (A.twoVariableAdjunction.adj₂.homEquiv (X₁ := m) (X₂ := 𝟙_ V) (X₃ := p))⟩

end ClosedModule

section Witnesses

/-- The two-variable adjunction of sets, `Set(A × B, C) ≅ Set(B, C^A) ≅ Set(A, C^B)`: the
cartesian product with the function set used twice.
Catalogue: ht-def-two-variable-adjunction. -/
noncomputable def setTwoVariableAdjunction_prepWitness :
    TwoVariableAdjunction (curriedTensor (Type)) internalHom internalHom :=
  closedTwoVariableAdjunction (Type)

/-- `Set` is a closed `Set`-module over itself: the action is the cartesian product, the
cotensor `{A, C}` and the hom `hom(B, C)` are both function sets.
Catalogue: ht-def-closed-v-module. -/
noncomputable def setClosedModule_prepWitness : ClosedModule (Type) (Type) where
  cotensor := internalHom
  enrichedHom := internalHom
  twoVariableAdjunction := setTwoVariableAdjunction_prepWitness

end Witnesses

section TwoVariableCharacterisation

universe v₁ v₂ v₃ u₁ u₂ u₃

/-- Characterisation (Riehl, (10.1.1)): the two bijections of a two-variable adjunction compose
to the third, `C₂(n, G(m,p)) ≃ C₁(m, H(n,p))`, matching `adj₁.homEquiv f` with `adj₂.homEquiv f`
for every `f : F(m,n) ⟶ p`. A definition dropping the second bijection `adj₂` (so that `H` is
unconstrained) does not state this.
Catalogue: ht-def-two-variable-adjunction. -/
theorem twoVariableAdjunction_third_homEquiv {C₁ : Type u₁} {C₂ : Type u₂} {C₃ : Type u₃}
    [Category.{v₁} C₁] [Category.{v₂} C₂] [Category.{v₃} C₃]
    {F : C₁ ⥤ C₂ ⥤ C₃} {G : C₁ᵒᵖ ⥤ C₃ ⥤ C₂} {H : C₂ᵒᵖ ⥤ C₃ ⥤ C₁}
    (A : TwoVariableAdjunction F G H) (m : C₁) (n : C₂) (p : C₃) :
    ∃ e : (n ⟶ (G.obj (op m)).obj p) ≃ (m ⟶ (H.obj (op n)).obj p),
      ∀ f : (F.obj m).obj n ⟶ p,
        e (A.adj₁.homEquiv (X₁ := m) (X₂ := n) (X₃ := p) f) =
          A.adj₂.homEquiv (X₁ := n) (X₂ := m) (X₃ := p) f :=
  ⟨(A.adj₁.homEquiv (X₁ := m) (X₂ := n) (X₃ := p)).symm.trans
      (A.adj₂.homEquiv (X₁ := n) (X₂ := m) (X₃ := p)),
    fun f => congrArg (A.adj₂.homEquiv (X₁ := n) (X₂ := m) (X₃ := p))
      ((A.adj₁.homEquiv (X₁ := m) (X₂ := n) (X₃ := p)).symm_apply_apply f)⟩

end TwoVariableCharacterisation

section ClosedModuleCharacterisation

/-- Characterisation (Riehl, Definition 10.1.3): in a closed `V`-module the action, the cotensor
and the hom are related by the bijections `M(v ⊙ₗ m, p) ≃ M(m, {v, p})` and
`M(v ⊙ₗ m, p) ≃ V(v, hom(m, p))` of a two-variable adjunction. A definition keeping only the
cotensor adjunction (leaving `hom` unconstrained) does not state the second.
Catalogue: ht-def-closed-v-module. -/
theorem closedModule_action_homEquiv {V : Type u} [Category.{v} V] [MonoidalCategory V]
    {M : Type u} [Category.{v} M] [MonoidalLeftAction V M] (A : ClosedModule V M) (v : V)
    (m p : M) :
    (∃ e : (((MonoidalLeftAction.curriedAction V M).obj v).obj m ⟶ p) ≃
        (m ⟶ (A.cotensor.obj (op v)).obj p),
      ∀ f, e f = A.twoVariableAdjunction.adj₁.homEquiv (X₁ := v) (X₂ := m) (X₃ := p) f) ∧
    ∃ e : (((MonoidalLeftAction.curriedAction V M).obj v).obj m ⟶ p) ≃
        (v ⟶ (A.enrichedHom.obj (op m)).obj p),
      ∀ f, e f = A.twoVariableAdjunction.adj₂.homEquiv (X₁ := m) (X₂ := v) (X₃ := p) f :=
  ⟨⟨A.twoVariableAdjunction.adj₁.homEquiv, fun _ => rfl⟩,
    ⟨A.twoVariableAdjunction.adj₂.homEquiv, fun _ => rfl⟩⟩

end ClosedModuleCharacterisation

section Agreement

/-- Mathlib agreement for the underlying category `C₀` (Riehl, Definition 3.4.5): the morphisms
`x ⟶ y` of `ForgetEnrichment V C` are the `V`-morphisms `𝟙_ V ⟶ C(x, y)`, i.e. `V(*, C(x,y))`;
the identity is `eId V x`; and composition is the lax structure map `λ⁻¹ ≫ (f ⊗ g)` of
`V(*, -)` followed by `V(*, ∘)` with `∘ = eComp V x y z`.
Catalogue: ht-def-underlying-category-of-an-enriched-category. -/
theorem forgetEnrichment_agreement (V : Type u) [Category.{v} V] [MonoidalCategory V]
    {C : Type u} [EnrichedCategory V C] (x y z : C) :
    (ForgetEnrichment.of V x ⟶ ForgetEnrichment.of V y) = (𝟙_ V ⟶ (x ⟶[V] y)) ∧
    ForgetEnrichment.homTo V (𝟙 (ForgetEnrichment.of V x)) = eId V x ∧
    ∀ (f : ForgetEnrichment.of V x ⟶ ForgetEnrichment.of V y)
      (g : ForgetEnrichment.of V y ⟶ ForgetEnrichment.of V z),
      ForgetEnrichment.homTo V (f ≫ g) =
        (λ_ (𝟙_ V)).inv ≫ (ForgetEnrichment.homTo V f ⊗ₘ ForgetEnrichment.homTo V g) ≫
          eComp V x y z :=
  ⟨rfl, ForgetEnrichment.homTo_id V _, fun f g => by
    rw [ForgetEnrichment.homTo_comp, Category.assoc]
    rfl⟩

/-- Mathlib agreement for the underlying functor (Riehl's convention that the letter `F` of a
`V`-functor also denotes its underlying functor `F₀`): `F.forget` on `ForgetEnrichment V C` sends
`x` to `F x` and `f : 𝟙_ V ⟶ C(x, y)` to `V(*, F_{x,y})(f) = f ≫ F_{x,y}`.
Catalogue: ht-not-convention-for-underlying-objects-sharing-a-name-with-an-enr. -/
theorem enrichedFunctor_forget_agreement (V : Type u) [Category.{v} V] [MonoidalCategory V]
    {C D : Type u} [EnrichedCategory V C] [EnrichedCategory V D] (F : EnrichedFunctor V C D)
    (x y : C) (f : ForgetEnrichment.of V x ⟶ ForgetEnrichment.of V y) :
    F.forget.obj (ForgetEnrichment.of V x) = ForgetEnrichment.of V (F.obj x) ∧
    ForgetEnrichment.homTo V (F.forget.map f) = ForgetEnrichment.homTo V f ≫ F.map x y :=
  ⟨rfl, rfl⟩

/-- Mathlib agreement for `kTop` (Riehl's `Top` from p. 65 on): an object of
`CompactlyGenerated.{u, u}` is a `k`-space, i.e. a subset is closed exactly when its preimage
under every continuous map from a compact Hausdorff space is closed.
Catalogue: ht-not-notational-convention-top-means-either-cgtop-or-ktop. -/
theorem compactlyGenerated_agreement (X : CompactlyGenerated.{u, u}) (s : Set X) :
    IsClosed s ↔ ∀ (S : CompHaus.{u}) (f : C(S, X)), IsClosed (f ⁻¹' s) :=
  ⟨fun hs _ f => hs.preimage f.continuous, UCompactlyGeneratedSpace.isClosed⟩

end Agreement

end CategoryTheory.EnrichedOrdinaryBasicSanity

open CategoryTheory MonoidalCategory MonoidalClosed

namespace HT.Witnesses.CategoryTheory.Enriched.Ordinary.Basic

/-- The two-variable adjunction of sets: `Set(A × B, C) ≅ Set(B, C^A) ≅ Set(A, C^B)`, the
cartesian product with the function set used twice (Riehl, §10.1). -/
noncomputable def setTwoVariableAdjunction :
    TwoVariableAdjunction (curriedTensor (Type)) internalHom internalHom :=
  EnrichedOrdinaryBasicSanity.closedTwoVariableAdjunction (Type)

/-- `Set` is a closed `Set`-module over itself: the action is the cartesian product, the
cotensor `{A, C}` and the hom `hom(B, C)` are both function sets (Riehl, Definition 10.1.3). -/
noncomputable def setClosedModule : ClosedModule (Type) (Type) where
  cotensor := internalHom
  enrichedHom := internalHom
  twoVariableAdjunction := EnrichedOrdinaryBasicSanity.closedTwoVariableAdjunction (Type)

end HT.Witnesses.CategoryTheory.Enriched.Ordinary.Basic
