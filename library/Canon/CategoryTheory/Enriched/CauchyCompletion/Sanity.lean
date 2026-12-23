import Canon.CategoryTheory.Enriched.CauchyCompletion
import Canon.CategoryTheory.Enriched.PresheafCategory.Sanity
import Canon.Lemmas.CategoryTheory.Enriched.CowedgeHomExt
import Canon.Lemmas.CategoryTheory.Enriched.TypeConstantPresheaf
import Mathlib.CategoryTheory.SingleObj
import Mathlib.Data.ZMod.Basic

namespace CategoryTheory

universe w u

open MonoidalCategory Limits Opposite MonoidalClosed FreeCocompletionSanity

attribute [local instance] MonoidalClosed.enrichedCategorySelf

section General

variable {V : Type u} [Category.{w} V] [MonoidalCategory V] [SymmetricCategory V]
  [MonoidalClosed V] {C : Type w} [EnrichedCategory V C]
  [∀ F G : EnrichedFunctor V Cᵒᵖ V, HasEnrichedEnd F G]

/-- The identity of an object `X` of `Cauchy(C)` is, at each `c`, the identity of `X c`. -/
theorem enrichedCauchyCompletion_id_π (X : enrichedCauchyCompletion V C) (c : Cᵒᵖ) :
    eId V X ≫ enrichedEnd.π X.1 X.1 c = eId V (X.1.obj c) :=
  enrichedPresheafCategory_id_π X.1 c

/-- The composition of `Cauchy(C)` is, at each `c`, the composition of `V` on the components. -/
theorem enrichedCauchyCompletion_comp_π (X Y Z : enrichedCauchyCompletion V C) (c : Cᵒᵖ) :
    eComp V X Y Z ≫ enrichedEnd.π X.1 Z.1 c =
      (enrichedEnd.π X.1 Y.1 c ⊗ₘ enrichedEnd.π Y.1 Z.1 c) ≫
        eComp V (X.1.obj c) (Y.1.obj c) (Z.1.obj c) :=
  enrichedPresheafCategory_comp_π X.1 Y.1 Z.1 c

/-- `Cauchy(C)` is a full `V`-subcategory of the presheaf category `[Cᵒᵖ, V]`: sending an object
to its presheaf is a `V`-functor to `[Cᵒᵖ, V]` which is the identity on the hom-objects. -/
noncomputable def enrichedCauchyCompletionInclusion :
    letI := enrichedPresheafCategory V C
    EnrichedFunctor V (enrichedCauchyCompletion V C) (EnrichedFunctor V Cᵒᵖ V) :=
  letI := enrichedPresheafCategory V C
  { obj := fun X => X.1
    map := fun X Y => 𝟙 _
    map_id := fun X => Category.comp_id _
    map_comp := fun X Y Z => by
      have h : ∀ {A B D : V} (e : A ⊗ B ⟶ D), e ≫ 𝟙 D = (𝟙 A ⊗ₘ 𝟙 B) ≫ e := fun e => by
        rw [Category.comp_id, id_tensorHom_id, Category.id_comp]
      exact h _ }

end General

section Complete

variable {V : Type u} [Category.{w} V] [MonoidalCategory V] [SymmetricCategory V]
  [MonoidalClosed V] [HasLimits V] {C : Type w} [EnrichedCategory V C]

/-- In the source's setting, where `V` has all small limits, `Cauchy(C)` is defined for every
small `V`-category `C`, and its hom-object from `X` to `Y` is the classical end of the presheaves:
the equalizer of the two morphisms `∏_c V(X c, Y c) ⇉ ∏_{c, c'} [Cᵒᵖ(c, c'), V(X c, Y c')]`. -/
theorem enrichedCauchyCompletion.nonempty_hom_iso_equalizer (X Y : enrichedCauchyCompletion V C) :
    Nonempty ((X ⟶[V] Y) ≅ equalizer (endLeft X.1 Y.1) (endRight X.1 Y.1)) :=
  nonempty_enrichedPresheafCategory_hom_iso_equalizer X.1 Y.1

end Complete

section Sets

variable {C : Type w} [Category.{w} C]

attribute [local instance low] TypePresheaf.enriched

attribute [local instance] hasEnrichedEnd_of_type

/-- Over sets, a representable presheaf `C(-, c₀)` on a small category has the right adjoint
`C(c₀, -)`: the coend is `C(c₀, c₀)`, the unit is the identity of `c₀`, and the counit
`C(c', c₀) × C(c₀, c) ⟶ C(c', c)` is the composition of `C`. -/
theorem hasProfunctorRightAdjoint_representable (c₀ : C) :
    (TypePresheaf.representable c₀).HasProfunctorRightAdjoint :=
  ⟨coyonedaFunctor c₀, yonedaCowedge c₀, ↾fun _ => 𝟙 c₀, fun _ _ => ↾fun x => x.1 ≫ x.2,
    yonedaCowedge_isUniversal c₀,
    fun _ _ _ => ConcreteCategory.hom_ext _ _ fun x => (Category.assoc x.1.1 x.1.2 x.2).symm,
    fun _ _ _ => ConcreteCategory.hom_ext _ _ fun x => Category.assoc x.1 x.2.1 x.2.2,
    fun c' => ⟨↾fun x => x.1 ≫ x.2,
      fun _ => ConcreteCategory.hom_ext _ _ fun x => (Category.assoc x.1 x.2.1 x.2.2).symm,
      ConcreteCategory.hom_ext (FC := TypeCat.Fun) _ _ fun (p : c' ⟶ c₀) =>
        (show p ≫ 𝟙 c₀ = p from Category.comp_id p)⟩,
    fun c => ⟨↾fun x => x.1 ≫ x.2,
      fun _ => ConcreteCategory.hom_ext _ _ fun x => Category.assoc x.1.1 x.1.2 x.2,
      ConcreteCategory.hom_ext (FC := TypeCat.Fun) _ _ fun (r : c₀ ⟶ c) =>
        (show 𝟙 c₀ ≫ r = r from Category.id_comp r)⟩⟩

/-- The Yoneda embedding of a small category lands in its Cauchy completion over sets: the
representable presheaf `C(-, c₀)` as an object of `Cauchy(C)`. -/
noncomputable def enrichedCauchyCompletion.representable (c₀ : C) :
    enrichedCauchyCompletion (Type w) C :=
  ⟨TypePresheaf.representable c₀, hasProfunctorRightAdjoint_representable c₀⟩

/-- Over sets, every object of `Cauchy(C)` is a quotient of a representable presheaf: it has an
element `p₀` over some `c₀` of which every element is a restriction along a morphism to `c₀`. -/
theorem enrichedCauchyCompletion.exists_generator (X : enrichedCauchyCompletion (Type w) C) :
    ∃ (c₀ : C) (p₀ : X.1.obj (op c₀)), ∀ (c' : C) (p' : X.1.obj (op c')),
      ∃ f : c' ⟶ c₀, (X.1.map (op c₀) (op c') f).hom p₀ = p' := by
  obtain ⟨right, coend, unit, counit, hU, -, -, hP, -⟩ := X.2
  obtain ⟨c₀, q₀, p₀, hx⟩ := hU.exists_leg_eq (unit PUnit.unit)
  refine ⟨c₀, p₀, fun c' p' => ?_⟩
  obtain ⟨a, ha, hlaw⟩ := hP c'
  refine ⟨counit c' c₀ (p', q₀), ?_⟩
  have h₁ : a (p', uncurry (coend.ι c₀) (q₀, p₀)) =
      (X.1.map (op c₀) (op c') (counit c' c₀ (p', q₀))).hom p₀ :=
    types_congr_hom (ha c₀) (p', (q₀, p₀))
  have h₂ : a (p', unit PUnit.unit) = p' := types_congr_hom hlaw p'
  rw [hx] at h₁
  exact h₁.symm.trans h₂

/-- Over sets, `Cauchy(∅)` is empty: the unit of an adjunction would be an element of an empty
coend. -/
theorem enrichedCauchyCompletion.isEmpty_of_isEmpty [IsEmpty C] :
    IsEmpty (enrichedCauchyCompletion (Type w) C) :=
  ⟨fun X => let ⟨c₀, _⟩ := enrichedCauchyCompletion.exists_generator X; isEmptyElim c₀⟩

/-- Over sets, an object of the Cauchy completion of the one-point category is a nonempty set. -/
theorem enrichedCauchyCompletion.nonempty_obj_point
    (X : enrichedCauchyCompletion Type (Discrete PUnit.{1})) :
    Nonempty (X.1.obj (op ⟨PUnit.unit⟩)) :=
  let ⟨_, p₀, _⟩ := enrichedCauchyCompletion.exists_generator X
  ⟨p₀⟩

/-- Over sets, an object of the Cauchy completion of the one-point category has at most one
element: with `nonempty_obj_point`, the objects of `Cauchy(pt)` are the one-point sets, the
retracts of the representable presheaf. -/
theorem enrichedCauchyCompletion.subsingleton_obj_point
    (X : enrichedCauchyCompletion Type (Discrete PUnit.{1})) :
    Subsingleton (X.1.obj (op ⟨PUnit.unit⟩)) := by
  obtain ⟨c₀, p₀, h⟩ := enrichedCauchyCompletion.exists_generator X
  have key : ∀ p' : X.1.obj (op ⟨PUnit.unit⟩), p' = p₀ := fun p' => by
    obtain ⟨f, hf⟩ := h ⟨PUnit.unit⟩ p'
    have hf' : f = 𝟙 c₀ := Subsingleton.elim _ _
    have hid : (X.1.map (op c₀) (op c₀) (𝟙 c₀)).hom p₀ = p₀ :=
      types_congr_hom (types_congr_hom (X.1.map_id (op c₀)) PUnit.unit) p₀
    rw [hf'] at hf
    exact hf.symm.trans hid
  exact ⟨fun a b => (key a).trans (key b).symm⟩

/-- The one-point category has a Cauchy completion with an object, its representable presheaf. -/
theorem enrichedCauchyCompletion.nonempty_point :
    Nonempty (enrichedCauchyCompletion Type (Discrete PUnit.{1})) :=
  ⟨enrichedCauchyCompletion.representable ⟨PUnit.unit⟩⟩

/-- The example of the parallel pair `• ⇉ •` over sets: the representable presheaf `C(-, one)`,
with its right adjoint `C(one, -)`, is an object of the Cauchy completion; at the object `zero`
its value is the set of the two parallel arrows. -/
theorem enrichedCauchyCompletion.card_representable_one_obj_zero :
    Nat.card ((enrichedCauchyCompletion.representable WalkingParallelPair.one).1.obj
      (op WalkingParallelPair.zero)) = 2 :=
  (Nat.card_congr parallelArrowsEquivBool).trans
    (by rw [Nat.card_eq_fintype_card, Fintype.card_bool])

/-- `Cauchy(• ⇉ •)` over sets contains the directed graphs with one vertex and no edge and the
walking edge, the two representable presheaves; the hom-object from the first to the second has
two elements, the two vertices of the edge, as in the presheaf category. -/
theorem enrichedCauchyCompletion.card_hom_representable_zero_one :
    Nat.card (enrichedCauchyCompletion.representable WalkingParallelPair.zero ⟶[Type]
      enrichedCauchyCompletion.representable WalkingParallelPair.one) = 2 :=
  CategoryTheory.card_hom_representable_zero_one

/-- The hom-objects of `Cauchy(• ⇉ •)` have a direction: from the walking edge to the graph with
one vertex and no edge the hom-object is empty. -/
theorem enrichedCauchyCompletion.isEmpty_hom_representable_one_zero :
    IsEmpty (enrichedCauchyCompletion.representable WalkingParallelPair.one ⟶[Type]
      enrichedCauchyCompletion.representable WalkingParallelPair.zero) :=
  CategoryTheory.isEmpty_hom_representable_one_zero

/-- `Cauchy(• ⇉ •)` over sets has a hom-object with exactly two elements. -/
theorem enrichedCauchyCompletion.exists_card_hom_eq_two :
    ∃ X Y : enrichedCauchyCompletion Type WalkingParallelPair, Nat.card (X ⟶[Type] Y) = 2 :=
  ⟨_, _, enrichedCauchyCompletion.card_hom_representable_zero_one⟩

/-- The Cauchy completion splits idempotents.  On the monoid `{1, 0}` under multiplication, seen
as a category with one object, the one-point presheaf, on which the idempotent `0` acts as the
identity, has a right adjoint: the one-point copresheaf, with coend the point and with counit
the idempotent `0`. -/
theorem hasProfunctorRightAdjoint_const_singleObj :
    (TypePresheaf.const (SingleObj (ZMod 2)) PUnit).HasProfunctorRightAdjoint :=
  ⟨TypePresheaf.coconst _ PUnit, TypePresheaf.constCowedge _ PUnit PUnit,
    ↾fun _ => (PUnit.unit, PUnit.unit), fun _ _ => ↾fun _ => (0 : ZMod 2),
    TypePresheaf.constCowedge_isUniversal _ _ _,
    fun _ _ _ => ConcreteCategory.hom_ext _ _ fun x => (mul_zero (x.2 : ZMod 2)).symm,
    fun _ _ _ => ConcreteCategory.hom_ext _ _ fun x => (zero_mul (x.1 : ZMod 2)).symm,
    fun _ => ⟨↾fun _ => PUnit.unit, fun _ => rfl, rfl⟩,
    fun _ => ⟨↾fun _ => PUnit.unit, fun _ => rfl, rfl⟩⟩

/-- The splitting of the idempotent `0` of the monoid `{1, 0}`, an object of the Cauchy
completion over sets of that monoid seen as a category with one object. -/
noncomputable def enrichedCauchyCompletion.splitIdempotent :
    enrichedCauchyCompletion Type (SingleObj (ZMod 2)) :=
  ⟨TypePresheaf.const _ PUnit, hasProfunctorRightAdjoint_const_singleObj⟩

/-- The Cauchy completion is larger than the category itself: the splitting of the idempotent
`0` of the monoid `{1, 0}` has one element … -/
theorem enrichedCauchyCompletion.card_splitIdempotent_obj :
    Nat.card (enrichedCauchyCompletion.splitIdempotent.1.obj (op (SingleObj.star (ZMod 2)))) = 1 :=
  (Nat.card_unique : Nat.card PUnit = 1)

/-- … while the only representable presheaf, of the only object, has two: the splitting is not
representable. -/
theorem enrichedCauchyCompletion.card_representable_singleObj :
    Nat.card ((enrichedCauchyCompletion.representable (SingleObj.star (ZMod 2))).1.obj
      (op (SingleObj.star (ZMod 2)))) = 2 :=
  Nat.card_zmod 2

end Sets

end CategoryTheory
