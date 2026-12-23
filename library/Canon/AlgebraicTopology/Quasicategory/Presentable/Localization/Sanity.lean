import Canon.AlgebraicTopology.Quasicategory.Presentable.Localization
import Canon.AlgebraicTopology.Quasicategory.Stable.Ind
import Mathlib.AlgebraicTopology.SimplicialSet.NerveAdjunction
import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate
import Mathlib.CategoryTheory.Limits.Lattice
import Mathlib.CategoryTheory.Localization.Monoidal.Basic
import Mathlib.CategoryTheory.Monoidal.OfHasFiniteProducts
import Mathlib.CategoryTheory.Monoidal.Types.Basic

universe u

open CategoryTheory MonoidalCategory Simplicial Limits

set_option quotPrecheck false in
local notation:10 a₁ " ⟶ᵇ " a₂ =>
  @Quiver.Hom SSet.QCat (Bicategory.toCategoryStruct (B := SSet.QCat)).toQuiver a₁ a₂

namespace SSet.QCat

/-- The identity of an ∞-category is a reflective localization.
Catalogue: ht-def-reflective-localization. -/
theorem isReflectiveLocalization_id (C : QCat.{u}) : IsReflectiveLocalization (𝟙 C) :=
  ⟨𝟙 C, Bicategory.Adjunction.id C,
    show IsIso (Bicategory.rightUnitor (𝟙 C)).hom from inferInstance⟩

/-- The local equivalences of the identity localization are exactly the equivalences of `C`.
Catalogue: ht-def-reflective-localization. -/
theorem localEquivalences_id_iff (C : QCat.{u}) {X Y : hoFunctor.obj C.obj} (f : X ⟶ Y) :
    localEquivalences (𝟙 C) f ↔ IsIso f := by
  change IsIso ((hoFunctor.map (𝟙 C.obj)).toFunctor.map f) ↔ IsIso f
  rw [CategoryTheory.Functor.map_id]
  rfl

/-- The local equivalences of `γ` are local equivalences of every composite `γ ≫ δ`.
Catalogue: ht-def-reflective-localization. -/
theorem localEquivalences_le_comp {C D E : QCat.{u}} (γ : C ⟶ D) (δ : D ⟶ E) :
    localEquivalences γ ≤ localEquivalences (γ ≫ δ) := by
  intro X Y f hf
  change IsIso ((hoFunctor.map γ.hom).toFunctor.map f) at hf
  change IsIso ((hoFunctor.map (γ.hom ≫ δ.hom)).toFunctor.map f)
  rw [hoFunctor.map_comp, Cat.Hom.comp_toFunctor, CategoryTheory.Functor.comp_map]
  infer_instance

/-- Reflective localizations are the Bousfield localizations of
`Canon.AlgebraicTopology.Quasicategory.Stable.Ind`: the two predicates are definitionally equal.
Catalogue: ht-def-reflective-localization. -/
theorem isReflectiveLocalization_iff_isBousfieldLocalization {C D : QCat.{u}} (γ : C ⟶ D) :
    IsReflectiveLocalization γ ↔ SSet.IsBousfieldLocalization γ :=
  Iff.rfl

/-- The right adjoint `G` of a reflective localization is fully faithful in the homotopy 2-category:
for all functors `x y : A ⟶ D`, the 2-cells `G ∘ x ⟶ G ∘ y` correspond bijectively to the 2-cells
`x ⟶ y`.
Catalogue: ht-def-reflective-localization. -/
theorem IsReflectiveLocalization.exists_rightAdjoint_fullyFaithful {C D : QCat.{u}} {γ : C ⟶ D}
    (h : IsReflectiveLocalization γ) :
    ∃ (G : D ⟶ C) (_ : Bicategory.Adjunction γ G), ∀ (A : QCat.{u}) (x y : A ⟶ᵇ D),
      Nonempty (((x ≫ G : A ⟶ᵇ C) ⟶ (y ≫ G : A ⟶ᵇ C)) ≃ (x ⟶ y)) := by
  obtain ⟨G, adj, hε⟩ := h
  exact ⟨G, adj, fun A x y => ⟨(adj.homEquiv₂ (g := x ≫ G) (h := y)).symm.trans
    ((Bicategory.associator x G γ ≪≫ Bicategory.whiskerLeftIso x (asIso adj.counit) ≪≫
      Bicategory.rightUnitor x).homCongr (Iso.refl y))⟩⟩

/-- The identity of a symmetric monoidal ∞-category is a symmetric monoidal localization.
Catalogue: ht-def-symmetric-monoidal-localization. -/
theorem isSymmetricMonoidalLocalization_id (C : QCat.{u})
    [MonoidalCategory (hoFunctor.obj C.obj)] [SymmetricCategory (hoFunctor.obj C.obj)] :
    IsSymmetricMonoidalLocalization (𝟙 C) := by
  refine ⟨isReflectiveLocalization_id C, fun X Y f hf Z => ?_⟩
  rw [localEquivalences_id_iff] at hf ⊢
  infer_instance

/-- A reflective localization is symmetric monoidal iff its local equivalences form a monoidal class
of morphisms of `hC` in Mathlib's sense (multiplicative, stable under whiskering on both sides).
Catalogue: ht-def-symmetric-monoidal-localization. -/
theorem isSymmetricMonoidalLocalization_iff {C D : QCat.{u}} (γ : C ⟶ D)
    [MonoidalCategory (hoFunctor.obj C.obj)] [SymmetricCategory (hoFunctor.obj C.obj)] :
    IsSymmetricMonoidalLocalization γ ↔
      IsReflectiveLocalization γ ∧ (localEquivalences γ).IsMonoidal := by
  constructor
  · rintro ⟨hγ, hW⟩
    have hM : (localEquivalences γ).IsMultiplicative :=
      inferInstanceAs ((MorphismProperty.isomorphisms _).inverseImage
        (hoFunctor.map γ.hom).toFunctor).IsMultiplicative
    refine ⟨hγ,
      { toIsMultiplicative := hM
        whiskerRight := fun f hf Z => hW f hf Z
        whiskerLeft := fun X {Y₁ Y₂} g hg => ?_ }⟩
    have e : X ◁ g = (β_ X Y₁).hom ≫ g ▷ X ≫ (β_ X Y₂).inv := by
      rw [← Category.assoc, ← BraidedCategory.braiding_naturality_right, Category.assoc,
        Iso.hom_inv_id, Category.comp_id]
    have hgX := hW g hg X
    change IsIso ((hoFunctor.map γ.hom).toFunctor.map _) at hgX ⊢
    rw [e, CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
    infer_instance
  · rintro ⟨hγ, hW⟩
    exact ⟨hγ, fun X Y f hf Z => MorphismProperty.whiskerRight_mem _ f hf Z⟩

/-- For a symmetric monoidal localization, local equivalences are closed under tensor products.
Catalogue: ht-def-symmetric-monoidal-localization. -/
theorem IsSymmetricMonoidalLocalization.tensorHom_mem {C D : QCat.{u}} {γ : C ⟶ D}
    [MonoidalCategory (hoFunctor.obj C.obj)] [SymmetricCategory (hoFunctor.obj C.obj)]
    (h : IsSymmetricMonoidalLocalization γ) {X₁ X₂ Y₁ Y₂ : hoFunctor.obj C.obj}
    {f : X₁ ⟶ X₂} {g : Y₁ ⟶ Y₂} (hf : localEquivalences γ f) (hg : localEquivalences γ g) :
    localEquivalences γ (f ⊗ₘ g) := by
  have := ((isSymmetricMonoidalLocalization_iff γ).1 h).2
  exact MorphismProperty.tensorHom_mem _ _ _ hf hg

/-- The identity of a symmetric monoidal ∞-category is a smashing localization, with `I = 𝟙`.
Catalogue: ht-def-smashing-localization-2. -/
theorem isSmashingLocalization_id (C : QCat.{u})
    [MonoidalCategory (hoFunctor.obj C.obj)] [SymmetricCategory (hoFunctor.obj C.obj)] :
    IsSmashingLocalization (𝟙 C) := by
  have hL : (hoFunctor.map ((𝟙 C : C ⟶ C).hom ≫ (𝟙 C : C ⟶ C).hom)).toFunctor =
      𝟭 (hoFunctor.obj C.obj) := by
    change (hoFunctor.map (𝟙 C.obj ≫ 𝟙 C.obj)).toFunctor = _
    rw [Category.comp_id, CategoryTheory.Functor.map_id]
    rfl
  exact ⟨𝟙 C, Bicategory.Adjunction.id C,
    show IsIso (Bicategory.rightUnitor (𝟙 C)).hom from inferInstance, 𝟙_ _,
    ⟨eqToIso hL ≪≫ (rightUnitorNatIso _).symm⟩⟩

/-- A reflective localization is smashing iff `L ≃ (−) ⊗ L𝟙`: the object `I` can always be taken to
be the localization of the tensor unit.
Catalogue: ht-def-smashing-localization-2. -/
theorem isSmashingLocalization_iff {C D : QCat.{u}} (γ : C ⟶ D)
    [MonoidalCategory (hoFunctor.obj C.obj)] [SymmetricCategory (hoFunctor.obj C.obj)] :
    IsSmashingLocalization γ ↔ ∃ (G : D ⟶ C) (adj : Bicategory.Adjunction γ G),
      IsIso adj.counit ∧ Nonempty ((hoFunctor.map (γ.hom ≫ G.hom)).toFunctor ≅
        tensorRight ((hoFunctor.map (γ.hom ≫ G.hom)).toFunctor.obj (𝟙_ _))) := by
  constructor
  · rintro ⟨G, adj, hε, I, ⟨φ⟩⟩
    exact ⟨G, adj, hε,
      ⟨φ ≪≫ (tensoringRight _).mapIso ((λ_ I).symm ≪≫ (φ.app (𝟙_ _)).symm)⟩⟩
  · rintro ⟨G, adj, hε, ⟨φ⟩⟩
    exact ⟨G, adj, hε, _, ⟨φ⟩⟩

/-- Over the braiding, `L ≃ (−) ⊗ I` and `L ≃ I ⊗ (−)` are the same condition: a reflective
localization is smashing iff its localization functor is `tensorLeft I` for some `I`. So the side
on which `I` is tensored is no choice of this definition.
Catalogue: ht-def-smashing-localization-2. -/
theorem isSmashingLocalization_iff_tensorLeft {C D : QCat.{u}} (γ : C ⟶ D)
    [MonoidalCategory (hoFunctor.obj C.obj)] [SymmetricCategory (hoFunctor.obj C.obj)] :
    IsSmashingLocalization γ ↔
      ∃ (G : D ⟶ C) (adj : Bicategory.Adjunction γ G), IsIso adj.counit ∧
        ∃ I : hoFunctor.obj C.obj,
          Nonempty ((hoFunctor.map (γ.hom ≫ G.hom)).toFunctor ≅ tensorLeft I) := by
  constructor
  · rintro ⟨G, adj, hε, I, ⟨φ⟩⟩
    exact ⟨G, adj, hε, I, ⟨φ ≪≫ (BraidedCategory.tensorLeftIsoTensorRight I).symm⟩⟩
  · rintro ⟨G, adj, hε, I, ⟨φ⟩⟩
    exact ⟨G, adj, hε, I, ⟨φ ≪≫ BraidedCategory.tensorLeftIsoTensorRight I⟩⟩

end SSet.QCat

namespace CategoryTheory.MonoidalCategory

/-- The tensor unit with its identity is an idempotent object.
Catalogue: ht-def-idempotent-object-idempotent-algebra. -/
theorem isIdempotentObject_id {𝒞 : Type*} [Category 𝒞] [MonoidalCategory 𝒞] :
    IsIdempotentObject (𝟙 (𝟙_ 𝒞)) :=
  ⟨inferInstance, inferInstance⟩

/-- In `(Type, ×)`, the point `true : 𝟙 ⟶ Bool` is not idempotent: `Bool ⟶ Bool × Bool`,
`b ↦ (true, b)`, misses `(false, false)`.
Catalogue: ht-def-idempotent-object-idempotent-algebra. -/
theorem not_isIdempotentObject_boolTrue :
    ¬ IsIdempotentObject (TypeCat.ofHom (fun _ => true) : 𝟙_ Type ⟶ Bool) := by
  rintro ⟨h, -⟩
  obtain ⟨p, hp⟩ := ((isIso_iff_bijective _).1 h).2 ((false, false) : Bool × Bool)
  change (true, p.2) = (false, false) at hp
  simp at hp

/-- The preorder `false ≤ true` as a monoidal category under `∨` (coproduct), with unit
`⊥ = false`.
Catalogue: ht-def-idempotent-object-idempotent-algebra. -/
noncomputable abbrev boolSupMonoidal : MonoidalCategory Bool :=
  monoidalOfHasFiniteCoproducts Bool

attribute [local instance] boolSupMonoidal

/-- In `(Bool, ∨)`, the unique map `false ⟶ true` exhibits `true` as an idempotent object, although
it is not an isomorphism.
Catalogue: ht-def-idempotent-object-idempotent-algebra. -/
theorem exists_isIdempotentObject_not_isIso :
    ∃ e : 𝟙_ Bool ⟶ true, IsIdempotentObject e ∧ ¬ IsIso e := by
  refine ⟨initial.to true, ⟨⟨coprod.desc coprod.inr coprod.inr, Subsingleton.elim _ _,
    Subsingleton.elim _ _⟩, ⟨coprod.desc coprod.inl coprod.inl, Subsingleton.elim _ _,
    Subsingleton.elim _ _⟩⟩, fun h => ?_⟩
  exact absurd (inv (initial.to true) ≫ initial.to false).le (by decide)

end CategoryTheory.MonoidalCategory

universe v w

/-- In a braided monoidal category, `e ▷ I` is an isomorphism iff `I ◁ e` is: the braidings
`β_{𝟙,I}` and `β_{I,I}` carry one to the other. So over a braided (for instance a symmetric)
structure the two conjuncts of `IsIdempotentObject` are equivalent, and dropping either one
changes nothing there.
Catalogue: ht-def-idempotent-object-idempotent-algebra. -/
theorem CategoryTheory.MonoidalCategory.isIso_whiskerRight_iff_isIso_whiskerLeft
    {𝒞 : Type w} [Category.{v} 𝒞] [MonoidalCategory 𝒞] [BraidedCategory 𝒞] {I : 𝒞}
    (e : 𝟙_ 𝒞 ⟶ I) : IsIso (e ▷ I) ↔ IsIso (I ◁ e) := by
  have h : e ▷ I = (β_ (𝟙_ 𝒞) I).hom ≫ (I ◁ e) ≫ (β_ I I).inv := by
    rw [← Category.assoc, ← BraidedCategory.braiding_naturality_left, Category.assoc,
      Iso.hom_inv_id, Category.comp_id]
  have h' : I ◁ e = (β_ (𝟙_ 𝒞) I).inv ≫ (e ▷ I) ≫ (β_ I I).hom := by
    rw [h, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id,
      Iso.inv_hom_id_assoc]
  constructor
  · intro _
    rw [h']
    infer_instance
  · intro _
    rw [h]
    infer_instance

namespace SSet

/-- The vertex of the tensor unit with its identity edge is an idempotent object of any symmetric
monoidal ∞-category.
Catalogue: ht-def-idempotent-object-idempotent-algebra. -/
theorem nonempty_idempotentObject (X : SSet.{u}) [X.Quasicategory]
    [MonoidalCategory (hoFunctor.obj X)] [SymmetricCategory (hoFunctor.obj X)] :
    Nonempty (IdempotentObject X) :=
  ⟨{ obj := (𝟙_ (hoFunctor.obj X)).as.as
     unit := Edge.id _
     isIdempotent := by
       have key : ∀ e : 𝟙_ (hoFunctor.obj X) ⟶ 𝟙_ (hoFunctor.obj X), e = 𝟙 _ →
           IsIdempotentObject e := by
         rintro e rfl
         exact isIdempotentObject_id
       exact key _ (Truncated.HomotopyCategory.homMk_id _) }⟩

/-- The homotopy category of the nerve of `Bool` is equivalent to `Bool` (`false ≤ true`).
Catalogue: ht-def-idempotent-object-idempotent-algebra. -/
noncomputable abbrev hoNerveBoolEquiv : hoFunctor.obj (nerve Bool) ≌ Bool :=
  Cat.equivOfIso (nerveFunctorCompHoFunctorIso.app (Cat.of Bool))

/-- `h(nerve Bool)` is thin, as `Bool` is.
Catalogue: ht-def-idempotent-object-idempotent-algebra. -/
instance : Quiver.IsThin (hoFunctor.obj (nerve Bool)) := fun _ _ =>
  ⟨fun _ _ => hoNerveBoolEquiv.functor.map_injective (Subsingleton.elim _ _)⟩

/-- `h(nerve Bool)` has finite coproducts (`∨`), as `Bool` does.
Catalogue: ht-def-idempotent-object-idempotent-algebra. -/
instance : HasFiniteCoproducts (hoFunctor.obj (nerve Bool)) :=
  ⟨fun _ => Adjunction.hasColimitsOfShape_of_equivalence hoNerveBoolEquiv.functor⟩

/-- `h(nerve Bool)` is symmetric monoidal under `∨` (coproduct), transported from `Bool`.
Catalogue: ht-def-idempotent-object-idempotent-algebra. -/
noncomputable abbrev hoNerveBoolMonoidal : MonoidalCategory (hoFunctor.obj (nerve Bool)) :=
  monoidalOfHasFiniteCoproducts _

attribute [local instance] hoNerveBoolMonoidal

/-- The symmetry of `∨` on `h(nerve Bool)`.
Catalogue: ht-def-idempotent-object-idempotent-algebra. -/
noncomputable abbrev hoNerveBoolSymmetric : SymmetricCategory (hoFunctor.obj (nerve Bool)) :=
  symmetricOfHasFiniteCoproducts _

attribute [local instance] hoNerveBoolSymmetric

/-- The edge `𝟙 ⟶ true` of `nerve Bool` from the vertex of the tensor unit (`⊥`).
Catalogue: ht-def-idempotent-object-idempotent-algebra. -/
noncomputable def nerveBoolUnitEdge :
    Edge (X := nerve Bool) (𝟙_ (hoFunctor.obj (nerve Bool))).as.as (nerveEquiv.symm true) :=
  nerve.homEquiv.symm (homOfLE (by simp))

/-- In the quasi-category `nerve Bool` (`Δ[1]`) with `∨`, the vertex `true` with the edge
`𝟙 ⟶ true` is an idempotent object.
Catalogue: ht-def-idempotent-object-idempotent-algebra. -/
theorem nonempty_idempotentObject_nerveBool : Nonempty (IdempotentObject (nerve Bool)) :=
  ⟨{ obj := nerveEquiv.symm true
     unit := nerveBoolUnitEdge
     isIdempotent :=
      ⟨⟨coprod.desc coprod.inr coprod.inr, Subsingleton.elim _ _, Subsingleton.elim _ _⟩,
        ⟨coprod.desc coprod.inl coprod.inl, Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩ }⟩

/-- The functor `h(nerve Bool) ⥤ Bool` reading off a vertex of `nerve Bool`.
Catalogue: ht-def-idempotent-object-idempotent-algebra. -/
abbrev hoNerveBoolDesc : hoFunctor.obj (nerve Bool) ⥤ Bool :=
  Truncated.HomotopyCategory.descOfTruncation (𝟙 _)

/-- The unit edge `𝟙 ⟶ true` of the idempotent object above is not an equivalence: `true` is not
the tensor unit of `(h(nerve Bool), ∨)`.
Catalogue: ht-def-idempotent-object-idempotent-algebra. -/
theorem not_isIso_nerveBoolUnitEdge :
    ¬ IsIso (show 𝟙_ (hoFunctor.obj (nerve Bool)) ⟶ _ from
      Truncated.HomotopyCategory.homMk nerveBoolUnitEdge.toTruncated) := by
  intro h
  have h₁ := (hoNerveBoolDesc.map (inv (show 𝟙_ (hoFunctor.obj (nerve Bool)) ⟶ _ from
      Truncated.HomotopyCategory.homMk nerveBoolUnitEdge.toTruncated))).le
  have h₂ := (hoNerveBoolDesc.map (initial.to (C := hoFunctor.obj (nerve Bool))
    (Truncated.HomotopyCategory.mk (nerveEquiv.symm false : ComposableArrows Bool 0)))).le
  change true ≤ _ at h₁
  change _ ≤ false at h₂
  exact absurd (h₁.trans h₂) (by decide)

end SSet

namespace SSet

attribute [local instance] hoNerveBoolMonoidal hoNerveBoolSymmetric

/-- The idempotent object `true` of the quasi-category `nerve Bool` (`Δ[1]`, the poset
`false ≤ true`) with `∨` (coproduct, unit `false`) on its homotopy category, with unit edge
`false ⟶ true`. It is not the tensor unit: its unit edge is not an equivalence
(`not_isIso_idempotentObjectNerveBool_unit`). It is the idempotent object of the smashing
localization `(−) ∨ true`.
Catalogue: ht-def-idempotent-object-idempotent-algebra. -/
noncomputable def idempotentObjectNerveBool : IdempotentObject (nerve Bool) where
  obj := nerveEquiv.symm true
  unit := nerveBoolUnitEdge
  isIdempotent :=
    ⟨⟨coprod.desc coprod.inr coprod.inr, Subsingleton.elim _ _, Subsingleton.elim _ _⟩,
      ⟨coprod.desc coprod.inl coprod.inl, Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩

/-- The unit edge of `idempotentObjectNerveBool` is not an equivalence, so this idempotent object
is not (equivalent to) the tensor unit with its identity.
Catalogue: ht-def-idempotent-object-idempotent-algebra. -/
theorem not_isIso_idempotentObjectNerveBool_unit :
    ¬ IsIso (show 𝟙_ (hoFunctor.obj (nerve Bool)) ⟶ _ from
      Truncated.HomotopyCategory.homMk idempotentObjectNerveBool.unit.toTruncated) :=
  not_isIso_nerveBoolUnitEdge

end SSet

namespace SSet.QCat

/-- Every functor from the quasi-category `nerve Bool` (`Δ[1]`, the poset `false ≤ true`) to the
point `nerve (Discrete PUnit)` has a local equivalence that is not an equivalence: the edge
`false ⟶ true` of `h(nerve Bool)` is not invertible there, but its image in the point is. A class
that ignores `γ` (the equivalences of `C` alone) is refused here (not proved here).
Catalogue: ht-def-reflective-localization. -/
theorem exists_localEquivalences_toPoint_not_isIso
    (γ : (⟨nerve Bool, inferInstance⟩ : QCat.{0}) ⟶
      ⟨nerve (Discrete PUnit.{1}), inferInstance⟩) :
    ∃ (X Y : hoFunctor.obj (nerve Bool)) (f : X ⟶ Y), ¬ IsIso f ∧ localEquivalences γ f := by
  let e : hoFunctor.obj (nerve Bool) ≌ Bool :=
    Cat.equivOfIso (nerveFunctorCompHoFunctorIso.app (Cat.of Bool))
  let e' : hoFunctor.obj (nerve (Discrete PUnit.{1})) ≌ Discrete PUnit.{1} :=
    Cat.equivOfIso (nerveFunctorCompHoFunctorIso.app (Cat.of (Discrete PUnit.{1})))
  refine ⟨_, _, e.inverse.map (homOfLE (show false ≤ true by decide)), fun h => ?_, ?_⟩
  · have : IsIso (homOfLE (show false ≤ true by decide)) :=
      e.fullyFaithfulInverse.isIso_of_isIso_map _
    exact absurd (leOfHom (inv (homOfLE (show false ≤ true by decide)))) (by decide)
  · change IsIso ((hoFunctor.map γ.hom).toFunctor.map _)
    exact isIso_of_reflects_iso _ e'.functor

/-- A smashing localization is a reflective localization: the adjunction that exhibits
`L ≃ (−) ⊗ I` has an invertible counit. Not proved here: whether a definition
that lets `L = G ∘ γ` come from any adjunction is refused here.
Catalogue: ht-def-smashing-localization-2. -/
theorem isReflectiveLocalization_of_isSmashingLocalization {C D : QCat.{u}} (γ : C ⟶ D)
    [MonoidalCategory (hoFunctor.obj C.obj)] [SymmetricCategory (hoFunctor.obj C.obj)]
    (h : IsSmashingLocalization γ) : IsReflectiveLocalization γ := by
  obtain ⟨G, adj, hε, -⟩ := h
  exact ⟨G, adj, hε⟩

/-- The functor `nerve Bool ⟶ Δ[0]` to the point.
Catalogue: ht-def-reflective-localization. -/
noncomputable abbrev nerveBoolToPoint :
    (⟨nerve Bool, inferInstance⟩ : QCat.{0}) ⟶ ⟨nerve (Discrete PUnit.{1}), inferInstance⟩ :=
  ⟨nerveMap (Functor.star Bool : Bool ⥤ Discrete PUnit.{1})⟩

/-- The functor `Δ[0] ⟶ nerve Bool` at the vertex `true`.
Catalogue: ht-def-reflective-localization. -/
noncomputable abbrev pointToNerveBoolTrue :
    (⟨nerve (Discrete PUnit.{1}), inferInstance⟩ : QCat.{0}) ⟶ ⟨nerve Bool, inferInstance⟩ :=
  ⟨nerveMap ((Functor.const (Discrete PUnit.{1})).obj true)⟩

/-- The vertex of the internal hom `Fun(X, Y)` given by a functor `f : X ⟶ Y`; its class
in `h Fun(X, Y)` is the object of the hom-category of `QCat` that `f` names.
Catalogue: ht-def-reflective-localization. -/
def internalHomVertex {X Y : QCat.{0}} (f : X ⟶ Y) : ((ihom X.obj).obj Y.obj) _⦋0⦌ :=
  { app := fun _ _ => f.hom.app _
    naturality := fun g _ => f.hom.naturality g }

/-- The objects of the hom-category `h Fun(X, Y)` of `QCat` are the classes of the
vertices `internalHomVertex f`.
Catalogue: ht-def-reflective-localization. -/
theorem homEquiv_eq_mk_internalHomVertex {X Y : QCat.{0}} (f : X ⟶ Y) :
    CatEnrichedOrdinary.homEquiv (C := QCat) f =
      Truncated.HomotopyCategory.mk (internalHomVertex f) :=
  rfl

/-- `decide (u = 1)` is monotone on `Fin 2`.
Catalogue: ht-def-reflective-localization. -/
theorem decide_eq_one_monotone : ∀ u v : Fin 2, u ≤ v → decide (u = 1) ≤ decide (v = 1) := by
  decide

/-- The edge of `Fun(nerve Bool, nerve Bool)` given by the homotopy `(b, t) ↦ b ∨ t`
from the identity to the constant functor at `true`.
Catalogue: ht-def-reflective-localization. -/
noncomputable def nerveBoolJoinTrue : ((ihom (nerve Bool)).obj (nerve Bool)) _⦋1⦌ :=
  { app := fun _ a => TypeCat.ofHom (fun x =>
      (Monotone.sup (CategoryTheory.Functor.monotone x)
        (fun _ _ h => decide_eq_one_monotone _ _ (a.unop.toOrderHom.monotone h) :
          Monotone (fun i => decide (a.unop.toOrderHom i = 1)))).functor)
    naturality := fun _ _ => by
      apply ConcreteCategory.hom_ext
      intro x
      exact CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ _ => Subsingleton.elim _ _) }

/-- The source of `nerveBoolJoinTrue` is the identity of `nerve Bool`.
Catalogue: ht-def-reflective-localization. -/
theorem nerveBoolJoinTrue_src :
    ((ihom (nerve Bool)).obj (nerve Bool)).δ 1 nerveBoolJoinTrue =
      internalHomVertex (𝟙 (⟨nerve Bool, inferInstance⟩ : QCat.{0})) := by
  apply Functor.HomObj.ext
  funext c a
  apply ConcreteCategory.hom_ext
  intro x
  refine CategoryTheory.Functor.ext (fun i => ?_) (fun _ _ _ => Subsingleton.elim _ _)
  have h : ∀ v : Fin 1, (SimplexCategory.δ (1 : Fin 2)).toOrderHom v = 0 := by decide
  change x.obj i ⊔ decide ((SimplexCategory.δ (1 : Fin 2)).toOrderHom (a.unop.toOrderHom i) = 1)
    = x.obj i
  rw [h]
  simp

/-- The target of `nerveBoolJoinTrue` is the constant functor at `true`.
Catalogue: ht-def-reflective-localization. -/
theorem nerveBoolJoinTrue_tgt :
    ((ihom (nerve Bool)).obj (nerve Bool)).δ 0 nerveBoolJoinTrue =
      internalHomVertex (nerveBoolToPoint ≫ pointToNerveBoolTrue) := by
  apply Functor.HomObj.ext
  funext c a
  apply ConcreteCategory.hom_ext
  intro x
  refine CategoryTheory.Functor.ext (fun i => ?_) (fun _ _ _ => Subsingleton.elim _ _)
  have h : ∀ v : Fin 1, (SimplexCategory.δ (0 : Fin 2)).toOrderHom v = 1 := by decide
  change x.obj i ⊔ decide ((SimplexCategory.δ (0 : Fin 2)).toOrderHom (a.unop.toOrderHom i) = 1)
    = true
  rw [h]
  simp

/-- All simplices of `Fun(nerve Bool, Δ[0])` agree.
Catalogue: ht-def-reflective-localization. -/
theorem subsingleton_internalHom_nerveBool_point (n : SimplexCategoryᵒᵖ) :
    Subsingleton (((ihom (nerve Bool)).obj (nerve (Discrete PUnit.{1}))).obj n) :=
  ⟨fun _ _ => by
    apply Functor.HomObj.ext
    funext c a
    apply ConcreteCategory.hom_ext
    intro z
    exact CategoryTheory.Functor.ext (fun _ => Subsingleton.elim _ _)
      (fun _ _ _ => Subsingleton.elim _ _)⟩

/-- Any two parallel 2-cells between functors `nerve Bool ⟶ Δ[0]` are equal.
Catalogue: ht-def-reflective-localization. -/
theorem twoCell_ext_nerveBool_point
    (f g : (⟨nerve Bool, inferInstance⟩ : QCat.{0}) ⟶ᵇ ⟨nerve (Discrete PUnit.{1}), inferInstance⟩)
    (α β : f ⟶ g) : α = β := by
  apply CatEnrichedOrdinary.Hom.ext
  let i0 : Unique (((truncation 2).obj ((ihom (nerve Bool)).obj (nerve (Discrete PUnit.{1})))).obj
      (Opposite.op ⟨SimplexCategory.mk 0, by decide⟩)) :=
    { default := internalHomVertex nerveBoolToPoint
      uniq := fun _ => (subsingleton_internalHom_nerveBool_point _).elim _ _ }
  have i1 : Subsingleton (((truncation 2).obj ((ihom (nerve Bool)).obj
      (nerve (Discrete PUnit.{1})))).obj (Opposite.op ⟨SimplexCategory.mk 1, by decide⟩)) :=
    subsingleton_internalHom_nerveBool_point _
  have key : ∀ (X Y : Cat.chosenTerminal.{0, 0}) (u v : X ⟶ Y), u = v := by
    intro X Y u v
    rcases u with ⟨⟨⟨u⟩⟩⟩
    rcases v with ⟨⟨⟨v⟩⟩⟩
    rfl
  exact (Cat.equivOfIso (@Truncated.HomotopyCategory.isoTerminal
    ((truncation 2).obj ((ihom (nerve Bool)).obj (nerve (Discrete PUnit.{1})))) i0 i1)).functor
    |>.map_injective (key _ _ _ _)

/-- The vertex of `Δ[0]` in each degree.
Catalogue: ht-def-reflective-localization. -/
def discretePUnitNerveSimplex (n : SimplexCategoryᵒᵖ) : (nerve (Discrete PUnit.{1})).obj n :=
  (Functor.star (Fin (n.unop.len + 1)) : _ ⥤ Discrete PUnit.{1})

/-- `Δ[0] = nerve (Discrete PUnit)` has one simplex in each degree.
Catalogue: ht-def-reflective-localization. -/
theorem discretePUnitNerve_simplex_eq (n : SimplexCategoryᵒᵖ)
    (p q : (nerve (Discrete PUnit.{1})).obj n) : p = q :=
  CategoryTheory.Functor.ext (fun _ => Subsingleton.elim _ _) (fun _ _ _ => Subsingleton.elim _ _)

/-- Evaluation of `Fun(Δ[0], nerve Bool)` at the point.
Catalogue: ht-def-reflective-localization. -/
noncomputable def internalHomPointNerveBoolEval :
    (ihom (nerve (Discrete PUnit.{1}))).obj (nerve Bool) ⟶ nerve Bool where
  app n := TypeCat.ofHom (fun σ => σ.app n (𝟙 n) (discretePUnitNerveSimplex n))
  naturality n m g := by
    apply ConcreteCategory.hom_ext
    intro σ
    have h := ConcreteCategory.congr_hom (σ.naturality g (𝟙 n)) (discretePUnitNerveSimplex n)
    simp only [ConcreteCategory.comp_apply] at h
    rw [discretePUnitNerve_simplex_eq m ((ConcreteCategory.hom ((nerve (Discrete PUnit.{1})).map g))
      (discretePUnitNerveSimplex n)) (discretePUnitNerveSimplex m)] at h
    exact h

/-- The constant functors `Δ[0] ⟶ nerve Bool`, as a map into `Fun(Δ[0], nerve Bool)`.
Catalogue: ht-def-reflective-localization. -/
noncomputable def internalHomPointNerveBoolConst :
    nerve Bool ⟶ (ihom (nerve (Discrete PUnit.{1}))).obj (nerve Bool) where
  app n := TypeCat.ofHom (fun x =>
    { app := fun _ a => TypeCat.ofHom (fun _ => (nerve Bool).map a x)
      naturality := fun {c d} f a => by
        apply ConcreteCategory.hom_ext
        intro p
        simp only [ConcreteCategory.comp_apply]
        exact Functor.map_comp_apply (nerve Bool) a f x })
  naturality n m g := by
    apply ConcreteCategory.hom_ext
    intro x
    apply Functor.HomObj.ext
    funext c a
    apply ConcreteCategory.hom_ext
    intro p
    exact Functor.map_comp_apply (nerve Bool) g a x

/-- `Fun(Δ[0], nerve Bool) ≅ nerve Bool`.
Catalogue: ht-def-reflective-localization. -/
noncomputable def internalHomPointNerveBoolIso :
    (ihom (nerve (Discrete PUnit.{1}))).obj (nerve Bool) ≅ nerve Bool where
  hom := internalHomPointNerveBoolEval
  inv := internalHomPointNerveBoolConst
  hom_inv_id := by
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro σ
    apply Functor.HomObj.ext
    funext c a
    apply ConcreteCategory.hom_ext
    intro p
    have h := ConcreteCategory.congr_hom (σ.naturality a (𝟙 n)) (discretePUnitNerveSimplex n)
    simp only [ConcreteCategory.comp_apply] at h
    rw [discretePUnitNerve_simplex_eq c ((ConcreteCategory.hom ((nerve (Discrete PUnit.{1})).map a))
      (discretePUnitNerveSimplex n)) p] at h
    change (ConcreteCategory.hom ((nerve Bool).map a)) ((ConcreteCategory.hom (σ.app n (𝟙 n)))
      (discretePUnitNerveSimplex n)) = (ConcreteCategory.hom (σ.app c a)) p
    refine h.symm.trans ?_
    exact congrArg (fun b => ConcreteCategory.hom (σ.app c b) p) (Category.id_comp a)
  inv_hom_id := by
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro x
    exact Functor.map_id_apply (nerve Bool) n x

/-- Any two parallel 2-cells between functors `Δ[0] ⟶ nerve Bool` are equal, as
`h Fun(Δ[0], nerve Bool) ≌ Bool` is thin.
Catalogue: ht-def-reflective-localization. -/
theorem twoCell_ext_point_nerveBool
    (f g : (⟨nerve (Discrete PUnit.{1}), inferInstance⟩ : QCat.{0}) ⟶ᵇ ⟨nerve Bool, inferInstance⟩)
    (α β : f ⟶ g) : α = β := by
  apply CatEnrichedOrdinary.Hom.ext
  have key : ∀ (x y : Bool) (u v : x ⟶ y), u = v := fun _ _ _ _ => Subsingleton.elim _ _
  exact (Cat.equivOfIso (hoFunctor.mapIso internalHomPointNerveBoolIso)).functor.map_injective
    ((Cat.equivOfIso (nerveFunctorCompHoFunctorIso.app (Cat.of Bool))).functor.map_injective
      (key _ _ _ _))

/-- `Δ[0] ⟶ nerve Bool ⟶ Δ[0]` is the identity.
Catalogue: ht-def-reflective-localization. -/
theorem pointToNerveBoolTrue_comp_nerveBoolToPoint :
    (pointToNerveBoolTrue ≫ nerveBoolToPoint : _ ⟶ᵇ _) = 𝟙 _ := by
  ext n x

/-- The adjunction `γ ⊣ G` for `γ : nerve Bool ⟶ Δ[0]` and `G = const true`: the unit is
the class of the homotopy `b ↦ b ∨ t`, the counit is the identity of `Δ[0]`.
Catalogue: ht-def-reflective-localization. -/
noncomputable def nerveBoolToPointAdjunction :
    Bicategory.Adjunction (nerveBoolToPoint : _ ⟶ᵇ _) (pointToNerveBoolTrue : _ ⟶ᵇ _) where
  unit := CatEnrichedOrdinary.Hom.mk (Truncated.HomotopyCategory.homMk
    (Edge.mk nerveBoolJoinTrue nerveBoolJoinTrue_src nerveBoolJoinTrue_tgt).toTruncated)
  counit := eqToHom pointToNerveBoolTrue_comp_nerveBoolToPoint
  left_triangle := twoCell_ext_nerveBool_point _ _ _ _
  right_triangle := twoCell_ext_point_nerveBool _ _ _ _

/-- The functor `nerve Bool ⟶ Δ[0]` is a reflective localization (its right adjoint `const true`
is fully faithful), that γ is no equivalence is not proved here.
Catalogue: ht-def-reflective-localization. -/
theorem isReflectiveLocalization_nerveBoolToPoint :
    IsReflectiveLocalization
      (⟨nerveMap (Functor.star Bool : Bool ⥤ Discrete PUnit.{1})⟩ :
        (⟨nerve Bool, inferInstance⟩ : QCat.{0}) ⟶ ⟨nerve (Discrete PUnit.{1}), inferInstance⟩) :=
  ⟨pointToNerveBoolTrue, nerveBoolToPointAdjunction, by
    dsimp only [nerveBoolToPointAdjunction]
    exact (eqToIso pointToNerveBoolTrue_comp_nerveBoolToPoint).isIso_hom⟩

/-- The constant simplex of `nerve Bool` at `b` in each degree.
Catalogue: ht-def-reflective-localization. -/
def nerveBoolConstSimplex (b : Bool) (n : SimplexCategoryᵒᵖ) : (nerve Bool).obj n :=
  ((Functor.const (Fin (n.unop.len + 1))).obj b : ComposableArrows Bool n.unop.len)

/-- Evaluation of `Fun(nerve Bool, nerve Bool)` at the vertex `b`.
Catalogue: ht-def-reflective-localization. -/
noncomputable def nerveBoolEval (b : Bool) :
    (ihom (nerve Bool)).obj (nerve Bool) ⟶ nerve Bool where
  app n := TypeCat.ofHom (fun σ => σ.app n (𝟙 n) (nerveBoolConstSimplex b n))
  naturality n m g := by
    apply ConcreteCategory.hom_ext
    intro σ
    have h := ConcreteCategory.congr_hom (σ.naturality g (𝟙 n)) (nerveBoolConstSimplex b n)
    simp only [ConcreteCategory.comp_apply] at h
    rw [show (ConcreteCategory.hom ((nerve Bool).map g)) (nerveBoolConstSimplex b n) =
      nerveBoolConstSimplex b m from
        CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ _ => Subsingleton.elim _ _)] at h
    exact h

/-- The functor `Δ[0] ⟶ nerve Bool` at the vertex `false` is not a reflective localization: the
counit `γ ∘ G ⟶ id` of any adjunction `γ ⊣ G` would be invertible, and evaluated at `true` its
inverse gives `true ≤ false`. Open: whether a definition that drops
the invertibility of the counit (any functor with a right adjoint; here `γ ⊣ !`) is refused here.
Catalogue: ht-def-reflective-localization. -/
theorem not_isReflectiveLocalization_pointToNerveBoolFalse :
    ¬ IsReflectiveLocalization
      (⟨nerveMap ((Functor.const (Discrete PUnit.{1})).obj false)⟩ :
        (⟨nerve (Discrete PUnit.{1}), inferInstance⟩ : QCat.{0}) ⟶
          ⟨nerve Bool, inferInstance⟩) := by
  rintro ⟨G, adj, hε⟩
  let Φ : hoFunctor.obj ((ihom (nerve Bool)).obj (nerve Bool)) ⥤ Bool :=
    (hoFunctor.map (nerveBoolEval true)).toFunctor ⋙
      (Truncated.HomotopyCategory.descOfTruncation (𝟙 _) : hoFunctor.obj (nerve Bool) ⥤ Bool)
  have h : true ≤ false := (Φ.map (inv adj.counit).base).le
  exact absurd h (by decide)

/-- A morphism of `h(nerve Bool)` between objects whose vertices are in order.
Catalogue: ht-def-smashing-localization-2. -/
noncomputable def hoNerveBoolHomOfLE (Y Z : hoFunctor.obj (nerve Bool))
    (h : nerveEquiv Y.as.as ≤ nerveEquiv Z.as.as) : Y ⟶ Z :=
  Truncated.HomotopyCategory.homMk (nerve.homEquiv.symm (homOfLE h)).toTruncated

section

attribute [local instance] hoNerveBoolMonoidal hoNerveBoolSymmetric

/-- The functor `nerve Bool ⟶ Δ[0]` is a smashing localization of `nerve Bool` with `∨`: its
localization functor `L = const true` is `(−) ∨ true`. This is a smashing localization that is not
the identity; `I = true` is not the tensor unit `false`. Not proved here: whether a definition that forces `I = 𝟙` is refused here.
Catalogue: ht-def-smashing-localization-2. -/
theorem isSmashingLocalization_nerveBoolToPoint :
    IsSmashingLocalization
      (⟨nerveMap (Functor.star Bool : Bool ⥤ Discrete PUnit.{1})⟩ :
        (⟨nerve Bool, inferInstance⟩ : QCat.{0}) ⟶
          ⟨nerve (Discrete PUnit.{1}), inferInstance⟩) := by
  let T : hoFunctor.obj (nerve Bool) := Truncated.HomotopyCategory.mk (nerveEquiv.symm true)
  refine ⟨pointToNerveBoolTrue, nerveBoolToPointAdjunction, ?_, T, ⟨?_⟩⟩
  · dsimp only [nerveBoolToPointAdjunction]
    exact (eqToIso pointToNerveBoolTrue_comp_nerveBoolToPoint).isIso_hom
  · refine NatIso.ofComponents (fun X => ⟨?_, ?_, Subsingleton.elim _ _, Subsingleton.elim _ _⟩)
      (fun _ => Subsingleton.elim _ _)
    · have hL : nerveEquiv ((hoFunctor.map (nerveBoolToPoint.hom ≫
          pointToNerveBoolTrue.hom)).toFunctor.obj X).as.as = true := rfl
      exact hoNerveBoolHomOfLE _ T (le_of_eq hL) ≫ coprod.inr
    · have hL : nerveEquiv ((hoFunctor.map (nerveBoolToPoint.hom ≫
          pointToNerveBoolTrue.hom)).toFunctor.obj X).as.as = true := rfl
      exact coprod.desc (hoNerveBoolHomOfLE _ _ (by rw [hL]; exact Bool.le_true _))
        (hoNerveBoolHomOfLE _ _ (by rw [hL]; exact Bool.le_true _))

/-- The functor `nerve Bool ⟶ Δ[0]` is a symmetric monoidal localization of `nerve Bool` with `∨`:
every morphism of `h(nerve Bool)` is a local equivalence, so `f ∨ Z` is one. The edge
`false ⟶ true` is local but `(false ⟶ true) ∨ false` is not invertible. Open: whether a definition that asks `f ⊗ id_Z` to be an equivalence is refused here.
Catalogue: ht-def-symmetric-monoidal-localization. -/
theorem isSymmetricMonoidalLocalization_nerveBoolToPoint :
    IsSymmetricMonoidalLocalization
      (⟨nerveMap (Functor.star Bool : Bool ⥤ Discrete PUnit.{1})⟩ :
        (⟨nerve Bool, inferInstance⟩ : QCat.{0}) ⟶ ⟨nerve (Discrete PUnit.{1}), inferInstance⟩) :=
  ⟨isReflectiveLocalization_nerveBoolToPoint, fun _ _ _ _ _ => by
    let e' : hoFunctor.obj (nerve (Discrete PUnit.{1})) ≌ Discrete PUnit.{1} :=
      Cat.equivOfIso (nerveFunctorCompHoFunctorIso.app (Cat.of (Discrete PUnit.{1})))
    change IsIso ((hoFunctor.map _).toFunctor.map _)
    exact isIso_of_reflects_iso _ e'.functor⟩

end

end SSet.QCat
