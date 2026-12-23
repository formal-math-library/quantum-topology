import Canon.CategoryTheory.Limits.Shapes.Universal
import Mathlib.CategoryTheory.Limits.Types.Coproducts
import Mathlib.CategoryTheory.Limits.Types.Products
import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.Algebra.Category.FGModuleCat.EssentiallySmall
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.SetTheory.Cardinal.Basic
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.SetTheory.Cardinal.Finite

universe v u

open CategoryTheory Limits

namespace CategoryTheory.Limits.Sanity

/-- Test (initial object): the empty type is initial in the category of types. -/
theorem pempty_isInitial : Nonempty (IsInitial (PEmpty.{u + 1} : Type u)) :=
  ⟨Types.isInitialPEmpty⟩

/-- Test (terminal object): the one-point type is terminal in the category of types. -/
theorem punit_isTerminal : Nonempty (IsTerminal (PUnit.{u + 1} : Type u)) :=
  ⟨Types.isTerminalPUnit⟩

/-- Test (product): in the category of types, the diagonal `⟨id, id⟩ : A ⟶ A × A`, read in the
Cartesian product through the canonical isomorphism, is `a ↦ (a, a)`. -/
theorem types_diag_eq (A : Type u) :
    diag A ≫ (Types.binaryProductIso A A).hom = ↾fun a : A => (a, a) := by
  ext a
  · exact ConcreteCategory.congr_hom (prod.lift_fst (𝟙 A) (𝟙 A)) a
  · exact ConcreteCategory.congr_hom (prod.lift_snd (𝟙 A) (𝟙 A)) a

/-- Test (essentially small category): finite-dimensional vector spaces over a field form an
essentially small category, while the category of all `K`-vector spaces in `Type u` is not
`u`-essentially small (free modules `κ.out →₀ K` on every `u`-cardinal `κ` are pairwise
non-isomorphic, and the `u`-cardinals do not form a `u`-small type). -/
theorem fgModuleCat_essentiallySmall_moduleCat_not (K : Type u) [Field K] :
    EssentiallySmall.{u} (FGModuleCat.{u} K) ∧ ¬ EssentiallySmall.{u} (ModuleCat.{u} K) := by
  refine ⟨inferInstance, ?_⟩
  rintro ⟨S, _, ⟨e⟩⟩
  let f : Cardinal.{u} → S := fun κ => e.functor.obj (ModuleCat.of K (κ.out →₀ K))
  have hf : Function.Injective f := by
    intro κ μ h
    have i : ModuleCat.of K (κ.out →₀ K) ≅ ModuleCat.of K (μ.out →₀ K) :=
      e.functor.preimageIso (eqToIso h)
    simpa [rank_finsupp_self'] using i.toLinearEquiv.rank_eq
  exact not_small_cardinal.{u, u} (small_of_injective hf)

/-- Test (co-cartesian category): the category of types carries a co-cartesian structure whose
initial object is the empty type and whose coproduct of `X` and `Y` is the disjoint union
`X ⊕ Y`. -/
theorem types_chosenFiniteCoproducts :
    ∃ c : ChosenFiniteCoproducts (Type u),
      c.initial.cocone.pt = PEmpty ∧ ∀ X Y : Type u, (c.coprod X Y).cocone.pt = (X ⊕ Y) :=
  ⟨⟨⟨_, Types.isInitialPEmpty⟩, Types.binaryCoproductColimitCocone⟩, rfl, fun _ _ => rfl⟩

variable {C : Type u} [Category.{v} C]

/-- Characterisation: a co-cartesian structure gives all finite coproducts (the chosen initial
object supplies the empty coproduct, the chosen pairs the binary ones). -/
theorem hasFiniteCoproducts_of_chosen (c : ChosenFiniteCoproducts C) : HasFiniteCoproducts C := by
  have : HasInitial C := IsInitial.hasInitial (X := c.initial.cocone.pt) <|
    IsInitial.ofUniqueHom (fun Y => c.initial.isColimit.desc (asEmptyCocone Y))
      (fun _ _ => c.initial.isColimit.hom_ext (by rintro ⟨⟨⟩⟩))
  have : ∀ {X Y : C}, HasColimit (pair X Y) := fun {X Y} => HasColimit.mk (c.coprod X Y)
  have : HasBinaryCoproducts C := hasBinaryCoproducts_of_hasColimit_pair C
  exact hasFiniteCoproducts_of_has_binary_and_initial

/-- Characterisation, converse: a category with finite coproducts carries a co-cartesian
structure (choose a colimit of the empty diagram and of every pair). -/
theorem nonempty_chosenFiniteCoproducts [HasFiniteCoproducts C] :
    Nonempty (ChosenFiniteCoproducts C) :=
  ⟨⟨⟨_, colimit.isColimit _⟩, fun _ _ => ⟨_, colimit.isColimit _⟩⟩⟩

/-- Non-instance: the integers, as a preorder category, carry no co-cartesian structure; they
have binary coproducts (`max`) but no initial object, since no integer is below all others. -/
theorem int_isEmpty_chosenFiniteCoproducts : IsEmpty (ChosenFiniteCoproducts ℤ) :=
  ⟨fun c => by
    have h : c.initial.cocone.pt ≤ c.initial.cocone.pt - 1 :=
      leOfHom (c.initial.isColimit.desc (asEmptyCocone (c.initial.cocone.pt - 1)))
    omega⟩

/-- The category of types with the empty type `PEmpty` as chosen initial object and the
disjoint union `X ⊕ Y` as chosen coproduct of `X` and `Y`, with injections `Sum.inl`, `Sum.inr`
and copairing `[f, g] = Sum.elim f g` (`Types.isInitialPEmpty`,
`Types.binaryCoproductColimitCocone`). This is Selinger's co-cartesian category `Set`,
§6.2, p. 43. -/
noncomputable def typesChosenFiniteCoproducts : ChosenFiniteCoproducts (Type u) where
  initial := ⟨asEmptyCocone PEmpty, Types.isInitialPEmpty⟩
  coprod := Types.binaryCoproductColimitCocone

/-- The chosen initial object of `typesChosenFiniteCoproducts` is the empty type. -/
theorem typesChosenFiniteCoproducts_initial_pt :
    typesChosenFiniteCoproducts.{u}.initial.cocone.pt = PEmpty :=
  rfl

/-- The chosen coproduct of `X` and `Y` in `typesChosenFiniteCoproducts` is `X ⊕ Y`. -/
theorem typesChosenFiniteCoproducts_coprod_pt (X Y : Type u) :
    (typesChosenFiniteCoproducts.coprod X Y).cocone.pt = (X ⊕ Y) :=
  rfl

/-- Test (copairing): in `typesChosenFiniteCoproducts` the copairing `[f, g]` of the universal
property is `Sum.elim f g`. -/
theorem typesChosenFiniteCoproducts_desc {X Y Z : Type u} (f : X ⟶ Z) (g : Y ⟶ Z) :
    (typesChosenFiniteCoproducts.coprod X Y).isColimit.desc (BinaryCofan.mk f g) =
      ↾(Sum.elim f g) :=
  rfl

/-- Test (non-degeneracy): the chosen coproduct of `Bool` with itself has four elements. -/
theorem card_typesChosenFiniteCoproducts_coprod_bool :
    Nat.card (typesChosenFiniteCoproducts.coprod Bool Bool).cocone.pt = 4 := by
  change Nat.card (Bool ⊕ Bool) = 4
  rw [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_bool]

/-- Rational vector spaces `ModuleCat ℚ`, with the chosen initial object the colimit of the
empty diagram (the zero space) and the chosen coproduct of `M` and `N` the colimit of
`pair M N`, which Mathlib identifies with the biproduct `M ⊞ N` (`biprod.isoCoprod`) and with
the product module `M × N` (`ModuleCat.biprodIsoProd`). -/
noncomputable def moduleCatChosenFiniteCoproducts : ChosenFiniteCoproducts (ModuleCat.{u} ℚ) :=
  ⟨⟨_, colimit.isColimit _⟩, fun _ _ => ⟨_, colimit.isColimit _⟩⟩

/-- The chosen coproduct `ℚ ⨿ ℚ` of `moduleCatChosenFiniteCoproducts` is isomorphic to
the module `ℚ × ℚ` (coproduct = biproduct = product in the additive category `ModuleCat ℚ`). -/
noncomputable def moduleCatCoprodRatIso :
    (moduleCatChosenFiniteCoproducts.coprod (ModuleCat.of ℚ ℚ) (ModuleCat.of ℚ ℚ)).cocone.pt ≅
      ModuleCat.of ℚ (ℚ × ℚ) :=
  show ModuleCat.of ℚ ℚ ⨿ ModuleCat.of ℚ ℚ ≅ ModuleCat.of ℚ (ℚ × ℚ) from
    (biprod.isoCoprod (ModuleCat.of ℚ ℚ) (ModuleCat.of ℚ ℚ)).symm ≪≫
      ModuleCat.biprodIsoProd (ModuleCat.of ℚ ℚ) (ModuleCat.of ℚ ℚ)

/-- Test (non-degeneracy, rank 2): the chosen coproduct of `ℚ` with itself in
`moduleCatChosenFiniteCoproducts` has dimension `2`. -/
theorem finrank_moduleCatChosenFiniteCoproducts_coprod_rat :
    Module.finrank ℚ
      (moduleCatChosenFiniteCoproducts.coprod (ModuleCat.of ℚ ℚ) (ModuleCat.of ℚ ℚ)).cocone.pt
      = 2 := by
  rw [moduleCatCoprodRatIso.toLinearEquiv.finrank_eq]
  change Module.finrank ℚ (ℚ × ℚ) = 2
  rw [Module.finrank_prod, Module.finrank_self]

/-- Agreement (initial object): `IsInitial X` holds exactly when for every object `Y` there is a
unique morphism `X ⟶ Y`, Selinger's definition.
Catalogue: qt-def-initial-object. -/
theorem nonempty_isInitial_iff_unique (X : C) :
    Nonempty (IsInitial X) ↔ ∀ Y : C, Nonempty (Unique (X ⟶ Y)) :=
  ⟨fun ⟨t⟩ Y => ⟨⟨⟨t.to Y⟩, fun f => t.hom_ext f _⟩⟩,
    fun hu => ⟨IsInitial.ofUnique X (h := fun Y => (hu Y).some)⟩⟩

/-- Agreement (terminal object): `IsTerminal X` holds exactly when for every object `Y` there is
a unique morphism `Y ⟶ X`, Selinger's definition.
Catalogue: qt-def-terminal-object. -/
theorem nonempty_isTerminal_iff_unique (X : C) :
    Nonempty (IsTerminal X) ↔ ∀ Y : C, Nonempty (Unique (Y ⟶ X)) :=
  ⟨fun ⟨t⟩ Y => ⟨⟨⟨t.from Y⟩, fun f => t.hom_ext f _⟩⟩,
    fun hu => ⟨IsTerminal.ofUnique X (h := fun Y => (hu Y).some)⟩⟩

/-- Agreement (product): a binary fan `s` on `(A, B)` (the object `s.pt` with `π₁ = s.fst` and
`π₂ = s.snd`) is a limit exactly when for every `Z` and `f : Z ⟶ A`, `g : Z ⟶ B` there is a
unique `h : Z ⟶ s.pt` with `h ≫ π₁ = f` and `h ≫ π₂ = g`, Selinger's definition.
Catalogue: qt-def-categorical-product. -/
theorem nonempty_isLimit_binaryFan_iff {A B : C} (s : BinaryFan A B) :
    Nonempty (IsLimit s) ↔
      ∀ (Z : C) (f : Z ⟶ A) (g : Z ⟶ B), ∃! h : Z ⟶ s.pt, h ≫ s.fst = f ∧ h ≫ s.snd = g := by
  constructor
  · rintro ⟨t⟩ Z f g
    obtain ⟨l, hl⟩ := BinaryFan.IsLimit.lift' t f g
    exact ⟨l, hl, fun m hm =>
      BinaryFan.IsLimit.hom_ext t (hm.1.trans hl.1.symm) (hm.2.trans hl.2.symm)⟩
  · intro hu
    exact ⟨BinaryFan.IsLimit.mk s (fun f g => (hu _ f g).exists.choose)
      (fun f g => (hu _ f g).exists.choose_spec.1) (fun f g => (hu _ f g).exists.choose_spec.2)
      (fun f g _ h₁ h₂ => (hu _ f g).unique ⟨h₁, h₂⟩ (hu _ f g).exists.choose_spec)⟩

/-- Agreement (coproduct): a binary cofan `s` on `(A, B)` (the object `s.pt` with `ι₁ = s.inl`
and `ι₂ = s.inr`) is a colimit exactly when for every `Z` and `f : A ⟶ Z`, `g : B ⟶ Z` there is
a unique `h : s.pt ⟶ Z` (the copairing `[f, g]`) with `ι₁ ≫ h = f` and `ι₂ ≫ h = g`, Selinger's
definition.
Catalogue: qt-def-categorical-coproduct. -/
theorem nonempty_isColimit_binaryCofan_iff {A B : C} (s : BinaryCofan A B) :
    Nonempty (IsColimit s) ↔
      ∀ (Z : C) (f : A ⟶ Z) (g : B ⟶ Z), ∃! h : s.pt ⟶ Z, s.inl ≫ h = f ∧ s.inr ≫ h = g := by
  constructor
  · rintro ⟨t⟩ Z f g
    obtain ⟨l, hl⟩ := BinaryCofan.IsColimit.desc' t f g
    exact ⟨l, hl, fun m hm =>
      BinaryCofan.IsColimit.hom_ext t (hm.1.trans hl.1.symm) (hm.2.trans hl.2.symm)⟩
  · intro hu
    exact ⟨BinaryCofan.IsColimit.mk s (fun f g => (hu _ f g).exists.choose)
      (fun f g => (hu _ f g).exists.choose_spec.1) (fun f g => (hu _ f g).exists.choose_spec.2)
      (fun f g _ h₁ h₂ => (hu _ f g).unique ⟨h₁, h₂⟩ (hu _ f g).exists.choose_spec)⟩

universe w

/-- Agreement (essentially small category): `EssentiallySmall.{w} C` holds exactly when `C` is
locally small and its isomorphism classes of objects (the skeleton) form a set, EGNO's
definition; the universe `w` is the source's ⸢set⸣.
Catalogue: qt-def-essentially-small-category. -/
theorem essentiallySmall_iff_locallySmall_and_small_skeleton :
    EssentiallySmall.{w} C ↔ LocallySmall.{w} C ∧ Small.{w} (Skeleton C) :=
  (essentiallySmall_iff C).trans and_comm

end CategoryTheory.Limits.Sanity
