import Canon.InfinityCat.TensorPresentable
import Canon.AlgebraicTopology.Quasicategory.Presentable.Categories
import Canon.InfinityCat.Models.CountableTypes
import Canon.InfinityCat.PresentableCategory.Sanity
import Canon.InfinityCat.TensorColimits.Sanity
import Canon.Lemmas.FoundationalLemmas.TensorPresentable.Examples
import Canon.Lemmas.FoundationalLemmas.TensorPresentable.LargeVectorSpaces
import Canon.Lemmas.FoundationalLemmas.TensorPresentable.PresentablyMonoidal
import Canon.Lemmas.FoundationalLemmas.TensorPresentable.RationalVectorSpaces.Presentable
import Canon.Lemmas.FoundationalLemmas.TensorPresentable.SmallShapes
import Canon.Lemmas.FoundationalLemmas.TensorPresentableTensor
import Canon.Lemmas.InfinityCat.TruthValuesPresentable

/-!
# Tests for ⊗-presentable symmetric monoidal infinity-categories

Sets with the cartesian product are ⊗-presentable relative to `ℵ₁`: the countable sets of natural
numbers form a small set of `ℵ₁`-compact generators and the product with a fixed set preserves all
colimits.  Sets with disjoint union have the same underlying infinity-category and are not
⊗-presentable: the disjoint union with a point does not preserve the empty colimit.  Truth values
with disjunction fail for the same reason.  The symmetric monoidal infinity-category whose
underlying infinity-category is a point is ⊗-presentable relative to every uncountable regular
cardinal, and relative to `ℵ₀` or to a singular cardinal nothing is.  Vector spaces over the
rationals with their tensor product are the linear example.  Frames with the meet are ⊗-presentable
relative to cardinals above their size, and open sets of sequences show that the cardinal matters;
a countable distributive lattice that is no frame fails on infinite joins only, and a lattice of
sets of reals on uncountable joins only.  The extended nonnegative reals and large vector spaces
show that compactness of the generators and local smallness are needed, the ordinals and the
natural numbers that the generators form a small set and that all small colimits exist.  The notion
agrees with presentable symmetric monoidality and with its reading on the tensor product.  For a
fixed regular `κ` presentability relative to `κ` implies presentability, and some `κ` serves
exactly when the infinity-category is presentable.
-/

namespace InfinityCat.TensorPresentableSanity

universe w u

open CategoryTheory Simplicial SSet SymmetricMonoidalInfinityCategory
open scoped Cardinal

/-! ### Presentability relative to a cardinal -/

/-- An infinity-category is presentable exactly when it is presentable relative to some regular
cardinal. -/
theorem exists_isPresentableRelativeTo_iff (C : SSet.{u}) [C.Quasicategory] :
    (∃ κ : Cardinal.{w}, κ.IsRegular ∧ IsPresentableRelativeTo κ C) ↔
      InfinityCat.IsPresentable.{w} C := by
  constructor
  · rintro ⟨κ, hκ, hc, hl, S, hS, hcomp, hgen⟩
    exact ⟨hc, hl, κ, S, hκ, hS, hcomp, hgen⟩
  · rintro ⟨hc, hl, κ, S, hκ, hS, hcomp, hgen⟩
    exact ⟨κ, hκ, hc, hl, S, hS, hcomp, hgen⟩

/-- The nerve of the category of types is presentable relative to `ℵ₁`. -/
theorem isPresentableRelativeTo_nerve_type :
    IsPresentableRelativeTo.{u, u + 1} ℵ₁ (nerve (Type u)) :=
  ⟨PresentableCategorySanity.isPresentable_nerve_type.{u}.1,
    PresentableCategorySanity.isPresentable_nerve_type.{u}.2.1, CountableTypes.exists_generators⟩

/-- The empty simplicial set is presentable relative to no cardinal: the empty diagram has no
colimit. -/
theorem not_isPresentableRelativeTo_empty (κ : Cardinal.{w}) :
    ¬ IsPresentableRelativeTo κ ((⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u}) := fun h => by
  obtain ⟨c, -⟩ := h.1 _ (fun _ => small_subset (Set.subset_univ _)) (𝟙 _)
  exact (coconeApex c).2

/-- Presentability relative to a cardinal is invariant under isomorphism. -/
theorem isPresentableRelativeTo_of_iso {κ : Cardinal.{w}} {C D : SSet.{u}} (e : C ≅ D)
    (h : IsPresentableRelativeTo κ C) : IsPresentableRelativeTo κ D :=
  ⟨exists_isColimitCocone_of_iso e h.1, exists_small_isWeakEquivalence_homSpace_of_iso e h.2.1,
    exists_generators_of_iso e h.2.2⟩

/-- The nerve of the ordinals of a universe has all small colimits and no small set that
generates, so it is presentable relative to no regular cardinal, and no symmetric monoidal structure
on it is ⊗-presentable. -/
theorem not_isPresentableRelativeTo_nerve_ordinal :
    (∀ {κ : Cardinal.{0}}, κ.IsRegular → ¬ IsPresentableRelativeTo κ (nerve Ordinal.{0})) ∧
      ∀ (κ : Cardinal.{0}) (C : SymmetricMonoidalInfinityCategory.{1}),
        Nonempty ((underlying C.proj : SSet.{1}) ≅ nerve Ordinal.{0}) →
          ¬ IsTensorPresentable κ C := by
  have hnot : ∀ {κ : Cardinal.{0}}, κ.IsRegular → ¬ IsPresentableRelativeTo κ (nerve Ordinal.{0}) :=
    fun {κ} hκ h => PresentableCategorySanity.not_isPresentable_nerve_ordinal
      ((exists_isPresentableRelativeTo_iff _).1 ⟨κ, hκ, h⟩)
  exact ⟨hnot, fun κ C ⟨e⟩ hC => hnot hC.1 (isPresentableRelativeTo_of_iso e hC.2.2.1)⟩

/-- Colimits of all small diagrams are asked for and those of finite diagrams do not suffice: the
natural numbers have finite joins and are all `ℵ₀`-compact, and are not presentable relative to
`ℵ₀`, nor is any symmetric monoidal structure on them ⊗-presentable. -/
theorem not_isPresentableRelativeTo_aleph0_nerve_nat :
    ¬ IsPresentableRelativeTo.{0} ℵ₀ (nerve ℕ) ∧
      ∀ (κ : Cardinal.{0}) (C : SymmetricMonoidalInfinityCategory.{0}),
        Nonempty ((underlying C.proj : SSet.{0}) ≅ nerve ℕ) → ¬ IsTensorPresentable κ C := by
  have hnot : ∀ {κ : Cardinal.{0}}, κ.IsRegular → ¬ IsPresentableRelativeTo κ (nerve ℕ) :=
    fun {κ} hκ h => PresentableCategorySanity.not_isPresentable_nerve_nat
      ((exists_isPresentableRelativeTo_iff _).1 ⟨κ, hκ, h⟩)
  exact ⟨hnot Cardinal.isRegular_aleph0,
    fun κ C ⟨e⟩ hC => hnot hC.1 (isPresentableRelativeTo_of_iso e hC.2.2.1)⟩

open PresentableCategorySanity in
/-- The cardinal matters and so does compactness of the generators: the nerve of the extended
nonnegative reals, small in the second universe, has only `0` as `ℵ₀`-compact object, so it is not
presentable relative to `ℵ₀`, though it is presentable. -/
theorem not_isPresentableRelativeTo_aleph0_nerve_ennreal :
    ¬ IsPresentableRelativeTo.{1} ℵ₀ (nerve ENNReal) := by
  rintro ⟨-, -, S, -, hcomp, hgen⟩
  obtain ⟨K, -, p, c, -, hp, hcol, hx⟩ := hgen (nerveEquiv.symm (1 : ENNReal))
  have hle : nerveEquiv (coconeApex c) ≤ (0 : ENNReal) :=
    ((isColimitCocone_nerve_iff_isLUB p c).1 hcol).2 (by
      rintro _ ⟨k, rfl⟩
      refine (isPresentable_succ_nerve_ennreal_and_eq_zero_of_isCardinalCompact_aleph0.2
        _ ?_).le
      exact (nerveEquiv.symm_apply_apply (p.app _ k)).symm ▸ hcomp _ (hp k))
  rw [hx, Equiv.apply_symm_apply] at hle
  exact one_ne_zero (le_antisymm hle zero_le)

/-- Local smallness is asked for and follows from nothing else: the vector spaces spanned by a
small set, over a field that is not small, have all small colimits and a small set of
`ℵ₀`-compact generators, and their mapping spaces are not small; so no symmetric monoidal
structure on them is ⊗-presentable. -/
theorem not_isPresentableRelativeTo_largeVect :
    ¬ IsPresentableRelativeTo.{0, 2} ℵ₀
        (nerve FoundationalLemmas.TensorPresentable.LargeVect.Vect) ∧
      ∀ (κ : Cardinal.{0}) (C : SymmetricMonoidalInfinityCategory.{2}),
        Nonempty ((underlying C.proj : SSet.{2}) ≅
          nerve FoundationalLemmas.TensorPresentable.LargeVect.Vect) → ¬ IsTensorPresentable κ C :=
  ⟨fun h =>
    FoundationalLemmas.TensorPresentable.LargeVect.not_exists_small_isWeakEquivalence_homSpace h.2.1,
    fun _ _ ⟨e⟩ hC =>
      FoundationalLemmas.TensorPresentable.LargeVect.not_exists_small_isWeakEquivalence_homSpace
        (isPresentableRelativeTo_of_iso e hC.2.2.1).2.1⟩

/-- For a regular cardinal `κ` the infinity-categories presentable relative to `κ` are the
`κ`-compactly generated ones. -/
theorem isCardinalCompactlyGenerated_iff (κ : Cardinal.{w}) (C : SSet.{u}) [C.Quasicategory] :
    SSet.IsCardinalCompactlyGenerated κ C ↔ κ.IsRegular ∧ IsPresentableRelativeTo κ C := by
  constructor
  · rintro ⟨hκ, ⟨-, hc, hl, -⟩, hS⟩
    exact ⟨hκ, hc, hl, hS⟩
  · rintro ⟨hκ, h⟩
    exact ⟨hκ, PresentableCategorySanity.IsPresentable.isPresentable_sset
      ((exists_isPresentableRelativeTo_iff C).1 ⟨κ, hκ, h⟩), h.2.2⟩

/-! ### Consequences -/

/-- The underlying infinity-category of a ⊗-presentable symmetric monoidal infinity-category is
presentable, and for every object there is a functor tensoring with it, which preserves small
colimits. -/
theorem isPresentable_underlying_and_exists_preserving {κ : Cardinal.{w}}
    {C : SymmetricMonoidalInfinityCategory.{u}} (h : IsTensorPresentable κ C) :
    (haveI := C.isSymmetricMonoidal.isCoCartesianFibration.1
     InfinityCat.IsPresentable.{w} (underlying C.proj : SSet.{u})) ∧
      ∀ V : (underlying C.proj : SSet.{u}) _⦋0⦌,
        ∃ G, IsCompatibleWithColimitsOfShape.IsTensorFunctor C.proj (NFin.rho 2) (NFin.fold 2) 1
            (fun _ => V) G ∧ SSet.PreservesSmallColimits.{w} G := by
  have := C.isSymmetricMonoidal
  refine ⟨?_, fun V => ?_⟩
  · have := C.isSymmetricMonoidal.isCoCartesianFibration.1
    exact (exists_isPresentableRelativeTo_iff _).1 ⟨κ, h.1, h.2.2.1⟩
  · obtain ⟨G, hG⟩ := TensorColimitsSanity.exists_isTensorFunctor C.proj 2 1 (fun _ => V)
    exact ⟨G, hG, h.2.2.2 V G hG⟩

/-- The functors `V ⊗ -` of the definition are the tensor product with its first variable fixed:
⊗-presentability is presentability and, for every object, preservation of small colimits by the
tensor product with it. -/
theorem isTensorPresentable_iff_of_isTensorProduct {C : SymmetricMonoidalInfinityCategory.{u}}
    {T : MonoidalCategory.tensorObj (underlying C.proj : SSet.{u}) (underlying C.proj : SSet.{u}) ⟶
      (underlying C.proj : SSet.{u})} (hT : C.IsTensorProduct T) (κ : Cardinal.{w}) :
    C.IsTensorPresentable κ ↔ κ.IsRegular ∧ ℵ₀ < κ ∧
      IsPresentableRelativeTo κ (underlying C.proj : SSet.{u}) ∧
        ∀ V, SSet.PreservesSmallColimits.{w}
          (CartesianMonoidalCategory.lift (SSet.const V) (𝟙 _) ≫ T :
            (underlying C.proj : SSet.{u}) ⟶ underlying C.proj) :=
  FoundationalLemmas.TensorPresentable.isTensorPresentable_iff_of_isTensorProduct hT κ

/-- ⊗-presentability relative to `κ` and presentable symmetric monoidality agree: the former is
the latter with an underlying infinity-category presentable relative to the uncountable regular
cardinal `κ`. -/
theorem isTensorPresentable_iff_isPresentablySymmetricMonoidal (κ : Cardinal.{w})
    (C : SymmetricMonoidalInfinityCategory.{u}) :
    C.IsTensorPresentable κ ↔ κ.IsRegular ∧ ℵ₀ < κ ∧
      IsPresentableRelativeTo κ (underlying C.proj : SSet.{u}) ∧
        C.IsPresentablySymmetricMonoidal.{w} :=
  FoundationalLemmas.TensorPresentable.isTensorPresentable_iff_isPresentablySymmetricMonoidal κ C

/-- Relative to `ℵ₀` nothing is ⊗-presentable. -/
theorem not_isTensorPresentable_aleph0 (C : SymmetricMonoidalInfinityCategory.{u}) :
    ¬ IsTensorPresentable.{w} ℵ₀ C :=
  fun h => lt_irrefl _ h.2.1

/-- Relative to a cardinal that is not regular nothing is ⊗-presentable, for instance relative
to `ℵ_ω`. -/
theorem not_isTensorPresentable_aleph_omega (C : SymmetricMonoidalInfinityCategory.{u}) :
    ¬ IsTensorPresentable.{w} (Cardinal.aleph Ordinal.omega0) C :=
  fun h => Cardinal.isSingular_aleph_omega0.not_isRegular h.1

/-! ### Sets with the cartesian product -/

/-- Sets with the cartesian product, as a symmetric monoidal infinity-category. -/
noncomputable def setsProd : SymmetricMonoidalInfinityCategory.{1} :=
  ⟨_, TypeProd.proj, inferInstance⟩

/-- Example: sets with the cartesian product are ⊗-presentable relative to `ℵ₁`. -/
theorem isTensorPresentable_setsProd : IsTensorPresentable.{0} ℵ₁ setsProd := by
  refine ⟨Cardinal.isRegular_aleph_one, Cardinal.aleph0_lt_aleph_one,
    isPresentableRelativeTo_of_iso TypeProd.underlyingIso isPresentableRelativeTo_nerve_type,
    fun V G hG => ?_⟩
  obtain ⟨Γ, ⟨e⟩, rfl⟩ := TypeProd.exists_iso_prodLeft_of_isTensorFunctor 2 1 (fun _ => V) G hG
  exact (CountableTypes.preservesSmallColimits_iso_comp_iso_iff TypeProd.underlyingIso.symm
    TypeProd.underlyingIso Γ).2
      fun K _ => TypeProd.preservesColimitsOfShape_nerveMap_of_iso_prodLeft K e

/-- The product is symmetric: in sets with the cartesian product the product with a fixed set on
the other side preserves small colimits too. -/
theorem preservesSmallColimits_setsProd_left
    (V : (underlying setsProd.proj : SSet.{1}) _⦋0⦌)
    (G : (underlying setsProd.proj : SSet.{1}) ⟶ underlying setsProd.proj)
    (hG : IsCompatibleWithColimitsOfShape.IsTensorFunctor setsProd.proj (NFin.rho 2) (NFin.fold 2) 0
      (fun _ => V) G) : SSet.PreservesSmallColimits.{0} G := by
  obtain ⟨Γ, ⟨e⟩, rfl⟩ := TypeProd.exists_iso_prodLeft_of_isTensorFunctor 2 0 (fun _ => V) G hG
  exact (CountableTypes.preservesSmallColimits_iso_comp_iso_iff TypeProd.underlyingIso.symm
    TypeProd.underlyingIso Γ).2
      fun K _ => TypeProd.preservesColimitsOfShape_nerveMap_of_iso_prodLeft K e

/-! ### Vector spaces over the rationals -/

open FoundationalLemmas.TensorPresentable in
/-- Example: vector spaces over the rationals with their tensor product are ⊗-presentable relative
to `ℵ₁`, and the tensor product with a space `W` is the nerve of the tensor product over the
rationals with `W`. -/
theorem isTensorPresentable_vectTensor :
    IsTensorPresentable.{0} ℵ₁ RatVect.vectTensor ∧
      ∃ T, RatVect.vectTensor.IsTensorProduct T ∧ ∀ W : RatVect.Vect,
        CartesianMonoidalCategory.lift
            (SSet.const (RatVect.underlyingIso.hom.app _ (nerveEquiv.symm W))) (𝟙 _) ≫ T =
          RatVect.underlyingIso.inv ≫ nerveMap (RatVect.tensorWith W) ≫ RatVect.underlyingIso.hom :=
  ⟨RatVect.isTensorPresentable_vectTensor, RatVect.exists_isTensorProduct⟩

/-! ### Sets with disjoint union -/

/-- Sets with disjoint union, as a symmetric monoidal infinity-category. -/
noncomputable def setsSum : SymmetricMonoidalInfinityCategory.{1} :=
  ⟨_, TypeFam.proj, inferInstance⟩

/-- The underlying infinity-category of sets with disjoint union is presentable relative to
`ℵ₁`. -/
theorem isPresentableRelativeTo_setsSum :
    IsPresentableRelativeTo.{0} ℵ₁ (underlying setsSum.proj : SSet.{1}) :=
  isPresentableRelativeTo_of_iso TypeFam.underlyingIso isPresentableRelativeTo_nerve_type

/-- In sets with disjoint union tensoring with a point does not preserve small colimits. -/
theorem exists_not_preservesSmallColimits_setsSum :
    ∃ V G, IsCompatibleWithColimitsOfShape.IsTensorFunctor setsSum.proj (NFin.rho 2) (NFin.fold 2) 1
        (fun _ => V) G ∧ ¬ SSet.PreservesSmallColimits.{0} G := by
  let V : (underlying TypeFam.proj : SSet.{1}) _⦋0⦌ :=
    TypeFam.underlyingIso.hom.app _ (nerveEquiv.symm (PUnit.{1} : Type))
  obtain ⟨G, hG⟩ := TypeFam.exists_isTensorFunctor 2 1 (fun _ => V)
  refine ⟨V, G, hG, ?_⟩
  obtain ⟨Γ, ⟨e⟩, rfl⟩ := TypeFam.exists_iso_sumLeft_of_isTensorFunctor 2 1 (fun _ => V) G hG
  intro h
  have h' := (CountableTypes.preservesSmallColimits_iso_comp_iso_iff TypeFam.underlyingIso.symm
    TypeFam.underlyingIso Γ).1 h SSet.FoundationsSanity.emptySSet fun _ => inferInstance
  have h3 : TypeFam.underlyingIso.inv.app _ V = nerveEquiv.symm (PUnit.{1} : Type) :=
    congrFun (congrArg (fun φ : nerve Type ⟶ nerve Type ↦ (φ.app (Opposite.op ⦋0⦌) : _ → _))
      TypeFam.underlyingIso.hom_inv_id) _
  have w : Σ _ : {j : Fin 2 // j ≠ 1}, nerveEquiv (TypeFam.underlyingIso.inv.app _ V) :=
    ⟨⟨0, by decide⟩, cast (congrArg (fun x ↦ (nerveEquiv x : Type)) h3).symm PUnit.unit⟩
  have : Nonempty (Γ.obj PEmpty) := ⟨(e.app PEmpty).toEquiv.symm (Sum.inl w)⟩
  refine not_preservesColimitsOfShape_nerveMap_of_nonempty _ (fun hK => ?_) Γ h'
  exact hK.nonempty.elim fun x => isEmptyElim x

/-- Non-example: sets with disjoint union are not ⊗-presentable relative to any cardinal, though
the underlying infinity-category is that of sets with the cartesian product, presentable relative
to `ℵ₁`. -/
theorem not_isTensorPresentable_setsSum :
    IsPresentableRelativeTo.{0} ℵ₁ (underlying setsSum.proj : SSet.{1}) ∧
      ∀ κ : Cardinal.{0}, ¬ IsTensorPresentable κ setsSum :=
  ⟨isPresentableRelativeTo_setsSum, fun κ h => by
    obtain ⟨V, G, hG, hnot⟩ := exists_not_preservesSmallColimits_setsSum
    exact hnot (h.2.2.2 V G hG)⟩

/-! ### Lattices with the meet -/

/-- Example: a frame with the meet is ⊗-presentable relative to every uncountable regular cardinal
above its number of elements. -/
theorem isTensorPresentable_frame {L : Type u} [Order.Frame L] {κ : Cardinal.{u}}
    (hκ : κ.IsRegular) (h0 : ℵ₀ < κ) (hL : Cardinal.mk L < κ) :
    IsTensorPresentable κ (FoundationalLemmas.TensorPresentable.meetCat L) :=
  FoundationalLemmas.TensorPresentable.isTensorPresentable_meetCat hκ h0 hL

/-- The cardinal is part of the notion: the open sets of sequences in an uncountable discrete
space, with the intersection, are not ⊗-presentable relative to `ℵ₁`. -/
theorem not_isTensorPresentable_aleph_one_opens :
    ¬ IsTensorPresentable.{0} ℵ₁ (FoundationalLemmas.TensorPresentable.meetCat
      (TopologicalSpace.Opens FoundationalLemmas.TensorPresentable.Sequences)) :=
  FoundationalLemmas.TensorPresentable.not_isTensorPresentable_aleph_one_opens

/-- Example: the same open sets, with the intersection, are ⊗-presentable relative to some
cardinal. -/
theorem exists_isTensorPresentable_opens :
    ∃ κ : Cardinal.{0}, IsTensorPresentable κ (FoundationalLemmas.TensorPresentable.meetCat
      (TopologicalSpace.Opens FoundationalLemmas.TensorPresentable.Sequences)) :=
  FoundationalLemmas.TensorPresentable.exists_isTensorPresentable_opens

/-- All small colimits are asked for: a countable distributive lattice that is no frame, with the
meet, is ⊗-presentable relative to no cardinal, presentable relative to `ℵ₁` though it is. -/
theorem not_isTensorPresentable_countableLattice :
    IsPresentableRelativeTo.{0} ℵ₁ (underlying
        (MeetFam.proj FoundationalLemmas.TensorPresentable.CountableLattice) : SSet.{0}) ∧
      ∀ κ : Cardinal.{0}, ¬ IsTensorPresentable κ
        (FoundationalLemmas.TensorPresentable.meetCat
          FoundationalLemmas.TensorPresentable.CountableLattice) :=
  ⟨FoundationalLemmas.TensorPresentable.isPresentableRelativeTo_countableLattice,
    FoundationalLemmas.TensorPresentable.not_isTensorPresentable_countableLattice⟩

open FoundationalLemmas.TensorPresentable in
/-- Colimits of countable diagrams do not suffice: in the lattice of subsets of the reals with a
point added the operation preserves countable least upper bounds and not all of them, so it is
⊗-presentable relative to no cardinal, presentable relative to `ℵ₁` though it is. -/
theorem not_isTensorPresentable_countability :
    IsPresentableRelativeTo.{0} ℵ₁ (underlying (SumFam.proj Countability) : SSet.{0}) ∧
      ∀ κ : Cardinal.{0}, ¬ IsTensorPresentable κ
        (⟨_, SumFam.proj Countability, inferInstance⟩ : SymmetricMonoidalInfinityCategory.{0}) :=
  ⟨⟨Countability.exists_isColimitCocone_underlying, Countability.exists_small_homSpace_underlying,
      Countability.exists_generators_underlying⟩,
    fun κ h => by
      obtain ⟨V, G, hG, hnot⟩ := Countability.exists_not_preservesSmallColimits
      exact hnot (h.2.2.2 V G hG)⟩

/-! ### Truth values and the point -/

/-- The underlying infinity-category of the truth values with disjunction is presentable relative
to every infinite cardinal: it is the nerve of two ordered truth values, both compact. -/
theorem isPresentableRelativeTo_truthValues {κ : Cardinal.{w}} (hκ : ℵ₀ ≤ κ) :
    IsPresentableRelativeTo κ (underlying PropFam.proj.{u} : SSet.{u}) :=
  isPresentableRelativeTo_of_iso (PropFam.fibreIso 1)
    ⟨fun _ _ p => (PropFam.exists_isColimitCocone_fibre p).imp fun _ h => h.1,
      fun a b => PropFam.exists_small_homSpace a b, PropFam.exists_generators_fibre hκ⟩

/-- In the truth values with disjunction the disjunction with a true one does not preserve the
empty colimit. -/
theorem exists_not_preservesSmallColimits_truthValues :
    ∃ V G, IsCompatibleWithColimitsOfShape.IsTensorFunctor PropFam.proj.{u} (NFin.rho 2)
        (NFin.fold 2) 1 (fun _ => V) G ∧ ¬ SSet.PreservesSmallColimits.{w} G := by
  obtain ⟨V, hV⟩ := TensorColimitsSanity.exists_val_iff.{u} True
  obtain ⟨x, hx⟩ := TensorColimitsSanity.exists_val_iff.{u} False
  refine ⟨V, const V, (TensorColimitsSanity.isTensorFunctor_proj_iff 2 1 (fun _ => V) (const V)).2
    fun c => ⟨fun _ => Or.inr ⟨⟨0, by decide⟩, hV.2 trivial⟩,
      fun _ => (congrArg PropFam.val (const_app_vertex V c)).mpr (hV.2 trivial)⟩, fun h => ?_⟩
  let E : SSet.{u} := ((⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u})
  have hE : Limits.IsInitial E := Subcomplex.isInitialBot
  obtain ⟨c, hc⟩ := (isPresentableRelativeTo_truthValues.{w, u} (le_refl ℵ₀)).1 E
    (fun _ => small_subset (Set.subset_univ _)) (hE.to _)
  obtain ⟨c', ha, -, hc'⟩ := h E (fun _ => small_subset (Set.subset_univ _)) _ c hc
  have hi := (isColimitCocone_iff_isHomInitial_of_isInitial hE _ c').1 hc'
  rw [ha] at hi
  obtain ⟨k⟩ := nonempty_hom_of_trivialFibrations_toUnit (hi x)
  let e := homSpaceEdge (yonedaEquiv k)
  have hval := PropFam.val_mono e.edge
  rw [show (underlying PropFam.proj.{u} : SSet.{u}).δ 1 e.edge = _ from e.src_eq,
    show (underlying PropFam.proj.{u} : SSet.{u}).δ 0 e.edge = _ from e.tgt_eq] at hval
  exact hx.1 (hval ((congrArg PropFam.val (const_app_vertex V (coconeApex c))).mpr (hV.2 trivial)))

/-- Non-example: the truth values with disjunction are ⊗-presentable relative to no cardinal,
though the underlying infinity-category is presentable relative to every infinite one. -/
theorem not_isTensorPresentable_truthValues (κ : Cardinal.{w}) :
    (ℵ₀ ≤ κ → IsPresentableRelativeTo κ (underlying PropFam.proj.{u} : SSet.{u})) ∧
      ¬ IsTensorPresentable κ
        (⟨_, PropFam.proj, inferInstance⟩ : SymmetricMonoidalInfinityCategory.{u}) :=
  ⟨isPresentableRelativeTo_truthValues, fun h => by
    obtain ⟨V, G, hG, hnot⟩ := exists_not_preservesSmallColimits_truthValues.{w, u}
    exact hnot (h.2.2.2 V G hG)⟩

/-- The identity of the nerve of pointed finite sets, whose underlying infinity-category is a
point, is ⊗-presentable relative to every uncountable regular cardinal. -/
theorem isTensorPresentable_id {κ : Cardinal.{w}} (hκ : κ.IsRegular) (h : ℵ₀ < κ) :
    IsTensorPresentable κ (⟨_, 𝟙 _, inferInstance⟩ : SymmetricMonoidalInfinityCategory.{u}) := by
  refine ⟨hκ, h, isPresentableRelativeTo_of_iso PropFam.fibreZeroIso
    ⟨fun _ _ p => (PropFam.exists_isColimitCocone_fibre p).imp fun _ h => h.1,
      fun a b => PropFam.exists_small_homSpace a b, PropFam.exists_generators_fibre hκ.1⟩,
    fun V G _ K _ p c hc => ?_⟩
  obtain rfl : G = 𝟙 _ := PropFam.hom_ext_underlying_id _ _
  exact mapsToColimit_of_isIso _ hc

/-- Example: the point is ⊗-presentable relative to `ℵ₁`. -/
theorem isTensorPresentable_aleph_one_id :
    IsTensorPresentable.{w} ℵ₁ (⟨_, 𝟙 _, inferInstance⟩ : SymmetricMonoidalInfinityCategory.{u}) :=
  isTensorPresentable_id Cardinal.isRegular_aleph_one Cardinal.aleph0_lt_aleph_one

end InfinityCat.TensorPresentableSanity
