import Canon.InfinityCat.PresentablyMonoidal
import Canon.InfinityCat.PresentableCategory.Sanity
import Canon.InfinityCat.TensorPresentable.Sanity
import Canon.InfinityCat.UnitAndTensor.Sanity
import Canon.Lemmas.FurtherTheory.PresentablyMonoidal.MeetTensor
import Mathlib.Order.CompleteBooleanAlgebra

/-!
# Tests for presentably symmetric monoidal infinity-categories

Sets with the cartesian product and rational vector spaces with their tensor product are
presentably symmetric monoidal, and so are the nerve of a frame with meet as tensor product, for
instance the sets of natural numbers with intersection, and the point.

Each part of the notion is needed.  Sets with disjoint union and truth values with disjunction
have a presentable underlying infinity-category and are not presentably symmetric monoidal, the
empty colimit not being preserved.  In a countable distributive lattice that is no frame the meet
preserves finite colimits and not all small ones.  The integers with a top element under the
minimum lack an initial object.  The ordinals of a universe with a top element have all small
colimits and the minimum preserves them in each variable, but no small set generates.

Colimits are preserved in each variable and not jointly: the intersection of sets of natural
numbers, as a functor on pairs, does not preserve coproducts.  It is enough that one tensor product
preserves small colimits when its first variable is fixed.
-/

namespace InfinityCat.PresentablyMonoidalSanity

universe w u

open CategoryTheory Simplicial SSet MonoidalCategory CartesianMonoidalCategory Opposite
open SymmetricMonoidalInfinityCategory TensorPresentableSanity
open scoped Cardinal

/-! ### One tensor product and one variable suffice -/

/-- In a presentably symmetric monoidal infinity-category some tensor product preserves small
colimits in each variable. -/
theorem exists_isTensorProduct_preserving {C : SymmetricMonoidalInfinityCategory.{u}}
    (h : C.IsPresentablySymmetricMonoidal.{w}) :
    ∃ T, C.IsTensorProduct T ∧ PreservesColimitsInEachVariable.{w} T :=
  (exists_isTensorProduct C).imp fun T hT => ⟨hT, h.2 T hT⟩

/-- The notion does not depend on the choice of a tensor product, and by symmetry one variable is
enough: given any tensor product `T`, a symmetric monoidal infinity-category is presentably
symmetric monoidal exactly when its underlying infinity-category is presentable and `T` preserves
small colimits when its first variable is fixed. -/
theorem isPresentablySymmetricMonoidal_iff_of_isTensorProduct
    {C : SymmetricMonoidalInfinityCategory.{u}}
    {T : (underlying C.proj : SSet.{u}) ⊗ (underlying C.proj : SSet.{u}) ⟶
      (underlying C.proj : SSet.{u})} (hT : C.IsTensorProduct T) :
    C.IsPresentablySymmetricMonoidal.{w} ↔
      (∃ _ : Quasicategory (underlying C.proj : SSet.{u}),
        IsPresentable.{w} (underlying C.proj : SSet.{u})) ∧
        ∀ V : (underlying C.proj : SSet.{u}) _⦋0⦌,
          SSet.PreservesSmallColimits.{w} (lift (SSet.const V) (𝟙 _) ≫ T) := by
  refine ⟨fun h => ⟨h.1, (h.2 T hT).2⟩, fun ⟨⟨hq, hP⟩, hV⟩ => ⟨⟨hq, hP⟩, fun T' hT' => ?_⟩⟩
  have hcol : ∀ K : SSet.{u}, (∀ n, Small.{w} (K.obj n)) →
      HasColimitsOfShape K (underlying C.proj : SSet.{u}) :=
    fun K hK => hasColimitsOfShape_of_isCocomplete hP.1 hK
  have h2 : ∀ V, SSet.PreservesSmallColimits.{w} (lift (SSet.const V) (𝟙 _) ≫ T') := fun V =>
    preservesSmallColimits_of_areNaturallyEquivalent hcol (hV V)
      ((FoundationalLemmas.areNaturallyEquivalent_of_isTensorProduct hT hT').comp_left _)
  exact ⟨fun V => preservesSmallColimits_of_areNaturallyEquivalent hcol (h2 V)
    (FoundationalLemmas.TensorPresentable.areNaturallyEquivalent_tensor_const_swap hT' V), h2⟩

/-! ### Examples -/

/-- Example: sets with the cartesian product are presentably symmetric monoidal. -/
theorem isPresentablySymmetricMonoidal_setsProd :
    setsProd.IsPresentablySymmetricMonoidal.{0} :=
  ((isTensorPresentable_iff_isPresentablySymmetricMonoidal _ _).1
    isTensorPresentable_setsProd).2.2.2

open FoundationalLemmas.TensorPresentable in
/-- Example: vector spaces over the rationals are presentably symmetric monoidal with a tensor
product that carries a space to its tensor product over the rationals with `W`, if the first
variable is `W`. -/
theorem isPresentablySymmetricMonoidal_vectTensor :
    RatVect.vectTensor.IsPresentablySymmetricMonoidal.{0} ∧
      ∃ T, RatVect.vectTensor.IsTensorProduct T ∧ ∀ W : RatVect.Vect,
        lift (SSet.const (RatVect.underlyingIso.hom.app _ (nerveEquiv.symm W))) (𝟙 _) ≫ T =
          RatVect.underlyingIso.inv ≫ nerveMap (RatVect.tensorWith W) ≫ RatVect.underlyingIso.hom :=
  ⟨((TensorPresentableSanity.isTensorPresentable_iff_isPresentablySymmetricMonoidal _ _).1
    isTensorPresentable_vectTensor.1).2.2.2, isTensorPresentable_vectTensor.2⟩

/-- The point is presentably symmetric monoidal. -/
theorem isPresentablySymmetricMonoidal_id :
    (of (𝟙 NFin.{u})).IsPresentablySymmetricMonoidal.{w} := by
  obtain ⟨hq, -⟩ := isPresentable_underlying_and_exists_preserving
    (isTensorPresentable_aleph_one_id.{w, u})
  refine ⟨⟨_, hq⟩, fun T _ => ⟨fun y => ?_, fun x => ?_⟩⟩ <;>
    · intro K _ p c hc
      rw [PropFam.hom_ext_underlying_id (_ ≫ T) (𝟙 _)]
      exact mapsToColimit_of_isIso _ hc

/-- In a meet-semilattice with a greatest element every tensor product takes the meet. -/
theorem val_app_of_isTensorProduct {L : Type u} [SemilatticeInf L] [OrderTop L]
    {T : (underlying (MeetFam.proj L) : SSet.{u}) ⊗ (underlying (MeetFam.proj L) : SSet.{u}) ⟶
      (underlying (MeetFam.proj L) : SSet.{u})}
    (hT : (of (MeetFam.proj L)).IsTensorProduct T)
    (x y : (underlying (MeetFam.proj L) : SSet.{u}) _⦋0⦌) :
    MeetFam.val (T.app _ (x, y)) = MeetFam.val x ⊓ MeetFam.val y :=
  FurtherTheory.PresentablyMonoidal.val_app_of_isTensorProduct hT x y

/-- A frame with meet as tensor product, small relative to the next universe, is presentably
symmetric monoidal. -/
theorem isPresentablySymmetricMonoidal_frame {L : Type u} [Order.Frame L] :
    (of (MeetFam.proj L)).IsPresentablySymmetricMonoidal.{u + 1} := by
  have : (nerve L).Quasicategory := inferInstance
  have := (MeetFam.isSymmetricMonoidal_proj (L := L)).isCoCartesianFibration.1
  have hq : Quasicategory (underlying (MeetFam.proj L) : SSet.{u}) := inferInstance
  obtain ⟨κ, hκ, hP⟩ := (exists_isPresentableRelativeTo_iff (nerve L)).2
    (PresentableCategorySanity.isPresentable_succ_nerve_of_completeLattice L)
  have hL : ∀ (a : L) (S : Set L) (x : L), IsLUB S x → IsLUB ((a ⊓ ·) '' S) (a ⊓ x) :=
    fun a S x h => by
      rw [h.unique (isLUB_sSup S), inf_sSup_eq, ← sSup_image]
      exact isLUB_sSup _
  exact ⟨⟨hq, (exists_isPresentableRelativeTo_iff _).1 ⟨κ, hκ,
      isPresentableRelativeTo_of_iso MeetFam.underlyingIso.symm hP⟩⟩,
    fun T hT => ⟨FurtherTheory.PresentablyMonoidal.preservesSmallColimits_right hT hL,
      FurtherTheory.PresentablyMonoidal.preservesSmallColimits_left hT hL⟩⟩

/-- Sets of natural numbers with intersection are presentably symmetric monoidal. -/
theorem isPresentablySymmetricMonoidal_set_nat :
    (of (MeetFam.proj (Set ℕ))).IsPresentablySymmetricMonoidal.{1} :=
  isPresentablySymmetricMonoidal_frame

/-- Colimits need not be preserved jointly: sets of natural numbers with intersection are
presentably symmetric monoidal, and no tensor product preserves small colimits as a functor on
pairs of sets. -/
theorem not_preservesSmallColimits_set_nat :
    (of (MeetFam.proj (Set ℕ))).IsPresentablySymmetricMonoidal.{1} ∧
      ∀ T, (of (MeetFam.proj (Set ℕ))).IsTensorProduct T → ¬ SSet.PreservesSmallColimits.{1} T :=
  ⟨isPresentablySymmetricMonoidal_frame, fun _ hT =>
    FurtherTheory.PresentablyMonoidal.not_preservesSmallColimits_of_isTensorProduct hT
      (a := Set.univ) (b := ∅) ⟨fun _ _ => le_top, fun _ h => h (Or.inl rfl)⟩
      (by simpa using Set.empty_ne_univ)⟩

/-! ### Non-examples -/

/-- Presentability relative to an uncountable regular cardinal gives presentability. -/
theorem exists_isPresentable_of_isPresentableRelativeTo {C : SymmetricMonoidalInfinityCategory.{u}}
    {κ : Cardinal.{w}} (hκ : κ.IsRegular)
    (h : IsPresentableRelativeTo κ (underlying C.proj : SSet.{u})) :
    ∃ _ : Quasicategory (underlying C.proj : SSet.{u}),
      IsPresentable.{w} (underlying C.proj : SSet.{u}) :=
  ⟨FoundationalLemmas.quasicategory_underlying C,
    @Iff.mp _ _ (@exists_isPresentableRelativeTo_iff _ (FoundationalLemmas.quasicategory_underlying C))
      ⟨κ, hκ, h⟩⟩

/-- Non-example: sets with disjoint union have a presentable underlying infinity-category, the
same as sets with the cartesian product, and are not presentably symmetric monoidal. -/
theorem not_isPresentablySymmetricMonoidal_setsSum :
    (∃ _ : Quasicategory (underlying setsSum.proj : SSet.{1}),
      IsPresentable.{0} (underlying setsSum.proj : SSet.{1})) ∧
        ¬ setsSum.IsPresentablySymmetricMonoidal.{0} :=
  ⟨exists_isPresentable_of_isPresentableRelativeTo Cardinal.isRegular_aleph_one
    isPresentableRelativeTo_setsSum, fun h => not_isTensorPresentable_setsSum.2 ℵ₁
      ((isTensorPresentable_iff_isPresentablySymmetricMonoidal _ _).2
        ⟨Cardinal.isRegular_aleph_one, Cardinal.aleph0_lt_aleph_one,
          isPresentableRelativeTo_setsSum, h⟩)⟩

/-- The truth values with disjunction have presentable underlying infinity-category and are not
presentably symmetric monoidal. -/
theorem not_isPresentablySymmetricMonoidal_truthValues :
    ¬ (of PropFam.proj.{u}).IsPresentablySymmetricMonoidal.{w} := fun h =>
  (not_isTensorPresentable_truthValues ℵ₁).2
    ((isTensorPresentable_iff_isPresentablySymmetricMonoidal _ _).2
      ⟨Cardinal.isRegular_aleph_one, Cardinal.aleph0_lt_aleph_one,
        isPresentableRelativeTo_truthValues Cardinal.aleph0_lt_aleph_one.le, h⟩)

open FoundationalLemmas.TensorPresentable in
/-- Non-example: preservation of finite colimits is not enough.  A countable distributive lattice
that is no frame, with the meet, has a presentable underlying infinity-category and is not
presentably symmetric monoidal. -/
theorem not_isPresentablySymmetricMonoidal_countableLattice :
    (∃ _ : Quasicategory (underlying (MeetFam.proj CountableLattice) : SSet.{0}),
      IsPresentable.{0} (underlying (MeetFam.proj CountableLattice) : SSet.{0})) ∧
        ¬ (of (MeetFam.proj CountableLattice)).IsPresentablySymmetricMonoidal.{0} :=
  ⟨exists_isPresentable_of_isPresentableRelativeTo (C := of (MeetFam.proj CountableLattice))
    Cardinal.isRegular_aleph_one TensorPresentableSanity.not_isTensorPresentable_countableLattice.1,
    fun h => TensorPresentableSanity.not_isTensorPresentable_countableLattice.2 ℵ₁
      ((TensorPresentableSanity.isTensorPresentable_iff_isPresentablySymmetricMonoidal _ _).2
        ⟨Cardinal.isRegular_aleph_one, Cardinal.aleph0_lt_aleph_one,
          TensorPresentableSanity.not_isTensorPresentable_countableLattice.1, h⟩)⟩

/-- The integers with a top element under the minimum are not presentably symmetric monoidal:
the empty diagram has no colimit. -/
theorem not_isPresentablySymmetricMonoidal_withTop_int :
    ¬ (of (MeetFam.proj (WithTop ℤ))).IsPresentablySymmetricMonoidal.{w} := by
  rintro ⟨⟨hq, hc, -⟩, -⟩
  let e := MeetFam.underlyingIso (L := WithTop ℤ)
  let p := NerveColimit.setDiagram (∅ : Set (WithTop ℤ))
  obtain ⟨c, hcol⟩ := hc _ (fun _ => inferInstance) (p ≫ e.inv)
  obtain ⟨c', -, -, hc'⟩ := mapsToColimit_of_isIso e.hom hcol
  have h := ((isColimitCocone_nerve_iff_isLUB _ c').1 hc').2
  have hb : ∀ b, nerveEquiv (coconeApex c') ≤ b := fun b => h (by
    rintro _ ⟨k, -⟩
    exact (show (∅ : Set (WithTop ℤ)) from k).2.elim)
  revert hb
  generalize nerveEquiv (coconeApex c') = x
  intro hb
  induction x with
  | top => exact WithTop.coe_ne_top (top_le_iff.1 (hb (0 : ℤ)))
  | coe m => exact absurd (WithTop.coe_le_coe.1 (hb (m - 1 : ℤ))) (by omega)

/-- Non-example: small colimits, and a tensor product preserving them in each variable, are not
enough.  The ordinals of the first universe with a top element under the minimum have both, and no
small set generates them, so they are not presentably symmetric monoidal. -/
theorem not_isPresentablySymmetricMonoidal_withTop_ordinal :
    SSet.IsCocomplete.{0} (underlying (MeetFam.proj (WithTop Ordinal.{0})) : SSet.{1}) ∧
      (∀ T, (of (MeetFam.proj (WithTop Ordinal.{0}))).IsTensorProduct T →
        PreservesColimitsInEachVariable.{0} T) ∧
      ¬ (of (MeetFam.proj (WithTop Ordinal.{0}))).IsPresentablySymmetricMonoidal.{0} := by
  have hL := FurtherTheory.PresentablyMonoidal.isLUB_image_inf_of_linearOrder
    (L := WithTop Ordinal.{0})
  refine ⟨exists_isColimitCocone_of_iso MeetFam.underlyingIso.symm
      ((SSet.FoundationsSanity.isCocomplete_nerve_iff _).2 fun S _ => ⟨sSup S, isLUB_sSup S⟩),
    fun T hT => ⟨FurtherTheory.PresentablyMonoidal.preservesSmallColimits_right hT hL,
      FurtherTheory.PresentablyMonoidal.preservesSmallColimits_left hT hL⟩, fun h => ?_⟩
  obtain ⟨hq, hP⟩ := h.1
  obtain ⟨κ, hκ, hP⟩ := (exists_isPresentableRelativeTo_iff _).2 hP
  obtain ⟨-, μ, S, -, hS, -, hgen⟩ := (PresentableCategorySanity.isPresentable_nerve_iff _).1
    ((exists_isPresentableRelativeTo_iff _).1
      ⟨κ, hκ, isPresentableRelativeTo_of_iso MeetFam.underlyingIso hP⟩)
  let S' : Set Ordinal.{0} := {a | (a : WithTop Ordinal.{0}) ∈ S}
  have : Small.{0} S' := small_of_injective (β := S) (f := fun a => ⟨a.1, a.2⟩)
    fun a b hab => Subtype.ext (WithTop.coe_injective (congrArg Subtype.val hab))
  obtain ⟨T, hT, -, hl⟩ := hgen (Order.succ (sSup S') : Ordinal.{0})
  refine (Order.lt_succ (sSup S')).not_ge (WithTop.coe_le_coe.1 (hl.2 fun t ht => ?_))
  obtain ⟨a, rfl⟩ := WithTop.ne_top_iff_exists.1
    ((hl.1 ht).trans_lt (WithTop.coe_lt_top _)).ne
  exact WithTop.coe_le_coe.2 (le_csSup Ordinal.bddAbove_of_small (hT ht))

end InfinityCat.PresentablyMonoidalSanity
