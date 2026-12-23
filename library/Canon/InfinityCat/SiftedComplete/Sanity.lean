import Canon.InfinityCat.SiftedComplete
import Canon.Lemmas.FoundationalLemmas.GoodTypes.FilteredNotSifted
import Canon.Lemmas.FoundationalLemmas.SiftedComplete.Binary
import Canon.Lemmas.FoundationalLemmas.SiftedComplete.FiniteLattice
import Canon.Lemmas.FoundationalLemmas.SiftedComplete.ShapeSize
import Canon.Lemmas.FoundationalLemmas.SiftedComplete.SmallPreservation
import Mathlib.AlgebraicTopology.SimplicialSet.PiZero
import Canon.InfinityCat.Good.Sanity

/-!
# Tests for sifted-complete symmetric monoidal infinity-categories

The tests of `Canon.InfinityCat.Good.Sanity` are carried through the definition, and the two
clauses of the notion are stated apart: the small sifted colimits exist, and the tensor
products preserve them.
-/

namespace InfinityCat

namespace SiftedCompleteSanity

universe u

open CategoryTheory SSet Simplicial GoodSanity

variable {V : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}}

/-- Sifted-complete is the condition called good. -/
theorem isSiftedComplete_iff_isGood : IsSiftedComplete q ↔ IsGood q :=
  Iff.rfl

/-- The two clauses of the notion: a symmetric monoidal infinity-category is sifted-complete
exactly when its underlying infinity-category has the colimits of every small sifted shape
and every tensor product in one variable, the other variables being fixed, preserves them. -/
theorem isSiftedComplete_iff :
    IsSiftedComplete q ↔ IsSymmetricMonoidal q ∧
      (∀ K : SSet.{u + 1}, (∀ m, Small.{u} (K.obj m)) → IsSifted K →
        HasColimitsOfShape K (underlying q : SSet.{u + 1})) ∧
      ∀ K : SSet.{u + 1}, (∀ m, Small.{u} (K.obj m)) → IsSifted K →
        ∀ (n : ℕ) (i : Fin n) (W : {j : Fin n // j ≠ i} → (underlying q : SSet.{u + 1}) _⦋0⦌)
          (G : (underlying q : SSet.{u + 1}) ⟶ underlying q),
          IsCompatibleWithColimitsOfShape.IsTensorFunctor q (NFin.rho n) (NFin.fold n) i W G →
            PreservesColimitsOfShape K G := by
  constructor
  · intro h
    exact ⟨h.isSymmetricMonoidal,
      fun K hK hs => ((isCompatibleWithColimitsOfShape_id_iff K q).1 (h.compatible K hK hs)).1,
      fun K hK hs => ((isCompatibleWithColimitsOfShape_id_iff K q).1 (h.compatible K hK hs)).2⟩
  · rintro ⟨h₁, h₂, h₃⟩
    exact ⟨h₁, fun K hK hs => (isCompatibleWithColimitsOfShape_id_iff K q).2
      ⟨h₂ K hK hs, h₃ K hK hs⟩⟩

/-- A sifted-complete symmetric monoidal infinity-category has the colimits of the point
shape, which is small and sifted, and its tensor products preserve them. -/
theorem isCompatibleWithColimitsOfShape_point (hq : IsSiftedComplete q) :
    IsCompatibleWithColimitsOfShape (Δ[0] : SSet.{u + 1}) (𝟙 _) q :=
  GoodSanity.isCompatibleWithColimitsOfShape_point hq

/-- The truth values, with the disjunction as tensor product, are sifted-complete, and they
are not compatible with colimits of the empty shape, although the empty simplicial set is
small: the disjunction with a true proposition does not preserve the initial object.  So the
shapes of the notion cannot be enlarged from the sifted ones to all small shapes. -/
theorem isSiftedComplete_and_not_isCompatibleWithColimitsOfShape_bot_truthValues :
    IsSiftedComplete PropFam.proj.{u + 1} ∧
      (∀ m, Small.{u} (((⊥ : (Δ[0] : SSet.{u + 1}).Subcomplex) : SSet.{u + 1}).obj m)) ∧
      ¬ IsCompatibleWithColimitsOfShape ((⊥ : (Δ[0] : SSet.{u + 1}).Subcomplex) : SSet.{u + 1})
        (𝟙 _) PropFam.proj.{u + 1} :=
  isGood_and_not_isCompatibleWithColimitsOfShape_bot_truthValues

/-- The inclusion of the empty simplicial subset of `N(Fin_*)` is not sifted-complete, because
it is not a symmetric monoidal infinity-category; yet it is compatible with colimits of every
small sifted shape. -/
theorem not_isSiftedComplete_bot :
    ¬ IsSiftedComplete (⊥ : NFin.{u + 1}.Subcomplex).ι ∧
      ∀ K : SSet.{u + 1}, (∀ m, Small.{u} (K.obj m)) → IsSifted K →
        IsCompatibleWithColimitsOfShape K (𝟙 _) (⊥ : NFin.{u + 1}.Subcomplex).ι :=
  not_isGood_bot

/-- The natural numbers, with the maximum as tensor product and `0` as unit, form a symmetric
monoidal infinity-category that is not sifted-complete: the increasing sequence of all
natural numbers, a diagram of small sifted shape, has no colimit. -/
theorem not_isSiftedComplete_joinFam_nat :
    IsSymmetricMonoidal (JoinFam.proj (ULift.{u + 1} ℕ)) ∧
      ¬ IsSiftedComplete (JoinFam.proj (ULift.{u + 1} ℕ)) :=
  not_isGood_joinFam_nat

/-- The filters on the natural numbers, with the infimum of two filters as tensor product,
form a symmetric monoidal infinity-category whose underlying infinity-category has the
colimits of every shape, and which is not sifted-complete: the infimum with the filter of
cofinite sets does not preserve the colimit of the increasing sequence of the principal
filters of the initial segments.  So the second clause of the notion, that the tensor product
preserves the small sifted colimits, does not follow from the first. -/
theorem not_isSiftedComplete_meetFam_filter :
    IsSymmetricMonoidal (MeetFam.proj (Filter (ULift.{u + 1} ℕ))) ∧
      (∀ K : SSet.{u + 1}, HasColimitsOfShape K
        (underlying (MeetFam.proj (Filter (ULift.{u + 1} ℕ))) : SSet.{u + 1})) ∧
      ¬ IsSiftedComplete (MeetFam.proj (Filter (ULift.{u + 1} ℕ))) :=
  not_isGood_meetFam_filter

/-- When the elements of a complete lattice `L`, with the meet as tensor product, are
sifted-complete, the meet with a fixed element commutes with the least upper bound of every
increasing sequence. -/
theorem iSup_inf_eq_of_isSiftedComplete_meetFam {L : Type (u + 1)} [CompleteLattice L]
    (h : IsSiftedComplete (MeetFam.proj L)) (v : L) {s : ℕ → L} (hs : Monotone s) :
    (⨆ n, s n) ⊓ v = ⨆ n, s n ⊓ v :=
  iSup_inf_eq_of_isGood_meetFam h v hs

/-- When the elements of a complete lattice `L`, with the meet as tensor product, are
sifted-complete, the meet of two variables preserves the least upper bounds of increasing
sequences of pairs: preservation in each variable gives joint preservation on this sifted
shape. -/
theorem iSup_inf_iSup_eq_of_isSiftedComplete_meetFam {L : Type (u + 1)} [CompleteLattice L]
    (h : IsSiftedComplete (MeetFam.proj L)) {s t : ℕ → L} (hs : Monotone s) (ht : Monotone t) :
    (⨆ n, s n) ⊓ (⨆ n, t n) = ⨆ n, s n ⊓ t n := by
  refine le_antisymm ?_ (iSup_le fun n ↦ inf_le_inf (le_iSup s n) (le_iSup t n))
  rw [iSup_inf_eq_of_isSiftedComplete_meetFam h _ hs]
  refine iSup_le fun m ↦ ?_
  rw [inf_comm, iSup_inf_eq_of_isSiftedComplete_meetFam h _ ht]
  exact iSup_le fun k ↦ le_iSup_of_le (max m k)
    (le_inf (inf_le_right.trans (hs (le_max_left m k)))
      (inf_le_left.trans (ht (le_max_right m k))))

/-- The elements of a frame, with the meet as tensor product and the greatest element as
unit, are sifted-complete: all least upper bounds exist, and the meet with a fixed element
commutes with them. -/
theorem isSiftedComplete_meetFam_of_frame (L : Type (u + 1)) [Order.Frame L] :
    IsSiftedComplete (MeetFam.proj L) :=
  (isGood_meetFam_of_frame L).1

/-- The small ordinals followed by the natural numbers in reverse order, with the minimum as
tensor product, are sifted-complete and lack the colimit of the chain of all small ordinals, a
sifted shape that is not small: only small shapes are asked. -/
theorem isSiftedComplete_meetFam_ordinal :
    IsSiftedComplete (MeetFam.proj (Ordinal.{u} ⊕ₗ ℕᵒᵈ)) ∧ ∃ K : SSet.{u + 1}, IsSifted K ∧
      ¬ HasColimitsOfShape K
        (underlying (MeetFam.proj (Ordinal.{u} ⊕ₗ ℕᵒᵈ)) : SSet.{u + 1}) :=
  isGood_meetFam_ordinal

/-- Sets with the disjoint union as tensor product are sifted-complete, and they are not
compatible with the colimits of the discrete simplicial set with two points, the coproducts
of two sets, although this shape is small: it is not sifted, and the disjoint union with a
point does not preserve coproducts of two sets. -/
theorem isSiftedComplete_and_not_isCompatibleWithColimitsOfShape_two_typeFam :
    IsSiftedComplete TypeFam.proj ∧
      (∀ m, Small.{0}
        (((SimplicialObject.const (Type 1)).obj (ULift.{1} Bool) : SSet.{1}).obj m)) ∧
      ¬ IsSifted ((SimplicialObject.const (Type 1)).obj (ULift.{1} Bool) : SSet.{1}) ∧
      ¬ IsCompatibleWithColimitsOfShape
        ((SimplicialObject.const (Type 1)).obj (ULift.{1} Bool) : SSet.{1}) (𝟙 _)
        TypeFam.proj :=
  isGood_and_not_isCompatibleWithColimitsOfShape_two_typeFam

/-- The notion in the source's own form: a symmetric monoidal infinity-category is sifted-complete
exactly when it has the colimits of the small sifted shapes and its tensor product, as a functor
of two variables on the product, preserves them jointly. -/
theorem isSiftedComplete_iff_forall_isTensorProduct
    (C : SymmetricMonoidalInfinityCategory.{u + 1}) :
    IsSiftedComplete C.proj ↔ ∀ K : SSet.{u + 1}, (∀ m, Small.{u} (K.obj m)) → IsSifted K →
      HasColimitsOfShape K (underlying C.proj : SSet.{u + 1}) ∧
        ∀ T, C.IsTensorProduct T → PreservesColimitsOfShape K T :=
  FoundationalLemmas.isSiftedComplete_iff_forall_isTensorProduct C

/-- The partitions of three points, with the meet as tensor product, are sifted-complete, and the
meet does not preserve pushouts: the shape of a span is small and connected, and is not sifted.
So the shapes of the notion cannot be enlarged to the connected ones. -/
theorem isSiftedComplete_and_not_isCompatibleWithColimitsOfShape_span :
    IsSiftedComplete (MeetFam.proj (Setoid (ULift.{u + 1} (Fin 3)))) ∧
      (∀ m, Small.{u}
        ((nerve (WithBot (PUnit.{u + 2} ⊕ PUnit.{u + 2})) : SSet.{u + 1}).obj m)) ∧
      SSet.IsConnected (nerve (WithBot (PUnit.{u + 2} ⊕ PUnit.{u + 2})) : SSet.{u + 1}) ∧
      ¬ IsSifted (nerve (WithBot (PUnit.{u + 2} ⊕ PUnit.{u + 2})) : SSet.{u + 1}) ∧
      ¬ IsCompatibleWithColimitsOfShape
        (nerve (WithBot (PUnit.{u + 2} ⊕ PUnit.{u + 2})) : SSet.{u + 1}) (𝟙 _)
        (MeetFam.proj (Setoid (ULift.{u + 1} (Fin 3)))) := by
  obtain ⟨h₁, h₂⟩ := FoundationalLemmas.SiftedComplete.exists_isSiftedComplete_not_compatible_span
  obtain ⟨hs, hn⟩ := FoundationalLemmas.SiftedComplete.small_and_not_isSifted_span
  refine ⟨h₁, hs, (isConnected_iff _).2 ⟨⟨fun x y ↦ ?_⟩, ⟨nerveEquiv.symm ⊥⟩⟩, hn, h₂⟩
  have key (x : π₀ (nerve (WithBot (PUnit.{u + 2} ⊕ PUnit.{u + 2})) : SSet.{u + 1})) :
      x = π₀.mk (nerveEquiv.symm ⊥) := by
    induction x with
    | mk v =>
      obtain ⟨a, rfl⟩ := nerveEquiv.symm.surjective v
      exact (π₀.sound (nerve.edgeMk (homOfLE bot_le))).symm
  rw [key x, key y]

/-- Types with an involution without fixed point, with the disjoint union as tensor product, are
a symmetric monoidal infinity-category compatible with the colimits of every small filtered
category, and are not sifted-complete: they lack the colimit of a small sifted shape. So the
sifted shapes cannot be replaced by the filtered ones. -/
theorem filtered_and_not_isSiftedComplete_invol :
    IsSymmetricMonoidal FoundationalLemmas.GoodTypes.InvolFam.proj ∧
      (∀ (J : Type 1) [Category.{0} J] [Small.{0} J] [IsFiltered J],
        IsCompatibleWithColimitsOfShape (nerve J) (𝟙 _)
          FoundationalLemmas.GoodTypes.InvolFam.proj) ∧
      ¬ IsSiftedComplete FoundationalLemmas.GoodTypes.InvolFam.proj :=
  ⟨FoundationalLemmas.GoodTypes.InvolFam.isSymmetricMonoidal_proj,
    fun J _ _ _ => FoundationalLemmas.GoodTypes.isCompatible_invol_of_isFiltered J,
    fun h => FoundationalLemmas.GoodTypes.not_hasColimitsOfShape_underlying_invol
      ((isSiftedComplete_iff.1 h).2.1 _ FoundationalLemmas.GoodTypes.small_nerve_involShape
        FoundationalLemmas.GoodTypes.isSifted_nerve_involShape)⟩

/-- The natural numbers in reverse order, with the minimum as tensor product, are sifted-complete
and have no colimit of the empty shape, which is small: sifted-completeness does not ask for all
small colimits. -/
theorem isSiftedComplete_and_not_hasColimitsOfShape_bot_natDual :
    IsSiftedComplete (MeetFam.proj (ULift.{u + 1} ℕ)ᵒᵈ) ∧
      (∀ m, Small.{u} (((⊥ : (Δ[0] : SSet.{u + 1}).Subcomplex) : SSet.{u + 1}).obj m)) ∧
      ¬ HasColimitsOfShape ((⊥ : (Δ[0] : SSet.{u + 1}).Subcomplex) : SSet.{u + 1})
        (underlying (MeetFam.proj (ULift.{u + 1} ℕ)ᵒᵈ) : SSet.{u + 1}) :=
  FoundationalLemmas.SiftedComplete.isSiftedComplete_and_not_hasColimitsOfShape_bot_natDual

/-- The small ordinals below a greatest element, with one element meeting each of them in the
least element, are sifted-complete for the meet, and a sifted colimit that is not small is not
preserved by the meet with that element: only small shapes are asked to be preserved. -/
theorem exists_isSiftedComplete_not_preservesColimitsOfShape :
    IsSiftedComplete (MeetFam.proj FoundationalLemmas.SiftedComplete.OrdinalsWithPoint.{u}) ∧
      ∃ K : SSet.{u + 1}, IsSifted K ∧
        ∃ (i : Fin 2)
          (W : {j : Fin 2 // j ≠ i} →
            (underlying (MeetFam.proj FoundationalLemmas.SiftedComplete.OrdinalsWithPoint.{u}) :
              SSet.{u + 1}) _⦋0⦌)
          (G : (underlying (MeetFam.proj FoundationalLemmas.SiftedComplete.OrdinalsWithPoint.{u}) :
              SSet.{u + 1}) ⟶
            underlying (MeetFam.proj FoundationalLemmas.SiftedComplete.OrdinalsWithPoint.{u})),
          IsCompatibleWithColimitsOfShape.IsTensorFunctor
              (MeetFam.proj FoundationalLemmas.SiftedComplete.OrdinalsWithPoint.{u})
              (NFin.rho 2) (NFin.fold 2) i W G ∧
            ¬ PreservesColimitsOfShape K G :=
  FoundationalLemmas.SiftedComplete.exists_isSiftedComplete_not_preservesColimitsOfShape

/-- The ordinals of the lowest universe, followed by the natural numbers in reverse order, with
the minimum as tensor product, are compatible with the colimits of every shape that is small in
the lowest universe, the countable shapes included, and are not sifted-complete in the next
universe: no smaller bound on the shapes gives the notion. -/
theorem not_isSiftedComplete_and_compatible_small_zero :
    IsSymmetricMonoidal (MeetFam.proj (ULift.{2} Ordinal.{0} ⊕ₗ ℕᵒᵈ)) ∧
      (∀ K : SSet.{2}, (∀ m, Small.{0} (K.obj m)) →
        IsCompatibleWithColimitsOfShape K (𝟙 _)
          (MeetFam.proj (ULift.{2} Ordinal.{0} ⊕ₗ ℕᵒᵈ))) ∧
      ¬ IsSiftedComplete (MeetFam.proj (ULift.{2} Ordinal.{0} ⊕ₗ ℕᵒᵈ)) :=
  FoundationalLemmas.SiftedComplete.not_isSiftedComplete_and_compatible_small_zero

/-- In a sifted-complete symmetric monoidal infinity-category every diagram indexed by a small
directed set with suprema of pairs has a colimit, which every tensor product with the other
factors fixed preserves: such shapes, sequences among them, are sifted. -/
theorem compatible_nerve_of_semilatticeSup (hq : IsSiftedComplete q) (P : Type (u + 1))
    [SemilatticeSup P] [Nonempty P] [Small.{u} P] :
    IsCompatibleWithColimitsOfShape (nerve P) (𝟙 _) q :=
  hq.compatible _ (fun m => SSet.small_nerve_obj _ m) (isSifted_nerve_of_semilatticeSup _)

end SiftedCompleteSanity

end InfinityCat
