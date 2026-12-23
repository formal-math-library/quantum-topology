import Canon.DerivedGeometry.DGCategory
import Canon.InfinityCat.Good
import Canon.InfinityCat.Cofinal.Sanity
import Canon.Lemmas.DerivedGeometry.DG.ModuleFamilySegal
import Canon.Lemmas.FurtherTheory.SheafColimits.Modules
import Canon.Lemmas.InfinityCat.TypeFamiliesColimits
import Canon.Lemmas.InfinityCat.JoinFamiliesColimit
import Canon.Lemmas.InfinityCat.MeetFamiliesColimit
import Canon.Lemmas.InfinityCat.MeetFamiliesFrame
import Canon.Lemmas.InfinityCat.OrdinalDualNat
import Canon.InfinityCat.TensorColimits.Sanity

/-!
# Tests for good symmetric monoidal infinity-categories

The symmetric monoidal infinity-category of truth values, whose tensor product is the
disjunction, is good: every diagram of truth values has a colimit, its disjunction, and a
disjunction with a fixed truth value commutes with the disjunction of a nonempty family.  It is
not compatible with colimits of the empty shape, which is small and not sifted: the condition
of the definition cannot be asked of all small shapes.  A good symmetric monoidal
infinity-category has the colimits of the point shape and its tensor products preserve them,
and the inclusion of the empty simplicial subset of `N(Fin_*)`, which is compatible with
colimits of every nonempty shape, is not good, because it is no symmetric monoidal
infinity-category.  The natural numbers with the maximum as tensor product are a symmetric
monoidal infinity-category that is not good: the nerve of the natural numbers is a small
sifted shape, and the diagram of that shape sending each number to itself has no colimit.
Sets with the disjoint union as tensor product are good, and their underlying
infinity-category, the nerve of the category of sets, is not a poset.  They are not
compatible with the colimits of the discrete shape with two points, which is small, has a
vertex and is not sifted: the disjoint union with a point does not preserve coproducts of two
sets.  The tensor products of a good symmetric monoidal infinity-category preserve the
colimits of every small sifted shape, and this is not a consequence of the rest of the
definition: the filters on the natural numbers, with the infimum of two filters as tensor
product, are a symmetric monoidal infinity-category whose underlying infinity-category has
the colimits of every shape, and they are not good, because the infimum with the filter of
cofinite sets does not preserve the colimit of the increasing sequence of the principal
filters of the initial segments.  In general, when the elements of a complete lattice with the
meet as tensor product are good, the meet with a fixed element commutes with the least upper
bounds of increasing sequences.  The elements of a frame, such as the subsets of a type with
the intersection, are good: a frame is a poset with all colimits and with finite products that
preserve them in each variable, and its tensor products preserve the colimits of every shape,
the empty one included, unlike those of the truth values with the disjunction.  More
generally a symmetric monoidal infinity-category that is compatible with the colimits of every
small shape is good.  The small ordinals followed by the natural numbers in reverse order,
with the minimum as tensor product, are good and lack the colimit of the chain of all small
ordinals, a sifted shape that is not small: only small shapes are asked.  The complexes of
vector spaces over a field of characteristic zero, with the tensor product of complexes, are
good, and so are the modules over a semifree commutative dg algebra.
-/

namespace InfinityCat

namespace GoodSanity

universe u

open CategoryTheory SSet Simplicial

variable {V : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}}

/-- The symmetric monoidal infinity-category of truth values, with the disjunction as tensor
product, is good. -/
theorem isGood_truthValues : IsGood PropFam.proj.{u + 1} :=
  ⟨SymmetricMonoidalSanity.isSymmetricMonoidal_truthValues, fun K _ hK =>
    (TensorColimitsSanity.isCompatibleWithColimitsOfShape_proj_iff K).2
      (CofinalSanity.nonempty_of_isSifted hK)⟩

/-- The good symmetric monoidal infinity-category of truth values is not compatible with
colimits of the empty shape, although the empty simplicial set is small: the disjunction with
a true proposition does not preserve the initial object.  So it is good only because the
empty shape is not sifted. -/
theorem isGood_and_not_isCompatibleWithColimitsOfShape_bot_truthValues :
    IsGood PropFam.proj.{u + 1} ∧
      (∀ m, Small.{u} (((⊥ : (Δ[0] : SSet.{u + 1}).Subcomplex) : SSet.{u + 1}).obj m)) ∧
      ¬ IsCompatibleWithColimitsOfShape ((⊥ : (Δ[0] : SSet.{u + 1}).Subcomplex) : SSet.{u + 1})
        (𝟙 _) PropFam.proj.{u + 1} :=
  ⟨isGood_truthValues, fun _ => inferInstance, fun h =>
    ((TensorColimitsSanity.isCompatibleWithColimitsOfShape_proj_iff _).1 h).elim fun x => x.2⟩

/-- A good symmetric monoidal infinity-category is compatible with colimits of the point
shape, which is small and sifted. -/
theorem isCompatibleWithColimitsOfShape_point (hq : IsGood q) :
    IsCompatibleWithColimitsOfShape (Δ[0] : SSet.{u + 1}) (𝟙 _) q :=
  hq.compatible _ (fun _ => inferInstance) CofinalSanity.isSifted_stdSimplex_zero

/-- The underlying infinity-category of a good symmetric monoidal infinity-category has the
colimits of every small sifted shape. -/
theorem hasColimitsOfShape_of_isGood (hq : IsGood q) (K : SSet.{u + 1})
    (hK : ∀ m, Small.{u} (K.obj m)) (hs : IsSifted K) :
    HasColimitsOfShape K (underlying q : SSet.{u + 1}) :=
  ((isCompatibleWithColimitsOfShape_id_iff K q).1 (hq.compatible K hK hs)).1

/-- In a good symmetric monoidal infinity-category every tensor product in one variable, the
other variables being fixed, preserves the colimits of every small sifted shape. -/
theorem preservesColimitsOfShape_of_isGood (hq : IsGood q) (K : SSet.{u + 1})
    (hK : ∀ m, Small.{u} (K.obj m)) (hs : IsSifted K) (n : ℕ) (i : Fin n)
    (W : {j : Fin n // j ≠ i} → (underlying q : SSet.{u + 1}) _⦋0⦌)
    (G : (underlying q : SSet.{u + 1}) ⟶ underlying q)
    (hG : IsCompatibleWithColimitsOfShape.IsTensorFunctor q (NFin.rho n) (NFin.fold n) i W G) :
    PreservesColimitsOfShape K G :=
  ((isCompatibleWithColimitsOfShape_id_iff K q).1 (hq.compatible K hK hs)).2 n i W G hG

/-- The inclusion of the empty simplicial subset of `N(Fin_*)` is compatible with colimits of
every shape that has a vertex: its underlying simplicial set is empty, so there is no diagram
and no cocone to consider. -/
theorem isCompatibleWithColimitsOfShape_bot (K : SSet.{u}) [Nonempty (K _⦋0⦌)] :
    IsCompatibleWithColimitsOfShape K (𝟙 _) (⊥ : NFin.{u}.Subcomplex).ι := by
  have hempty : IsEmpty ((underlying (⊥ : NFin.{u}.Subcomplex).ι : SSet.{u}) _⦋0⦌) :=
    ⟨fun x => x.1.2⟩
  exact (isCompatibleWithColimitsOfShape_id_iff K _).2
    ⟨fun p => (hempty.false (p.app _ (Classical.arbitrary _))).elim,
      fun _ _ _ _ _ _ x _ => (hempty.false x).elim⟩

/-- The inclusion of the empty simplicial subset of `N(Fin_*)` is not good, because it is not
a symmetric monoidal infinity-category; yet it is compatible with colimits of every small
sifted shape. -/
theorem not_isGood_bot :
    ¬ IsGood (⊥ : NFin.{u + 1}.Subcomplex).ι ∧
      ∀ K : SSet.{u + 1}, (∀ m, Small.{u} (K.obj m)) → IsSifted K →
        IsCompatibleWithColimitsOfShape K (𝟙 _) (⊥ : NFin.{u + 1}.Subcomplex).ι :=
  ⟨fun h => SymmetricMonoidalSanity.not_isSymmetricMonoidal_bot h.isSymmetricMonoidal,
    fun K _ hK => by
      have := CofinalSanity.nonempty_of_isSifted hK
      exact isCompatibleWithColimitsOfShape_bot K⟩

/-- The simplices of the nerve of a countable preorder form countable sets. -/
theorem countable_nerve_obj (P : Type u) [Preorder P] [Countable P] (m : SimplexCategoryᵒᵖ) :
    Countable ((nerve P).obj m) := by
  have hinj : Function.Injective fun σ : ComposableArrows P m.unop.len => σ.obj :=
    fun σ τ h => CategoryTheory.Functor.ext (fun i => congrFun h i)
      fun _ _ _ => Subsingleton.elim _ _
  exact hinj.countable

/-- The natural numbers, with the maximum as tensor product and `0` as unit, are not
compatible with colimits of the shape of the nerve of the natural numbers, which is small and
sifted: the diagram sending each number to itself has no colimit, as no natural number is an
upper bound of all of them. -/
theorem not_isCompatibleWithColimitsOfShape_nerve_nat :
    (∀ m, Small.{u} ((nerve (ULift.{u + 1} ℕ)).obj m)) ∧ IsSifted (nerve (ULift.{u + 1} ℕ)) ∧
      ¬ IsCompatibleWithColimitsOfShape (nerve (ULift.{u + 1} ℕ)) (𝟙 _)
        (JoinFam.proj (ULift.{u + 1} ℕ)) := by
  refine ⟨fun m => ?_, isSifted_nerve_of_semilatticeSup _, fun h => ?_⟩
  · have := countable_nerve_obj (ULift.{u + 1} ℕ) m
    exact Countable.toSmall _
  · exact JoinFam.not_hasColimitsOfShape_nerve (L := ULift.{u + 1} ℕ)
      (fun y => ⟨⟨y.down + 1⟩, fun hle =>
        absurd (show y.down + 1 ≤ y.down from hle) (by omega)⟩)
      ((isCompatibleWithColimitsOfShape_id_iff _ _).1 h).1

/-- The natural numbers, with the maximum as tensor product and `0` as unit, form a symmetric
monoidal infinity-category that is not good: they do not have the colimits of the shape of the
nerve of the natural numbers, which is small and sifted. -/
theorem not_isGood_joinFam_nat :
    IsSymmetricMonoidal (JoinFam.proj (ULift.{u + 1} ℕ)) ∧
      ¬ IsGood (JoinFam.proj (ULift.{u + 1} ℕ)) :=
  ⟨JoinFam.isSymmetricMonoidal_proj _, fun h =>
    not_isCompatibleWithColimitsOfShape_nerve_nat.2.2
      (h.compatible _ not_isCompatibleWithColimitsOfShape_nerve_nat.1
        not_isCompatibleWithColimitsOfShape_nerve_nat.2.1)⟩

/-- The filters on the natural numbers, with the infimum of two filters as tensor product
and the filter whose only member is the set of all natural numbers as unit, form a symmetric
monoidal infinity-category whose underlying infinity-category has the colimits of every shape,
and which is not good: the nerve of the natural numbers is a small sifted shape, and the
infimum with the filter of cofinite sets does not preserve the colimit of the increasing
sequence of the principal filters of the initial segments.  So the existence of the small
sifted colimits does not make a symmetric monoidal infinity-category good: the tensor
products have to preserve them. -/
theorem not_isGood_meetFam_filter :
    IsSymmetricMonoidal (MeetFam.proj (Filter (ULift.{u + 1} ℕ))) ∧
      (∀ K : SSet.{u + 1}, HasColimitsOfShape K
        (underlying (MeetFam.proj (Filter (ULift.{u + 1} ℕ))) : SSet.{u + 1})) ∧
      ¬ IsGood (MeetFam.proj (Filter (ULift.{u + 1} ℕ))) :=
  ⟨MeetFam.isSymmetricMonoidal_proj _, MeetFam.hasColimitsOfShape_underlying, fun h =>
    MeetFam.not_isCompatibleWithColimitsOfShape_nerve_nat_filter
      (h.compatible _ not_isCompatibleWithColimitsOfShape_nerve_nat.1
        not_isCompatibleWithColimitsOfShape_nerve_nat.2.1)⟩

/-- When the elements of a complete lattice `L`, with the meet as tensor product, form a good
symmetric monoidal infinity-category, the meet with a fixed element commutes with the least
upper bound of every increasing sequence: the tensor product preserves the colimit of the
sequence. -/
theorem iSup_inf_eq_of_isGood_meetFam {L : Type (u + 1)} [CompleteLattice L]
    (h : IsGood (MeetFam.proj L)) (v : L) {s : ℕ → L} (hs : Monotone s) :
    (⨆ n, s n) ⊓ v = ⨆ n, s n ⊓ v := by
  by_contra hne
  exact MeetFam.not_isCompatibleWithColimitsOfShape_nerve_nat hs hne
    (h.compatible _ not_isCompatibleWithColimitsOfShape_nerve_nat.1
      not_isCompatibleWithColimitsOfShape_nerve_nat.2.1)

/-- A symmetric monoidal infinity-category that is compatible with the colimits of every small
shape is good: such is a symmetric monoidal infinity-category with all small colimits whose
tensor products preserve them in each variable. -/
theorem isGood_of_forall_isCompatibleWithColimitsOfShape (hq : IsSymmetricMonoidal q)
    (h : ∀ K : SSet.{u + 1}, (∀ m, Small.{u} (K.obj m)) →
      IsCompatibleWithColimitsOfShape K (𝟙 _) q) : IsGood q :=
  ⟨hq, fun K hK _ => h K hK⟩

/-- The elements of a frame `L`, with the meet as tensor product and the greatest element as
unit, form a good symmetric monoidal infinity-category, and they are compatible with the
colimits of every shape, sifted or not: all least upper bounds exist, and every tensor
product in one variable is the meet with a fixed element, which commutes with them.  A frame
is a poset that has all colimits and is Cartesian closed, with its finite products. -/
theorem isGood_meetFam_of_frame (L : Type (u + 1)) [Order.Frame L] :
    IsGood (MeetFam.proj L) ∧
      ∀ K : SSet.{u + 1}, IsCompatibleWithColimitsOfShape K (𝟙 _) (MeetFam.proj L) :=
  ⟨isGood_of_forall_isCompatibleWithColimitsOfShape (MeetFam.isSymmetricMonoidal_proj L)
    fun K _ => MeetFam.isCompatibleWithColimitsOfShape_of_frame K,
    MeetFam.isCompatibleWithColimitsOfShape_of_frame⟩

/-- In a linear order the minimum with a fixed element carries the least upper bound of a
family to the least upper bound of the minima. -/
theorem isLUB_range_inf_right {L : Type*} [LinearOrder L] {ι : Type*} (f : ι → L) (v : L)
    {x : L} (hx : IsLUB (Set.range f) x) : IsLUB (Set.range fun i => f i ⊓ v) (x ⊓ v) := by
  refine ⟨?_, fun y hy => le_of_not_gt fun hlt => ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact inf_le_inf_right v (hx.1 ⟨i, rfl⟩)
  · obtain ⟨i, hi⟩ : ∃ i, y < f i := by
      by_contra! hle
      exact (lt_inf_iff.1 hlt).1.not_ge (hx.2 (by rintro _ ⟨i, rfl⟩; exact hle i))
    exact (lt_inf_iff.2 ⟨hi, (lt_inf_iff.1 hlt).2⟩).not_ge (hy ⟨i, rfl⟩)

/-- The small ordinals followed by the natural numbers in reverse order, with the minimum as
tensor product, are good: they have the colimits of all small shapes, and the minimum with a
fixed element preserves them.  The chain of all small ordinals, a sifted shape that is not
small, has no colimit among them. -/
theorem isGood_meetFam_ordinal :
    IsGood (MeetFam.proj (Ordinal.{u} ⊕ₗ ℕᵒᵈ)) ∧ ∃ K : SSet.{u + 1}, IsSifted K ∧
      ¬ HasColimitsOfShape K
        (underlying (MeetFam.proj (Ordinal.{u} ⊕ₗ ℕᵒᵈ)) : SSet.{u + 1}) := by
  refine ⟨isGood_of_forall_isCompatibleWithColimitsOfShape (MeetFam.isSymmetricMonoidal_proj _)
    fun K hK => (isCompatibleWithColimitsOfShape_id_iff K _).2
      ⟨HasColimitsOfShape.of_iso MeetFam.underlyingIso.symm
        ((InfinityCat.hasColimitsOfShape_nerve_iff K).2 fun d => ?_), fun n i W G hG => ?_⟩,
    nerve Ordinal.{u}, isSifted_nerve_of_semilatticeSup _,
    fun hc => not_hasColimitsOfShape_nerve_ordinal (hc.of_iso MeetFam.underlyingIso)⟩
  · have := hK (Opposite.op ⦋0⦌)
    exact exists_isLUB_range_ordinal fun k : K _⦋0⦌ => nerveEquiv (d.app _ k)
  · rw [MeetFam.eq_of_isTensorFunctor hG]
    exact PreservesColimitsOfShape.iso_comp_iso MeetFam.underlyingIso MeetFam.underlyingIso.symm
      ((preservesColimitsOfShape_nerveMap_iff _ (MeetFam.monotone_inf_right _) K).2
        fun d _ hx => isLUB_range_inf_right (fun k : K _⦋0⦌ => nerveEquiv (d.app _ k)) _ hx)

/-- The subsets of a type, with the intersection as tensor product and the whole type as unit,
form a good symmetric monoidal infinity-category.  Unlike the truth values with the
disjunction, they are compatible with the colimits of the empty shape: the intersection with
a fixed subset preserves the empty subset, the initial object. -/
theorem isGood_meetFam_set (α : Type (u + 1)) :
    IsGood (MeetFam.proj (Set α)) ∧
      IsCompatibleWithColimitsOfShape ((⊥ : (Δ[0] : SSet.{u + 1}).Subcomplex) : SSet.{u + 1})
        (𝟙 _) (MeetFam.proj (Set α)) :=
  ⟨(isGood_meetFam_of_frame (Set α)).1, (isGood_meetFam_of_frame (Set α)).2 _⟩

/-- Sets with the disjoint union as tensor product, the nerve of the category of finite
families of sets over `N(Fin_*)`, are a good symmetric monoidal infinity-category.  Their
underlying infinity-category is the nerve of the category of sets, which is not a poset. -/
theorem isGood_typeFam : IsGood TypeFam.proj :=
  TypeFam.isGood_proj

/-- Sets with the disjoint union are good, and they are not compatible with the colimits of
the discrete simplicial set with two points, the coproducts of two sets, although this shape
is small and has a vertex: it is not sifted, and the disjoint union with a point does not
preserve coproducts of two sets.  So the shapes of the definition cannot be enlarged from the
sifted ones to all small shapes with a vertex. -/
theorem isGood_and_not_isCompatibleWithColimitsOfShape_two_typeFam :
    IsGood TypeFam.proj ∧
      (∀ m, Small.{0}
        (((SimplicialObject.const (Type 1)).obj (ULift.{1} Bool) : SSet.{1}).obj m)) ∧
      ¬ IsSifted ((SimplicialObject.const (Type 1)).obj (ULift.{1} Bool) : SSet.{1}) ∧
      ¬ IsCompatibleWithColimitsOfShape
        ((SimplicialObject.const (Type 1)).obj (ULift.{1} Bool) : SSet.{1}) (𝟙 _)
        TypeFam.proj :=
  have h : (ULift.up true : ULift.{1} Bool) ≠ ULift.up false := by simp
  ⟨isGood_typeFam, fun _ => inferInstanceAs (Small.{0} (ULift.{1} Bool)), not_isSifted_const h,
    TypeFam.not_isCompatibleWithColimitsOfShape_proj_const h⟩

/-- The modules over a semifree commutative dg algebra `R` over a commutative ring that contains
the rational numbers, with the tensor product over `R`, are a good symmetric monoidal
infinity-category: all small colimits exist, and the tensor product preserves them in each
variable. -/
theorem isGood_modProj {k : Type u} [CommRing k] [Algebra ℚ k]
    (R : {R : CommDGAlgCat.{u} k // DerivedGeometry.IsSemifree R}) :
    IsGood (DerivedGeometry.modProj (DerivedGeometry.algebraVertex R)) :=
  isGood_of_forall_isCompatibleWithColimitsOfShape (DerivedGeometry.isSymmetricMonoidal_modProj R)
    (FurtherTheory.SheafColimits.isCompatibleWithColimitsOfShape_modProj R)

/-- The complexes of vector spaces over a field `k` of characteristic zero, with the tensor
product of complexes, are a good symmetric monoidal infinity-category. -/
theorem isGood_vectProj (k : Type u) [Field k] [CharZero k] :
    IsGood (DerivedGeometry.vectProj k) :=
  isGood_modProj (DerivedGeometry.groundSemifree k)

end GoodSanity

end InfinityCat
