import Canon.InfinityCat.AccessibleTStructure
import Canon.InfinityCat.FullSubcomplex.Sanity
import Canon.InfinityCat.PresentableCategory.Sanity
import Canon.InfinityCat.TStructure.Sanity
import Canon.Lemmas.InfinityCat.DerivedCategory.SingleDegree
import Canon.Lemmas.InfinityCat.LocalObjects.CompactEnds
import Canon.Lemmas.InfinityCat.RightAdjointAccessible.Presentable
import Canon.Lemmas.InfinityCat.Transport.TrivialFibrationPresentable
import Canon.Lemmas.FurtherTheorems.PerfectStacks.SmallTensor.EvenComplexes
import Canon.Lemmas.FurtherNotions.StableExample.Accessible

/-!
# Tests for accessible t-structures

* A t-structure on a presentable category is accessible exactly when a small set of objects
  generates its connective part under small colimits.
* The t-structure that homology gives the derived category of a ring is accessible.
* For the two trivial t-structures of a stable category, accessible means that the category is
  presentable.  The complexes of vector spaces with homology of finite even dimension are not.
-/

namespace InfinityCat

namespace AccessibleTStructureSanity

open CategoryTheory SSet Simplicial Opposite Limits FurtherTheorems.PerfectStacks
  FurtherNotions.StableExample
open scoped Cardinal

universe w u

/-- **Generators.**  A t-structure on a presentable category is accessible exactly when its
connective part is the smallest class of objects that contains some small set and is closed under
small colimits. -/
theorem isAccessibleTStructure_iff_exists_isLeast {C : SSet.{u}} [Quasicategory C]
    (hC : IsPresentable.{w} C) {P Q : Set (C _⦋0⦌)} (h : IsTStructure C P Q) :
    IsAccessibleTStructure.{w} C P Q ↔ ∃ S : Set (C _⦋0⦌), Small.{w} S ∧
      IsLeast {T | S ⊆ T ∧ IsClosedUnderSmallColimits.{w} C T} P := by
  have hP := isClosedUnderSmallColimits_connective.{w} h
  constructor
  · rintro ⟨-, -, _, -, -, κ, S, -, hS, -, hgen⟩
    refine ⟨(fullSubcomplex C P).ι.app _ '' S, inferInstance, ⟨?_, hP⟩, fun T ⟨hST, hT⟩ x hx => ?_⟩
    · rintro _ ⟨s, -, rfl⟩
      exact (vertex_mem_fullSubcomplex_iff _).1 s.2
    · obtain ⟨K, hK, p, c, -, hp, hc, hcx⟩ := hgen ⟨x, (vertex_mem_fullSubcomplex_iff _).2 hx⟩
      have := hT K hK _ _ (fun k => hST ⟨_, hp k, rfl⟩)
        ((mapsToColimit_iff _ c).1 (hP.preservesSmallColimits_ι hC.1 K hK p c hc))
      rw [coconeApex_coconeSpaceMap, hcx] at this
      exact this
  · rintro ⟨S, hS, ⟨hSP, -⟩, hleast⟩
    have hmem (x : S) : x.1 ∈ (fullSubcomplex C P).obj (op ⦋0⦌) :=
      (vertex_mem_fullSubcomplex_iff _).2 (hSP x.2)
    obtain ⟨κ, hκ, -, hS'⟩ := exists_cardinal_isCardinalCompact hC.sset (fun x : S => x.1) ℵ₀
    let t : S → (fullSubcomplex C P : SSet.{u}) _⦋0⦌ := fun x => ⟨x.1, hmem x⟩
    refine ⟨⟨inferInstance, hC⟩, h, quasicategory_fullSubcomplex P,
      isPresentable_of_detectsInvertible
        (fun K hK p => (hP.exists_isColimitCocone hC.1 K hK p).imp fun _ h => h.1)
        (exists_small_homSpace_fullSubcomplex hC.2.1) hκ (Set.range t)
        (Set.forall_mem_range.2 fun x => hP.isCardinalCompact hC.1 (t x) (hS' x))
        (.of_closure (fun K => ∀ n, Small.{w} (K.obj n)) fun T hT hcol x => ?_)⟩
    let T' : Set (C _⦋0⦌) := {x | ∃ hx, (⟨x, hx⟩ : (fullSubcomplex C P : SSet.{u}) _⦋0⦌) ∈ T}
    refine (hleast (a := T') ⟨fun x hx => ⟨hmem ⟨x, hx⟩, hT ⟨⟨x, hx⟩, rfl⟩⟩,
      fun K hK p c hp hc => ?_⟩ ((vertex_mem_fullSubcomplex_iff _).1 x.2)).2
    have hpP := range_le_fullSubcomplex p fun k => (vertex_mem_fullSubcomplex_iff _).1 (hp k).1
    obtain ⟨p, rfl⟩ : ∃ q, q ≫ (fullSubcomplex C P).ι = p := ⟨SSet.Subcomplex.lift p hpP, rfl⟩
    obtain ⟨c, rfl, -, hc'⟩ := (isFullInclusion_infinityCat_fullSubcomplex P).exists_isColimitCocone
      p hc (x := ⟨coconeApex c, (vertex_mem_fullSubcomplex_iff _).2
        (hP K hK _ c (fun k => (vertex_mem_fullSubcomplex_iff _).1 (hp k).1) hc)⟩) rfl
    have h₁ := hcol K hK (coconeCylinder c) (coconeApex c) (isColimitCocone_of_sset hc') fun k => by
      rw [ι₀_coconeCylinder]
      exact (hp k).2
    rw [coconeApex_coconeSpaceMap]
    exact ⟨(coconeApex c).2, h₁⟩

/-- **Modules over a ring.**  The complexes without homology in negative degrees are the connective
part of just one accessible t-structure of the derived category, whose coconnective part are the
complexes without homology in positive degrees.  Neither part contains the other. -/
theorem isAccessibleTStructure_derived_iff (R : Type u) [Ring R] [Nontrivial R] :
    (∀ Q, IsAccessibleTStructure.{u} (derivedInfinityCategory (ModuleCat.{u} R))
      (derivedGE (ModuleCat.{u} R) 0) Q ↔ Q = derivedLE (ModuleCat.{u} R) 0) ∧
      ¬ derivedGE (ModuleCat.{u} R) 0 ⊆ derivedLE (ModuleCat.{u} R) 0 ∧
      ¬ derivedLE (ModuleCat.{u} R) 0 ⊆ derivedGE (ModuleCat.{u} R) 0 := by
  have h := isAccessibleTStructure_derived R
  refine ⟨fun Q => ⟨fun hQ => ?_, fun hQ => hQ ▸ h⟩, fun hsub => ?_, fun hsub => ?_⟩
  · exact (TStructureSanity.rightOrthogonal_eq hQ.2.1).symm.trans
      (TStructureSanity.rightOrthogonal_eq h.2.1)
  · obtain ⟨x, hx⟩ := exists_isZero_homology_iff R 1
    exact (hx 1).1 (hsub (fun i hi => (hx i).2 (by omega)) 1 one_pos) rfl
  · obtain ⟨x, hx⟩ := exists_isZero_homology_iff R (-1)
    exact (hx (-1)).1 (hsub (fun i hi => (hx i).2 (by omega)) (-1) (by omega)) rfl

/-- The class of all objects is presentable exactly when `C` is. -/
theorem isPresentableClass_univ_iff (C : SSet.{u}) [Quasicategory C] :
    IsPresentableClass.{w} C Set.univ ↔ IsPresentable.{w} C := by
  have hq : Quasicategory (fullSubcomplex C Set.univ : SSet.{u}) :=
    FullSubcomplexSanity.quasicategory
  have htop : fullSubcomplex C Set.univ = ⊤ := FullSubcomplexSanity.univ_eq_top
  have : IsIso (fullSubcomplex C Set.univ).ι := by
    rw [htop]
    exact (Subcomplex.topIso C).isIso_hom
  have h := isPresentable_iff_of_trivialFibration.{w}
    (trivialFibrations_of_isIso (fullSubcomplex C Set.univ).ι)
  exact ⟨fun ⟨_, hP⟩ => h.1 hP, fun hC => ⟨hq, h.2 hC⟩⟩

/-- For a t-structure with every object connective, accessible means that `C` is presentable. -/
theorem isAccessibleTStructure_univ_iff {C : SSet.{u}} [Quasicategory C] {Q : Set (C _⦋0⦌)}
    (h : IsTStructure C Set.univ Q) :
    IsAccessibleTStructure.{w} C Set.univ Q ↔ IsPresentable.{w} C :=
  ⟨fun hA => hA.1.choose_spec,
    fun hC => ⟨⟨inferInstance, hC⟩, h, (isPresentableClass_univ_iff C).2 hC⟩⟩

/-- An inhabited full subcategory on initial objects of a quasicategory is contractible. -/
theorem trivialFibrations_toUnit_initial {C : SSet.{u}} [Quasicategory C] {P : Set (C _⦋0⦌)}
    (hne : P.Nonempty) (hP : ∀ z ∈ P, IsHomInitial C z) :
    trivialFibrations (stdSimplex.isTerminalObj₀.from (fullSubcomplex C P : SSet.{u})) := by
  have h : ∀ n, HasLiftingProperty (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι
      ((fullSubcomplex C P).ι ≫ stdSimplex.isTerminalObj₀.from C) :=
    hasLiftingProperty_fullSubcomplex_of_isInitialOver
      (fun z hz n σ τ _ h0 =>
        (isStronglyInitial_of_isHomInitial (hP z hz) n σ h0).imp fun l hl =>
          ⟨hl, stdSimplex.isTerminalObj₀.hom_ext _ _⟩)
      (fun c => ⟨hne.some, hne.some_mem,
        SSet.yonedaEquiv.symm.injective (stdSimplex.isTerminalObj₀.hom_ext _ _)⟩)
  rw [stdSimplex.isTerminalObj₀.hom_ext (stdSimplex.isTerminalObj₀.from _)
    ((fullSubcomplex C P).ι ≫ stdSimplex.isTerminalObj₀.from C), trivialFibrations,
    rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  exact h n

/-- The zero objects of a stable category form a presentable class. -/
theorem isPresentableClass_zeros {C : SSet.{u}} [Quasicategory C] (hC : IsStableCategory C) :
    IsPresentableClass.{w} C {v | IsZeroVertex C v} := by
  refine ⟨quasicategory_fullSubcomplex _,
    PresentableCategorySanity.isPresentable_of_contractible ?_⟩
  have h := trivialFibrations_toUnit_initial (P := {v | IsZeroVertex C v}) hC.exists_zero
    fun z hz => hz.1
  have : IsIso (SemiCartesianMonoidalCategory.toUnit (Δ[0] : SSet.{u})) :=
    (stdSimplex.isTerminalObj₀.uniqueUpToIso
      CartesianMonoidalCategory.isTerminalTensorUnit).isIso_hom
  rw [CartesianMonoidalCategory.toUnit_unique (SemiCartesianMonoidalCategory.toUnit _)
    (stdSimplex.isTerminalObj₀.from _ ≫ SemiCartesianMonoidalCategory.toUnit _)]
  exact (MorphismProperty.monomorphisms SSet.{u}).rlp.comp_mem _ _ h
    (trivialFibrations_of_isIso _)

/-- For the t-structure with only the zero objects connective, accessible means that `C` is
presentable. -/
theorem isAccessibleTStructure_zeros_iff {C : SSet.{u}} [Quasicategory C]
    (hC : IsStableCategory C) :
    IsAccessibleTStructure.{w} C {v | IsZeroVertex C v} Set.univ ↔ IsPresentable.{w} C :=
  ⟨fun h => h.1.choose_spec, fun h => ⟨⟨inferInstance, h⟩, TStructureSanity.isTStructure_zeros hC,
    isPresentableClass_zeros hC⟩⟩

/-- The complexes of vector spaces whose total homology has finite even dimension form a stable
category that is not presentable, a line being a retract of a plane.  Its t-structure with only the
zero objects connective is not accessible, although these form a presentable class. -/
theorem not_isAccessibleTStructure_evenComplexes (k : Type u) [Field k] :
    let C : SSet.{u + 1} := fullSubcomplex (derivedInfinityCategory (ModuleCat.{u} k))
      (evenComplexes k)
    IsTStructure C {v | IsZeroVertex C v} Set.univ ∧
      IsPresentableClass.{u} C {v | IsZeroVertex C v} ∧
      ¬ IsAccessibleTStructure.{u} C {v | IsZeroVertex C v} Set.univ := by
  have hC := isStableCategory_evenComplexes (k := k)
  have := hC.quasicategory
  refine ⟨TStructureSanity.isTStructure_zeros hC, isPresentableClass_zeros hC, fun h => ?_⟩
  exact not_isIdempotentComplete_evenComplexes k
    (((isAccessibleTStructure_zeros_iff hC).1 h).1 _ fun n => inferInstance)

end AccessibleTStructureSanity

end InfinityCat
