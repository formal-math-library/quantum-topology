import Canon.InfinityCat.RightComplete
import Canon.InfinityCat.RightComplete.Completion.Sanity
import Canon.Lemmas.InfinityCat.RightComplete.Criterion
import Canon.Lemmas.InfinityCat.RightComplete.Sequences

/-!
# Tests for right complete t-structures

One functor that sends each object to the tower of its covers decides whether a t-structure is right
complete.  Then every tower of the completion is the tower of the covers of an object, and an object
of arbitrarily low degree is zero; this is enough when the coconnective part is closed under
countable coproducts.

The derived infinity-category of a Grothendieck abelian category is right complete; the complexes in
it with homology bounded below are not, as a tower of them need not come from one.  Sequences of
objects can be equivalent to their right completion without being right complete.  The t-structure
whose only connective objects are zero is right complete when all objects are zero, and only then.
-/

namespace InfinityCat

namespace RightCompleteSanity

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed SSet Simplicial
  Opposite RightCompletionSanity

universe w v u

section Stable

variable {C : SSet.{u}} {P Q : Set (C _⦋0⦌)}

/-- A t-structure is right complete exactly when one functor that sends each object to the tower of
its covers is an equivalence. -/
theorem isRightComplete_iff (h : IsTStructure C P Q) {F : C ⟶ (rightCompletion C P Q : SSet.{u})}
    (hF : IsCoverFunctor P Q F) : IsRightComplete C P Q ↔ IsEquivalence F := by
  have := h.isStableCategory.quasicategory
  have : Quasicategory (rightCompletion C P Q : SSet.{u}) := FullSubcomplexSanity.quasicategory
  exact ⟨fun ⟨_, _, hG, hG'⟩ =>
    hG'.of_areNaturallyEquivalent (areNaturallyEquivalent_of_isCoverFunctor h hG hF),
    fun hF' => ⟨h, F, hF, hF'⟩⟩

/-- An object isomorphic to a cover is a cover. -/
theorem exists_isTruncationEdge_of_iso (h : IsTStructure C P Q) {x y y' : C _⦋0⦌} {k : ℤ}
    {e : Edge y x} (he : IsTruncationEdge C P Q k (yonedaEquiv.symm e.edge))
    (i : hoObj y ≅ hoObj y') :
    ∃ e' : Edge y' x, IsTruncationEdge C P Q k (yonedaEquiv.symm e'.edge) := by
  have := h.isStableCategory.quasicategory
  rw [isTruncationEdge_iff_bijective h] at he
  obtain ⟨e', he'⟩ := TwoCells.exists_homMk_eq
    (i.inv ≫ (Truncated.HomotopyCategory.homMk e.toTruncated : hoObj y ⟶ hoObj x))
  refine ⟨e', (isTruncationEdge_iff_bijective h k e').2
    ⟨(FurtherTheory.isTStructure_degree h (-k)).connective_of_iso ⟨i⟩ he.1, fun w hw => ?_⟩⟩
  rw [he']
  convert (he.2 w hw).comp ((Iso.refl (hoObj w)).homCongr i.symm).bijective using 2 with g
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (Category.id_comp _).symm)

/-- For a right complete t-structure every tower of the completion is the tower of the covers of an
object. -/
theorem exists_colimit (hc : IsRightComplete C P Q) (G : (rightCompletion C P Q : SSet.{u}) _⦋0⦌) :
    ∃ x : C _⦋0⦌, ∀ k : ℤ,
      ∃ e : Edge ((homOfVertex G.1).app _ (nerveEquiv.symm (ULift.up k))) x,
        IsTruncationEdge C P Q k (yonedaEquiv.symm e.edge) := by
  obtain ⟨h, F, hF, hF'⟩ := hc
  have := h.isStableCategory.quasicategory
  obtain ⟨x, i, hi⟩ := EquivalenceSanity.exists_invertible_edge_of_isEquivalence hF' G
  refine ⟨x, fun k => ?_⟩
  obtain ⟨e, he⟩ := exists_isTruncationEdge_app hF x k
  let ev := (rightCompletion C P Q).ι ≫ SSet.evalAt C (nerveEquiv.symm (ULift.up.{u} k))
  have hev (v : (rightCompletion C P Q : SSet.{u}) _⦋0⦌) :
      ev.app (op ⦋0⦌) v = (homOfVertex v.1).app (op ⦋0⦌) (nerveEquiv.symm (ULift.up k)) :=
    evalAt_app_eq_homOfVertex_app v.1 _
  obtain ⟨j⟩ := (hi.map ev).nonempty_invStruct
  have hj : IsIso (Truncated.HomotopyCategory.homMk (i.map ev).toTruncated :
    hoObj _ ⟶ hoObj _) := isIso_homMk_of_invStruct j
  exact exists_isTruncationEdge_of_iso h he (eqToIso (congrArg hoObj (hev _).symm) ≪≫
    @asIso _ _ _ _ _ hj ≪≫ eqToIso (congrArg hoObj (hev _)))

/-- For a right complete t-structure an object of arbitrarily low degree is zero. -/
theorem isZeroVertex_of_mem_coconnectiveUpTo (hc : IsRightComplete C P Q) {x : C _⦋0⦌}
    (hx : ∀ n, x ∈ coconnectiveUpTo C Q n) : IsZeroVertex C x := by
  obtain ⟨h, F, hF, hF'⟩ := hc
  have hC := h.isStableCategory
  have := hC.quasicategory
  have := hF'.2.1
  have h₀ {y : C _⦋0⦌} (hy : ∀ n, y ∈ coconnectiveUpTo C Q n) : IsZeroVertex _ (F.app _ y) := by
    refine (isFullInclusion_infinityCat_fullSubcomplex _).isZeroVertex_of_app <|
      isZeroVertex_of_evalAt fun k => ?_
    obtain ⟨k, rfl⟩ := nerveEquiv.symm.surjective k
    obtain ⟨e, he⟩ := exists_isTruncationEdge_app hF y k.down
    rw [isTruncationEdge_iff_bijective h] at he
    refine (congrArg (IsZeroVertex C) (evalAt_app_eq_homOfVertex_app _ _)).mpr
      (isZeroVertex_of_subsingleton hC ?_)
    have := (SatakeTheory.DerivedFoundations.mem_coconnectiveUpTo_iff h (-k.down - 1) y).1 (hy _) _
      (by rw [sub_add_cancel]; exact he.1)
    exact (he.2 _ he.1).1.subsingleton
  obtain ⟨z, hz⟩ := hC.exists_zero
  have := isEquivalence_hoFunctor_map hF'
  refine isZeroVertex_of_iso ((hoFunctor.map F).toFunctor.preimageIso
    ((isZero_hoObj (h₀ fun n => ?_)).iso (isZero_hoObj (h₀ hx)))) hz
  exact (SatakeTheory.DerivedFoundations.mem_coconnectiveUpTo_iff h n z).2 fun _ _ =>
    ⟨fun a b => (isZero_hoObj hz).eq_of_tgt a b⟩

/-- When the coconnective part is closed under countable coproducts, a t-structure is right complete
exactly when only zero has arbitrarily low degree. -/
theorem isRightComplete_iff_separated (h : IsTStructure C P Q)
    (hC : HasColimitsOfShape (DiscreteDiagram.sset (ULift.{u} ℕ)) C)
    (hQ : ∀ (c : DiscreteDiagram.sset (ULift.{u} ℕ) ⊗ Δ[1] ⟶ C) (x : C _⦋0⦌),
      IsColimitCocone c x → (∀ n, (ι₀ ≫ c).app _ n ∈ Q) → x ∈ Q) :
    IsRightComplete C P Q ↔ ∀ x, (∀ n, x ∈ coconnectiveUpTo C Q n) → IsZeroVertex C x :=
  ⟨fun hc _ => isZeroVertex_of_mem_coconnectiveUpTo hc, isRightComplete_of_separated h hC hQ⟩

end Stable

section Derived

open Limits

variable {A : Type u} [Category.{v} A] [Abelian A] [IsGrothendieckAbelian.{w} A]

variable (A) in
/-- The derived infinity-category of a Grothendieck abelian category is right complete. -/
theorem isRightComplete_derived :
    IsRightComplete (derivedInfinityCategory A) (derivedGE A 0) (derivedLE A 0) := by
  have h := TStructureSanity.isTStructure_derived.{w} A
  obtain ⟨R, hR, hRe⟩ := FurtherNotions.StableExample.exists_isEquivalence_rightCompletion.{w} A
  obtain rfl : R = forgetLastTerm _ _ _ :=
    (cancel_mono (rightCompletion _ _ _).ι).1 (hR.trans (forgetLastTerm_comp_ι _ _ _).symm)
  obtain ⟨s, hs, hs'⟩ := exists_section_lastTerm h
  exact ⟨h, _, isCoverFunctor_of_section hs', hs.comp hRe⟩

/-- The complexes with homology bounded below span a stable infinity-category with a t-structure
which is not right complete, although only zero has arbitrarily low degree in it. -/
theorem not_isRightComplete_bounded {X : A} (hX : ¬ IsZero X) :
    let C : SSet := fullSubcomplex (derivedInfinityCategory A) {x | ∃ n, x ∈ derivedGE A n}
    let P : Set (C _⦋0⦌) := {x | x.1 ∈ derivedGE A 0}
    let Q : Set (C _⦋0⦌) := {x | x.1 ∈ derivedLE A 0}
    IsTStructure C P Q ∧ (∀ x, (∀ n, x ∈ coconnectiveUpTo C Q n) → IsZeroVertex C x) ∧
      ¬ IsRightComplete C P Q := by
  have h := TStructureSanity.isTStructure_derived.{w} A
  have hR : {x | ∃ n, x ∈ derivedGE A n} =
      rightBounded (derivedInfinityCategory A) (derivedGE A 0) :=
    Set.ext fun x => exists_congr fun n => by rw [TStructureSanity.connectiveFrom_derived]
  rw [hR]
  refine ⟨isTStructure_rightBounded h, fun x => isZeroVertex_rightBounded h, fun hc => ?_⟩
  obtain ⟨T, hT, H⟩ := exists_tower_rightBounded.{w} hX
  obtain ⟨x, hx⟩ := exists_colimit hc ⟨_, hT⟩
  obtain ⟨k, hk⟩ := H x
  have := hx k
  rw [homOfVertex_diagramVertex_eq] at this
  exact hk _ this.choose_spec

end Derived

/-- Some other equivalence to the right completion is not enough.  When the connective sequences of
objects are those that begin with zero, the right completion is equivalent to all sequences, but the
functor to it forgets the first terms. -/
theorem not_isRightComplete_sequences {D : SSet.{u}} (hD : IsStableCategory D) {v : D _⦋0⦌}
    (hv : ¬ IsZeroVertex D v) :
    let C := (ihom (DiscreteDiagram.sset (ULift.{u} ℕ))).obj D
    let P : Set (C _⦋0⦌) := {x | IsZeroVertex D ((homOfVertex x).app (op ⦋0⦌) (ULift.up 0))}
    let Q : Set (C _⦋0⦌) :=
      {x | ∀ n ≠ 0, IsZeroVertex D ((homOfVertex x).app (op ⦋0⦌) (ULift.up n))}
    IsTStructure C P Q ∧ (∃ F : C ⟶ (rightCompletion C P Q : SSet.{u}), IsEquivalence F) ∧
      ¬ IsRightComplete C P Q := by
  obtain ⟨h, hF, x, hx, hx'⟩ := DiscreteDiagram.exists_isEquivalence_rightCompletion hD hv
  exact ⟨h, hF, fun hc => hx' (isZeroVertex_of_mem_coconnectiveUpTo hc hx)⟩

/-! ### The trivial t-structure -/

section Trivial

/-- A quasicategory that has an object and in which all objects are zero is equivalent to the
point. -/
theorem isEquivalence_toPoint {X : SSet.{u}} [Quasicategory X] (x₀ : X _⦋0⦌)
    (hX : ∀ x, IsZeroVertex X x) :
    IsEquivalence (stdSimplex.isTerminalObj₀.from X : X ⟶ Δ[0]) := by
  refine isEquivalence_of_trivialFibration _ fun n => ⟨fun {f g} sq => ?_⟩
  obtain ⟨l, hl⟩ : ∃ l : Δ[n] ⟶ X, (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι ≫ l = f := by
    cases n with
    | zero =>
      have : IsEmpty ((∂Δ[0] : SSet.{u}) _⦋0⦌) := by
        rw [boundary_zero]
        exact ⟨fun x => x.2.elim⟩
      exact ⟨const x₀, hom_ext_of_isEmpty_vertex _ _⟩
    | succ n => exact (isStronglyFinal_iff_isHomTerminal _).2 (hX _).2 n f rfl
  exact ⟨⟨⟨l, hl, stdSimplex.isTerminalObj₀.hom_ext _ _⟩⟩⟩

variable {C : SSet.{u}} (hC : IsStableCategory C)
include hC

/-- When only the zero objects are connective, a stable infinity-category is right complete exactly
when all its objects are zero: the others have arbitrarily low degree. -/
theorem isRightComplete_zeros_iff :
    IsRightComplete C {v | IsZeroVertex C v} Set.univ ↔ ∀ x, IsZeroVertex C x := by
  have := hC.quasicategory
  have ht := TStructureSanity.isTStructure_zeros hC
  refine ⟨fun h x => isZeroVertex_of_mem_coconnectiveUpTo h fun n => ?_, fun h => ?_⟩
  · let := suspensionHasShift hC
    exact ⟨((hoObj x)⟦-n⟧ : hoFunctor.obj C).as.as, Set.mem_univ _,
      (isShift_iff (suspensionShiftIso hC) hC n _ x).2
        ⟨(shiftFunctorCompIsoId _ (-n) n (neg_add_cancel n)).app (hoObj x)⟩⟩
  · obtain ⟨z, -⟩ := hC.exists_zero
    obtain ⟨F, hF⟩ := exists_isCoverFunctor ht
    have : Quasicategory (rightCompletion C {v | IsZeroVertex C v} Set.univ : SSet.{u}) :=
      FullSubcomplexSanity.quasicategory
    refine ⟨ht, F, hF, IsEquivalence.of_comp_right (isEquivalence_toPoint (F.app _ z) fun G =>
      (isFullInclusion_infinityCat_fullSubcomplex _).isZeroVertex_of_app <|
        isZeroVertex_of_evalAt fun k => h _) ?_⟩
    rw [stdSimplex.isTerminalObj₀.hom_ext (F ≫ _) (stdSimplex.isTerminalObj₀.from C)]
    exact isEquivalence_toPoint z h

end Trivial

/-- A simplicial set that is not a stable infinity-category with a t-structure is not right
complete: with no connective object there is none. -/
theorem not_isRightComplete_empty {C : SSet.{u}} (Q : Set (C _⦋0⦌)) : ¬ IsRightComplete C ∅ Q :=
  fun ⟨h, _⟩ => by
    obtain ⟨F, -, -, hF, -⟩ := h.exists_triangle h.isStableCategory.exists_zero.choose
    exact hF

end RightCompleteSanity

end InfinityCat
